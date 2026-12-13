structure O2PassCheck : sig
  val run : bool -> TextIO.instream -> TextIO.outstream -> unit
end = struct
  open o2PassML

  fun parseBool "0" = false
    | parseBool "1" = true
    | parseBool value = raise Fail ("invalid boolean " ^ value)

  fun formatBool value = if value then "1" else "0"

  fun parseOption parse "-" = NONE
    | parseOption parse value = SOME (parse value)

  fun formatOption format NONE = "-"
    | formatOption format (SOME value) = format value

  fun opcode name =
    case List.find (fn (text, _) => text = name) opcodes of
      SOME (_, code) => code
    | NONE => raise Fail ("unsupported opcode " ^ name)

  fun opcodeName code =
    #1 (valOf (List.find (fn (_, item) => item = code) opcodes))

  fun operand field =
    let val value = String.extract (field, 1, NONE)
    in case String.sub (field, 0) of
      #"v" => mk_v value
    | #"l" => mk_l value
    | #"n" => mk_n (valOf (IntInf.fromString value))
    | _ => raise Fail ("unknown operand " ^ field)
    end

  fun operandField value =
    case read_operand value of
      ("n", (_, number)) => "n" ^ IntInf.toString number
    | (kind, (name, _)) => kind ^ name

  fun instruction next paramIndex (operation :: count :: pin :: fields) =
        let
          val outputs = valOf (Int.fromString count)
          val code = opcode operation
          val (inputs, nextParam) =
            if is_param code then ([mk_n paramIndex], paramIndex + 1)
            else (stack_operands code (map operand (List.drop (fields, outputs))), paramIndex)
        in (make_inst next code inputs (List.take (fields, outputs))
              (parseOption (valOf o IntInf.fromString) pin), nextParam) end
    | instruction _ _ _ = raise Fail "malformed instruction"

  fun instructions (("I" :: fields) :: rest) next paramIndex acc =
        let val (inst, nextParam) = instruction next paramIndex fields
        in instructions rest (next + 1) nextParam (inst :: acc) end
    | instructions rest next paramIndex acc = (rev acc, rest, next, paramIndex)

  fun blocks (["B", label] :: rest) next paramIndex acc =
        let val (insts, rest', next', nextParam) = instructions rest next paramIndex []
        in blocks rest' next' nextParam ((label, insts) :: acc) end
    | blocks rest next _ acc = (rev acc, rest, next)

  fun functions (["F", name, noinline, buffer, returns, param, publishes] :: rest) next acc =
        let
          val (bbs, rest', next') = blocks rest next 0 []
          val fmp = case parseOption parseBool param of
                      NONE => NONE
                    | SOME hidden => SOME (hidden, parseBool publishes)
          val func = make_func name (parseBool noinline) (parseOption parseBool buffer)
                       (parseOption (valOf o IntInf.fromString) returns) fmp bbs
        in functions rest' next' (func :: acc) end
    | functions [] _ acc = rev acc
    | functions _ _ _ = raise Fail "malformed function"

  fun applyPass pass position live func =
    case pass of
      "AffineFoldingPass" => SOME (affine_pass func)
    | "AlgebraicOptimizationPass" => SOME (#1 (algebraic_pass (make_supply func) func))
    | "Mem2Var" => Option.map #1 (mem2var_pass (make_supply func) func)
    | "LoadElimination" => SOME (load_pass func)
    | "RevertToAssert" => SOME (#1 (rta_pass (make_supply func) func))
    | "RemoveUnusedVariablesPass" => SOME (unused_pass func)
    | "CSE" => SOME (cse_pass (if position = "34" then 6 else 20) func)
    | "BranchOptimizationPass" => SOME (#1 (branch_python_pass live (make_supply func) func))
    | "BranchOptimizationHOL" => SOME (#1 (branch_hol_pass (make_supply func) func))
    | "AssertCombinerPass" => SOME (#1 (assert_pass (make_supply func) func))
    | "FmpPrunePass" => fmp_pass func
    | _ => case List.find (fn (name, _) => name = pass) d1_passes of
             SOME (_, transform) => SOME (transform func)
           | NONE => raise Fail ("unsupported pass " ^ pass)

  fun formatFunction emit func =
    let
      val (name, (noinline, (buffer, (returns, (fmp, bbs))))) = read_func func
      val (param, publishes) = case fmp of NONE => ("-", "-")
                                         | SOME (p, q) => (formatBool p, formatBool q)
      fun inst (code, (ops, (outputs, pin))) =
        let val inputs = if is_param code then [] else stack_operands code ops
        in emit (["I", opcodeName code, Int.toString (length outputs),
                  formatOption IntInf.toString pin] @
                 outputs @ map operandField inputs) end
      fun block (label, insts) = (emit ["B", label]; List.app inst insts)
    in
      emit ["F", name, formatBool noinline, formatOption formatBool buffer,
            formatOption IntInf.toString returns, param, publishes];
      List.app block bbs
    end

  fun runCut identity emit pass position target rows =
    let
      fun run (["X", entry] :: rest) =
            let
              val (liveRows, body) = List.partition (fn ["L", _, _] => true | _ => false) rest
              val (queryRows, nonQueries) = List.partition
                (fn ["Q", _, _] => true | _ => false) body
              val (layoutRows, instRows) = List.partition
                (fn kind :: _ => List.exists (fn tag => tag = kind) ["J", "U", "M"]
                  | [] => false) nonQueries
              val funcs = functions instRows 0 []
              val entryName = parseOption (fn name => name) entry
              fun live label =
                case List.find (fn [_, key, _] => key = label | _ => false) liveRows of
                  SOME [_, _, count] => valOf (IntInf.fromString count)
                | _ => raise Fail ("missing liveness for " ^ label)
              fun query ["Q", reader, writer] =
                    (valOf (IntInf.fromString reader), valOf (IntInf.fromString writer))
                | query _ = raise Fail "malformed alias query"
              fun formatAnswers () =
                case funcs of
                  [func] => List.app (fn answer => emit ["Q", formatBool answer])
                    (memory_alias_queries func (map query queryRows))
                | _ => raise Fail "expected a single function for alias queries"
              fun concretize () =
                let
                  fun num value = valOf (IntInf.fromString value)
                  val reserved = List.mapPartial (fn ["J", pos, size] =>
                    SOME (num pos, num size) | _ => NONE) layoutRows
                  fun addLayout func =
                    let
                      val name = #1 (read_func func)
                      val eom = List.mapPartial (fn ["U", owner, size] =>
                        if owner = name then SOME (num size) else NONE
                        | _ => NONE) layoutRows
                      val allocations = List.mapPartial (fn ["M", owner, id, pos, size] =>
                        if owner = name then SOME (num id, (num pos, num size)) else NONE
                        | _ => NONE) layoutRows
                    in layout_fn func (Option.map #1 (List.getItem eom)) allocations end
                  val ctx = layout_ctx (make_ctx (map addLayout funcs) entryName) reserved
                  val func = valOf (find_fn ctx target)
                in
                  case concretize_pass ctx func of
                    SOME result => (SOME target, [result])
                  | NONE => raise Fail "concretize pass returned NONE"
                end
              val (resultEntry, resultFuncs) =
                if identity orelse pass = "MemoryAliasQueries" then (entryName, funcs)
                else if pass = "FunctionInlinerPass" then read_ctx (inline_pass (make_ctx funcs entryName))
                else if pass = "ConcretizeMemLocPass" then concretize ()
                else if (pass = "DeadStoreElimination" andalso position = "29") orelse
                        pass = "MemoryStoreSurvivors" then
                  (entryName, map memory_store_pass funcs)
                else case funcs of
                       [func] => (entryName, [valOf (applyPass pass position live func)
                                               handle Option => raise Fail "pass returned NONE"])
                     | _ => raise Fail "expected a single function"
            in
              emit ["X", formatOption (fn name => name) resultEntry];
              if identity then List.app emit (liveRows @ queryRows) else ();
              if not identity andalso pass = "MemoryAliasQueries" then formatAnswers ()
              else if not identity andalso pass = "MemoryStoreSurvivors" then
                List.app (fn func => List.app (fn id => emit ["D", IntInf.toString id])
                  (instruction_ids func)) resultFuncs
              else List.app (formatFunction emit) resultFuncs;
              if identity then List.app emit layoutRows else ()
            end
        | run _ = raise Fail "missing context row"
    in
      run rows handle compilerNativeRuntime.Stuck reason => emit ["E", reason]
                    | Fail reason => emit ["E", reason]
                    | Overflow => emit ["E", "overflow"]
    end

  fun run identity input output =
    let
      fun emit fields = TextIO.output (output, String.concatWith "\t" fields ^ "\n")
      fun flush [] _ = ()
        | flush (key as ["C", _, _, position, pass, target]) rows =
            (emit key; runCut identity emit pass position target (rev rows))
        | flush _ _ = raise Fail "malformed cut"
      fun loop key rows =
        case TextIO.inputLine input of
          NONE => flush key rows
        | SOME line =>
            case String.fields (fn c => c = #"\t") (String.substring (line, 0, size line - 1)) of
              cut as ("C" :: _) => (flush key rows; loop cut [])
            | row => loop key (row :: rows)
    in loop [] [] end
end

val () =
  case CommandLine.arguments () of
    [] => O2PassCheck.run false TextIO.stdIn TextIO.stdOut
  | ["--identity"] => O2PassCheck.run true TextIO.stdIn TextIO.stdOut
  | _ => raise Fail "usage: o2-pass-check [--identity]"
