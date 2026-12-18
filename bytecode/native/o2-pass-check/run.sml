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

  val number = valOf o IntInf.fromString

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
    | #"n" => mk_n (number value)
    | _ => raise Fail ("unknown operand " ^ field)
    end

  fun operandField value =
    case read_operand value of
      ("n", (_, value)) => "n" ^ IntInf.toString value
    | (kind, (name, _)) => kind ^ name

  fun instruction next paramIndex (operation :: count :: fields) =
        let
          val outputs = valOf (Int.fromString count)
          val code = opcode operation
          val (inputs, nextParam) =
            if is_param code then ([mk_n paramIndex], paramIndex + 1)
            else (stack_operands code (map operand (List.drop (fields, outputs))), paramIndex)
        in (make_inst next code inputs (List.take (fields, outputs)), nextParam) end
    | instruction _ _ _ = raise Fail "malformed instruction"

  fun instructions (("I" :: fields) :: rest) next paramIndex acc =
        let val (inst, nextParam) = instruction next paramIndex fields
        in instructions rest (next + 1) nextParam (inst :: acc) end
    | instructions rest next paramIndex acc = (rev acc, rest, next, paramIndex)

  fun blocks (["B", label] :: rest) next paramIndex bbs bounds =
        let
          val (body, bounds') = case rest of
              ["Q", eom] :: tail => (tail, (label, number eom) :: bounds)
            | _ => (rest, bounds)
          val (insts, rest', next', nextParam) = instructions body next paramIndex []
        in blocks rest' next' nextParam ((label, insts) :: bbs) bounds' end
    | blocks rest next _ bbs bounds = (rev bbs, bounds, rest, next)

  fun allocations (["A", index, position] :: rest) start acc =
        allocations rest start ((start + number index, number position) :: acc)
    | allocations rest _ acc = (rest, acc)

  fun readFunction (["F", name, noinline, buffer, returns, param, publishes] ::
                    ["M", eom] :: rest) next =
        let
          val (body, forced) = allocations rest next []
          val (bbs, bounds, rest', next') = blocks body next 0 [] []
          val fmp = Option.map (fn hidden => (hidden, parseBool publishes)) (parseOption parseBool param)
          val func = make_func name (parseBool noinline) (parseOption parseBool buffer)
                       (parseOption number returns) fmp (parseOption number eom) bounds forced bbs
        in (func, rest', next') end
    | readFunction _ _ = raise Fail "malformed function"

  fun functions [] _ acc = rev acc
    | functions rows next acc =
        let val (func, rest, next') = readFunction rows next
        in functions rest next' (func :: acc) end

  fun reservations (["R", start, size] :: rest) acc =
        reservations rest ((number start, number size) :: acc)
    | reservations rest acc = (rev acc, rest)

  fun bytes hex =
    let
      fun read i =
        if i = String.size hex then []
        else valOf (StringCvt.scanString (IntInf.scan StringCvt.HEX)
                      (String.substring (hex, i, 2))) :: read (i + 2)
    in data_bytes (read 0) end

  fun items (["J", label] :: rest) acc = items rest (data_label label :: acc)
    | items (["H", hex] :: rest) acc = items rest (bytes hex :: acc)
    | items rest acc = (rev acc, rest)

  fun sections (["D", label] :: rest) acc =
        let val (content, next) = items rest []
        in sections next (make_data label content :: acc) end
    | sections rest acc = (rev acc, rest)

  fun readUnit (["X", entry] :: rest) =
        let
          val (reserved, rest') = reservations rest []
          val (data, body) = sections rest' []
        in make_unit (parseOption (fn name => name) entry) reserved (functions body 0 []) data end
    | readUnit _ = raise Fail "missing context header"

  fun formatFunction emit func =
    let
      val (name, (noinline, (buffer, (returns, (fmp, bbs))))) = read_func func
      val (param, publishes) = case fmp of NONE => ("-", "-")
                                         | SOME (p, q) => (formatBool p, formatBool q)
      fun inst (code, (ops, outputs)) =
        let val inputs = if is_param code then [] else stack_operands code ops
        in emit (["I", opcodeName code, Int.toString (length outputs)] @
                 outputs @ map operandField inputs) end
      fun block (label, insts) = (emit ["B", label]; List.app inst insts)
    in
      emit ["F", name, formatBool noinline, formatOption formatBool buffer,
            formatOption IntInf.toString returns, param, publishes];
      List.app block bbs
    end

  fun show "*" emit unit =
        let val (entry, funcs) = parts unit
        in emit ["X", formatOption (fn name => name) entry]; List.app (formatFunction emit) funcs end
    | show target emit unit =
        Option.app (formatFunction emit) (find_func unit target)

  fun seedUnit rows =
    let val unit = readUnit rows in (unit, make_supply unit) end

  fun seed "*" rows _ = seedUnit rows
    | seed _ rows (unit, supply) =
        let
          val (func, rest, _) = readFunction rows (next_id supply)
          val () = if null rest then () else raise Fail "extra function in pin cut"
          val unit' = seed_func unit func
        in (unit', make_supply unit') end

  fun dispatchIndex "g1" = 0
    | dispatchIndex "g4" = 1
    | dispatchIndex position = valOf (Int.fromString position) + 1

  datatype 'a outcome = Completed of 'a | Failed of exn | TimedOut

  fun fmpDeadline run =
    let
      open MLton
      val alarm = Itimer.signal Itimer.Real
      val previous = Signal.getHandler alarm
      fun timer value = Itimer.set (Itimer.Real, {interval = Time.zeroTime, value = value})
      val active = ref true
      val result = Thread.switch (fn caller =>
        let
          fun finish outcome = Thread.switch (fn _ =>
            (active := false; timer Time.zeroTime; Thread.prepare (caller, outcome)))
          val worker = Thread.new (fn () => finish (Completed (run ()) handle error => Failed error))
          val () = Signal.setHandler (alarm, Signal.Handler.handler (fn interrupted =>
            if !active then (active := false; Thread.prepare (caller, TimedOut)) else interrupted))
          val () = timer (Time.fromSeconds 2)
        in Thread.prepare (worker, ()) end)
      val () = Signal.setHandler (alarm, previous)
    in
      case result of
        Completed value => value
      | Failed error => raise error
      | TimedOut => raise Fail "native timeout (2 s)"
    end

  fun apply "g2" _ _ = raise Fail "no dispatcher arm"
    | apply "g3" _ _ = raise Fail "no dispatcher arm"
    | apply "g5" _ (unit, _) =
        let val unit' = inline_pass unit in (unit', make_supply unit') end
    | apply "g6" _ (unit, supply) = (prune_pass unit, supply)
    | apply position target (unit, supply) =
        let
          val (supported, runner) = List.nth (dispatch, dispatchIndex position)
          val () = if supported then () else raise Fail "no dispatcher arm"
          val func = case find_func unit target of
              SOME f => f | NONE => raise Fail "function missing from HOL context"
          fun run () = runner unit supply func
          val outcome = if position = "38" then fmpDeadline run else run ()
          val result = case outcome of SOME r => r | NONE => raise Fail "pass returned NONE"
          val (newFunc, (labels, (relabels, newSupply))) = pass_result result
          val unit' = valOf (put_func unit newFunc)
          val updated = case update_labels labels relabels unit' of
              SOME u => u | NONE => raise Fail "pass label map was rejected"
        in (updated, newSupply) end

  fun run isolated input output =
    let
      fun emit fields = TextIO.output (output, String.concatWith "\t" fields ^ "\n")

      fun restore target rows state = seed target (rev rows) state
      fun flush [] _ _ state = state
        | flush (key as ["C", _, _, "g0", _, "*"]) _ expected _ =
            (emit key; SOME (seedUnit (rev expected)))
        | flush (key as ["C", _, _, position, _, target]) beforeRows expected (SOME state) =
            let
              val () = emit key
              val current = if isolated then restore target beforeRows state else state
              fun stopped reason = (emit ["E", reason]; restore target expected state)
              val advanced =
                (let val result as (unit, _) = apply position target current
                 in show target emit unit
                  ; if isolated then restore target expected state else result
                 end)
                handle compilerNativeRuntime.Stuck reason => stopped ("native stuck: " ^ reason)
                     | Fail reason => stopped reason
                     | Overflow => stopped "native overflow"
                     | Match => stopped "native pattern match failed"
                     | Bind => stopped "native pattern binding failed"
                     | Subscript => stopped "native subscript out of range"
            in SOME advanced end
        | flush _ _ _ _ = raise Fail "malformed cut"

      fun loop key beforeRows expected readingExpected state =
        case TextIO.inputLine input of
          NONE => ignore (flush key beforeRows expected state)
        | SOME line =>
            case String.fields (fn c => c = #"\t") (String.substring (line, 0, size line - 1)) of
              cut as ("C" :: _) =>
                loop cut [] [] false (flush key beforeRows expected state)
            | ["P"] => loop key beforeRows expected true state
            | row => if readingExpected then loop key beforeRows (row :: expected) true state
                     else loop key (row :: beforeRows) expected false state
    in loop [] [] [] false NONE end
end

val () =
  case CommandLine.arguments () of
    [] => O2PassCheck.run false TextIO.stdIn TextIO.stdOut
  | ["--per-position"] => O2PassCheck.run true TextIO.stdIn TextIO.stdOut
  | _ => raise Fail "usage: o2-pass-check [--per-position]"
