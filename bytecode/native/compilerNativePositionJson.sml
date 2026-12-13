structure compilerNativePositionJson = struct
  structure M = compilerNativePositionML
  structure E = compilerNativePositionML_0

  fun quoted text = let
    fun escape #"\"" = "\\\""
      | escape #"\\" = "\\\\"
      | escape c =
          if Char.ord c < 32 then
            "\\u" ^ StringCvt.padLeft #"0" 4 (Int.fmt StringCvt.HEX (Char.ord c))
          else String.str c
  in "\"" ^ String.translate escape text ^ "\"" end

  fun array items = "[" ^ String.concatWith "," items ^ "]"
  fun field (key, value) = quoted key ^ ":" ^ value
  fun obj fields = "{" ^ String.concatWith "," (map field fields) ^ "}"

  fun operand opnd =
    case M.trace_operand_parts opnd of
      (kind, (SOME n, _)) => array [quoted kind, IntInf.toString n]
    | (kind, (NONE, name)) => array [quoted kind, quoted name]

  fun instruction inst = let
    val (opcode, (operands, outputs)) = M.trace_inst_parts inst
  in array [quoted (M.trace_opcode opcode), array (map operand operands),
            array (map quoted outputs)] end

  fun block b = let
    val (label, instructions) = M.trace_block_parts b
  in array [quoted label, array (map instruction instructions)] end

  fun func f tags = let
    val (name, blocks) = M.trace_fn_parts f
  in array ([quoted name, array (map block blocks)] @ tags) end

  fun data_item item =
    case M.trace_item_parts item of
      (SOME bytes, _) => array [quoted "bytes", quoted (compilerNativeParity.hex_bytes bytes)]
    | (NONE, label) => array [quoted "label", quoted label]

  fun section d = let
    val (label, items) = M.trace_section_parts d
  in array [quoted label, array (map data_item items)] end

  fun events [] _ = []
    | events (E.VenomUnit (position, u) :: rest) _ = let
        val (entry, (functions, data)) = M.trace_unit_parts u
      in array [IntInf.toString position,
                (case entry of SOME name => quoted name | NONE => "null"),
                array (map (fn f => func f []) functions),
                array (map section data)] :: events rest 0 end
    | events (E.VenomFunction f :: rest) n = let
        val tags = if n mod 9 = 1 then
          [array (map (array o map Bool.toString) (M.trace_allocation_escapes f))]
          else []
      in func f tags :: events rest (n + 1) end

  fun finish dir (name, emitted) = let
    val trace = M.take_trace ()
    val path = OS.Path.concat (dir, name ^ ".json")
    val out = TextIO.openOut path
    val text = obj [("complete", Bool.toString emitted), ("events", array (events trace 0))]
  in
    (TextIO.output (out, text ^ "\n") handle e => (TextIO.closeOut out; raise e));
    TextIO.closeOut out
  end

  fun run () = let
    val dir = case OS.Process.getEnv "NATIVE_VENOM_TRACE" of
                SOME dir => dir
              | NONE => raise Fail "set NATIVE_VENOM_TRACE to a separate output directory"
    val () = case CommandLine.arguments () of
                 fixtures :: _ =>
                   if OS.FileSys.fullPath dir = OS.FileSys.fullPath fixtures then
                     raise Fail "NATIVE_VENOM_TRACE would overwrite the fixture JSON"
                   else ()
               | [] => ()
  in
    compilerNativeJson.finish_fixture := finish dir;
    compilerNativeJson.run true
  end

  fun fail message =
    (TextIO.output (TextIO.stdErr, message ^ "\n");
     TextIO.flushOut TextIO.stdErr;
     Posix.Process.exit 0w2)

  fun main () =
    run () handle compilerNativeJson.Usage message => fail message
                | e => fail (General.exnMessage e)
end

fun main () = compilerNativePositionJson.main ()
