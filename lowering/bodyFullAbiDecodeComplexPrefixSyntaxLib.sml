(* Shared quotations for the complex-header prefix and its projection. *)
structure bodyFullAbiDecodeComplexPrefixSyntaxLib =
struct
open HolKernel boolLib bossLib
open bodyFullAbiDecodeInterfaceTheory abiDecodePtrPrimsTheory
     abiDecoderCoherenceTheory abiDecoderMemberInfosTheory abiDecodePtrMemberFrameTheory
     abiDecoderReentryTheory abiEncoderTheory vyperABITheory valueEncodingTheory
     loweringStateRelDefsTheory compileEnvTheory emitHelperPropsTheory
     venomStateTheory venomInstTheory wordsTheory listTheory finite_mapTheory
     fragExecTheory

val guarded_to_buf_entry = bodyFullAbiDecodeRuntimeLoopSyntaxLib.guarded_to_buf_entry;
val guarded_decoder_pre = bodyFullAbiDecodeRuntimeLoopSyntaxLib.guarded_decoder_pre;

val empty_member_entry = ``\dst src opc base_op hi elems env sf tys tvs live protected start finish s G tn d.
    LIST_REL (abi_decoder_coherent ce env sf) tys tvs /\
    elems = abi_decoder_member_infos sf ce tys /\ hi <> Lit 0w /\
    (?off h. eval_operand src s = SOME (n2w off) /\
      eval_operand hi s = SOME (n2w h) /\
      off+SUM (MAP (abi_embedded_static_size ce.ce_struct_fields) tys) <= h /\
      h <= w2n input_word+LENGTH input_bytes) /\
    compile_abi_decode_complex_elems dst src opc base_op hi elems 0 0 start =
      ((),finish) /\
    eval_operand dst s = SOME (n2w d) /\
    (^guarded_decoder_pre) live protected start finish dst src opc base_op hi d d
      (SUM (MAP (type_memory_bytes ce) tys)) s G tn``;
end
