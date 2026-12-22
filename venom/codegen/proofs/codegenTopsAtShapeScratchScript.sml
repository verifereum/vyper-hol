(* Scratch: statement texts of the code generator's tops at a general shape.
   Every text is admitted; nothing here is proved. *)
Theory codegenTopsAtShapeScratch
Ancestors
  codegenLabelDisciplined codegenEntrySim codegenEntryRel codeJumpMap
  fnSimSpec contextCodegenRel codegenRel unitShapeDefs o2UnitShapeDefs
  venomExecSemantics venomState asmSem symbolResolve codegen

val _ = Parse.hide "cp";

Theorem codegen_entry_asm_sim_state_at:
  !sh lo o2pc fuel rpolicy unit cp prog Inv vs as.
    code_jump_map_ok prog lo o2pc /\
    generate_context_plan unit.cu_context = SOME cp /\
    codegen_assembly rpolicy unit = SOME prog /\
    unit_shape_ok_at sh unit /\
    codegen_context_obligations Inv unit.cu_context cp /\
    codegen_reachability_package Inv unit.cu_context vs /\
    codegen_asm_entry_rel_reloc lo cp prog vs as
    ==>
    (!ret vs'. run_context fuel unit.cu_context vs <> IntRet ret vs') /\
    (!vs'. run_context fuel unit.cu_context vs = Halt vs' ==>
       ?n as'. asm_steps lo o2pc prog n as = AsmHalt as' /\
               venom_asm_terminal_rel vs' as') /\
    (!a vs'. run_context fuel unit.cu_context vs = Abort a vs' ==>
       ?n as'.
         ((a = Revert_abort /\ asm_steps lo o2pc prog n as = AsmRevert as') \/
          (a = ExHalt_abort /\ asm_steps lo o2pc prog n as = AsmFault as')) /\
         venom_asm_terminal_rel vs' as')
Proof
  cheat
QED

(* Prints each text's free variables and the theory of every constant in it. *)
val _ =
  let
    val tm = concl codegen_entry_asm_sim_state_at
    val consts = HOLset.listItems
      (List.foldl (fn (c, s) => HOLset.add (s, c))
         (HOLset.empty String.compare)
         (map (fn c => let val {Name, Thy, ...} = dest_thy_const c
                       in Thy ^ "$" ^ Name end)
              (find_terms is_const tm)))
  in
    print ("FREE VARS: [" ^
      String.concatWith ", " (map (fst o dest_var) (free_vars tm)) ^ "]\n");
    print ("CONSTANTS: " ^ String.concatWith " " consts ^ "\n")
  end
