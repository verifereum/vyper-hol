Theory vyperTestDefs_functional_codegen_types_test_identifier_naming[no_sig_docs]
Ancestors jsonToVyper
Libs vyperTestLib
val () = holbuild_extra_deps ["../vyper-test-exports/functional/codegen/types/test_identifier_naming.json", "../vyper-test-exports/functional/codegen/types/test_identifier_naming.json.provenance", "../../VYPER_PIN", "../semantics-profile.json", "../semantics-test-constraints.txt", "../semantics-build-constraints.txt", "../../tools/vyper_test_exports.py", "../../tools/vyper_test_export_plugin.py", "../../tools/vyper_annotated_ast.py", "../../.github/actions/setup-vyper-test-exports/action.yml", "../vyper-regression"];
val () = make_definitions_for_file ("functional_codegen_types_test_identifier_naming", "../vyper-test-exports/functional/codegen/types/test_identifier_naming.json");
