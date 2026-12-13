Theory vyperTestDefs_functional_codegen_storage_variables_test_dynamic_member_writes_part1[no_sig_docs]
Ancestors jsonToVyper
Libs vyperTestLib
val () = holbuild_extra_deps ["../vyper-test-exports/functional/codegen/storage_variables/test_dynamic_member_writes.json", "../vyper-test-exports/functional/codegen/storage_variables/test_dynamic_member_writes.json.provenance", "../../VYPER_PIN", "../semantics-profile.json", "../semantics-test-constraints.txt", "../semantics-build-constraints.txt", "../../tools/vyper_test_exports.py", "../../tools/vyper_test_export_plugin.py", "../../tools/vyper_annotated_ast.py", "../../.github/actions/setup-vyper-test-exports/action.yml", "../vyper-regression"];
val () = make_definitions_for_file_range ("functional_codegen_storage_variables_test_dynamic_member_writes", "../vyper-test-exports/functional/codegen/storage_variables/test_dynamic_member_writes.json", 37, 4);
