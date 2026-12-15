Theory vyperTestDefs_functional_codegen_calling_convention_test_modifiable_external_contract_calls[no_sig_docs]
Ancestors jsonToVyper
Libs vyperTestLib
val () = holbuild_extra_deps ["../vyper-test-exports/functional/codegen/calling_convention/test_modifiable_external_contract_calls.json", "../vyper-test-exports/functional/codegen/calling_convention/test_modifiable_external_contract_calls.json.provenance", "../../VYPER_PIN", "../semantics-profile.json", "../semantics-test-constraints.txt", "../semantics-build-constraints.txt", "../../tools/vyper_test_exports.py", "../../tools/vyper_test_export_plugin.py", "../../tools/vyper_annotated_ast.py", "../../.github/actions/setup-vyper-test-exports/action.yml", "../vyper-regression"];
val () = make_definitions_for_file ("functional_codegen_calling_convention_test_modifiable_external_contract_calls", "../vyper-test-exports/functional/codegen/calling_convention/test_modifiable_external_contract_calls.json");
