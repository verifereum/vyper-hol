Theory vyperTestDefs_functional_examples_storage_test_advanced_storage[no_sig_docs]
Ancestors jsonToVyper
Libs vyperTestLib
val () = holbuild_extra_deps ["../vyper-test-exports/functional/examples/storage/test_advanced_storage.json", "../vyper-test-exports/functional/examples/storage/test_advanced_storage.json.provenance", "../../VYPER_PIN", "../semantics-profile.json", "../semantics-test-constraints.txt", "../semantics-build-constraints.txt", "../../tools/vyper_test_exports.py", "../../tools/vyper_test_export_plugin.py", "../../tools/vyper_annotated_ast.py", "../../.github/actions/setup-vyper-test-exports/action.yml", "../vyper-regression"];
val () = make_definitions_for_file ("functional_examples_storage_test_advanced_storage", "../vyper-test-exports/functional/examples/storage/test_advanced_storage.json");
