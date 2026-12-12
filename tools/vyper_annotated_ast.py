#!/usr/bin/env python3
"""Export annotated ASTs with the pinned compiler's typed constant getter bases."""

from __future__ import annotations

import sys
from typing import NotRequired, TypeAlias, TypedDict, cast

from vyper import ast as vy_ast
from vyper.cli.vyper_compile import _parse_args
from vyper.compiler import OUTPUT_FORMATS, output
from vyper.compiler.phases import CompilerData
from vyper.semantics.types import DArrayT, SArrayT

__all__ = ["install_annotated_ast_export"]


Json: TypeAlias = str | int | float | bool | None | list["Json"] | dict[str, "Json"]


class DeclarationNode(TypedDict):
    node_id: int
    getter_base: NotRequired[dict[str, Json]]


class ModuleNode(TypedDict):
    body: list[DeclarationNode]


class AnnotatedAst(TypedDict):
    contract_name: str
    ast: ModuleNode
    imports: list[ModuleNode]


def _getter_base(decl: vy_ast.VariableDecl) -> vy_ast.VyperNode:
    getter = decl._expanded_getter
    base = getter.body[0].value
    for index in reversed(range(len(getter.args.args))):
        if not (isinstance(base, vy_ast.Subscript)
                and isinstance(base.slice, vy_ast.Name)
                and base.slice.id == f"arg{index}"):
            raise ValueError(f"unexpected getter subscript for {decl.target.id} at argument {index}")
        base = base.value
    return base


def _build_annotated_ast(compiler_data: CompilerData) -> AnnotatedAst:
    annotated = cast(AnnotatedAst, output.build_annotated_ast_dict(compiler_data))
    modules = [compiler_data.annotated_vyper_module, *output._get_reachable_imports(compiler_data)]
    exported_modules = (annotated["ast"], *annotated["imports"])
    for module, exported in zip(modules, exported_modules, strict=True):
        declarations = {node["node_id"]: node for node in exported["body"]}
        for decl in module.get_children(vy_ast.VariableDecl, {"is_public": True, "is_constant": True}):
            if isinstance(decl.target._metadata["type"], (SArrayT, DArrayT)):
                declarations[decl.node_id]["getter_base"] = _getter_base(decl).to_dict()
    return annotated


def install_annotated_ast_export() -> None:
    OUTPUT_FORMATS["annotated_ast_dict"] = _build_annotated_ast


if __name__ == "__main__":
    install_annotated_ast_export()
    _parse_args(sys.argv[1:])
