#!/usr/bin/env python3
"""Check the Lean obligations against rango_h from this checkout of r24."""

import ast
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
r24 = HERE.parent / "uno_r24.py"
tree = ast.parse(r24.read_text(encoding="utf-8"), filename=str(r24))
# Evaluate just the pure range function, without loading a SAT backend.
fn, = [n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == "rango_h"]
scope = {"__builtins__": {"min": min, "max": max, "range": range}}
exec(compile(ast.Module(body=[fn], type_ignores=[]), str(r24), "exec"), scope)
expected = [(k, h) for k in range(1, 19) for h in scope["rango_h"](k)]
source = (HERE / "ES7" / "CasesG.lean").read_text(encoding="utf-8")
rows = re.findall(r"^  g(\d+)_(\d+) : P (\d+) (\d+)$", source, re.MULTILINE)
names = [(int(i), int(j)) for i, j, _, _ in rows]
pairs = [(int(i), int(j)) for _, _, i, j in rows]
if names != pairs or pairs != expected or len(set(pairs)) != 142 or len(pairs) != 142:
    raise SystemExit(f"Case mismatch. Missing {set(expected)-set(pairs)}, extra {set(pairs)-set(expected)}")
if list(scope["rango_h"](0)) != list(range(3, 12)):
    raise SystemExit("Unexpected k = 0 range")
print("G agrees with uno_r24.rango_h for all 142 distinct cases. F has 9 original cases.")
