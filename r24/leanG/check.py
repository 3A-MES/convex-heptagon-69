#!/usr/bin/env python3
"""Run the G extension in a prepared checkout of Uyar's ES7 project."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
MODULES = (
    "FirstG", "ContactG", "CasesG", "ReductionG",
    "GNames", "GGeometry", "GEvents", "GPresent", "GOrder", "GLive",
    "GTurn", "GCups", "GLast", "GKept", "GRank", "GInc", "GWitness",
    "GOut", "GPivotIn", "GPivot", "GGrow", "GFull", "GPaths", "GPacket",
    "GRealise", "GUnsat",
)
UPSTREAM = "446dcfe64dc98fa6cf2015844a116bbc12b0162e"
PLANS = "347bdfad2bafce69ab36a7759eafc1ed78ce693d"


def blob(path):
    data = path.read_bytes()
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()


def verify_files(root, full):
    for line in (HERE / "uyar-blobs.txt").read_text().splitlines():
        sha, name = line.split()
        if blob(root / name) != sha:
            raise SystemExit(f"{name} differs from Uyar {UPSTREAM}")
    checks = root / "inputs.sha256"
    if blob(checks) != PLANS:
        raise SystemExit("Unexpected upstream inputs.sha256")
    names = {"H12", "K10"}
    if full:
        names.update(["T24"] + [f"F{i}" for i in range(3, 12)])
    checked = 0
    for line in checks.read_text().splitlines():
        sha, name = line.split()
        if Path(name).name.split(".")[0] not in names:
            continue
        digest = hashlib.sha256()
        with (root / name).open("rb") as f:
            for buf in iter(lambda: f.read(1024 * 1024), b""):
                digest.update(buf)
        if digest.hexdigest() != sha:
            raise SystemExit(f"Unexpected plan {name}")
        checked += 1
    if checked != 3 * len(names):
        raise SystemExit("Incomplete input manifest")
    print(f"Checked the ES7 core sources and {checked} original plan files", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="183-erdos-szekeres-es7/lean")
    parser.add_argument("--full", action="store_true", help="also load T24 and F3 through F11")
    args = parser.parse_args()
    root = args.project.resolve()
    os.environ.setdefault("LEAN_NUM_THREADS", "3")

    def run(*cmd):
        print("+", *cmd, flush=True)
        subprocess.run(cmd, check=True, cwd=root)

    run(sys.executable, HERE / "check_ranges.py")
    verify_files(root, args.full)
    run("lake", "env", "lean", "--version")
    run("lake", "build", "ES7.Segment")
    dest = root / ".lake/build/lib/lean/ES7"
    generator = HERE.parent / "genG"
    run("lake", "env", "lean", f"--root={generator}", "-o", dest.parent / "GenG.olean",
        generator / "GenG.lean")
    for m in MODULES:
        run("lake", "env", "lean", f"--root={HERE}", "-o", dest / f"{m}.olean",
            HERE / "ES7" / f"{m}.lean")
    run("lake", "env", "lean", f"--root={HERE}", HERE / "VerifyG.lean")
    run("lake", "env", "leanchecker", "-v", "GenG", *(f"ES7.{m}" for m in MODULES))
    if args.full:
        # Keep the large cases sequential even on machines with many cores.
        run("lake", "build", "ES7.Terminal")
        for h in range(3, 12):
            run("lake", "build", f"ES7.F{h}")
            run("lake", "build", f"ES7.EncodeF{h}")
        run("lake", "env", "lean", f"--root={HERE}", HERE / "FullG.lean")


if __name__ == "__main__":
    main()
