"""Recompile the surface lemmas and replay their compiled declarations."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
FOUNDATION = ROOT / "foundation" / "lean"
SURFACE = ROOT / "verification" / "lean"
REVISION = "56a005855ea17e0b0958f73ec801ae140b0a1679"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AUDIT = re.compile(
    r"^'([\w.]+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)$",
    re.MULTILINE,
)
FORBIDDEN = re.compile(
    r"\b(sorry|admit|axiom|sorryAx|native_decide|unsafe|implemented_by|"
    r"ofReduceBool|ofReduceNat)\b|debug\.skipKernelTC|@\[\s*extern\b"
)
MODULES = [
    (FOUNDATION, "SubcubicDensity"), (FOUNDATION, "Closure.Chains"),
    (FOUNDATION, "Closure.Explosion"), (FOUNDATION, "Closure.Carriers"),
    (FOUNDATION, "Closure.Colourful"), (SURFACE, "SurfaceCounting"),
    (SURFACE, "SurfaceFilling"), (SURFACE, "SurfaceTransversal"),
]


def run(command, cwd, env):
    result = subprocess.run(command, cwd=cwd, env=env, capture_output=True, text=True)
    output = (result.stdout + result.stderr).strip()
    if result.returncode:
        raise RuntimeError(output or f"{command[0]} exited {result.returncode}")
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mathlib", type=Path, help="built checkout at the pinned revision")
    args = parser.parse_args()
    lib = args.mathlib.resolve()
    env = os.environ.copy()
    if run(["git", "rev-parse", "HEAD"], lib, env) != REVISION:
        raise RuntimeError("Mathlib revision differs from the pin")
    lake = shutil.which("lake")
    if not lake:
        raise RuntimeError("Set PATH to the Lean 4.35.0 bin directory")
    sysroot = Path(run([lake, "env", "lean", "--print-prefix"], lib, env))
    lean = sysroot / "bin" / "lean"
    version = run([lean, "--version"], lib, env)
    if "version 4.35.0," not in version:
        raise RuntimeError(version)
    print(version + "\nMathlib " + REVISION, flush=True)
    search_path = run([lake, "env", "printenv", "LEAN_PATH"], lib, env)
    with tempfile.TemporaryDirectory(prefix="surface-lean-") as temporary:
        objects = Path(temporary) / "objects"
        env["LEAN_PATH"] = str(objects) + os.pathsep + search_path
        reports = 0
        for directory, module in MODULES:
            relative = Path(*module.split("."))
            source = relative.with_suffix(".lean")
            contents = (directory / source).read_text(encoding="utf-8")
            if FORBIDDEN.search(contents):
                raise RuntimeError(f"Unexpected source construct in {source}")
            expected = re.findall(r"^#print axioms ([\w.]+)$", contents, re.MULTILINE)
            target = objects / relative.with_suffix(".olean")
            target.parent.mkdir(exist_ok=True, parents=True)
            output = run([lean, "-o", target, source], directory, env)
            names = []
            extra = AUDIT.sub("", output).strip()
            if extra:
                raise RuntimeError(f"Unexpected diagnostic in {source}: {extra}")
            for match in AUDIT.finditer(output):
                name, axioms = match.groups()
                if {a.strip() for a in (axioms or "").split(",") if a.strip()} - ALLOWED:
                    raise RuntimeError(f"Unexpected axiom in {name}")
                names.append(name)
            if names != expected:
                raise RuntimeError(f"Missing axiom report in {source}")
            reports += len(names)
            print(output or f"Compiled {module}", flush=True)
        modules = [name for _, name in MODULES]
        output = run([sysroot / "bin" / "leanchecker", "--verbose", *modules], objects, env)
        if sorted(re.findall(r"^replaying ([\w.]+)$", output, re.MULTILINE)) != sorted(modules):
            raise RuntimeError("Kernel replay omitted a compiled module")
        print(f"Kernel replay passed for {len(modules)} modules and {reports} declarations.")


if __name__ == "__main__":
    main()
