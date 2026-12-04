"""Compile and kernel-replay the local Lean result against the published foundation."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile


def run(command, cwd, env):
    completed = subprocess.run(command, cwd=cwd, env=env, capture_output=True, text=True)
    if completed.returncode:
        raise RuntimeError(completed.stdout + completed.stderr)
    return (completed.stdout + completed.stderr).strip()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mathlib", type=Path)
    parser.add_argument("foundation_objects", type=Path)
    args = parser.parse_args()
    lib = args.mathlib.resolve()
    foundation = args.foundation_objects.resolve()
    assert (foundation / "Closure" / "Residual.olean").is_file()
    directory = Path(__file__).resolve().parent
    source = directory / "Unmarked.lean"
    env = os.environ.copy()
    revision = run(["git", "rev-parse", "HEAD"], lib, env)
    assert revision == "56a005855ea17e0b0958f73ec801ae140b0a1679"
    # Lake selects the toolchain pinned by the Mathlib checkout.
    binary = Path(run(["lake", "env", "lean", "--print-prefix"], lib, env)) / "bin"
    env["PATH"] = os.pathsep.join([str(binary), env["PATH"]])
    version = run([binary / "lean", "--version"], lib, env)
    assert "version 4.35.0," in version
    search = run([binary / "lake", "env", "printenv", "LEAN_PATH"], lib, env)
    assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", source.read_text())
    print(version)
    print("Mathlib", revision)
    print("Unmarked.lean SHA256", hashlib.sha256(source.read_bytes()).hexdigest())
    with tempfile.TemporaryDirectory(prefix="projective-unmarked-") as scratch:
        env["LEAN_PATH"] = os.pathsep.join([scratch, str(foundation), search])
        output = run([binary / "lean", "-o", Path(scratch) / "Unmarked.olean", source.name],
                     directory, env)
        expected = {"ProjectiveSix.extendSubcubic", "ProjectiveSix.totalFromUnmarked",
                    "ProjectiveSix.strictCount"}
        seen = set()
        for line in output.splitlines():
            m = re.fullmatch(r"'([^']+)' depends on axioms: \[(.+)\]", line)
            assert m is not None, line
            assert set(m.group(2).split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}
            seen.add(m.group(1))
        assert seen == expected
        print(output)
        replay = run([binary / "leanchecker", "--verbose", "Unmarked"], scratch, env)
        assert "replaying Unmarked" in replay.splitlines(), replay
        print(replay)
    print("Lean compilation and kernel replay both exited successfully.")
