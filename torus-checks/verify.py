"""Run the finite checks in the torus paper, including the two imported clique steps."""

from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def main():
    tests = [
        HERE / "check_five_clique.py",
        HERE / "check_signed_old_pairs.py",
        HERE / "check_four_pair_menus.py",
        HERE / "check_double_release_transfers.py",
        HERE / "check_leaf_cycle.py",
        HERE / "check_leaf_traces.py",
        HERE / "check_hosts.py",
        ROOT / "projective-checks" / "check_two_centers.py",
        ROOT / "projective-checks" / "check_adjacent_centers.py",
        ROOT / "verification" / "clique" / "verify_clique.py",
    ]
    for path in tests:
        print(path.relative_to(ROOT), flush=True)
        subprocess.run([sys.executable, "-B", path.name], cwd=path.parent, check=True)


if __name__ == "__main__":
    main()
