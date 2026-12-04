"""Reproduce the finite calculations in the projective-plane paper."""
from pathlib import Path
import subprocess
import sys


def main():
    directory = Path(__file__).resolve().parent
    checks = (
        "check_tight_trees", "check_two_centers", "check_adjacent_centers",
        "check_signed_paths", "check_compressed_cores", "check_signed_cores",
        "check_closed_sources", "check_release_sources", "check_marked_construction",
        "check_colours",
    )
    for check in checks:
        print(check, flush=True)
        subprocess.run([sys.executable, "-B", str(directory/(check+".py"))], cwd=directory, check=True)
    print("All finite checks completed.", flush=True)


if __name__ == "__main__":
    main()
