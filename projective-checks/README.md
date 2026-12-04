# Reproducing the projective-plane proof checks

The finite part of Lemma 8.1 uses the complete star geometries for disjoint and consecutive releases. The two short programs enumerate admissible point labels, injections of the star ports into four colors, and the signed leaf matchings. The terminal matching comes from the proof, so no bound on the host graph's order is involved.

From the repository root, with Python 3.11 or later, run:

```sh
python3 -m pip install networkx==3.6.1 pycosat==0.6.6
python3 -B projective-checks/verify_fast.py
```

The star enumeration, the tight-tree check, the palette path-state check and the torus witnesses use only the Python standard library. For just the finite part of the short-curve proof, run:

```sh
python3 -B projective-checks/check_two_centers.py
python3 -B projective-checks/check_adjacent_centers.py
```

| Check | Scope |
| --- | --- |
| `check_two_centers.py`, `check_adjacent_centers.py` | All 52 and 11 geometries. The totals are 52,154 and 4,683 signed terminal matchings. |
| `check_tight_trees.py` | Closure of all 11 half-tree states and 121 joins under the tight subcubic tree recurrence. |
| `check_signed_paths.py` | Attainable-color transitions with arbitrary inputs, one direct root-root edge, asynchronous endpoints and constant-list cycles. |
| `check_compressed_cores.py`, `check_signed_cores.py` | Exact integer coefficients on the specified atlas cases, digons, leaf extensions and signed parity controls. The signed checker also tests the numerical conditions for tight cycles. |
| `check_closed_sources.py`, `check_release_sources.py` | Reciprocal donors, tandem circular options and neutral-seed assignment. A source without a neutral seed is an expected control for the separate closed-source argument. |
| `check_marked_construction.py` | Rebuilds 32 marked inputs from their surface descriptions. The SAT problem is restricted to the white edges. Release decisions, path endpoints, remaining incidences and the final total-color check are separate steps. |
| `check_colours.py` | Verifies the sixteen sporadic six-regular torus presentations, the eleven-cycle example and the join of an edge and a pentagon. |

The marked inputs are 32 choices of decomposition and cut on six projective triangulations. Their graph orders lie between 16 and 223. Seven reconstructions contain a signed incidence path and three contain a signed incidence cycle. The results of the fast suite are recorded in [finite-replay.txt](finite-replay.txt).

## Lean scope

With the binaries of Lean 4.35.0 on PATH, the palette file needs only the standard library:

```sh
python3 -B projective-checks/verify_palette.py
```

The four theorems verify pair complementation, legal endpoint choices, the two old edges at a single root, and consistent offers between reciprocal donors. The checker recompiles the source, reports the axioms and independently replays the resulting module in the kernel.

The graph-level readout and strict count in `Unmarked.lean` import the planar foundation's `Closure.Residual`. Use Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679` and the matching Lean 4.35.0 toolchain. After obtaining the Mathlib cache, from the repository root run:

```sh
python3 -B foundation/verify_lean.py /path/to/mathlib4 --export-oleans /path/to/foundation-objects
python3 -B projective-checks/verify_unmarked.py /path/to/mathlib4 /path/to/foundation-objects
```

[Kernel replay](lean-replay.txt) records the named results. The general projective-plane theorem, including the surface topology and the list polynomial on arbitrarily large compressed graphs, is proved in the paper. Earlier marking and six-clique sources are in `foundation/` and `verification/`.
