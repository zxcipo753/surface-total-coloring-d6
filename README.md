# Total eight-colorings of four-colorable graphs on the projective plane and the torus

Peiwei Wu and Qian Peng, *Total eight-colorings of four-colorable graphs on the projective plane and the torus*, v1.0.0, Zenodo (2026). [Version DOI: 10.5281/zenodo.24837190](https://doi.org/10.5281/zenodo.24837190)

[Read the paper](surface-total-coloring-d6.pdf) · [LaTeX source](surface-total-coloring-d6.tex) · [Download the verification package](https://github.com/zxcipo753/surface-total-coloring-d6/releases/tag/v1.0.0)

Every finite simple four-colorable graph of maximum degree at most six that embeds on the projective plane or the torus has a proper total coloring with eight colors. The embedding may have arbitrary edge-width or girth. The same conclusion holds for every graph of maximum degree at most six on either surface containing a six-clique. On the projective plane the outstanding case consists of five-chromatic graphs of maximum degree six without a six-clique.

## The packing theorem

Four-colorability and maximum degree at most six suffice whenever the graph contains no two vertex-disjoint subdivisions of $K_{3,3}$. In the planar construction, a single such subdivision could obstruct either of two steps. The packing hypothesis bounds the number of odd cycles whose Kempe rotations interact. A five-spoke obstruction in the count for an independent transversal forms a Petersen graph. The possible Petersen graphs contribute at most twelve extra incidences, within the strict density bound. Section 5 deduces the two surface statements and proves the six-clique extension.

## Reproduce the verification

From the repository root, run the finite checks with Python 3. They use only the standard library.

```sh
python3 -B verification/verify_geometry.py
python3 -B verification/clique/verify_clique.py
python3 -B foundation/verify_marking.py
```

The geometry check tests all 120 labeled spoke matchings. The ten with no aligned pair admit the nine-path subdivision exhibited in Section 4. It also replays the odd-cycle construction at orders 7 through 201 and checks interacting rotations at orders 7 and 9. The proof for all odd orders is in Section 3. The six-clique checker validates 187 representative edge colorings, expands their orbits and decides every one of the 117,649 labeled boundary assignments.

For the Lean checks, use Lean 4.35.0 and Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. With Git and elan installed, a fresh Mathlib checkout can be prepared as follows.

```sh
git clone https://github.com/leanprover-community/mathlib4.git
git -C mathlib4 checkout 56a005855ea17e0b0958f73ec801ae140b0a1679
(cd mathlib4 && lake exe cache get)
python3 -B verification/verify_lean.py mathlib4
python3 -B foundation/verify_lean.py mathlib4
```

The incremental replay checks eight modules and audits fifteen declarations. It covers the finite simultaneous-choice estimate, the odd matching and incidence inequalities, and the strict subcubic independent-transversal theorem. The geometric interpretation of the counts, the identification of the Petersen systems, the surface deduction, and the six-clique extension are proved in the paper. The frozen foundation replay checks 92 modules and audits 210 declarations. Each driver compiles into a temporary directory and invokes the independent Lean kernel checker. [Incremental replay transcript](verification/lean-replay.txt) · [Versioned planar foundation](https://doi.org/10.5281/zenodo.24836232)

Build the manuscript from the repository root with `tectonic surface-total-coloring-d6.tex`. The release PDF was built with Tectonic 0.17.0.

## Authors and reuse

[Peiwei Wu](https://orcid.org/0009-0008-3096-1669) and [Qian Peng](https://orcid.org/0009-0009-2486-2485) authored the planar coloring construction used here. The research brief identified the two surface obstructions and supplied the six-clique reduction. Qian Peng handles correspondence at `qianpeng@student.unimelb.edu.au`. OpenAI Codex developed the rotation and counting arguments, checked them against the planar construction, implemented the additional verification, and drafted and revised the paper.

The manuscript is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The code and verification scripts use the [MIT license](LICENSE).
