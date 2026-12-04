# Total coloring of graphs on the projective plane

Peiwei Wu and Qian Peng. Version 2.0.0, 5 December 2026. [Cite the versioned preprint](https://doi.org/10.5281/zenodo.24846368).

[Read the paper](projective-plane-total-coloring-d6.pdf) · [LaTeX source](projective-plane-total-coloring-d6.tex) · [Verification and reproduction](projective-checks/README.md)

## Result

Every finite simple graph embeddable in the projective plane with maximum degree at most six admits a proper total coloring with eight colors. Combining the degree-six case with the known results through degree five, the projective-plane degree-seven theorem of Sanders and Zhao, and Zhao's bound from degree eight proves the Total Coloring Conjecture on the projective plane.

Cutting along a shortest one-sided curve gives a four-coloring off a set of exceptional vertices. The proof restores those vertices using four protected edge matchings. A list-coloring argument prepares the two ends of each residual path before the vertices receive their colors. When two exceptional vertices are adjacent along a residual edge, the pair condition at the ends of that path changes to a complement condition.

On the torus the eight-color bound holds for every six-regular simple graph and its subgraphs, for hosts in this degree range with chromatic number at least six, and for hosts that become four-colorable on deletion of at most two vertices. The general nonregular five-chromatic toroidal case remains open here.

## Verification

The finite part of the short-curve argument checks 52,154 signed matchings for two disjoint releases and 4,683 for consecutive releases. Independent tests cover the path transitions and polynomial calculations. The staged construction also rebuilds 32 complete total colorings, including instances with a signed path and instances with a signed cycle.

Lean 4 checks the readout from a four-colorable unmarked subgraph, the strict counting bound used for the marking, and four finite palette theorems. The shortest-curve reduction, general list lemma and composition into the main graph theorem are proved in the manuscript. The reproduction guide gives the precise coverage and commands.

## Previous version

Version 1.0.0 proves the four-colorable and six-clique cases on both surfaces. Its [paper](surface-total-coloring-d6.pdf), [version-specific DOI](https://doi.org/10.5281/zenodo.24837190), and the [versioned planar foundation](https://doi.org/10.5281/zenodo.24836232) are available separately. The [concept DOI](https://doi.org/10.5281/zenodo.24837189) identifies the version history.

## Author contributions and use of AI

Peiwei Wu and Qian Peng authored the planar and surface constructions used here. Their research brief singled out five-chromatic projective-planar hosts and asked whether the four-color construction could survive local precoloring at the remaining vertices. Qian Peng handles correspondence. OpenAI Codex developed the shortest-curve reduction, the signed list and path arguments, and the release selection proof. It searched the literature, implemented and ran the computational checks, and drafted and revised the manuscript.

Correspondence: Qian Peng, qianpeng@student.unimelb.edu.au. ORCID: [Peiwei Wu](https://orcid.org/0009-0008-3096-1669) and [Qian Peng](https://orcid.org/0009-0009-2486-2485).

The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The verification code uses the [MIT license](LICENSE).
