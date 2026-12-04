# Total eight-coloring of toroidal graphs of maximum degree at most six

Peiwei Wu and Qian Peng. Version 3.0.0, 5 December 2026. [Cite the versioned preprint](https://doi.org/10.5281/zenodo.24848333).

[Read the paper](toroidal-total-coloring-d6.pdf) · [LaTeX source](toroidal-total-coloring-d6.tex) · [Verification and reproduction](torus-checks/README.md)

Every finite simple graph embeddable on the torus with maximum degree at most six admits a proper total coloring with eight colors. This settles the degree-six case of the Total Coloring Conjecture on the torus, including nonregular graphs of chromatic number five.

A five-clique in a torus embedding has disk faces. For a host with no six-clique, four-coloring these disks permits deletion of just two clique vertices. For a graph without a five-clique, the protected matchings from version 2.0.0 leave a coloring problem on the adjacent pairs in a minimum deletion set. A fixed point on a leaf of the resulting tree of cycles permits the pairs to be colored at arbitrary order.

## Verification

The finite checks cover 7,056 ordered local configurations and the four-hue signed transitions. Two independent finite-state calculations allow arbitrarily long leaf cycles. The example file supplies 42 complete total colorings of nonregular five-chromatic toroidal hosts. Lean 4.35.0 checks the signed move, the rule for a two-edge release and the abstract leaf-cycle identity for arbitrary lengths. The passage from the graph to these local conditions is proved in the paper. [Verification instructions](torus-checks/README.md)

## Previous versions

Version 2.0.0 proves the Total Coloring Conjecture on the projective plane. Its toroidal cases include six-regular hosts, their subgraphs and hosts of chromatic number at least six. [Projective-plane paper](projective-plane-total-coloring-d6.pdf) · [Version 2.0.0](https://doi.org/10.5281/zenodo.24846368)

Version 1.0.0 treats four-colorable hosts and hosts containing a six-clique on both surfaces. [Surface paper](surface-total-coloring-d6.pdf) · [Version 1.0.0](https://doi.org/10.5281/zenodo.24837190) · [Version history](https://doi.org/10.5281/zenodo.24837189)

## Author contributions and use of AI

Peiwei Wu and Qian Peng authored the underlying surface results and identified the nonregular five-chromatic toroidal problem. Qian Peng handles correspondence at qianpeng@student.unimelb.edu.au. OpenAI Codex developed the toroidal five-clique reduction, adapted and checked the paired-root construction from the companion work, implemented finite checks, searched the literature and prepared the manuscript.

The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The verification code uses the [MIT license](LICENSE).
