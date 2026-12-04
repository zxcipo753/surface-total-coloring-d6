# What the verified eight-total-colouring theorem proves

4 December 2026. The auxiliary Codex thread checked the mathematical meaning of the finite-graph theorem in the shared proof. The Lean declaration `eightOnTotalGraph` applies `EightTotal.firstTarget` to obtain the statement below. [Verified conclusion](VerifiedConclusion.lean) · [Original theorem](../../EightTotal.lean)

> Let $G$ be a finite simple graph with maximum degree at most six. Suppose its vertices admit a proper four-colouring and it contains no subdivision of $K_{3,3}$ as a subgraph. Then the chromatic number of its total graph is at most eight.

Here the input four-colouring concerns the vertices of $G$. The output colours all vertices and edges from a single palette of size eight. The theorem places no condition on total colourings of vertex-deleted graphs. It covers disconnected graphs, isolated vertices and the empty graph. At maximum degree six, eight equals Δ + 2. At smaller degrees this declaration supplies the uniform bound eight. [Formal hypotheses](../FirstTarget.lean) · [Translation in both directions](TargetScope.lean)

## Total colouring

The audit forms the total graph on the disjoint union of the vertices and the actual unordered edges of $G$. Two vertices conflict when adjacent in $G$. Two distinct edges conflict when they share an endpoint. A vertex and an edge conflict when the vertex is an endpoint of the edge. For any palette, `totalIff` turns the project's vertex and edge colourings into a proper colouring of this total graph by taking their union. Restriction to the two summands gives the converse. For every natural $k$, `totalChromaticBound` identifies the existence of a `Fin k` total colouring with a total-graph chromatic number at most $k$. This is the definition used in the planar total-colouring literature. [Proof](TargetScope.lean) · [Mathlib's line graph](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Combinatorics/SimpleGraph/LineGraph.lean#L35) · [Zhu, Liu and Rao](https://arxiv.org/abs/1812.00133)

## Subdivision and degree

A standard subdivision replaces each of the nine edges of $K_{3,3}$ by a simple path. All six branch vertices are distinct. The interiors of the paths are mutually disjoint and avoid every branch vertex. The ambient graph can contain arbitrary additional edges. The audit states these requirements directly as `UtilityReplacement` and proves them equivalent to the project's `K33Subdivision`. Lean's path type requires a vertex list without repetitions. Distinct endpoints force every one of the nine paths to have positive length. [Equivalence](TargetScope.lean) · [Mathlib's path definition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Combinatorics/SimpleGraph/Paths.lean#L71) · [Diestel, *Graph Theory*, §1.7, p. 19](https://diestel-graph-theory.com/GrTh5_corrections.pdf#page=2)

The subtle case in the forward implication is a branch vertex lying inside a path with different endpoints. Take another prescribed path starting or ending at that branch. The two paths now meet there, and the project's intersection rule forces the meeting to be a common prescribed endpoint. This contradicts interior membership. In the reverse implication, a meeting of two distinct paths must be a common endpoint by freshness and disjointness of interiors. Injectivity identifies the common endpoint's index. [Proof of `subdivisionIff`](TargetScope.lean)

On finite simple graphs, `maxDegreeIff` identifies the project's per-vertex bound on the number of neighbours with Mathlib's maximum degree. Four-colourability itself excludes a five-clique, discharging the separate `CliqueFree 5` argument of `FirstTarget`. The reverse direction in `targetIffTextbook` uses classical decidability of adjacency, so the helper's decidability instance makes no mathematical restriction. [Degree and scope equivalence](TargetScope.lean) · [Five-clique implication](../FirstTarget.lean)

## Tests on explicit graphs

| Host graph | Lean-checked result | What it tests |
|---|---|---|
| A single edge $K_2$ | A total colouring with two colours is impossible. | Its two vertices and its edge must all have distinct colours. |
| The complete graph $K_6$ | The nine cross-edges of a $3+3$ partition give a subdivision witness. | Paths of length one are allowed, as are the six unused edges within the parts. |
| $K_5$ with one new vertex on each edge | The host is two-colourable, has maximum degree four, excludes every $K_{3,3}$ subdivision, and the verified theorem applies to it. | The hypotheses cover a nonplanar graph. They allow subdivisions of $K_5$. |

For the third test, Lean checks the ten unordered pairs of distinct original vertices and the degrees of all fifteen vertices. The six branch vertices of a $K_{3,3}$ subdivision would each need three distinct neighbours. There are only five vertices of degree at least three in the host. Its nonplanarity follows from the exhibited subdivision of $K_5$ by the classical theorem. [Example proofs](ScopeExamples.lean) · [Application to the subdivided graph](VerifiedConclusion.lean) · [Kuratowski's paper](https://doi.org/10.4064/fm-15-1-271-283)

## Consequence for planar graphs

The four-colour theorem supplies the vertex-colouring hypothesis for every finite planar graph. A planar graph also excludes a subdivision of $K_{3,3}$. Applying the audited theorem gives χ″(G) ≤ 8 for every finite simple planar graph with Δ(G) ≤ 6. This mathematical implication uses these two established results. The separate formalisation from a genus-zero rotation system belongs to the main proof thread. [Four-colour theorem](https://thomas.math.gatech.edu/FC/fourcolor.html) · [Kuratowski's paper](https://doi.org/10.4064/fm-15-1-271-283) · [Main thread's verification record](../../../FORMAL_STATUS.md)

## Verification

The two equivalence and example modules use the original definitions independently of the proof of `EightTotal.firstTarget`. A third module imports that theorem and applies the equivalence. The verification record gives the SHA-256 of the frozen mathematical sources and each audit file, the Lean and mathlib versions, the axiom report for each declaration and the exit status of each kernel replay. The three modules expose twelve audited declarations, each using a subset of `propext`, `Classical.choice` and `Quot.sound`. [Verification record](verification.txt)

The auxiliary source verifier includes the audit modules. With the pinned Lean toolchain on the path, run the following from `direct_proof/lean` to rebuild its dependency set from source. [Verifier](../verify.py)

```sh
python3 Closure/verify.py /path/to/mathlib4
```
