module

public import Closure.FirstTarget
public import Mathlib.Tactic

@[expose] public section

namespace PlanarTotal.Closure.Audit

open SimpleGraph
variable {V : Type*} (G : SimpleGraph V)

/-- Adjacency of the total graph on the disjoint union of the vertices and
unordered edges. The four cases are stated directly on the original graph. -/
def conflicts : V ⊕ G.edgeSet → V ⊕ G.edgeSet → Prop
  | .inl v, .inl w => G.Adj v w
  | .inl v, .inr e => v ∈ e.val
  | .inr e, .inl v => v ∈ e.val
  | .inr e, .inr f => e ≠ f ∧ ∃ v, v ∈ e.val ∧ v ∈ f.val

def totalGraph : SimpleGraph (V ⊕ G.edgeSet) where
  Adj := conflicts G
  symm.symm x y := by
    rcases x with v | e <;> rcases y with w | f
    · exact fun adj => adj.symm
    · exact id
    · exact id
    · rintro ⟨ne, v, ve, vf⟩; exact ⟨ne.symm, v, vf, ve⟩
  loopless.irrefl x := by
    cases x with
    | inl v => exact G.loopless.irrefl v
    | inr e => exact fun h => h.1 rfl

/-- For any palette, each formal total colouring gives an ordinary proper
colouring of the total graph, and restriction to the two summands works back. -/
theorem totalIff (A : Type*) :
    Nonempty (TotalColouring G A) ↔ Nonempty ((totalGraph G).Coloring A) := by
  constructor
  · rintro ⟨c⟩
    refine ⟨Coloring.mk (Sum.elim c.vertex c.edge) ?_⟩
    rintro (v | e) (w | f) adj
    · exact c.vertex.valid adj
    · exact c.incidence v f adj
    · exact (c.incidence w e adj).symm
    · exact c.edge.valid (lineGraph_adj_iff_exists.mpr adj)
  · rintro ⟨c⟩
    refine ⟨⟨Coloring.mk (fun v => c (.inl v)) ?_, Coloring.mk (fun e => c (.inr e)) ?_, ?_⟩⟩
    · intro v w h; exact c.valid (show (totalGraph G).Adj (.inl v) (.inl w) from h)
    · intro e f h; exact c.valid (show (totalGraph G).Adj (.inr e) (.inr f) from lineGraph_adj_iff_exists.mp h)
    · intro v e h; exact c.valid (show (totalGraph G).Adj (.inl v) (.inr e) from h)

theorem totalChromaticBound (k : Nat) :
    Nonempty (TotalColouring G (Fin k)) ↔ (totalGraph G).chromaticNumber ≤ k :=
  (totalIff G (Fin k)).trans chromaticNumber_le_iff_colorable.symm

def Interior {x y : V} (p : G.Path x y) (v : V) := v ∈ p.val.support ∧ v ≠ x ∧ v ≠ y

/-- The edge-replacement definition of a subdivision uses a replacement of each edge
by a simple path with fresh internal vertices disjoint between paths. -/
structure UtilityReplacement where
  branch : (Fin 3 ⊕ Fin 3) ↪ V
  path (i j : Fin 3) : G.Path (branch (.inl i)) (branch (.inr j))
  fresh : ∀ i j t, ¬Interior G (path i j) (branch t)
  disjoint : ∀ {i j k l : Fin 3}, (i, j) ≠ (k, l) → ∀ v, Interior G (path i j) v → ¬Interior G (path k l) v

private theorem branchOnPath (D : UtilityReplacement G) {i j t}
    (mem : D.branch t ∈ (D.path i j).val.support) : t = .inl i ∨ t = .inr j := by
  by_contra! bad
  exact D.fresh i j t ⟨mem, fun eq => bad.1 (D.branch.injective eq), fun eq => bad.2 (D.branch.injective eq)⟩

theorem subdivisionIff : Nonempty (K33Subdivision G) ↔ Nonempty (UtilityReplacement G) := by
  constructor
  · rintro ⟨D⟩
    refine ⟨⟨D.branch, D.path, ?_, ?_⟩⟩
    · -- A third branch on a path also lies on an incident path of its own.
      rintro i j (k | l) ⟨mem, nl, nr⟩
      · by_cases eq : i = k
        · exact nl (congrArg (fun t => D.branch (.inl t)) eq.symm)
        rcases D.intersection (i := i) (j := j) (k := k) (l := j) (fun e => eq (congrArg Prod.fst e))
          _ mem (D.path k j).val.start_mem_support with left | right
        · exact eq left.1
        · exact nr right.2
      · by_cases eq : j = l
        · exact nr (congrArg (fun t => D.branch (.inr t)) eq.symm)
        rcases D.intersection (i := i) (j := j) (k := i) (l := l) (fun e => eq (congrArg Prod.snd e))
          _ mem (D.path i l).val.end_mem_support with left | right
        · exact nl left.2
        · exact eq right.1
    · rintro i j k l neq v ⟨onE, notL, notR⟩ ⟨onF, _, _⟩
      exact (D.intersection neq v onE onF).elim (fun hl => notL hl.2) (fun hr => notR hr.2)
  · rintro ⟨D⟩
    refine ⟨⟨D.branch, D.path, ?_⟩⟩
    intro i j k l neq v lhs rhs
    by_cases src : v = D.branch (.inl i)
    · rw [src] at rhs
      rcases branchOnPath G D rhs with e | e
      · exact Or.inl ⟨Sum.inl.inj e, src⟩
      · cases e
    by_cases dst : v = D.branch (.inr j)
    · rw [dst] at rhs
      rcases branchOnPath G D rhs with e | e
      · cases e
      · exact Or.inr ⟨Sum.inr.inj e, dst⟩
    have inner : Interior G (D.path i j) v := ⟨lhs, src, dst⟩
    exact False.elim (D.disjoint neq v inner ⟨rhs,
      fun eq => D.fresh i j (.inl k) (eq ▸ inner), fun eq => D.fresh i j (.inr l) (eq ▸ inner)⟩)

theorem maxDegreeIff [Fintype V] [DecidableRel G.Adj] (k : Nat) :
    (∀ v, (G.neighborSet v).ncard ≤ k) ↔ G.maxDegree ≤ k := by
  simp only [ncard_neighborSet]
  exact ⟨G.maxDegree_le_of_forall_degree_le k, fun h v => (G.degree_le_maxDegree v).trans h⟩

/-- The exact target translated into the total graph, maximum degree and
ordinary internally vertex-disjoint edge replacements, in both directions. -/
theorem targetIffTextbook.{u} : FirstTarget.{u} ↔
    ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.maxDegree ≤ 6 → H.Colorable 4 → ¬Nonempty (UtilityReplacement H) →
      (totalGraph H).chromaticNumber ≤ 8 := by
  rw [firstTarget_iff]
  constructor
  · intro solve W _ H _ degree four excludes
    exact (totalChromaticBound H 8).mp (solve W H ((maxDegreeIff H 6).mpr degree) four
      (fun witness => excludes ((subdivisionIff H).mp witness)))
  · intro solve W _ H degree four excludes
    classical
    exact (totalChromaticBound H 8).mpr (solve W H ((maxDegreeIff H 6).mp degree) four
      (fun witness => excludes ((subdivisionIff H).mpr witness)))

#print axioms PlanarTotal.Closure.Audit.totalIff
#print axioms PlanarTotal.Closure.Audit.totalChromaticBound
#print axioms PlanarTotal.Closure.Audit.subdivisionIff
#print axioms PlanarTotal.Closure.Audit.maxDegreeIff
#print axioms PlanarTotal.Closure.Audit.targetIffTextbook

end PlanarTotal.Closure.Audit
