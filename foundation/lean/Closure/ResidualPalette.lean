module

public import Closure.ListPeeling

@[expose] public section

namespace PlanarTotal.Closure.Residual

open SimpleGraph Finset

variable {V : Type*}
abbrev Hue := Fin 4

def forbidden (base : V → Hue) (mark : V → Option Hue) (v : V) : Finset Hue :=
  if mark v=none then {base v} else ∅

noncomputable def innerList (Q : SimpleGraph V) (base : V → Hue) (mark : V → Option Hue)
    (e : Q.edgeSet) : Finset Hue := by
  classical
  exact univ.filter fun a => ∀ v∈e.val, a∉forbidden base mark v

theorem mem_inner (Q : SimpleGraph V) (base : V → Hue) (mark : V → Option Hue)
    (e : Q.edgeSet) (a : Hue) : a∈innerList Q base mark e ↔ ∀ v∈e.val, a∉forbidden base mark v := by
  classical simp [innerList]

theorem endsList (Q : SimpleGraph V) (base : V → Hue) (mark : V → Option Hue)
    {x y : V} (xy : Q.Adj x y) :
    innerList Q base mark ⟨s(x,y),xy⟩ = (univ \ (forbidden base mark x ∪ forbidden base mark y)) := by
  classical
  ext a; rw [mem_inner]
  simp [Sym2.mem_iff, not_or]

section Degrees

variable [Fintype V] [DecidableEq V] (Q : SimpleGraph V) [DecidableRel Q.Adj]

private def atVertex (v : V) : Finset Q.edgeSet := univ.filter (fun e => v∈e.val)

private theorem atCard (v : V) : (atVertex Q v).card = Q.degree v := by
  have e : (↑(atVertex Q v) : Type _) ≃ Q.incidenceSet v := {
    toFun := fun d => ⟨d.val.val,d.val.property,(Finset.mem_filter.mp d.property).2⟩
    invFun := fun d => ⟨⟨d.val,d.property.1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.property.2⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe,Q.card_incidenceSet_eq_degree] using Fintype.card_congr e

/-- A line-graph neighbour contributes at one of the two ends after the edge
itself is removed from both incidence sets. -/
theorem lineDegree [DecidableRel Q.lineGraph.Adj] {x y : V} (xy : Q.Adj x y) :
    Q.lineGraph.degree ⟨s(x,y),xy⟩+2 ≤ Q.degree x+Q.degree y := by
  classical
  let e : Q.edgeSet := ⟨s(x,y),xy⟩
  have ax : e∈atVertex Q x := by simp [atVertex,e]
  have ay : e∈atVertex Q y := by simp [atVertex,e]
  have incl : Q.lineGraph.neighborFinset e ⊆ (atVertex Q x).erase e ∪ (atVertex Q y).erase e := by
    intro d hd
    obtain ⟨ne,v,onE,onD⟩ := lineGraph_adj_iff_exists.mp ((Q.lineGraph.mem_neighborFinset _ _).mp hd)
    have which : v=x ∨ v=y := Sym2.mem_iff.mp onE
    rcases which with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_filter.mpr ⟨Finset.mem_univ _,onD⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_filter.mpr ⟨Finset.mem_univ _,onD⟩⟩)
  have limit := (Finset.card_le_card incl).trans (Finset.card_union_le _ _)
  have cx := Finset.card_erase_add_one ax
  have cy := Finset.card_erase_add_one ay
  rw [atCard] at cx cy
  change (Q.lineGraph.neighborFinset e).card+2 ≤ Q.degree x+Q.degree y
  omega

omit [DecidableEq V] in
private theorem endpointCost (base : V → Hue) (mark : V → Option Hue) (sub : ∀ v, Q.degree v≤3)
    (unmarked : ∀ v, mark v=none → Q.degree v≤2) (v : V) :
    Q.degree v+(forbidden base mark v).card≤3 := by
  by_cases h : mark v=none
  · simpa [forbidden,h] using Nat.succ_le_succ (unmarked v h)
  · simpa [forbidden,h] using sub v

/-- Actual four-colour edge lists dominate line degree. Every edge with a
leaf end has strict surplus. Marked vertices may also have degree below three. -/
theorem listDegrees [DecidableRel Q.lineGraph.Adj] (base : V → Hue) (mark : V → Option Hue)
    (sub : ∀ v, Q.degree v≤3) (unmarked : ∀ v, mark v=none → Q.degree v≤2)
    {x y : V} (xy : Q.Adj x y) :
    let e : Q.edgeSet := ⟨s(x,y),xy⟩
    Q.lineGraph.degree e ≤ (innerList Q base mark e).card ∧
      (Q.degree x≤1 → Q.lineGraph.degree e < (innerList Q base mark e).card) := by
  classical
  dsimp only
  rw [endsList]
  let A := forbidden base mark x
  let B := forbidden base mark y
  have ux : Q.degree x+A.card≤3 := endpointCost Q base mark sub unmarked x
  have uy : Q.degree y+B.card≤3 := endpointCost Q base mark sub unmarked y
  have one : A.card≤1 := by by_cases h : mark x=none <;> simp [A,forbidden,h]
  have original := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (A ∪ B))
  have four : (univ : Finset Hue).card=4 := by decide
  have limit := Finset.card_union_le A B
  have ld := lineDegree Q xy
  change _ ≤ (univ \ (A ∪ B)).card ∧ (_ → _ < (univ \ (A ∪ B)).card)
  omega

end Degrees

/-- Combine the four protected colours and four inner colours on vertices
and edges into a genuine total colouring with palette Fin 8. -/
theorem eightFromListed (G Q : SimpleGraph V) (base : G.Coloring Hue) (mark : V → Option Hue)
    (kept : G.edgeSet → Hue)
    (indep : ∀ {u v}, G.Adj u v → ∀ a, mark u=some a → mark v≠some a)
    (proper : ∀ {e d : G.edgeSet}, e.val∉Q.edgeSet → d.val∉Q.edgeSet →
      G.lineGraph.Adj e d → kept e≠kept d)
    (compatible : ∀ (e : G.edgeSet), e.val∉Q.edgeSet → ∀ v∈e.val, mark v≠some (kept e))
    (residual : Q.lineGraph.Coloring Hue) (listed : ∀ e, residual e∈innerList Q base mark e) :
    Nonempty (TotalColouring G (Fin 8)) := by
  classical
  let vc (v : V) : Hue ⊕ Hue := match mark v with
    | some a => Sum.inl a
    | none => Sum.inr (base v)
  let ec (e : G.edgeSet) : Hue ⊕ Hue :=
    if h : e.val∈Q.edgeSet then Sum.inr (residual ⟨e.val,h⟩) else Sum.inl (kept e)
  have vproper {u v : V} (uv : G.Adj u v) : vc u≠vc v := by
    cases hu : mark u with
    | none =>
      cases hv : mark v with
      | none => simpa [vc,hu,hv] using base.valid uv
      | some b => simp [vc,hu,hv]
    | some a =>
      cases hv : mark v with
      | none => simp [vc,hu,hv]
      | some b =>
        have ne : a≠b := fun h => indep uv a hu (h ▸ hv)
        simpa [vc,hu,hv] using ne
  have eproper {e d : G.edgeSet} (ed : G.lineGraph.Adj e d) : ec e≠ec d := by
    by_cases he : e.val∈Q.edgeSet <;> by_cases hd : d.val∈Q.edgeSet
    · have adj : Q.lineGraph.Adj ⟨e.val,he⟩ ⟨d.val,hd⟩ := (lineGraph_adj_iff_exists.mpr
        ⟨fun h => ed.1 (Subtype.ext (congrArg (fun d : Q.edgeSet => d.val) h)),(lineGraph_adj_iff_exists.mp ed).2⟩)
      simpa [ec,he,hd] using residual.valid adj
    · simp [ec,he,hd]
    · simp [ec,he,hd]
    · simpa [ec,he,hd] using proper he hd ed
  have inc (v : V) (e : G.edgeSet) (touch : v∈e.val) : vc v≠ec e := by
    by_cases he : e.val∈Q.edgeSet
    · cases hm : mark v with
      | none =>
        have free := (mem_inner Q base mark _ _).mp (listed ⟨e.val,he⟩) v touch
        have diff : residual ⟨e.val,he⟩ ≠ base v := by simpa [forbidden,hm] using free
        simpa [vc,ec,he,hm] using diff.symm
      | some a => simp [vc,ec,he,hm]
    · cases hm : mark v with
      | none => simp [vc,ec,he,hm]
      | some a =>
        have diff : a ≠ kept e := fun eq => compatible e he v touch (eq ▸ hm)
        simpa [vc,ec,he,hm] using diff
  exact ⟨⟨Coloring.mk (fun v => finSumFinEquiv (vc v)) (fun h => finSumFinEquiv.injective.ne (vproper h)),
    Coloring.mk (fun e => finSumFinEquiv (ec e)) (fun h => finSumFinEquiv.injective.ne (eproper h)),
    fun v e hv => finSumFinEquiv.injective.ne (inc v e hv)⟩⟩

#print axioms PlanarTotal.Closure.Residual.listDegrees
#print axioms PlanarTotal.Closure.Residual.eightFromListed

end PlanarTotal.Closure.Residual
