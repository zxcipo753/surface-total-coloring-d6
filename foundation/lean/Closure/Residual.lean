module

public import Closure.ConnectedResidual

@[expose] public section

namespace PlanarTotal.Closure.Residual

open Finset SimpleGraph
variable {V : Type*} (Q : SimpleGraph V)

private abbrev ComponentEdge := (c : Q.ConnectedComponent) × (Q.induce c.supp).edgeSet

private def project (a : ComponentEdge Q) : Q.edgeSet :=
  ⟨a.2.val.map Subtype.val,by
    obtain ⟨c,⟨⟨x,y⟩,h⟩⟩ := a
    exact h⟩

private theorem cover (e : Q.edgeSet) : ∃ a : ComponentEdge Q, project Q a=e := by
  rcases e with ⟨⟨x,y⟩,h⟩
  let c := Q.connectedComponentMk x
  have hx : x∈c.supp := rfl
  have hy := (c.mem_supp_congr_adj (Q.mem_edgeSet.mp h)).mp hx
  exact ⟨⟨c,⟨s((⟨x,hx⟩ : c.supp),(⟨y,hy⟩ : c.supp)),h⟩⟩,rfl⟩

private theorem evaluate (colour : ∀ c : Q.ConnectedComponent, (Q.induce c.supp).lineGraph.Coloring Hue)
    (a b : ComponentEdge Q) (adj : Q.lineGraph.Adj (project Q a) (project Q b)) :
    colour a.1 a.2 ≠ colour b.1 b.2 := by
  obtain ⟨c,e⟩ := a
  obtain ⟨d,f⟩ := b
  obtain ⟨different,w,wa,wb⟩ := lineGraph_adj_iff_exists.mp adj
  obtain ⟨u,hu,eqU⟩ := Sym2.mem_map.mp wa
  obtain ⟨v,hv,eqV⟩ := Sym2.mem_map.mp wb
  change u.val=w at eqU
  change v.val=w at eqV
  have same := ConnectedComponent.eq_of_common_vertex (c:=c) (c':=d)
    (v:=w) (eqU ▸ u.property) (eqV ▸ v.property)
  subst d
  apply (colour c).valid
  apply lineGraph_adj_iff_exists.mpr
  have uv : u=v := Subtype.ext (eqU.trans eqV.symm)
  exact ⟨fun eq => different (congrArg (fun t => project Q ⟨c,t⟩) eq),u,hu,uv.symm ▸ hv⟩

variable [Fintype V] [DecidableEq V] [DecidableRel Q.Adj]

/-- Four inner colours suffice on every finite subcubic residual graph.
The prescribed base is a proper vertex colouring. Every unmarked vertex has
degree at most two. There is no restriction on connected components. -/
theorem residualListed (base : Q.Coloring Hue) (mark : V → Option Hue)
    (sub : ∀ v, Q.degree v≤3) (unmarked : ∀ v, mark v=none → Q.degree v≤2) :
    ∃ g : Q.lineGraph.Coloring Hue, ∀ e, g e∈innerList Q base mark e := by
  classical
  let baseC (c : Q.ConnectedComponent) : (Q.induce c.supp).Coloring Hue :=
    Coloring.mk (fun v => base v.val) (fun e => base.valid e)
  have localColour (c : Q.ConnectedComponent) :
      ∃ g : (Q.induce c.supp).lineGraph.Coloring Hue, ∀ e,
        g e∈innerList _ (baseC c) (fun v => mark v.val) e := by
    have exactDegree (v : c.supp) : (Q.induce c.supp).degree v=Q.degree v.val :=
      Q.degree_induce_of_neighborSet_subset (fun w hw => (c.mem_supp_congr_adj hw).mp v.property)
    exact connectedListed _ c.maximal_connected_induce_supp.prop _ _
      (fun v => (exactDegree v).symm ▸ sub v.val)
      (fun v h => (exactDegree v).symm ▸ unmarked v.val h)
  choose colour listed using localColour
  choose lift right using cover Q
  let f (e : Q.edgeSet) := colour (lift e).1 (lift e).2
  have proper {e d : Q.edgeSet} (adj : Q.lineGraph.Adj e d) : f e≠f d :=
    evaluate Q colour _ _ (by simpa only [right] using adj)
  refine ⟨Coloring.mk f (fun h => proper h),?_⟩
  intro e
  change f e∈innerList Q base mark e
  apply (mem_inner _ _ _ _ _).mpr
  intro w hw
  rw [←right e] at hw
  obtain ⟨v,he,eq⟩ := Sym2.mem_map.mp hw
  have legal := (mem_inner _ _ _ _ _).mp (listed _ (lift e).2) v he
  change v.val=w at eq
  have value (c : Q.ConnectedComponent) (u : c.supp) : baseC c u=base u.val := rfl
  simpa only [f,forbidden,value,←eq] using legal

/-- Compatible protected marks and kept edges yield the actual eight-total-colouring.
The residual list-colouring is constructed inside the proof. -/
theorem eightFromMarks (G : SimpleGraph V) (incl : Q≤G) (base : G.Coloring Hue)
    (mark : V → Option Hue) (kept : G.edgeSet → Hue)
    (indep : ∀ {u v}, G.Adj u v → ∀ a, mark u=some a → mark v≠some a)
    (proper : ∀ {e d : G.edgeSet}, e.val∉Q.edgeSet → d.val∉Q.edgeSet →
      G.lineGraph.Adj e d → kept e≠kept d)
    (compatible : ∀ (e : G.edgeSet), e.val∉Q.edgeSet → ∀ v∈e.val, mark v≠some (kept e))
    (sub : ∀ v, Q.degree v≤3) (unmarked : ∀ v, mark v=none → Q.degree v≤2) :
    Nonempty (TotalColouring G (Fin 8)) := by
  let restricted : Q.Coloring Hue := Coloring.mk base (fun edge => base.valid (incl edge))
  obtain ⟨colour,listed⟩ := residualListed Q restricted mark sub unmarked
  exact eightFromListed G Q base mark kept indep proper compatible colour listed

#print axioms PlanarTotal.Closure.Residual.residualListed
#print axioms PlanarTotal.Closure.Residual.eightFromMarks

end PlanarTotal.Closure.Residual
