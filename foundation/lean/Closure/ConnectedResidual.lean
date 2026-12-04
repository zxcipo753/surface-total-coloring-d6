module

public import Closure.PureRim
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

namespace PlanarTotal.Closure.Residual

open Finset SimpleGraph Lists
variable {V : Type*} {Q : SimpleGraph V}

private theorem acrossSite {e d : Q.edgeSet} {v : V} (ve : v∈e.val) (vd : v∈d.val) :
    Q.lineGraph.Reachable e d := by
  by_cases same : e=d
  · subst d; exact .rfl
  · exact (lineGraph_adj_iff_exists.mpr ⟨same,v,ve,vd⟩).reachable

private theorem follow {u v : V} (w : Q.Walk u v) {e d : Q.edgeSet} (ue : u∈e.val) (vd : v∈d.val) :
    Q.lineGraph.Reachable e d := by
  induction w generalizing e with
  | nil => exact acrossSite ue vd
  | @cons x y z xy tail ih =>
    let middle : Q.edgeSet := ⟨s(x,y),xy⟩
    exact (acrossSite (d:=middle) ue (by simp [middle])).trans (ih (e:=middle) (by simp [middle]) vd)

theorem lineConnected (connected : Q.Preconnected) : Q.lineGraph.Preconnected := by
  rintro ⟨⟨a,b⟩,hw⟩ ⟨⟨x,y⟩,he⟩
  exact follow (connected a x).some (by simp) (by simp)

variable [Fintype V] [DecidableEq V] (Q) [DecidableRel Q.Adj]

omit [DecidableEq V] in
private theorem fromUniv {L : Q.edgeSet → Finset Hue} (p : ∃ g, Painted Q.lineGraph L univ g) :
    ∃ g : Q.lineGraph.Coloring Hue, ∀ e, g e∈L e := by
  obtain ⟨g,legal,proper⟩ := p
  exact ⟨Coloring.mk g (fun {x y} xy => proper x (Finset.mem_univ _) y (Finset.mem_univ _) xy),
    fun e => legal e (Finset.mem_univ _)⟩

/-- The four inner colours list-colour every connected residual component.
The proof covers trees, pure cycles and arbitrary chorded or attached cycles. -/
theorem connectedListed (conn : Q.Connected) (base : Q.Coloring Hue) (mark : V → Option Hue)
    (sub : ∀ v, Q.degree v≤3) (unmarked : ∀ v, mark v=none → Q.degree v≤2) :
    ∃ g : Q.lineGraph.Coloring Hue, ∀ e, g e∈innerList Q base mark e := by
  classical
  rcases isEmpty_or_nonempty Q.edgeSet with empty | ⟨first⟩
  · have := empty; exact ⟨Coloring.ofIsEmpty,fun e => isEmptyElim e⟩
  rcases first with ⟨⟨s,t⟩,st⟩
  have : Nontrivial V := ⟨s,t,(Q.mem_edgeSet.mp st).ne⟩
  let L := innerList Q base mark
  have enough (e : Q.edgeSet) : Q.lineGraph.degree e ≤ (L e).card := by
    rcases e with ⟨⟨x,y⟩,xy⟩
    exact (listDegrees Q base mark sub unmarked (Q.mem_edgeSet.mp xy)).1
  have line := lineConnected conn.preconnected
  by_cases tree : Q.IsAcyclic
  · have tr : Q.IsTree := ⟨conn,tree⟩
    obtain ⟨x,one⟩ := tr.exists_vert_degree_one_of_nontrivial
    obtain ⟨y,xy⟩ := (Q.degree_pos_iff_exists_adj x).mp (by omega : 0<Q.degree x)
    let e : Q.edgeSet := ⟨s(x,y),xy⟩
    have room : Q.lineGraph.degree e < (L e).card := (listDegrees Q base mark sub unmarked xy).2 (by omega)
    apply fromUniv
    apply surplusOn Q.lineGraph L (linkedUniv _ line)
      (fun v _ => by simpa [inside] using enough v) (Finset.mem_univ e)
    simpa [inside] using room
  obtain ⟨v,w,hw⟩ : ∃ (v : V) (w : Q.Walk v v), w.IsCycle := by
    by_contra! h; exact tree (fun _ p => h _ p)
  let n := w.length-3
  have length : w.length=n+3 := by have := hw.three_le_length; dsimp [n]; omega
  obtain ⟨F⟩ : cycleGraph (n+3) ⊑ Q :=
    (cycleGraph_isContained_iff (by omega)).mpr ⟨v,w,hw,length⟩
  let R := lineRim F
  by_cases all : R.sites=univ
  · apply fromUniv
    rw [←all]; exact pureRimLists F base mark
  have omitted : ∃ e : Q.edgeSet, e∈univ ∧ e∉R.sites := by
    by_contra! h; exact all (Finset.eq_univ_of_forall fun x => h x (Finset.mem_univ _))
  obtain ⟨d,hd,z,_,off,dz⟩ := linkedUniv _ line R.sites (Finset.subset_univ _)
    ⟨R.site 0,R.member 0⟩ omitted
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨_,x,xd,xz⟩ := lineGraph_adj_iff_exists.mp dz
  have contact : ∃ j, F j=x := by
    change x∈s(F i,F (i+1)) at xd
    rcases Sym2.mem_iff.mp xd with h | h <;> exact ⟨_,h.symm⟩
  obtain ⟨j,rfl⟩ := contact
  let y := Sym2.Mem.other xz
  have ends : s(F j,y)=z.val := Sym2.other_spec xz
  have xy : Q.Adj (F j) y := Q.mem_edgeSet.mp (ends.symm ▸ z.property)
  let e : Q.edgeSet := ⟨s(F j,y),xy⟩
  have eq : e=z := Subtype.ext ends
  have except : e∉R.sites := fun h => off (eq ▸ h)
  exact fromCore Q.lineGraph L line enough (C:=insert e R.sites) (Finset.insert_nonempty _ _)
    (extraEdgeCore F j xy except)

#print axioms PlanarTotal.Closure.Residual.connectedListed

end PlanarTotal.Closure.Residual
