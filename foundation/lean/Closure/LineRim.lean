module

public import Closure.RimLists
public import Closure.ResidualPalette

@[expose] public section

namespace PlanarTotal.Closure.Residual

open Finset SimpleGraph Lists
variable {V : Type*} {Q : SimpleGraph V} {n : Nat}

/-- An embedded ordinary cycle may have chords in the original graph. -/
abbrev CycleCopy (Q : SimpleGraph V) (n : Nat) := SimpleGraph.Copy (cycleGraph (n+3)) Q

theorem cycleSteps (i j : Fin (n+3)) :
    (cycleGraph (n+3)).Adj i j ↔ i=j+1 ∨ j=i+1 := by
  rw [cycleGraph_adj]; simp only [sub_eq_iff_eq_add, add_comm (1 : Fin (n+3))]

private theorem noTwoSteps (i : Fin (n+3)) : i+1+1≠i := by
  intro eq
  have h : i+(1+1)=i+0 := by simpa [add_assoc] using eq
  have bad := congrArg Fin.val (add_left_cancel h)
  simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2<n+3)] at bad

def rimEdge (F : CycleCopy Q n) (i : Fin (n+3)) : Q.edgeSet :=
  ⟨s(F i,F (i+1)), F.toHom.map_adj ((cycleSteps _ _).mpr (Or.inr rfl))⟩

theorem rimEdgeInj (F : CycleCopy Q n) : Function.Injective (rimEdge F) := by
  intro i j h
  have eq : s(F i,F (i+1))=s(F j,F (j+1)) := congrArg Subtype.val h
  rcases Sym2.eq_iff.mp eq with ⟨same,_⟩ | ⟨a,b⟩
  · exact F.injective same
  · have ij := F.injective a; have ji := F.injective b
    exact False.elim (noTwoSteps i (by rw [ji,←ij]))

theorem lineRimAdj (F : CycleCopy Q n) (i j : Fin (n+3)) :
    Q.lineGraph.Adj (rimEdge F i) (rimEdge F j) ↔ (cycleGraph (n+3)).Adj i j := by
  rw [lineGraph_adj_iff_exists,cycleSteps]
  constructor
  · rintro ⟨ne,x,a,b⟩
    have ij : i≠j := fun eq => ne (eq ▸ rfl)
    change x∈s(F i,F (i+1)) at a
    change x∈s(F j,F (j+1)) at b
    rcases Sym2.mem_iff.mp a with hi | hi <;> rcases Sym2.mem_iff.mp b with hj | hj
    · exact False.elim (ij (F.injective (hi.symm.trans hj)))
    · exact Or.inl (F.injective (hi.symm.trans hj))
    · exact Or.inr (F.injective (hj.symm.trans hi))
    · exact False.elim (ij (add_right_cancel (F.injective (hi.symm.trans hj))))
  · intro near
    have diff := ((cycleSteps _ _).mpr near).ne
    refine ⟨(rimEdgeInj F).ne diff,?_⟩
    rcases near with eq | eq
    · subst i; exact ⟨F (j+1),by simp [rimEdge],by simp [rimEdge]⟩
    · subst j; exact ⟨F (i+1),by simp [rimEdge],by simp [rimEdge]⟩

def lineRim (F : CycleCopy Q n) : Rim Q.lineGraph n where
  site := ⟨rimEdge F,rimEdgeInj F⟩
  adjacent := lineRimAdj F

section Incidences

variable [Fintype V] [DecidableEq V] [DecidableRel Q.Adj] [DecidableRel Q.lineGraph.Adj]
variable (F : CycleCopy Q n)

private def atSite (v : V) : Finset Q.edgeSet := (lineRim F).sites.filter (fun e => v∈e.val)

omit [Fintype V] [DecidableRel Q.Adj] [DecidableRel Q.lineGraph.Adj] in
private theorem sitePair (j : Fin (n+3)) : atSite F (F j) = {rimEdge F j,rimEdge F (j-1)} := by
  ext e
  constructor
  · intro h
    obtain ⟨rim,touch⟩ := Finset.mem_filter.mp h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp rim
    change F j∈s(F i,F (i+1)) at touch
    rcases Sym2.mem_iff.mp touch with a | b
    · have eq := F.injective a; subst j; simp [lineRim]
    · have eq := F.injective b; subst j; simp [lineRim]
  · intro h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact Finset.mem_filter.mpr ⟨(lineRim F).member j,by simp [rimEdge]⟩
    obtain rfl := Finset.mem_singleton.mp h
    exact Finset.mem_filter.mpr ⟨(lineRim F).member _,by simp [rimEdge]⟩

omit [Fintype V] [DecidableRel Q.Adj] [DecidableRel Q.lineGraph.Adj] in
private theorem noSite (v : V) (h : ∀ i, F i≠v) : atSite F v=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨rim,contact⟩ := Finset.mem_filter.mp he
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp rim
  change v∈s(F i,F (i+1)) at contact
  rcases Sym2.mem_iff.mp contact with hi | hi <;> exact h _ hi.symm

private theorem edgeNeighbours {x y : V} (xy : Q.Adj x y) (off : (⟨s(x,y),xy⟩ : Q.edgeSet) ∉ (lineRim F).sites) :
    let z : Q.edgeSet := ⟨s(x,y),xy⟩
    Q.lineGraph.neighborFinset z ∩ (lineRim F).sites = atSite F x ∪ atSite F y := by
  intro z
  change z∉(lineRim F).sites at off
  ext e
  rw [Finset.mem_inter,SimpleGraph.mem_neighborFinset,lineGraph_adj_iff_exists,Finset.mem_union]
  change _ ↔ e∈(lineRim F).sites.filter (fun d => x∈d.val) ∨ e∈(lineRim F).sites.filter (fun d => y∈d.val)
  rw [Finset.mem_filter,Finset.mem_filter]
  constructor
  · rintro ⟨⟨_,w,onZ,onE⟩,he⟩
    rcases Sym2.mem_iff.mp onZ with rfl | rfl
    · exact Or.inl ⟨he,onE⟩
    · exact Or.inr ⟨he,onE⟩
  · rintro (⟨he,has⟩ | ⟨he,has⟩)
    · exact ⟨⟨fun eq => off (eq.symm ▸ he),x,by simp [z],has⟩,he⟩
    · exact ⟨⟨fun eq => off (eq.symm ▸ he),y,by simp [z],has⟩,he⟩

/-- Any extra original edge incident to the cycle yields an actual
degree-choosable core in its line graph. The second endpoint may lie on the cycle. -/
theorem extraEdgeCore {K : Type*} [DecidableEq K] [Nonempty K] (j : Fin (n+3)) {y : V}
    (xy : Q.Adj (F j) y) (off : (⟨s(F j,y),xy⟩ : Q.edgeSet) ∉ (lineRim F).sites)
    (L : Q.edgeSet → Finset K) :
    let z : Q.edgeSet := ⟨s(F j,y),xy⟩
    let C := insert z (lineRim F).sites
    (∀ e∈C, inside Q.lineGraph C e ≤ (L e).card) → ∃ f, Painted Q.lineGraph L C f := by
  classical
  intro z C enough
  let R := lineRim F
  change z∉R.sites at off
  have diff (i : Fin (n+3)) : i≠i-1 := by
    intro eq
    have := ((cycleSteps (i-1) i).mpr (Or.inr (by simp))).ne
    exact this eq.symm
  have common {i : Fin (n+3)} (touch : F j∈(rimEdge F i).val) : Q.lineGraph.Adj z (R.site i) := by
    apply lineGraph_adj_iff_exists.mpr
    exact ⟨fun eq => off (eq.symm ▸ R.member i),F j,by simp [z],touch⟩
  apply R.listCore z off (diff j) (common (by simp [rimEdge])) (common (by simp [rimEdge])) _ L enough
  have count (i : Fin (n+3)) : (atSite F (F i)).card=2 := by simp [sitePair,(rimEdgeInj F).ne (diff i)]
  change (Q.lineGraph.neighborFinset z ∩ R.sites).card≤2 ∨ 4≤ (Q.lineGraph.neighborFinset z ∩ R.sites).card
  rw [show Q.lineGraph.neighborFinset z ∩ R.sites=atSite F (F j) ∪ atSite F y from edgeNeighbours F xy off]
  by_cases h : ∃ i, F i=y
  · obtain ⟨i,rfl⟩ := h
    have disjoint : Disjoint (atSite F (F j)) (atSite F (F i)) := by
      apply Finset.disjoint_left.mpr
      intro e a b
      obtain ⟨onR,hj⟩ := Finset.mem_filter.mp a
      have hi := (Finset.mem_filter.mp b).2
      have eq : e=z := Subtype.ext ((Sym2.mem_and_mem_iff xy.ne).mp ⟨hj,hi⟩)
      exact off (eq ▸ onR)
    right; rw [Finset.card_union_of_disjoint disjoint,count,count]
  · left; rw [noSite F y (by simpa using h),Finset.union_empty,count]

#print axioms PlanarTotal.Closure.Residual.extraEdgeCore

end Incidences

end PlanarTotal.Closure.Residual
