module

public import DisjointRims

@[expose] public section

namespace PlanarTotal.BlankAssignments

open PlanarTotal.MaximalKempe PlanarTotal.TriangleRefill PlanarTotal.RimRotation
open PlanarTotal.RotateBlank PlanarTotal.DisjointRims

variable {V K : Type*} [Fintype V] [Fintype K] {G : SimpleGraph V}

noncomputable def blankN (C : Partial G K) (x : V) : Finset V := by
  classical exact (G.neighborFinset x).filter fun y => C.colour x y=none

noncomputable def misses (C : Partial G K) (x : V) : Finset K := by
  classical exact Finset.univ.filter (Missing C x)

omit [Fintype K] in
theorem memBlank (C : Partial G K) {x y : V} : y∈blankN C x ↔ G.Adj x y ∧ C.colour x y=none := by
  classical simp [blankN]

omit [Fintype V] in
theorem memMiss (C : Partial G K) {x : V} {c : K} : c∈misses C x ↔ Missing C x c := by
  classical simp only [misses,Finset.mem_filter_univ]

/-- All blanks incident to a vertex can receive distinct missing colours,
including when several of the blanks share this endpoint. -/
theorem localAssignment [DecidableRel G.Adj] (C : Partial G K) (x : V)
    (bound : G.degree x ≤ Fintype.card K) : Nonempty (↑(blankN C x) ↪ ↑(misses C x)) := by
  classical
  let n := G.neighborFinset x
  let used := Finset.univ \ misses C x
  let filled := n \ blankN C x
  have hit (c : ↑used) : ∃ y : ↑filled, C.colour x y.val = some c.val := by
    have absent := (Finset.mem_sdiff.mp c.property).2
    have has : ¬Missing C x c.val := fun h => absent (by simpa [misses] using h)
    obtain ⟨y,eq⟩ : ∃ y, C.colour x y=some c.val := by simpa [Missing] using has
    have yes : y∈n := (G.mem_neighborFinset ..).mpr (C.supported eq)
    have no : y∉blankN C x := fun h => by rw [(memBlank C).mp h |>.2] at eq; contradiction
    exact ⟨⟨y,Finset.mem_sdiff.mpr ⟨yes,no⟩⟩,eq⟩
  choose w hw using hit
  have inj : Function.Injective w := by
    intro c d eq
    apply Subtype.ext
    exact Option.some.inj ((hw c).symm.trans (eq ▸ hw d))
  have usedBound := Fintype.card_le_of_injective w inj
  rw [Fintype.card_coe,Fintype.card_coe] at usedBound
  have blankCount : filled.card+(blankN C x).card=n.card :=
    Finset.card_sdiff_add_card_eq_card (fun y hy => (G.mem_neighborFinset ..).mpr ((memBlank C).mp hy).1)
  have hues : used.card+(misses C x).card=Fintype.card K := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  have deg : n.card = G.degree x := G.card_neighborFinset_eq_degree x
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_coe,Fintype.card_coe]
  omega

/-- Each blank is indexed once by ordering its endpoints through a finite
enumeration. This ordering does not restrict the later positions of blanks. -/
def Index (C : Partial G K) := {e : V×V // G.Adj e.1 e.2 ∧ C.colour e.1 e.2=none ∧
  Fintype.equivFin V e.1 < Fintype.equivFin V e.2}

noncomputable instance (C : Partial G K) : Fintype (Index C) := by
  classical unfold Index; infer_instance

omit [Fintype K] in
theorem edgeIndex (C : Partial G K) : Function.Injective (fun e : Index C => s(e.1.1,e.1.2)) := by
  intro i j eq
  have p := i.2.2.2
  have q := j.2.2.2
  simp only [Sym2.eq,Sym2.rel_iff',Prod.mk.injEq,Prod.swap_prod_mk] at eq
  rcases eq with h | ⟨h,l⟩
  · exact Subtype.ext (Prod.ext h.1 h.2)
  · rw [h,l] at p
    exact False.elim (lt_asymm p q)

omit [Fintype K] in
theorem covered (C : Partial G K) {x y : V} (adj : G.Adj x y) (blank : C.colour x y=none) :
    ∃ e : Index C, sameEdge x y e.1.1 e.1.2 := by
  have ne : Fintype.equivFin V x ≠ Fintype.equivFin V y := (Fintype.equivFin V).injective.ne adj.ne
  rcases lt_or_gt_of_ne ne with ord|ord
  · exact ⟨⟨(x,y),adj,blank,ord⟩,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨⟨(y,x),adj.symm,(C.symmetric y x).trans blank,ord⟩,Or.inr ⟨rfl,rfl⟩⟩

omit [Fintype K] in
theorem leftBlank (C : Partial G K) (i : Index C) : i.1.2∈blankN C i.1.1 :=
  (memBlank C).mpr ⟨i.2.1,i.2.2.1⟩

omit [Fintype K] in
theorem rightBlank (C : Partial G K) (i : Index C) : i.1.1∈blankN C i.1.2 :=
  (memBlank C).mpr ⟨i.2.1.symm,(C.symmetric _ _).trans i.2.2.1⟩

/-- Extract frames using the supplied labels at every blank end. This
preserves the specific assignments of a triangle-minimizing extremum. -/
theorem specifiedFrames [DecidableEq V] [DecidableEq K]
    (C : Partial G K) (mc : Maximum C) (labels : (x : V) → ↑(blankN C x) ↪ ↑(misses C x)) :
    ∃ F : Family V K (Index C), (∀ i, Frame C (F.site i) (F.first i) (F.second i)) ∧
      (∀ i, F.site i (start _)=i.1.1 ∧ F.site i (finish _)=i.1.2 ∧
        F.first i=(labels i.1.2 ⟨_,rightBlank C i⟩).val ∧ F.second i=(labels i.1.1 ⟨_,leftBlank C i⟩).val) ∧
      ∀ x y, G.Adj x y → C.colour x y=none →
        ∃ i, sameEdge x y (F.site i (start _)) (F.site i (finish _)) := by
  classical
  let blanks (i : Index C) : Blank V K :=
    ⟨i.1.1,i.1.2,(labels i.1.1 ⟨_,leftBlank C i⟩).val,(labels i.1.2 ⟨_,rightBlank C i⟩).val⟩
  have valid (i) : Assigned C (blanks i).u (blanks i).v (blanks i).a (blanks i).b := by
    refine ⟨i.2.1,i.2.2.1,?_,?_⟩
    · exact (memMiss C).mp (labels _ ⟨_,leftBlank C i⟩).property
    · exact (memMiss C).mp (labels _ ⟨_,rightBlank C i⟩).property
  have endpoint {i x c} (m : (blanks i).mark x c) :
      ∃ y : ↑(blankN C x), s(x,y.val)=(blanks i).edge ∧ c=(labels x y).val := by
    rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨⟨_,leftBlank C i⟩,rfl,rfl⟩
    · exact ⟨⟨_,rightBlank C i⟩,Sym2.eq_swap,rfl⟩
  have unique {i j} (ne : i≠j) (x : V) (c : K) (p : (blanks i).mark x c) (q : (blanks j).mark x c) : False := by
    obtain ⟨y,ei,hy⟩ := endpoint p
    obtain ⟨z,ej,hz⟩ := endpoint q
    have eq := (labels x).injective (Subtype.ext (hy.symm.trans hz))
    exact ne (edgeIndex C (ei.symm.trans (eq ▸ ej)))
  obtain ⟨F,frames,endpoints⟩ := constructFamily C mc blanks valid (edgeIndex C) unique
  refine ⟨F,frames,endpoints,?_⟩
  intro x y adj blank
  obtain ⟨i,eq⟩ := covered C adj blank
  exact ⟨i,by rw [(endpoints i).1,(endpoints i).2.1]; exact eq⟩

/-- Every maximum partial colouring with at least the maximum degree many
ordinary colours supplies a frame for every blank, with no restriction on
the colours of vertices. -/
theorem allBlankFrames [DecidableEq V] [DecidableEq K] [DecidableRel G.Adj]
    (C : Partial G K) (mc : Maximum C) (bound : ∀ x, G.degree x ≤ Fintype.card K) :
    ∃ F : Family V K (Index C), (∀ i, Frame C (F.site i) (F.first i) (F.second i)) ∧
      (∀ i, F.site i (start _)=i.1.1 ∧ F.site i (finish _)=i.1.2) ∧
      ∀ x y, G.Adj x y → C.colour x y=none →
        ∃ i, sameEdge x y (F.site i (start _)) (F.site i (finish _)) := by
  classical
  obtain ⟨F,frames,ends,cover⟩ := specifiedFrames C mc (fun x => (localAssignment C x (bound x)).some)
  exact ⟨F,frames,fun i => ⟨(ends i).1,(ends i).2.1⟩,cover⟩

#print axioms PlanarTotal.BlankAssignments.localAssignment
#print axioms PlanarTotal.BlankAssignments.specifiedFrames
#print axioms PlanarTotal.BlankAssignments.allBlankFrames

end PlanarTotal.BlankAssignments
