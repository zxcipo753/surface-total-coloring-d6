module

public import Closure.FirstTarget
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

@[expose] public section

namespace PlanarTotal.UtilityMinor

open SimpleGraph PlanarTotal.Closure
open scoped Classical
variable {V : Type*} {G : SimpleGraph V} (T : K33Subdivision G)

private theorem nontrivial (i j) : ¬(T.path i j).val.Nil :=
  Walk.not_nil_of_ne (fun e => by cases T.branch.injective e)

private def row (i : Fin 3) (x : V) := ∃ j, x∈(T.path i j).val.dropLast.support

private theorem full {i j x} (h : x∈(T.path i j).val.dropLast.support) :
    x∈(T.path i j).val.support := by
  rw [←(T.path i j).val.support_dropLast_concat (nontrivial T i j)]
  exact List.mem_append_left _ h

private theorem before {i j x} (h : x∈(T.path i j).val.dropLast.support) :
    x≠T.branch (.inr j) := by
  have nodup := (T.path i j).property.support_nodup
  rw [←(T.path i j).val.support_dropLast_concat (nontrivial T i j),List.nodup_append'] at nodup
  exact fun eq => nodup.2.2 h (by simp [eq])

private theorem notRight {i x} (h : row T i x) (k : Fin 3) : x≠T.branch (.inr k) := by
  rintro rfl
  obtain ⟨j,h⟩ := h
  let l : Fin 3 := i+1
  have diff : i≠l := by dsimp [l]; omega
  have inc := T.intersection (i:=i) (j:=j) (k:=l) (l:=k)
    (fun e => diff (congrArg Prod.fst e)) _ (full T h) (T.path l k).val.end_mem_support
  rcases inc with ⟨bad,_⟩ | ⟨rfl,_⟩
  · exact diff bad
  · exact before T h rfl

private noncomputable def branch [Fintype V] : Fin 3 ⊕ Fin 3 → Finset V
  | .inl i => Finset.univ.filter (row T i)
  | .inr j => {T.branch (.inr j)}

private theorem leftMem [Fintype V] {i x} : x∈branch T (.inl i) ↔ row T i x := by simp [branch]

private theorem home (i : Fin 3) : row T i (T.branch (.inl i)) :=
  ⟨0,(T.path i 0).val.dropLast.start_mem_support⟩

private theorem rowsApart {i k x} (ik : i≠k) (hi : row T i x) (hk : row T k x) : False := by
  obtain ⟨j,atJ⟩ := hi
  obtain ⟨l,atL⟩ := hk
  rcases T.intersection (i:=i) (j:=j) (k:=k) (l:=l)
    (fun e => ik (congrArg Prod.fst e)) x (full T atJ) (full T atL) with ⟨bad,_⟩ | ⟨_,bad⟩
  · exact ik bad
  · exact before T atJ bad

include T in
/-- Contract each subdivided spoke towards its left branch vertex up to
the penultimate vertex. The six finite sets are nonempty, connected,
pairwise disjoint, and retain all nine adjacencies. -/
theorem branchSets [Fintype V] :
    ∃ B : Fin 3 ⊕ Fin 3 → Finset V,
      (∀ v, (B v).Nonempty) ∧ (∀ v, (G.induce (↑(B v) : Set V)).Connected) ∧
      (∀ u v, u≠v → Disjoint (B u) (B v)) ∧
      ∀ i j, ∃ x∈B (.inl i), ∃ y∈B (.inr j), G.Adj x y := by
  classical
  refine ⟨branch T,?_,?_,?_,?_⟩
  · rintro (i|j)
    · exact ⟨_,(leftMem T).2 (home T i)⟩
    · exact ⟨_,Finset.mem_singleton_self _⟩
  · rintro (i|j)
    · rw [connected_iff_exists_forall_reachable]
      refine ⟨⟨T.branch (.inl i),(leftMem T).2 (home T i)⟩,?_⟩
      intro y
      obtain ⟨j,mem⟩ := (leftMem T).1 y.property
      let p := (T.path i j).val.dropLast
      exact ⟨(p.takeUntil y.val mem).induce _ (fun z hz =>
        (leftMem T).2 ⟨j,p.support_takeUntil_subset_support mem hz⟩)⟩
    · rw [connected_iff_exists_forall_reachable]
      refine ⟨⟨T.branch (.inr j),Finset.mem_singleton_self _⟩,?_⟩
      intro y
      have eq := Finset.mem_singleton.mp y.property
      have id : y=⟨T.branch (.inr j),Finset.mem_singleton_self _⟩ := Subtype.ext eq
      subst y
      exact Reachable.rfl
  · rintro (i|j) (k|l) ne <;> apply Finset.disjoint_left.mpr <;> intro x first second
    · exact rowsApart T (fun e => ne (congrArg Sum.inl e)) ((leftMem T).1 first) ((leftMem T).1 second)
    · exact notRight T ((leftMem T).1 first) l (Finset.mem_singleton.mp second)
    · exact notRight T ((leftMem T).1 second) j (Finset.mem_singleton.mp first)
    · exact ne (T.branch.injective ((Finset.mem_singleton.mp first).symm.trans (Finset.mem_singleton.mp second)))
  · intro i j
    let p := (T.path i j).val
    exact ⟨p.penultimate,(leftMem T).2 ⟨j,p.dropLast.end_mem_support⟩,_,Finset.mem_singleton_self _,
      p.adj_penultimate (nontrivial T i j)⟩

#print axioms PlanarTotal.UtilityMinor.branchSets

end PlanarTotal.UtilityMinor
