module

public import Closure.FirstTarget
public import Mathlib.Tactic

@[expose] public section

namespace PlanarTotal.Closure.PentagonContacts

open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

private def sites (f : Fin 5 ↪ V) := univ.map f
private def near (f : Fin 5 ↪ V) (i : Fin 5) : Finset V := {f (i-1), f (i+1)}

omit [DecidableEq V] in
private theorem hasSite (f : Fin 5 ↪ V) (x : V) : x∈sites f ↔ ∃ i, f i=x := by simp [sites]

private theorem nearCard (f : Fin 5 ↪ V) (i : Fin 5) : (near f i).card=2 := by
  have diff : ∀ i : Fin 5, i-1≠i+1 := by decide
  simp [near,diff]

private theorem nearWithin (f : Fin 5 ↪ V) (i : Fin 5) : near f i ⊆ (sites f).erase (f i) := by
  have diff : ∀ j : Fin 5, j-1≠j ∧ j+1≠j := by decide
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | eq
  · exact Finset.mem_erase.mpr ⟨f.injective.ne (diff i).1, (hasSite f _).mpr ⟨_,rfl⟩⟩
  · obtain rfl := Finset.mem_singleton.mp eq
    exact Finset.mem_erase.mpr ⟨f.injective.ne (diff i).2, (hasSite f _).mpr ⟨_,rfl⟩⟩

private theorem rimEdges {f : Fin 5 ↪ V} (i : Fin 5) {y : V} (hy : y∈near f i) :
    ∃ j, s(f i,y) = s(f j,f (j+1)) := by
  rcases Finset.mem_insert.mp hy with rfl | eq
  · exact ⟨i-1,by simp [Sym2.eq_swap]⟩
  · obtain rfl := Finset.mem_singleton.mp eq; exact ⟨i,rfl⟩

/-- Two edge-disjoint pentagons in a K₅-free graph cannot share all five
sites. Both vertex sets and both sets of rim edges belong to the original graph. -/
theorem privateSite (f g : Fin 5 ↪ V)
    (edgeF : ∀ i, G.Adj (f i) (f (i+1))) (edgeG : ∀ i, G.Adj (g i) (g (i+1)))
    (edgeDisjoint : ∀ i j, s(f i,f (i+1)) ≠ s(g j,g (j+1)))
    (noFive : G.CliqueFree 5) : ∃ i, ∀ j, f i≠g j := by
  classical
  by_contra! cover
  have incl : sites f ⊆ sites g := by
    intro v hv
    obtain ⟨i,rfl⟩ := (hasSite f _).mp hv
    obtain ⟨j,hj⟩ := cover i
    exact (hasSite g _).mpr ⟨j,hj.symm⟩
  have size (r : Fin 5 ↪ V) : (sites r).card=5 := by simp [sites]
  have same : sites f = sites g := Finset.eq_of_subset_of_card_le incl (by simp [size])
  apply noFive (sites f)
  refine ⟨?_,size f⟩
  intro x hx y hy ne
  obtain ⟨i,rfl⟩ := (hasSite f _).mp hx
  obtain ⟨j,hj⟩ := cover i
  have separate : Disjoint (near f i) (near g j) := by
    apply Finset.disjoint_left.mpr
    intro z hz gz
    obtain ⟨a,ea⟩ := rimEdges i hz
    obtain ⟨b,eb⟩ := rimEdges j gz
    exact edgeDisjoint a b (ea.symm.trans (hj ▸ eb))
  have total : near f i ∪ near g j = (sites f).erase (f i) := by
    apply Finset.eq_of_subset_of_card_le
    · apply Finset.union_subset (nearWithin f i)
      simpa only [same,hj] using nearWithin g j
    · have hm : f i∈sites f := (hasSite f _).mpr ⟨i,rfl⟩
      rw [Finset.card_union_of_disjoint separate,nearCard,nearCard,Finset.card_erase_of_mem hm,size]
  have mem : y∈near f i ∪ near g j := total ▸ Finset.mem_erase.mpr ⟨ne.symm,hy⟩
  have adjacent (r : Fin 5 ↪ V) (ed : ∀ a, G.Adj (r a) (r (a+1))) (k) (atY : y∈near r k) :
      G.Adj (r k) y := by
    obtain ⟨a,ha⟩ := rimEdges k atY
    exact G.mem_edgeSet.mp (ha ▸ G.mem_edgeSet.mpr (ed a))
  rcases Finset.mem_union.mp mem with left | right
  · exact adjacent f edgeF i left
  · rw [hj]; exact adjacent g edgeG j right

#print axioms PlanarTotal.Closure.PentagonContacts.privateSite

end PlanarTotal.Closure.PentagonContacts
