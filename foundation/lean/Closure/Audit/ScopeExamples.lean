module

public import Closure.Audit.TargetScope

@[expose] public section

namespace PlanarTotal.Closure.Audit.Examples

open SimpleGraph

/-- Every branch of a copy of a subdivided cubic graph represented by these
nine paths must have at least three distinct neighbours in the host. -/
theorem branchDegree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : K33Subdivision G) (b : Fin 3 ⊕ Fin 3) : 3 ≤ G.degree (D.branch b) := by
  have nontrivial (i j) : ¬(D.path i j).val.Nil :=
    Walk.not_nil_of_ne (fun eq => by cases D.branch.injective eq)
  have lower (v : V) (n : Fin 3 → G.neighborSet v) (inj : Function.Injective n) :
      3 ≤ G.degree v := by
    simpa [G.card_neighborSet_eq_degree] using Fintype.card_le_of_injective n inj
  rcases b with i | j
  · let n (j : Fin 3) : G.neighborSet (D.branch (.inl i)) :=
      ⟨(D.path i j).val.snd, Walk.adj_snd (nontrivial i j)⟩
    apply lower _ n
    intro j l eq
    by_contra ne
    have same := congrArg Subtype.val eq
    have atL : (n j).val ∈ (D.path i l).val.support :=
      same ▸ (D.path i l).val.getVert_mem_support 1
    rcases D.intersection (i := i) (j := j) (k := i) (l := l) (fun e => ne (congrArg Prod.snd e))
      (n j).val ((D.path i j).val.getVert_mem_support 1) atL with h | h
    · exact (n j).property.ne h.2.symm
    · exact ne h.1
  · let n (i : Fin 3) : G.neighborSet (D.branch (.inr j)) :=
      ⟨(D.path i j).val.penultimate,(Walk.adj_penultimate (nontrivial i j)).symm⟩
    apply lower _ n
    intro i k eq
    by_contra ne
    have same := congrArg Subtype.val eq
    have atK : (n i).val ∈ (D.path k j).val.support :=
      same ▸ (D.path k j).val.getVert_mem_support ((D.path k j).val.length - 1)
    rcases D.intersection (i := i) (j := j) (k := k) (l := j) (fun e => ne (congrArg Prod.fst e))
      (n i).val ((D.path i j).val.getVert_mem_support _) atK with h | h
    · exact ne h.1
    · exact (n i).property.ne h.2.symm

/-- Subdivide each of the ten edges of K₅ once. The two summands distinguish
the five original vertices from the ten vertices inserted in those edges. -/
abbrev VFive := Fin 5 ⊕ Fin 10

def ends : Fin 10 → Fin 5 × Fin 5 :=
  ![(0, 1),(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 4),(2, 3),(2, 4),(3, 4)]

theorem allPairs : ∀ i j : Fin 5, i < j → ∃! e : Fin 10, ends e = (i, j) := by
  unfold ExistsUnique
  decide

def joins : VFive → VFive → Bool
  | .inl i, .inr e | .inr e, .inl i => i == (ends e).1 || i == (ends e).2
  | _, _ => false

def subdivFive : SimpleGraph VFive where
  Adj x y := joins x y = true
  symm.symm x y := by rcases x with x | x <;> rcases y with y | y <;> exact id
  loopless.irrefl x := by rcases x with x | x <;> exact Bool.false_ne_true

instance : DecidableRel subdivFive.Adj :=
  fun x y => inferInstanceAs (Decidable (joins x y = true))

private theorem degrees : ∀ v : VFive, subdivFive.degree v = v.elim (fun _ => 4) (fun _ => 2) := by
  decide +kernel

/-- This explicitly nonplanar subdivision satisfies even a two-colour bound
on vertices and the exclusion required by the main theorem. -/
theorem subdividedFiveScope :
    subdivFive.Colorable 2 ∧ subdivFive.maxDegree = 4 ∧ ¬Nonempty (K33Subdivision subdivFive) := by
  constructor
  · refine ⟨Coloring.mk (G := subdivFive) (Sum.elim (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2))) ?_⟩
    rintro (i | e) (j | f) h <;> first | exact False.elim (Bool.false_ne_true h) | simp
  constructor
  · apply Nat.le_antisymm
    · apply subdivFive.maxDegree_le_of_forall_degree_le
      rintro (i | e) <;> simp [degrees]
    · simpa [degrees] using subdivFive.degree_le_maxDegree (.inl 0)
  · rintro ⟨D⟩
    have original (b : Fin 3 ⊕ Fin 3) : ∃ i, D.branch b = .inl i := by
      cases hb : D.branch b with
      | inl i => exact ⟨_, rfl⟩
      | inr e =>
        have h := branchDegree subdivFive D b
        rw [hb, degrees] at h
        exact False.elim ((by decide : ¬3 ≤ 2) h)
    choose f hf using original
    have inj : Function.Injective f := fun {a b} eq =>
      D.branch.injective ((hf a).trans ((congrArg Sum.inl eq).trans (hf b).symm))
    have size := Fintype.card_le_of_injective f inj
    simp at size

/-- All nine paths can have length one, even when the host supplies six
additional edges within the two parts. -/
theorem completeSixContains : Nonempty (K33Subdivision (⊤ : SimpleGraph (Fin 3 ⊕ Fin 3))) := by
  let G : SimpleGraph (Fin 3 ⊕ Fin 3) := ⊤
  let p (i j : Fin 3) : G.Path (.inl i) (.inr j) :=
    ⟨Walk.cons (show G.Adj (.inl i) (.inr j) from fun h => by cases h) .nil, by simp⟩
  apply (subdivisionIff G).mpr
  refine ⟨⟨Function.Embedding.refl _, p, ?_, ?_⟩⟩
  · intro i j t h
    rcases h with ⟨mem, neL, neR⟩
    simp [p, Walk.support] at mem
    exact mem.elim neL neR
  · rintro i j k l _ v ⟨mem, neL, neR⟩ _
    simp [p, Walk.support] at mem
    exact mem.elim neL neR

/-- The two vertices and the one edge of K₂ require three distinct colours. -/
theorem oneEdgeNeedsThree : ¬Nonempty (TotalColouring (⊤ : SimpleGraph (Fin 2)) (Fin 2)) := by
  rintro ⟨c⟩
  have adj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  let edge : (⊤ : SimpleGraph (Fin 2)).edgeSet := ⟨s(0, 1), adj⟩
  have v := c.vertex.valid adj
  have e0 := c.incidence 0 edge (by simp [edge])
  have e1 := c.incidence 1 edge (by simp [edge])
  have three {a b d : Fin 2} : a ≠ b → a ≠ d → b ≠ d → False := by omega
  exact three v e0 e1

end PlanarTotal.Closure.Audit.Examples

#print axioms PlanarTotal.Closure.Audit.Examples.branchDegree
#print axioms PlanarTotal.Closure.Audit.Examples.allPairs
#print axioms PlanarTotal.Closure.Audit.Examples.subdividedFiveScope
#print axioms PlanarTotal.Closure.Audit.Examples.completeSixContains
#print axioms PlanarTotal.Closure.Audit.Examples.oneEdgeNeedsThree
