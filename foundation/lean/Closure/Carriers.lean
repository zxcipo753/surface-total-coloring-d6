module

public import Closure.Explosion

@[expose] public section

namespace PlanarTotal.Closure.Chains

open Finset
variable {I W : Type*} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]

omit [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W] in
theorem carriedSum (T : Finset I) (A : Finset W → Prop) (j : Nat) (F : I → Chain W)
    (valid : ∀ i ∈ T, Carried A j (F i)) : Carried A j (∑ i ∈ T, F i) := by
  classical
  induction T using Finset.induction_on with
  | empty => intro s nz; simp at nz
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (valid i (by simp)).add (ih fun a ha => valid a (by simp [ha]))

omit [Fintype I] in
theorem boundarySum (T : Finset I) (F : I → Chain W) :
    boundary (∑ i ∈ T, F i) = ∑ i ∈ T, boundary (F i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih => simp [hi,ih]

/-- The boundary on the Boolean lattice of sets of parts. -/
def down (F : Finset I → Chain W) (S : Finset I) : Chain W := ∑ i ∈ S, F (S.erase i)

omit [Fintype W] [DecidableEq W] in
private theorem complementBoundary (F : Finset I → Chain W) (w : Finset W) (S : Finset I) :
    boundary (fun t : Finset I => F tᶜ w) Sᶜ = down F S w := by
  classical
  simp only [boundary, boundaryOn, down, Finset.sum_apply, strip, Finset.mem_compl, ite_not]
  rw [←Finset.sum_filter]
  apply Finset.sum_congr
  · ext i; simp
  · intro i hi
    congr 2
    ext a
    simp

omit [Fintype W] [DecidableEq W] in
theorem downTwice (F : Finset I → Chain W) (S : Finset I) : down (down F) S = 0 := by
  funext w
  have eq : (fun t : Finset I => down F tᶜ w) = boundary (fun t : Finset I => F tᶜ w) := by
    funext t; simpa using (complementBoundary F w tᶜ).symm
  rw [←complementBoundary, eq, boundary_twice]; rfl

/-- The generator in augmented cardinality zero. -/
def emptyChain : Chain W := fun s => if s=∅ then 1 else 0

omit [Fintype W] in
@[simp] theorem emptyChain_empty : (emptyChain : Chain W) ∅ = 1 := by simp [emptyChain]

@[simp] theorem boundary_emptyChain : boundary (emptyChain : Chain W) = 0 := by
  have every (x : W) : strip x emptyChain = 0 := by
    funext s; by_cases h : x∈s <;> simp [strip,emptyChain,h]
  simp [boundary,boundaryOn,every]

/-- Independent chains on every subfamily, compatible under taking boundaries. -/
theorem existsCarrier (A : Finset I → Finset W → Prop)
    (mono : ∀ {S T : Finset I}, S ⊆ T → ∀ s, A S s → A T s)
    (base : A ∅ ∅) (fill : ∀ S, Fills (A S) S.card) :
    ∃ F : Finset I → Chain W, F ∅ = emptyChain ∧
      ∀ S, Carried (A S) S.card (F S) ∧ boundary (F S) = down F S := by
  classical
  have bySize (n : Nat) : ∃ F : Finset I → Chain W, F ∅ = emptyChain ∧
      ∀ S, S.card ≤ n → Carried (A S) S.card (F S) ∧ boundary (F S) = down F S := by
    induction n with
    | zero =>
      refine ⟨fun _ => emptyChain, rfl, ?_⟩
      intro S hs
      have se : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst S
      constructor
      · intro s nz
        by_cases e : s=∅
        · subst s; exact ⟨rfl,base⟩
        · simp [emptyChain,e] at nz
      · simp [down]
    | succ n ih =>
      obtain ⟨F,emptyF,old⟩ := ih
      have step (S : Finset I) (sz : S.card = n+1) :
          ∃ b, Carried (A S) S.card b ∧ boundary b = down F S := by
        have small {i : I} (hi : i ∈ S) : (S.erase i).card=n := by
          have := Finset.card_erase_add_one hi; omega
        have valid : Carried (A S) n (down F S) := by
          apply carriedSum
          intro i hi
          have ou := (old (S.erase i) (by rw [small hi])).1
          rw [small hi] at ou
          exact ou.mono (mono (Finset.erase_subset i S))
        have cycle : boundary (down F S) = 0 := by
          unfold down
          rw [boundarySum, ←downTwice F S]
          apply Finset.sum_congr rfl
          intro i hi; exact (old _ (by rw [small hi])).2
        simpa [sz] using fill S n (by omega) _ valid cycle
      let H (S : Finset I) : Chain W := if h : S.card=n+1 then (step S h).choose else F S
      have same (S : Finset I) (hs : S.card ≤ n) : H S = F S := by simp [H,show S.card≠n+1 by omega]
      refine ⟨H, (same ∅ (by simp)).trans emptyF, ?_⟩
      intro S hS
      have lower : down H S = down F S := by
        apply Finset.sum_congr rfl
        intro i hi
        apply same
        have := Finset.card_erase_add_one hi; omega
      rw [lower]
      by_cases eq : S.card = n+1
      · simpa [H,eq] using (step S eq).choose_spec
      · have le : S.card ≤ n := by omega
        rw [same S le]; exact old S le
  obtain ⟨F,baseF,all⟩ := bySize (Fintype.card I)
  exact ⟨F,baseF,fun S => all S (Finset.card_le_univ _)⟩

#print axioms PlanarTotal.Closure.Chains.existsCarrier

end PlanarTotal.Closure.Chains
