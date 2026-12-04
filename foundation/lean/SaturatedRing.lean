module

public import Mathlib.Tactic

@[expose] public section

/- A saturated link hue forbids each of the two marks at most once.
   All results in this file concern the actual adjacent choices on a cycle. -/
namespace PlanarTotal.SaturatedRing

private theorem bool_cases_of_ne {a b : Bool} (h : a ≠ b) (c : Bool) :
    c = a ∨ c = b := by
  cases a <;> cases b <;> cases c <;> simp_all

def CanMark {V : Type*} (H K : V → Bool → Prop) (x : V) (b : Bool) : Prop :=
  H x b ∧ K x b

private theorem only_two {V : Type*} {H : V → Bool → Prop}
    (uniq : ∀ b x y, ¬H x b → ¬H y b → x = y)
    {x y : V} (hne : x ≠ y) {a b : Bool} (hx : ¬H x a) (hy : ¬H y b) :
    ∀ z c, ¬H z c → z = x ∨ z = y := by
  have hab : a ≠ b := by
    rintro rfl
    exact hne (uniq a x y hx hy)
  intro z c hz
  rcases bool_cases_of_ne hab c with rfl | rfl
  · exact Or.inl (uniq c z x hz hx)
  · exact Or.inr (uniq c z y hz hy)

/-- A cycle-specific insertion argument expressed using three graph properties. -/
theorem insertOnConnected {V : Type*} (adj : V → V → Prop)
    (connected : ∀ f : V → Bool, (∀ x y, adj x y → f x = f y) → ∀ x y, f x = f y)
    (twoNbr : ∀ x, ∃ u v, adj x u ∧ adj x v ∧ u ≠ v)
    (outside : ∀ x y, x ≠ y → ∀ u v, ∃ z, (adj x z ∨ adj y z) ∧ z ≠ u ∧ z ≠ v)
    (H K : V → Bool → Prop)
    (uniq : ∀ b x y, ¬H x b → ¬H y b → x = y)
    (eachH : ∀ x, ∃ b, H x b) (eachK : ∀ x, ∃ b, K x b)
    (twoFree : ∃ s t, s ≠ t ∧ (∀ b, K s b) ∧ (∀ b, K t b)) :
    ∃ x y b, adj x y ∧ CanMark H K x b ∧ CanMark H K y (!b) := by
  classical
  obtain ⟨s, t, hst, sk, tk⟩ := twoFree
  by_contra fail
  let dead (x : V) := ∀ b, ¬ CanMark H K x b
  let full (x : V) := ∀ b, CanMark H K x b
  have neighbour {x y} (hx : full x) (xy : adj x y) : dead y := by
    intro b hb
    exact fail ⟨x, y, !b, xy, hx (!b), by simpa using hb⟩
  have ban {x} (hx : dead x) : ∃ b, ¬H x b := by
    obtain ⟨b, kb⟩ := eachK x
    exact ⟨b, fun h => hx b ⟨h, kb⟩⟩
  have live {x} (hk : ∀ b, K x b) : ¬dead x := by
    obtain ⟨b, hb⟩ := eachH x
    exact fun hd => hd b ⟨hb, hk b⟩
  by_cases hasFull : ∃ x, full x
  · obtain ⟨w, hw⟩ := hasFull
    obtain ⟨u, v, wu, wv, uv⟩ := twoNbr w
    have du := neighbour hw wu
    have dv := neighbour hw wv
    obtain ⟨a, ua⟩ := ban du
    obtain ⟨b, vb⟩ := ban dv
    have whereBan := only_two uniq uv ua vb
    have both {z} (zk : ∀ c, K z c) : full z := by
      intro c
      refine ⟨?_, zk c⟩
      by_contra bad
      rcases whereBan z c bad with rfl | rfl
      · exact live zk du
      · exact live zk dv
    obtain ⟨z, sz, zu, zv⟩ := outside s t hst u v
    have dz : dead z := sz.elim (neighbour (both sk)) (neighbour (both tk))
    obtain ⟨c, zc⟩ := ban dz
    exact (whereBan z c zc).elim zu zv
  · have lacks {x} (xk : ∀ c, K x c) : ∃ c, ¬H x c := by
      by_contra! h
      exact hasFull ⟨x, fun c => ⟨h c, xk c⟩⟩
    obtain ⟨a, sa⟩ := lacks sk
    obtain ⟨b, tb⟩ := lacks tk
    have whereBan := only_two uniq hst sa tb
    have atLeast (z : V) : ∃ c, CanMark H K z c := by
      by_cases isS : z = s
      · subst z
        obtain ⟨c, h⟩ := eachH s
        exact ⟨c, h, sk c⟩
      by_cases isT : z = t
      · subst z
        obtain ⟨c, h⟩ := eachH t
        exact ⟨c, h, tk c⟩
      obtain ⟨c, kc⟩ := eachK z
      refine ⟨c, ?_, kc⟩
      by_contra bad
      exact (whereBan z c bad).elim isS isT
    let pick (z : V) := Classical.choose (atLeast z)
    have legal (z : V) : CanMark H K z (pick z) := Classical.choose_spec (atLeast z)
    have fixed := connected pick (fun x y xy => by
      by_contra hne
      have flip : (!pick x) = pick y := by
        revert hne
        generalize pick x = i
        generalize pick y = j
        cases i <;> cases j <;> decide
      exact fail ⟨x, y, pick x, xy, legal x, flip.symm ▸ legal y⟩) s t
    have ab : a ≠ b := by
      rintro rfl
      exact hst (uniq a s t sa tb)
    rcases bool_cases_of_ne ab (pick s) with eq | eq
    · exact sa (eq ▸ (legal s).1)
    · have same : pick t = b := fixed.symm.trans eq
      exact tb (same ▸ (legal t).1)

def nextVal (n j : Nat) := if j + 1 < n then j + 1 else 0
def prevVal (n j : Nat) := if j = 0 then n - 1 else j - 1

def next {n : Nat} (x : Fin n) : Fin n := ⟨nextVal n x.val, by
  have := x.isLt
  unfold nextVal
  split <;> omega⟩

def prev {n : Nat} (x : Fin n) : Fin n := ⟨prevVal n x.val, by
  have := x.isLt
  unfold prevVal
  split <;> omega⟩

def RimAdj {n : Nat} (x y : Fin n) : Prop := y = next x ∨ y = prev x

private theorem next_ne_prev {n : Nat} (hn : 5 ≤ n) (x : Fin n) : next x ≠ prev x := by
  intro bad
  have eq := congrArg Fin.val bad
  have := x.isLt
  change nextVal n x.val = prevVal n x.val at eq
  unfold nextVal prevVal at eq
  split at eq <;> split at eq <;> omega

private theorem outside_rim {n : Nat} (hn : 5 ≤ n) (x y : Fin n) (xy : x ≠ y)
    (u v : Fin n) : ∃ z, (RimAdj x z ∨ RimAdj y z) ∧ z ≠ u ∧ z ≠ v := by
  classical
  by_contra no
  have covered {z : Fin n} (hz : RimAdj x z ∨ RimAdj y z) : z = u ∨ z = v := by
    by_contra! h
    exact no ⟨z, hz, h.1, h.2⟩
  have nx := covered (Or.inl (Or.inl rfl : RimAdj x (next x)))
  have px := covered (Or.inl (Or.inr rfl : RimAdj x (prev x)))
  have ny := covered (Or.inr (Or.inl rfl : RimAdj y (next y)))
  have py := covered (Or.inr (Or.inr rfl : RimAdj y (prev y)))
  have hx := next_ne_prev hn x
  have hy := next_ne_prev hn y
  have equal : (next x = next y) ∨ (next x = prev y ∧ prev x = next y) := by
    rcases nx with ha | ha <;> rcases px with hb | hb <;>
      rcases ny with hc | hc <;> rcases py with hd | hd <;> simp_all
  apply xy
  apply Fin.ext
  have ix := x.isLt
  have iy := y.isLt
  rcases equal with he | ⟨ha, hb⟩
  · have eq := congrArg Fin.val he
    change nextVal n x.val = nextVal n y.val at eq
    unfold nextVal at eq
    split at eq <;> split at eq <;> omega
  · have e := congrArg Fin.val ha
    have f := congrArg Fin.val hb
    change nextVal n x.val = prevVal n y.val at e
    change prevVal n x.val = nextVal n y.val at f
    unfold nextVal prevVal at e f
    split at e <;> split at e <;> split at f <;> split at f <;> omega

private theorem rim_connected {n : Nat} (hn : 5 ≤ n) (f : Fin n → Bool)
    (stable : ∀ x y, RimAdj x y → f x = f y) : ∀ x y, f x = f y := by
  let first : Fin n := ⟨0, by omega⟩
  have all (i : Nat) (lt : i < n) : f ⟨i, lt⟩ = f first := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hi : i < n := by omega
      have step : RimAdj (⟨i, hi⟩ : Fin n) ⟨i+1, lt⟩ := by
        apply Or.inl
        apply Fin.ext
        simp [next, nextVal, lt]
      exact (stable _ _ step).symm.trans (ih hi)
  intro x y
  exact (all _ x.isLt).trans (all _ y.isLt).symm

/-- An actual adjacent edge with the two distinct legal marks on an arbitrary ring. -/
theorem saturatedRing {n : Nat} (hn : 5 ≤ n) (H K : Fin n → Bool → Prop)
    (uniq : ∀ b x y, ¬H x b → ¬H y b → x = y)
    (eachH : ∀ x, ∃ b, H x b) (eachK : ∀ x, ∃ b, K x b)
    (twoFree : ∃ s t, s ≠ t ∧ (∀ b, K s b) ∧ (∀ b, K t b)) :
    ∃ x y b, RimAdj x y ∧ CanMark H K x b ∧ CanMark H K y (!b) :=
  insertOnConnected RimAdj (rim_connected hn)
    (fun x => ⟨next x, prev x, Or.inl rfl, Or.inr rfl, next_ne_prev hn x⟩)
    (outside_rim hn) H K uniq eachH eachK twoFree

#print axioms PlanarTotal.SaturatedRing.saturatedRing

end PlanarTotal.SaturatedRing
