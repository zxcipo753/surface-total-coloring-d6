import Mathlib.Tactic

/- Counting lemmas for the two positions at which the surface proof differs
from the planar argument. The finsets in the first two lemmas can depend on
the other rim's rotation. -/
namespace SurfaceTotal
open Finset

theorem disjointTranslate {X : Type*} [Fintype X] [DecidableEq X]
    (bad : Finset X) (shift : X ↪ X) (away : Disjoint bad (bad.map shift)) :
    2 * bad.card ≤ Fintype.card X := by
  have bound := Finset.card_le_univ (bad ∪ bad.map shift)
  rw [Finset.card_union_of_disjoint away, Finset.card_map] at bound
  omega

/-- Index a chord by its first endpoint. Consecutive chords in the
two-step cyclic order meet at one endpoint. A single hue is a matching. -/
theorem badAnchorsSmall {X : Type*} [Fintype X] [DecidableEq X]
    (step : X ≃ X) (noFour : ∀ x, step (step (step (step x))) ≠ x)
    (hue : X → X → Prop) [DecidableRel hue]
    (symm : ∀ {x y}, hue x y → hue y x)
    (matching : ∀ {x y z}, hue x y → hue x z → y = z)
    (oddSize : Odd (Fintype.card X)) :
    2 * (univ.filter fun x => hue x (step (step x))).card < Fintype.card X := by
  classical
  let bad := univ.filter fun x => hue x (step (step x))
  let jump := (step.trans step).toEmbedding
  have away : Disjoint bad (bad.map jump) := by
    rw [Finset.disjoint_left]
    intro y hy mapped
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp mapped
    have first : hue x (step (step x)) := (Finset.mem_filter.mp hx).2
    have second : hue (step (step x)) (step (step (step (step x)))) :=
      (Finset.mem_filter.mp hy).2
    exact noFour x (matching second (symm first))
  have bound := disjointTranslate bad jump away
  obtain ⟨m, hm⟩ := oddSize
  change 2 * bad.card < Fintype.card X
  omega

theorem jointChoice {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y]
    (badX : Y → Finset X) (badY : X → Finset Y)
    (col : ∀ y, 2 * (badX y).card < Fintype.card X)
    (row : ∀ x, 2 * (badY x).card < Fintype.card Y) :
    ∃ x y, x ∉ badX y ∧ y ∉ badY x := by
  classical
  by_contra! cover
  let a (x : X) (y : Y) : ℕ := if x ∈ badX y then 1 else 0
  let b (x : X) (y : Y) : ℕ := if y ∈ badY x then 1 else 0
  have cols : 2 * (∑ x, ∑ y, a x y) < Fintype.card X * Fintype.card Y := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have h := Finset.sum_lt_sum_of_nonempty (s := (univ : Finset Y)) univ_nonempty
      (f := fun y => 2 * (badX y).card) (g := fun _ => Fintype.card X) (fun y _ => col y)
    simpa [a, mul_comm] using h
  have rows : 2 * (∑ x, ∑ y, b x y) < Fintype.card X * Fintype.card Y := by
    rw [Finset.mul_sum]
    have h := Finset.sum_lt_sum_of_nonempty (s := (univ : Finset X)) univ_nonempty
      (f := fun x => 2 * (badY x).card) (g := fun _ => Fintype.card Y) (fun x _ => row x)
    simpa [b] using h
  have each (x : X) (y : Y) : 1 ≤ a x y + b x y := by
    by_cases hx : x ∈ badX y
    · simp [a, hx]
    · simp [a, b, hx, cover x y hx]
  have allCells := Finset.sum_le_sum (s := (univ : Finset X))
    (fun x _ => Finset.sum_le_sum (s := (univ : Finset Y)) (fun y _ => each x y))
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul,
    mul_one] at allCells
  omega

/-- In one direction the five lands of each incoming pentagon are disjoint.
A heptagon therefore receives at most one group in that direction. -/
theorem longRimCapacity (n packets : ℕ) (length : 7 ≤ n) (odd : n % 2 = 1)
    (threeDirections : packets ≤ 3 * (n / 5)) : packets + 18 ≤ 3 * n := by
  omega

/-- A monochromatic double-pentagon uses both incident rims completely.
Two different systems in the same spare color and link hue would be disjoint. -/
theorem uniqueSpokeSystem {I R : Type*} (rims : I → Set R)
    (packing : ∀ i j, ((rims i) ∩ (rims j)).Nonempty)
    (oneSystem : ∀ r i j, r ∈ rims i → r ∈ rims j → i = j) :
    Subsingleton I := by
  constructor
  intro i j
  obtain ⟨r, hi, hj⟩ := packing i j
  exact oneSystem r i j hi hj

/-- Degree accounting for an arbitrary union of single parts. The upper
bound allows two senders for each of the six exceptional hue pairs. -/
theorem surfacePotential (s ell L edges pentDegree longDegree receipts short : ℕ)
    (degrees : 2 * edges = pentDegree + longDegree)
    (pent : pentDegree ≤ 12*s + receipts + short)
    (long : longDegree ≤ 3*L)
    (received : receipts + 18*ell ≤ 3*L)
    (shortBound : short ≤ 12) :
    2 * edges + 18*(s+ell) ≤ 6*(5*s+L) + 12 := by omega

#print axioms SurfaceTotal.disjointTranslate
#print axioms SurfaceTotal.badAnchorsSmall
#print axioms SurfaceTotal.jointChoice
#print axioms SurfaceTotal.longRimCapacity
#print axioms SurfaceTotal.uniqueSpokeSystem
#print axioms SurfaceTotal.surfacePotential

end SurfaceTotal
