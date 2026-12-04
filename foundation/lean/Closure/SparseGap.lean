module

public import Closure.DensePlan

@[expose] public section

namespace PlanarTotal.Closure.SparseGap

open SimpleGraph MaximalKempe RimRotation RotateBlank SingleFamily AuxiliaryPrograms DoublePlan
open WindowSelection

variable {X O : Type*} (F : Family X (Fin 6) O) {selected : O → Prop}
variable (long : ∀ i : Singles F selected, 5≤2*F.half i.val+1) (d : Doubles F selected)

/-- Maximal uncontacted arc between two contacts. The two outside contacts
may be the same site when the double has a single contact site. -/
structure Gap where
  offset : Nat
  width : Nat
  two : 2≤width
  proper : width<2*F.half d.val+1
  before : ∃ h, Contact F long d (position F d offset 0) h
  after : ∃ h, Contact F long d (position F d offset (width+1)) h
  clear : ∀ j, 1≤j → j≤width → ¬∃ h, Contact F long d (position F d offset j) h

theorem posAdd (o k : Nat) : position F d o k=Fin.ofNat _ o+Fin.ofNat _ k := by
  apply Fin.ext; exact Nat.add_mod _ _ _

theorem periodic (o k : Nat) : position F d o (k+(2*F.half d.val+1))=position F d o k := by
  apply Fin.ext
  let n := 2*F.half d.val+1
  change (o+(k+n))%n=(o+k)%n
  rw [←Nat.add_assoc,Nat.add_mod_right]

theorem ofSparse (someContact : ∃ x h, Contact F long d x h) (notDense : ¬DensePlan.Dense F long d) :
    Nonempty (Gap F long d) := by
  classical
  unfold DensePlan.Dense at notDense
  push Not at notDense
  obtain ⟨u,n0,n1⟩ := notDense
  let n := 2*F.half d.val+1
  let P (k : Nat) := ∃ h, Contact F long d (position F d u.val k) h
  let T := (Finset.range n).filter P
  have orig : (Fin.ofNat n u.val : Coord F d)=u := Fin.ext (Nat.mod_eq_of_lt u.isLt)
  have zero : position F d u.val 0=u := by
    change Fin.ofNat n (u.val+0)=u; exact orig
  have no0 : ¬P 0 := fun ⟨h,yes⟩ => n0 h (zero ▸ yes)
  have no1 : ¬P 1 := by
    intro ⟨h,yes⟩
    have step := following F d u.val 0
    rw [zero] at step
    exact n1 h (step ▸ yes)
  have nonempty : T.Nonempty := by
    obtain ⟨x,h,hit⟩ := someContact
    let diff := x-u
    have atX : position F d u.val diff.val=x := by
      rw [posAdd,orig,show Fin.ofNat n diff.val=diff from Fin.ext (Nat.mod_eq_of_lt diff.isLt)]
      exact add_sub_cancel _ _
    exact ⟨diff.val,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr diff.isLt,h,atX.symm ▸ hit⟩⟩
  let j := T.min' nonempty
  let i := T.max' nonempty
  have mj : j∈T := Finset.min'_mem _ _
  have mi : i∈T := Finset.max'_mem _ _
  have jn := Finset.mem_range.mp (Finset.mem_filter.mp mj).1
  have inn := Finset.mem_range.mp (Finset.mem_filter.mp mi).1
  have ji : j ≤ i := Finset.le_max' _ _ mj
  have first : P j := (Finset.mem_filter.mp mj).2
  have last : P i := (Finset.mem_filter.mp mi).2
  have two : 2≤j := by
    by_contra! small
    have only : j=0 ∨ j=1 := by omega
    rcases only with e|e
    · exact no0 (e ▸ first)
    · exact no1 (e ▸ first)
  let len := n-i+j-1
  have low : 2≤len := by dsimp [len]; omega
  have upper : len<n := by dsimp [len]; omega
  have shift (k) : position F d (u.val+i) k=position F d u.val (i+k) := by
    simp only [position,Nat.add_assoc]
  refine ⟨⟨u.val+i,len,low,upper,?_,?_,?_⟩⟩
  · rw [shift]; exact last
  · rw [shift,show i+(len+1)=j+n by dsimp [len]; omega,periodic]; exact first
  · intro k start finish touch
    rw [shift] at touch
    by_cases samePeriod : i+k<n
    · have mem : i+k∈T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr samePeriod,touch⟩
      have le : i+k ≤ i := Finset.le_max' _ _ mem
      omega
    · let r := i+k-n
      have eq : i+k=r+n := by dsimp [r]; omega
      rw [eq,periodic] at touch
      have small : r<j := by dsimp [r,len] at *; omega
      have mem : r∈T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),touch⟩
      have le : j≤r := Finset.min'_le _ _ mem
      omega

theorem changeOnPath {f : Nat → Bool} {a b : Nat} (ab : a≤b) (opposite : f a≠f b) :
    ∃ k, a≤k ∧ k<b ∧ f k≠f (k+1) := by
  by_contra! no
  apply opposite
  have const (k : Nat) (ak : a≤k) (kb : k≤b) : f a=f k := by
    induction k,ak using Nat.le_induction with
    | base => rfl
    | succ k ak ih => exact (ih (by omega)).trans (no k ak (by omega))
  exact const b ab le_rfl

#print axioms PlanarTotal.Closure.SparseGap.ofSparse

end PlanarTotal.Closure.SparseGap
