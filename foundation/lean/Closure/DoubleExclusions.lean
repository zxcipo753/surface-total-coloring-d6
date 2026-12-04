module

public import Closure.OptionDirections

@[expose] public section

namespace PlanarTotal.Closure.OptionDirections

open Finset PartDensity
variable {W I D : Type*} [Fintype W] [DecidableEq W] [DecidableEq I]

/-- Each exclusion is an unordered pair of options on different circles.
It is issued by one double circle, at two sites of that double. -/
structure Exclusions (owner : W → I) (D : Type*) where
  atDouble : W → Option D
  pairs : D → Finset (Sym2 W)
  count : ∀ d, (pairs d).card≤2
  different : ∀ d v w, s(v,w)∈pairs d → owner v≠owner w
  attribution : ∀ d v w, s(v,w)∈pairs d → atDouble v=some d

variable {owner : W → I} (E : Exclusions owner D)

def Exclusions.neighbours (v : W) : Finset W := match E.atDouble v with
  | none => ∅
  | some d => univ.filter (fun w => s(v,w)∈E.pairs d)

omit [DecidableEq I] in
theorem Exclusions.neighbour_iff (v w : W) :
    w∈E.neighbours v ↔ ∃ d, s(v,w)∈E.pairs d := by
  constructor
  · intro h
    cases hd : E.atDouble v with
    | none => simp [neighbours,hd] at h
    | some d => exact ⟨d,by simpa [neighbours,hd] using h⟩
  · rintro ⟨d,hd⟩; simpa [neighbours,E.attribution _ _ _ hd] using hd

omit [DecidableEq I] in
theorem Exclusions.atMostTwo (v : W) : (E.neighbours v).card≤2 := by
  cases ha : E.atDouble v with
  | none => simp [neighbours,ha]
  | some d =>
    apply le_trans _ (E.count d)
    apply Finset.card_le_card_of_injOn (fun w => s(v,w))
    · intro w hw; simpa [neighbours,ha] using hw
    · intro u _ w _ eq; exact Sym2.congr_right.mp eq

/-- An entire part meeting only one double is charged at most twice. Reversing
a pair cannot create a second charge in that part because its owners differ. -/
theorem Exclusions.twoInPart (i : I) (d : D)
    (one : ∀ v, owner v=i → ∀ d', E.atDouble v=some d' → d'=d) :
    ∑ v∈fibre univ owner i, (E.neighbours v).card≤2 := by
  classical
  let A := fibre univ owner i
  let terms := A.sigma E.neighbours
  have info (v w : W) (mem : (⟨v,w⟩ : (a : W) × W) ∈ terms) :
      owner v=i ∧ s(v,w)∈E.pairs d := by
    obtain ⟨inA,nei⟩ := Finset.mem_sigma.mp mem
    have who := (Finset.mem_filter.mp inA).2
    obtain ⟨d',pair⟩ := (E.neighbour_iff _ _).mp nei
    exact ⟨who,(one v who d' (E.attribution _ _ _ pair)) ▸ pair⟩
  have bound : terms.card ≤ (E.pairs d).card := by
    apply Finset.card_le_card_of_injOn (fun a : (x : W) × W => s(a.1,a.2))
    · rintro ⟨v,w⟩ mem; exact (info _ _ mem).2
    · rintro ⟨v,w⟩ hw ⟨v',w'⟩ hw' eq
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · obtain ⟨who,pair⟩ := info _ _ hw
        exact False.elim (E.different _ _ _ pair (who.trans (info _ _ hw').1.symm))
  simpa only [terms,A,Finset.card_sigma] using bound.trans (E.count d)

#print axioms PlanarTotal.Closure.OptionDirections.Exclusions.twoInPart

end PlanarTotal.Closure.OptionDirections
