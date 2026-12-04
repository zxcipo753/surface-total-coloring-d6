import Std

namespace ReleaseTransfers

abbrev Hue := Fin 4
abbrev Pair := Fin 6

def hueBit (h : Hue) : Nat := 1 <<< h.val

def pairMask (p : Pair) : Nat :=
  match p.val with
  | 0 => 3
  | 1 => 5
  | 2 => 6
  | 3 => 9
  | 4 => 10
  | _ => 12

def containsHue (s : Nat) (h : Hue) : Bool := (s &&& hueBit h) != 0

def missingRule (a b : Pair) (h k : Hue) : Bool :=
  h != k && (List.finRange 4).any fun x =>
    containsHue (pairMask a) x && x != h && x != k &&
    (List.finRange 4).any fun y =>
      containsHue (pairMask b) y && y != h && y != k && y != x

def bipartitionSide (a b : Pair) : Nat :=
  if (pairMask a &&& pairMask b) == 0 then pairMask a else pairMask a ||| pairMask b

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

/-- The fourth hue at the middle of a double release is on the opposite side. -/
theorem missingRuleIff : ∀ (a b : Pair) (h k : Hue), a ≠ b →
    missingRule a b h k =
      (containsHue (bipartitionSide a b) h != containsHue (bipartitionSide a b) k) := by
  decide

def closesPath (f₁ f₂ h k : Hue) (negative flip : Bool) : Bool :=
  (List.finRange 4).any fun a =>
    a != f₁ && a != h && (List.finRange 4).any fun b =>
      b != f₂ && b != k &&
      (if negative then
         (hueBit a ||| hueBit h ||| hueBit b ||| hueBit k) != 15
       else a != b) &&
      let left := 15 ^^^ (hueBit f₁ ||| hueBit a)
      let right := 15 ^^^ (hueBit f₂ ||| hueBit b)
      left != (if flip then 15 ^^^ right else right)

/-- Breaking a signed cycle with three available hues at each end. -/
theorem signedCycleMove : ∀ (f₁ f₂ h k : Hue) (negative flip : Bool),
    (negative = true ∨ h = k) → closesPath f₁ f₂ h k negative flip = true := by
  decide

#print axioms missingRuleIff
#print axioms signedCycleMove

end ReleaseTransfers
