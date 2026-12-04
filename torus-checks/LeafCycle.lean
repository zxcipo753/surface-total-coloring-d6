import Std
import ReleaseTransfers

namespace LeafCycle

open ReleaseTransfers

-- Normalize the two point labels to 0 and 1; never offer both at one site.
def straight (a b : Pair) (flip : Bool) : Bool :=
  let x := pairMask a
  let y := pairMask b
  x != 3 && y != 3 && (x &&& y) != 0 &&
    (List.finRange 4).all fun h =>
      !(containsHue (x &&& y) h) ||
        (((hueBit h == ((x &&& (x - 1)) ^^^ x)) != flip) ==
         (hueBit h == ((y &&& (y - 1)) ^^^ y)))

-- At an ordinary site a changing bijection removes only its own point hue.
def ordinary (a b : Pair) (flip : Bool) : Bool :=
  straight a b flip && (pairMask a &&& (15 ^^^ pairMask b) &&& 12) == 0

def reachable (start current : Pair) (flip : Bool) : Bool :=
  let word := match start.val with
    | 0 => 0 | 1 => 2068 | 2 => 2068 | 3 => 1344 | 4 => 1344 | _ => 1024
  word.testBit (2 * current.val + (if flip then 1 else 0))

set_option maxRecDepth 50000
set_option maxHeartbeats 1000000

private theorem first : ∀ a : Pair, pairMask a ≠ 3 → reachable a a false = true := by
  decide

private theorem step : ∀ (s a b : Pair) (p q : Bool),
    reachable s a p = true → ordinary a b q = true →
    reachable s b (p != q) = true := by decide

private theorem close : ∀ (s a : Pair) (p q : Bool),
    reachable s a p = true → straight a s q = true → (p != q) = false := by decide

/-- A path of any finite length of bijective ordinary straight transfers. -/
inductive Walk (s : Pair) : Pair → Bool → Prop where
  | start (h : pairMask s ≠ 3) : Walk s s false
  | extend {a : Pair} {p : Bool} (path : Walk s a p) (b : Pair) (q : Bool)
      (h : ordinary a b q = true) : Walk s b (p != q)

private theorem pathReach {s a : Pair} {p : Bool} (path : Walk s a p) :
    reachable s a p = true := by
  induction path with
  | start h => exact first _ h
  | extend path b q h ih => exact step _ _ _ _ _ ih h

/-- A leaf cycle containing one exceptional straight bijection induces the identity. -/
theorem leafCycleIdentity {s a : Pair} {p q : Bool} (path : Walk s a p)
    (connector : straight a s q = true) : (p != q) = false :=
  close s a p q (pathReach path) connector

#print axioms leafCycleIdentity

end LeafCycle
