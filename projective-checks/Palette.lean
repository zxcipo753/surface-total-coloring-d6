import Std

namespace ProjectivePalette

abbrev Hue := Fin 4
abbrev Pair := Fin 6

/-- The six pairs ab, ac, ad, bc, bd, cd, in that order. -/
def mask (p : Pair) : Nat := [3, 5, 9, 6, 10, 12][p.val]!
def member (p : Pair) (h : Hue) : Bool := (mask p).testBit h.val
def opposite (p : Pair) : Pair := ⟨5 - p.val, by omega⟩

/-- An old edge in A takes c. Its input h forbids c, and the other
    end of the path forbids the simultaneous pair {h,c} = D. -/
def legal (a d : Pair) (h c : Hue) : Bool :=
  member a c && (h != c) && !(member d h && member d c)

def offers (a d : Pair) (h out : Hue) : Bool :=
  member a out && (List.finRange 4).any (fun c => legal a d h c && (c != out))

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem complement :
    ∀ (p : Pair) (h : Hue), member (opposite p) h = !(member p h) := by decide

theorem chooseEndpoint :
    ∀ (a d : Pair) (h : Hue), a ≠ d →
      ∃ c : Hue, legal a d h c = true := by decide

theorem distinctOldEdges :
    ∀ (a d : Pair) (h : Hue), a ≠ d →
      ∃ x y : Hue, member a x = true ∧ member d y = true ∧
        x ≠ h ∧ y ≠ h ∧ x ≠ y := by decide

theorem reciprocalOffers :
    ∀ (a b d f : Pair), a ≠ b → d ≠ f →
      ∃ h k : Hue, offers a b h k = true ∧ offers d f k h = true := by decide

#print axioms complement
#print axioms chooseEndpoint
#print axioms distinctOldEdges
#print axioms reciprocalOffers

end ProjectivePalette
