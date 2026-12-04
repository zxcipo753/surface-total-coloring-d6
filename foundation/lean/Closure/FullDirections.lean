module

public import Closure.SpokeGeometry
public import Closure.PentagonContacts

@[expose] public section

namespace PlanarTotal.Closure

open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {n : Nat} [NeZero n]

/-- Five coincidences on one target odd rim force its length to be at least
seven. The rims may meet everywhere and are required to be edge-disjoint. -/
theorem fullContactTargetLength (atLeast : 5≤n) (odd : Odd n) (f : Fin 5 ↪ V) (g : Fin n ↪ V)
    (edgeF : ∀ i, G.Adj (f i) (f (i+1))) (edgeG : ∀ j, G.Adj (g j) (g (j+1)))
    (onTarget : ∀ i, ∃ j, f i=g j) (disjoint : ∀ i j, s(f i,f (i+1))≠s(g j,g (j+1)))
    (noFive : G.CliqueFree 5) : 7≤n := by
  classical
  by_contra tooShort
  obtain ⟨k,parity⟩ := odd
  have eq : n=5 := by omega
  clear parity
  subst n
  obtain ⟨i,nowhere⟩ := PentagonContacts.privateSite f g edgeF edgeG disjoint noFive
  obtain ⟨j,here⟩ := onTarget i
  exact nowhere j here

/-- The two genuine geometric ways in which an ordinary pentagon direction
is full. End injectivity, target attribution and the absence of a simultaneous
gap are the upstream conclusions needed for a link. Coincidences use edge
disjointness of the two circles. -/
inductive FullDirection (f : Fin 5 ↪ V) (g : Fin n ↪ V) (x y : V) : Prop where
  | links (p : Fin 5 ↪ Fin n) (apart : ∀ i j, f i≠g j)
      (present : ∀ i, G.Adj (f i) (g (p i)))
      (noGap : ∀ i, ¬(p i+1=p (i+1) ∨ p (i+1)+1=p i)) : FullDirection f g x y
  | contacts (same : x=y) (onTarget : ∀ i, ∃ j, f i=g j)
      (disjoint : ∀ i j, s(f i,f (i+1))≠s(g j,g (j+1))) : FullDirection f g x y

/-- Supplies the recipient alternative in the single-option density theorem
directly from physical edges, point coincidences and the two forbidden subgraphs. -/
theorem fullDirectionTarget (atLeast : 5≤n) (odd : Odd n) (f : Fin 5 ↪ V) (g : Fin n ↪ V)
    (edgeF : ∀ i, G.Adj (f i) (f (i+1))) (edgeG : ∀ j, G.Adj (g j) (g (j+1)))
    (noFive : G.CliqueFree 5) (no33 : ¬Nonempty (K33Subdivision G)) {x y : V}
    (kind : FullDirection (G:=G) f g x y) : 8≤n ∨ (x=y ∧ 7≤n) := by
  cases kind with
  | links p apart present noGap =>
    have long := FiveLinks.fullLinkTargetLength atLeast odd f g p apart edgeF edgeG present no33 noGap
    exact Or.inl (by omega)
  | contacts same onTarget disjoint =>
    exact Or.inr ⟨same,fullContactTargetLength atLeast odd f g edgeF edgeG onTarget disjoint noFive⟩

#print axioms PlanarTotal.Closure.fullContactTargetLength
#print axioms PlanarTotal.Closure.fullDirectionTarget

end PlanarTotal.Closure
