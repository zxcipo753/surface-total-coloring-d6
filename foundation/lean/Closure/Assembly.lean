module

public import Closure.MarkedPartial

@[expose] public section

namespace PlanarTotal.Closure

open SimpleGraph Residual
open PlanarTotal.MaximalKempe (Partial Missing)

variable {V : Type*} {G : SimpleGraph V}

/-- A vertex carries a protected colour when an actual incident blank edge
reserves it there. The two ends of a blank may make different reservations. -/
def Assigned (C : Partial G (Fin 6)) (reserve : V → V → Fin 6) (x : V) (a : Hue) : Prop :=
  ∃ y, G.Adj x y ∧ C.colour x y=none ∧ reserve x y=protect a

/-- The combinatorial output required of the ranked-frame and selection proof. -/
structure CompatibleAssignments (G : SimpleGraph V) where
  partialColouring : Partial G (Fin 6)
  reserve : V → V → Fin 6
  missing : ∀ {x y}, G.Adj x y → partialColouring.colour x y=none → Missing partialColouring x (reserve x y)
  unique : ∀ {x y z}, G.Adj x y → G.Adj x z → partialColouring.colour x y=none →
    partialColouring.colour x z=none → reserve x y=reserve x z → y=z
  atMostOne : ∀ {x a b}, Assigned partialColouring reserve x a → Assigned partialColouring reserve x b → a=b
  independent : ∀ {x y a}, G.Adj x y → Assigned partialColouring reserve x a →
    ¬ Assigned partialColouring reserve y a

/-- Section 1 from compatible protected assignments to the common palette Fin 8.
Both the edge lists and the colours on them are obtained internally. -/
theorem totalOfAssignments [Fintype V] (colourable : G.Colorable 4) (M : CompatibleAssignments G) :
    Nonempty (TotalColouring G (Fin 8)) := by
  classical
  let has := Assigned M.partialColouring M.reserve
  let mark (v : V) : Option Hue := if h : ∃ a, has v a then some h.choose else none
  have iff (x : V) (a : Hue) : mark x=some a ↔ has x a := by
    by_cases h : ∃ b, has x b
    · simp [mark,h]
      exact ⟨fun eq => eq ▸ h.choose_spec, fun yes => M.atMostOne h.choose_spec yes⟩
    · have no : ¬has x a := fun yes => h ⟨a,yes⟩
      simp [mark,h,no]
  apply eightFromRotated M.partialColouring colourable.some M.reserve mark M.missing M.unique
  · intro x y a xy blank chosen; exact (iff x a).mpr ⟨y,xy,blank,chosen⟩
  · intro x a eq
    obtain ⟨y,xy,blank,chosen⟩ := (iff x a).mp eq
    exact chosen ▸ M.missing xy blank
  · intro x y xy a hx hy; exact M.independent xy ((iff x a).mp hx) ((iff y a).mp hy)

/-- A sufficient graph-level interface for the named first target. -/
theorem firstTargetOfAssignments.{u}
    (marking : ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
      (∀ v, (G.neighborSet v).ncard≤6) → G.Colorable 4 → G.CliqueFree 5 →
      (¬Nonempty (K33Subdivision G)) → Nonempty (CompatibleAssignments G)) : FirstTarget.{u} := by
  intro V _ G degree colours noFive no33
  exact totalOfAssignments colours (marking V G degree colours noFive no33).some

#print axioms PlanarTotal.Closure.totalOfAssignments
#print axioms PlanarTotal.Closure.firstTargetOfAssignments

end PlanarTotal.Closure
