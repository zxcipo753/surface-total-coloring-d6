module

public import DoubleContactReduction

@[expose] public section

namespace PlanarTotal.CriticalFamily

open PlanarTotal.MaximalKempe PlanarTotal.RimRotation PlanarTotal.RotateBlank
open PlanarTotal.GenuineLinks PlanarTotal.RankedFrames PlanarTotal.BlankAssignments
open PlanarTotal.MarkedRotations PlanarTotal.MinimalFamily PlanarTotal.SubfamilyMarks
open PlanarTotal.TriangleInsertion PlanarTotal.DoubleContacts PlanarTotal.DoubleContactReduction
open PlanarTotal.ProtectedTriangles PlanarTotal.Closure PlanarTotal.Closure.RimContacts
open PlanarTotal.Closure.Residual
variable {V I : Type*} {G : SimpleGraph V} {F : Family V (Fin 6) I}

private theorem allProtected {A : Finset I} (bad : MinimalFailure F G A) {i : I} (member : i∈A) : Protected F i := by
  classical
  by_contra inactive
  obtain ⟨P,ok⟩ := bad.2 (A.erase i) (Finset.erase_ssubset member)
  have old {j x a} (jA : j∈A) (mark : At P j x a) : j∈A.erase i := by
    refine Finset.mem_erase.mpr ⟨?_,jA⟩
    intro eq; subst j
    exact inactive ⟨protect a,a.isLt,(locate mark).2⟩
  apply bad.1
  exact ⟨P,fun {j l x a b} (jA : j∈A) (lA : l∈A) (m : At P j x a) (n : At P l x b) =>
    ok.one (old jA m) (old lA n) m n,
    fun {j l x y a} (jA : j∈A) (lA : l∈A) (m : At P j x a) (n : At P l y a) =>
      ok.independent (old jA m) (old lA n) m n⟩

/-- Conditions that would hold together on one actual original graph if
there were no eight-total-colouring. The converse is not required. -/
structure Configuration (G : SimpleGraph V) [Fintype V] where
  scheme : Scheme G
  family : Family V (Fin 6) (Index scheme.colouring)
  active : Finset (Index scheme.colouring)
  valid : Valid scheme
  maximal : Maximum scheme.colouring
  ranked : ∀ B, Valid B → ¬Better (ranks G) B scheme
  frames : ∀ i, Frame scheme.colouring (family.site i) (family.first i) (family.second i)
  covers : ∀ x y, G.Adj x y → scheme.colouring.colour x y=none →
    ∃ i, sameEdge x y (family.site i (start _)) (family.site i (finish _))
  minimal : MinimalFailure family G active
  protectedRims : ∀ i∈active, Protected family i
  long : ∀ i∈active, 5≤2*family.half i+1
  disjointDoubles : ∀ i∈active, ∀ j∈active, i≠j → Double family i → Double family j →
    ∀ n m, family.site i n≠family.site j m
  freeSites : ∀ i∈active, (∀ j∈active, j≠i → ∀ n m, family.site i n≠family.site j m) →
    ∀ a b : Hue, a≠b → Carries family i (protect a) → Carries family i (protect b) →
    ∀ h : Fin 6, h.val<4 → ¬Carries family i h →
      ∃ s t, s≠t ∧ Free scheme.colouring family active i h s ∧ Free scheme.colouring family active i h t

/-- Reduction of the first target to a minimal subfamily of length at least
five with pairwise disjoint doubles and two free sites in each required
direction. No colouring on a deleted graph or choices of auxiliary marks
are input assumptions. -/
theorem ofNoEight [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (bound : ∀ v, G.degree v≤6) (four : G.Colorable 4) (noUtility : ¬Nonempty (K33Subdivision G))
    (no : ¬Nonempty (TotalColouring G (Fin 8))) : Nonempty (Configuration G) := by
  classical
  obtain ⟨S,F,valid,mc,rank,fr,cover,triangles⟩ := rankedFamily bound (four.cliqueFree (by decide)) noUtility
  have bad : ¬∃ P : Choice F, P.Compatible G := fun ⟨P,ok⟩ => no (eightFromRimChoices four S.colouring F fr cover P ok)
  obtain ⟨A,failed⟩ := chooseMinimal bad
  have protected' {i} (hi : i∈A) : Protected F i := allProtected failed hi
  have long {i} (hi : i∈A) : 5≤2*F.half i+1 := by
    have pos := TriangleIsolation.positive (fr i)
    by_contra! short
    have tri : F.half i=1 := by omega
    obtain ⟨h,low,hue⟩ := protected' hi
    rcases triangles i tri with ⟨p,q⟩|⟨p,q⟩ <;> rcases hue with eq|eq
    all_goals first | rw [eq,p] at low; contradiction | rw [eq,q] at low; contradiction
  exact ⟨{
    scheme:=S, family:=F, active:=A, valid:=valid, maximal:=mc, ranked:=rank, frames:=fr, covers:=cover, minimal:=failed,
    protectedRims:=fun _ present => protected' present, long:=fun _ present => long present,
    disjointDoubles:=fun _ ii _ jj distinct di dj =>
      DoubleContactReduction.disjointDoubles bound S mc rank F fr A failed (fun _ active _ => long active) ii jj distinct di dj,
    freeSites:=fun _ ii separate a b ab ai bi h small outside =>
      twoFreeSites bound S mc rank F fr A failed _ ii separate (long ii) a b ab ai bi h small outside }⟩

/-- Providing the remaining compatible choices on every such configuration
would settle the exact shared target. -/
theorem firstTargetOfExclusion.{u} (exclude : ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    (∀ v, (G.neighborSet v).ncard≤6) → G.Colorable 4 → ¬Nonempty (K33Subdivision G) →
    ¬Nonempty (Configuration G)) : FirstTarget.{u} := by
  intro V _ G degree four _ noUtility
  classical
  by_contra no
  have bound (v : V) : G.degree v≤6 := by simpa using degree v
  exact exclude V G degree four noUtility (ofNoEight bound four noUtility no)

#print axioms PlanarTotal.CriticalFamily.ofNoEight
#print axioms PlanarTotal.CriticalFamily.firstTargetOfExclusion

end PlanarTotal.CriticalFamily
