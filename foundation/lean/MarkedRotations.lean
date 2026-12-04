module

public import RetagRotation
public import Closure.Assembly

@[expose] public section

namespace PlanarTotal.MarkedRotations

open PlanarTotal.MaximalKempe PlanarTotal.RimRotation PlanarTotal.RotateBlank
open PlanarTotal.RankedFrames PlanarTotal.BlankAssignments PlanarTotal.RetagRotation
open PlanarTotal.Closure PlanarTotal.Closure.Residual
variable {V I : Type*} {G : SimpleGraph V}

/-- A choice is geometric. It specifies where on each old rim the new
blank is placed and which of the two missing hues goes to each end. -/
structure Choice (F : Family V (Fin 6) I) where
  anchor : (i : I) → Fin (2*F.half i+1)
  reverse : I → Bool

namespace Choice

variable {F : Family V (Fin 6) I}

def firstEnd (P : Choice F) (i : I) := shift (F.site i) (P.anchor i) (finish _)
def secondEnd (P : Choice F) (i : I) := shift (F.site i) (P.anchor i) (start _)
def firstHue (P : Choice F) (i : I) := if P.reverse i then F.second i else F.first i
def secondHue (P : Choice F) (i : I) := if P.reverse i then F.first i else F.second i

def Marks (P : Choice F) (x : V) (a : Hue) : Prop :=
  ∃ i, (x=P.firstEnd i ∧ P.firstHue i=protect a) ∨ (x=P.secondEnd i ∧ P.secondHue i=protect a)

structure Compatible (P : Choice F) (G : SimpleGraph V) : Prop where
  one : ∀ {x a b}, P.Marks x a → P.Marks x b → a=b
  independent : ∀ {x y a}, G.Adj x y → P.Marks x a → ¬P.Marks y a

end Choice

/-- Exact equivalence between the marks read from cyclic positions and the
protected reservations on actual blank edges of the realized colouring. -/
theorem realizeChoices [Fintype V] [DecidableEq V] [Fintype I] (C : Partial G (Fin 6))
    (F : Family V (Fin 6) I) (frames : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
    (cover : ∀ x y, G.Adj x y → C.colour x y=none → ∃ i, sameEdge x y (F.site i (start _)) (F.site i (finish _)))
    (P : Choice F) :
    ∃ T : Scheme G, Valid T ∧ (∀ w, PlanarTotal.TriangleRefill.weight T.colouring w=PlanarTotal.TriangleRefill.weight C w) ∧
      ∀ x a, Closure.Assigned T.colouring T.tag x a ↔ P.Marks x a := by
  classical
  obtain ⟨T,ok,rank,fr,tags,_,_,all⟩ := completeRotation C F frames cover P.anchor P.reverse
  refine ⟨T,ok,rank,?_⟩
  intro x a
  constructor
  · rintro ⟨y,adj,blank,hue⟩
    obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := all _ _ adj blank
    · exact ⟨i,Or.inl ⟨rfl,(tags i).1.symm.trans hue⟩⟩
    · exact ⟨i,Or.inr ⟨rfl,(tags i).2.symm.trans hue⟩⟩
  · rintro ⟨i,⟨rfl,hue⟩|⟨rfl,hue⟩⟩
    · exact ⟨P.secondEnd i,by simpa only [Choice.firstEnd,Choice.secondEnd,endStep] using (fr i).along (finish _),
          (fr i).blank,(tags i).1.trans hue⟩
    · exact ⟨P.firstEnd i,by simpa only [Choice.firstEnd,Choice.secondEnd,endStep] using ((fr i).along (finish _)).symm,
          (T.colouring.symmetric _ _).trans (fr i).blank,(tags i).2.trans hue⟩

/-- The marks read solely on the old rims suffice to obtain the common
eight-colour palette. The ordinary colours of the other edges, the final
vertex colours and the listed residual edge colouring are all constructed. -/
theorem eightFromRimChoices [Fintype V] [DecidableEq V] [Fintype I] (colourable : G.Colorable 4)
    (C : Partial G (Fin 6)) (F : Family V (Fin 6) I)
    (frames : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
    (cover : ∀ x y, G.Adj x y → C.colour x y=none → ∃ i, sameEdge x y (F.site i (start _)) (F.site i (finish _)))
    (P : Choice F) (compatible : P.Compatible G) : Nonempty (TotalColouring G (Fin 8)) := by
  classical
  obtain ⟨T,valid,_,atSite⟩ := realizeChoices C F frames cover P
  apply totalOfAssignments colourable
  exact {
    partialColouring := T.colouring
    reserve := T.tag
    missing := fun {x y} adj blank => (valid x).1 y ((memBlank _).mpr ⟨adj,blank⟩)
    unique := fun {x y z} xy xz by' bz => (valid x).2 y ((memBlank _).mpr ⟨xy,by'⟩) z ((memBlank _).mpr ⟨xz,bz⟩)
    atMostOne := fun hx hy => compatible.one ((atSite _ _).mp hx) ((atSite _ _).mp hy)
    independent := fun adj hx hy => compatible.independent adj ((atSite _ _).mp hx) ((atSite _ _).mp hy)
  }

#print axioms PlanarTotal.MarkedRotations.realizeChoices
#print axioms PlanarTotal.MarkedRotations.eightFromRimChoices

end PlanarTotal.MarkedRotations
