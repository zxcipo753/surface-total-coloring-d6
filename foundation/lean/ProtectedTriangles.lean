module

public import BalancedEscape
public import PreparedRims

@[expose] public section

namespace PlanarTotal.ProtectedTriangles

open PlanarTotal.MaximalKempe PlanarTotal.TriangleRefill PlanarTotal.RimRotation
open PlanarTotal.RotateBlank PlanarTotal.RankedFrames PlanarTotal.BlankAssignments
open PlanarTotal.KempeTransport PlanarTotal.PreparedRims PlanarTotal.BalancedEscape
open PlanarTotal.GenuineLinks PlanarTotal.Closure
variable {V I : Type*} [Fintype V] {G : SimpleGraph V}

private theorem sameRanks {S T : Scheme G} (weights : ∀ w, weight T.colouring w=weight S.colouring w) :
    ∀ f∈ranks G, f T=f S := by
  intro f m
  rcases List.mem_cons.mp m with rfl|other
  · change (used T.colouring).card=(used S.colouring).card
    rw [weightOne,weightOne,weights]
  · obtain ⟨c,_,rfl⟩ := List.mem_map.mp other
    exact weights _

private theorem betterTransfer {A : Type*} (fs : List (A → ℕ)) (x y z : A)
    (same : ∀ f∈fs, f y=f z) (better : Better fs x y) : Better fs x z := by
  induction fs with
  | nil => exact better
  | cons f fs ih =>
    rcases better with gain|⟨eq,rest⟩
    · exact .inl ((same f (.head ..)) ▸ gain)
    · exact .inr ⟨eq.trans (same f (.head ..)),ih (fun g m => same g (.tail _ m)) rest⟩

/-- In a triangle-minimal ranked scheme, a triangular rim has neither hue
earlier than any exterior hue. The comparison is between two actual fully
tagged colourings on the original graph. -/
theorem noEarlier [DecidableEq V] [Fintype I] (S : Scheme G) (mc : Maximum S.colouring)
    (rank : ∀ B, Valid B → ¬Better (ranks G) B S)
    (minimum : ∀ B : Scheme G, Valid B → (∀ w, weight B.colouring w=weight S.colouring w) → triangles S≤triangles B)
    (F : Family V (Fin 6) I) (frames : ∀ i, Frame S.colouring (F.site i) (F.first i) (F.second i))
    (cover : ∀ x y, G.Adj x y → S.colouring.colour x y=none → ∃ i, sameEdge x y (F.site i (start _)) (F.site i (finish _)))
    (count : triangles S=(Finset.univ.filter fun i => F.half i=1).card)
    (noFive : G.CliqueFree 5) (noUtility : ¬Nonempty (K33Subdivision G))
    (t : I) (tri : F.half t=1) (p h : Fin 6) (own : Carries F t p)
    (outside : ¬Carries F t h) : ¬p<h := by
  classical
  intro early
  obtain ⟨T,x,y,z,valid,weightT,num,edge,blank,separated,oldTag,quiet,xz,yz,ready⟩ :=
    prepare S.colouring F frames cover noFive noUtility t tri p h own (fun e => outside (.inl e)) (fun e => outside (.inr e))
  have rankT (B : Scheme G) (ok : Valid B) (gain : Better (ranks G) B T) : False :=
    rank B ok (betterTransfer (ranks G) B T S (sameRanks weightT) gain)
  have mcT : Maximum T.colouring := by
    intro D
    rw [weightOne T.colouring,weightT,←weightOne S.colouring]
    exact mc D
  have free : Missing T.colouring x p := oldTag ▸ (valid x).1 y ((memBlank _).mpr ⟨edge,blank⟩)
  let side := (bicolour T.colouring p h).Reachable x
  obtain ⟨closed,weights⟩ := balance T valid rankT early free
  obtain ⟨ok,less⟩ := strictDescent T valid mcT p h (ne_of_lt early) side closed edge blank
    (show side x from .rfl) separated oldTag quiet.1 quiet.2 xz yz ready
  have least := minimum _ ok (fun w => (weights w).trans (weightT w))
  rw [num,←count] at less
  exact (not_lt_of_ge least) less

private theorem lowestTwo : ∀ a b : Fin 6, a≠b →
    (∀ p h : Fin 6, (p=a ∨ p=b) → ¬(h=a ∨ h=b) → ¬p<h) →
    (a=4 ∧ b=5) ∨ (a=5 ∧ b=4) := by decide +kernel

/-- Every finite simple graph of maximum degree at most six with these
two planar obstructions excluded admits a complete ranked family in which
all triangular defects have the two unprotected hues. Colour numbering
in this statement starts at zero. -/
theorem rankedFamily [DecidableEq V] [DecidableRel G.Adj] (bound : ∀ x, G.degree x≤6)
    (noFive : G.CliqueFree 5) (noUtility : ¬Nonempty (K33Subdivision G)) :
    ∃ (S : Scheme G) (F : Family V (Fin 6) (Index S.colouring)),
      Valid S ∧ Maximum S.colouring ∧ (∀ B, Valid B → ¬Better (ranks G) B S) ∧
      (∀ i, Frame S.colouring (F.site i) (F.first i) (F.second i)) ∧
      (∀ x y, G.Adj x y → S.colouring.colour x y=none →
        ∃ i, sameEdge x y (F.site i (start _)) (F.site i (finish _))) ∧
      ∀ i, F.half i=1 → ((F.first i=4 ∧ F.second i=5) ∨ (F.first i=5 ∧ F.second i=4)) := by
  classical
  obtain ⟨S,valid,mc,rank,minimum⟩ := extremum (G:=G) bound
  obtain ⟨F,frames,_,count,cover⟩ := exactFrames S valid mc
  refine ⟨S,F,valid,mc,rank,frames,cover,fun i tri => lowestTwo _ _ (F.distinct i) ?_⟩
  exact fun p h own outside => noEarlier S mc rank minimum F frames cover count noFive noUtility i tri p h own outside

#print axioms PlanarTotal.ProtectedTriangles.noEarlier
#print axioms PlanarTotal.ProtectedTriangles.rankedFamily

end PlanarTotal.ProtectedTriangles
