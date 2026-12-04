module

public import SubfamilyMarks
public import DoubleReinsertion

@[expose] public section

namespace PlanarTotal.MinimalFamily

open PlanarTotal.MaximalKempe PlanarTotal.RimRotation PlanarTotal.RotateBlank
open PlanarTotal.GenuineLinks PlanarTotal.LinkConcentration PlanarTotal.RankedFrames
open PlanarTotal.MarkedRotations PlanarTotal.TriangleInsertion PlanarTotal.Closure.Residual
open PlanarTotal.DoubleReinsertion PlanarTotal.SubfamilyMarks
variable {V I : Type*} {G : SimpleGraph V} {F : Family V (Fin 6) I}

def Feasible (F : Family V (Fin 6) I) (G : SimpleGraph V) (A : Finset I) :=
  ∃ P : Choice F, CompatibleOn P G (fun i => i∈A)

def MinimalFailure (F : Family V (Fin 6) I) (G : SimpleGraph V) (A : Finset I) :=
  ¬Feasible F G A ∧ ∀ B, B ⊂ A → Feasible F G B

/-- Failure on the covering family would give a minimal failed subfamily
of the actual rims, by cardinality. -/
theorem chooseMinimal [Fintype I] (no : ¬∃ P : Choice F, P.Compatible G) :
    ∃ A, MinimalFailure F G A := by
  classical
  let bad := Finset.univ.filter fun A : Finset I => ¬Feasible F G A
  have allBad : ¬Feasible F G Finset.univ := by
    rintro ⟨P,good⟩
    exact no ⟨P,(allCompatible P).mp (by simpa only [Finset.mem_univ] using good)⟩
  obtain ⟨A,hA,least⟩ := bad.exists_min_image Finset.card ⟨Finset.univ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,allBad⟩⟩
  refine ⟨A,(Finset.mem_filter.mp hA).2,fun B smaller => ?_⟩
  by_contra fail
  exact (not_lt_of_ge (least B (Finset.mem_filter.mpr ⟨Finset.mem_univ _,fail⟩))) (Finset.card_lt_card smaller)

def Free (C : Partial G (Fin 6)) (F : Family V (Fin 6) I) (A : Finset I) (i : I) (h : Fin 6)
    (s : Fin (2*F.half i+1)) := ∀ j∈A, ¬LinksTo C F i h s j

private theorem denseOutside {X : Type*} [Nonempty X] (occupied : X → Prop)
    (no : ¬∃ s t, s≠t ∧ ¬occupied s ∧ ¬occupied t) :
    ∃ g, ∀ s, s≠g → occupied s := by
  classical
  by_cases empty : ∃ s, ¬occupied s
  · obtain ⟨g,missing⟩ := empty
    exact ⟨g,fun s ne => by by_contra elsewhere; exact no ⟨s,g,ne,elsewhere,missing⟩⟩
  · exact ⟨Classical.arbitrary X,fun s _ => not_not.mp (fun noS => empty ⟨s,noS⟩)⟩

/-- An isolated long double can always be reinserted when one
complementary link hue occurs at all but possibly one site. All earlier
marks are retained, with both compatibility conditions on the new family. -/
theorem reinsert [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype I]
    (bound : ∀ x, G.degree x≤6) (S : Scheme G) (mc : Maximum S.colouring) (rank : ∀ T, Valid T → ¬Better (ranks G) T S)
    (F : Family V (Fin 6) I) (fr : ∀ i, Frame S.colouring (F.site i) (F.first i) (F.second i))
    (P : Choice F) (active : I → Prop) (ok : CompatibleOn P G active) (i : I) (out : ¬active i)
    (separate : ∀ j, active j → ∀ n m, F.site i n≠F.site j m) (long : 5≤2*F.half i+1)
    (a b : Hue) (ab : a≠b) (ai : Carries F i (protect a)) (bi : Carries F i (protect b))
    (h : Fin 6) (smallH : h.val<4) (outside : ¬Carries F i h) (g : Fin (2*F.half i+1))
    (dense : ∀ s, s≠g → ∃ j, LinksTo S.colouring F i h s j) :
    ∃ Q : Choice F, CompatibleOn Q G (fun j => j=i ∨ active j) ∧
      ∀ j, j≠i → ∀ x c, At Q j x c ↔ At P j x c := by
  obtain ⟨s,t,near,safeS,safeT⟩ := positions bound S mc rank F fr P active ok.one i out long a b ab ai bi h smallH outside g dense
  have adjacent : G.Adj (F.site i s) (F.site i t) := near.elim
    (fun e => e.symm ▸ (fr i).along s) (fun e => e.symm ▸ ((fr i).along t).symm)
  have unmarked (n) (j : I) (aj : active j) (c : Hue) : ¬At P j (F.site i n) c := by
    intro mark
    obtain ⟨⟨m,e⟩,_⟩ := locate mark
    exact separate j aj n m e.symm
  exact extendDouble P active ok i out s t near adjacent.ne a b ab ai bi (unmarked s) (unmarked t) safeS safeT

/-- In a minimal unmarkable subfamily, every isolated double has two
different sites free of links in EACH complementary hue. The words
'free' and 'isolated' are tested on the very same subfamily. -/
theorem twoFreeSites [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype I]
    (bound : ∀ x, G.degree x≤6) (S : Scheme G) (mc : Maximum S.colouring) (rank : ∀ T, Valid T → ¬Better (ranks G) T S)
    (F : Family V (Fin 6) I) (fr : ∀ i, Frame S.colouring (F.site i) (F.first i) (F.second i))
    (A : Finset I) (failed : MinimalFailure F G A) (i : I) (incl : i∈A)
    (separate : ∀ j∈A, j≠i → ∀ n m, F.site i n≠F.site j m) (long : 5≤2*F.half i+1)
    (a b : Hue) (ab : a≠b) (ai : Carries F i (protect a)) (bi : Carries F i (protect b))
    (h : Fin 6) (smallH : h.val<4) (outside : ¬Carries F i h) :
    ∃ s t, s≠t ∧ Free S.colouring F A i h s ∧ Free S.colouring F A i h t := by
  classical
  let occupied (s : Fin (2*F.half i+1)) := ∃ j∈A, LinksTo S.colouring F i h s j
  have free s : Free S.colouring F A i h s ↔ ¬occupied s := by
    constructor
    · intro safe ⟨j,aj,link⟩; exact safe j aj link
    · intro notOcc j aj link; exact notOcc ⟨j,aj,link⟩
  by_contra no
  obtain ⟨g,dense⟩ := denseOutside occupied (fun ⟨s,t,ne,x,y⟩ => no ⟨s,t,ne,(free s).mpr x,(free t).mpr y⟩)
  obtain ⟨P,ok⟩ := failed.2 (A.erase i) (Finset.erase_ssubset incl)
  let active (j : I) := j∈A.erase i
  have absent : ¬active i := by simp [active]
  obtain ⟨Q,good,_⟩ := reinsert bound S mc rank F fr P active ok i absent
    (fun j aj => separate j (Finset.mem_erase.mp aj).2 (Finset.mem_erase.mp aj).1) long a b ab ai bi h smallH outside g
    (fun s ne => (dense s ne).elim (fun j ⟨_,link⟩ => ⟨j,link⟩))
  have same : (fun j => j=i ∨ active j)=(fun j => j∈A) := by
    funext j; apply propext
    by_cases ji : j=i <;> simp [ji,active,incl]
  exact failed.1 ⟨Q,same ▸ good⟩

#print axioms PlanarTotal.MinimalFamily.chooseMinimal
#print axioms PlanarTotal.MinimalFamily.reinsert
#print axioms PlanarTotal.MinimalFamily.twoFreeSites

end PlanarTotal.MinimalFamily
