module

public import Closure.SingleFamily
public import Closure.PhysicalNetwork

@[expose] public section

namespace PlanarTotal.Closure.SingleFamily

open SimpleGraph MaximalKempe RimRotation RotateBlank GenuineLinks OptionDirections
open SelectionNetwork PortSelection

variable {X O V : Type*} {G : SimpleGraph X} (F : Family X (Fin 6) O) {selected : O → Prop}
variable (long : ∀ i : Singles F selected, 5≤2*F.half i.val+1)

def Touch (w : Sites F (selected:=selected)) (d : Doubles F selected) : Prop :=
  ∃ u, F.site d.val u=physicalSite F long w

theorem touchUnique {w : Sites F (selected:=selected)} {d e : Doubles F selected}
    (a : Touch F long w d) (b : Touch F long w e) : d=e := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  exact Subtype.ext (RimContacts.doubleAtSite F (distinctTypes F w.1 d) (distinctTypes F w.1 e)
    (protectedHue F w.1).isLt (carriesProtected F w.1) d.property.2 e.property.2 _ u v hu hv)

noncomputable def doubleAt (w : Sites F (selected:=selected)) : Option (Doubles F selected) := by
  classical exact if hit : ∃ d, Touch F long w d then some hit.choose else none

theorem doubleAt_iff (w : Sites F (selected:=selected)) (d : Doubles F selected) :
    doubleAt F long w=some d ↔ Touch F long w d := by
  classical
  by_cases hit : ∃ e, Touch F long w e
  · simp [doubleAt,hit]
    exact ⟨fun eq => eq ▸ hit.choose_spec,fun hd => touchUnique F long hit.choose_spec hd⟩
  · have no : ¬Touch F long w d := fun p => hit ⟨_,p⟩
    simp [doubleAt,hit,no]

/-- Actual pairs issued by doubles give the conflict-graph exclusion data.
Attribution to exactly one double is proved from the physical point. -/
noncomputable def exclusions (pairs : Doubles F selected → Finset (Sym2 (Sites F (selected:=selected))))
    (size : ∀ d, (pairs d).card≤2)
    (different : ∀ d u v, s(u,v)∈pairs d → u.1≠v.1)
    (atSite : ∀ d u v, s(u,v)∈pairs d → Touch F long u d) :
    Exclusions (Sigma.fst : Sites F (selected:=selected) → _) (Doubles F selected) where
  atDouble := doubleAt F long
  pairs := pairs
  count := size
  different := different
  attribution d u v mem := (doubleAt_iff F long u d).mpr (atSite d u v mem)

def pair (d : Doubles F selected) : Fin 2 ↪ Fin 4 where
  toFun b := if b=0 then ⟨(F.first d).val,d.property.2.1⟩ else ⟨(F.second d).val,d.property.2.2⟩
  inj' := by
    intro a b eq
    fin_cases a <;> fin_cases b <;> first | rfl |
      exact False.elim ((F.distinct d.val) (Fin.ext (congrArg (fun a : Fin 4 => a.val) eq))) |
      exact False.elim ((F.distinct d.val).symm (Fin.ext (congrArg (fun a : Fin 4 => a.val) eq)))

theorem carriesPair (d : Doubles F selected) (b : Fin 2) : Carries F d.val (Residual.protect (pair F d b)) := by
  fin_cases b
  · exact Or.inl (Fin.ext rfl)
  · exact Or.inr (Fin.ext rfl)

variable [Fintype X] [DecidableEq X] [Fintype O] (C : Partial G (Fin 6)) (mc : Maximum C)
variable (frames : ∀ i, Frame C (F.site i) (F.first i) (F.second i))

/-- The double windows for the static graph, using only the physical meaning
of a wire incident to a single terminal. No condition on longer traces is used. -/
noncomputable def toDoubleWindows {E : Pin V → Pin V → Prop}
    (P : Ports (rims F long C frames) E) (hue : ∀ i, P.hue i=protectedHue F i)
    (ex : Exclusions (Sigma.fst : Sites F (selected:=selected) → _) (Doubles F selected))
    (actual : ∀ w, ex.atDouble w=doubleAt F long w)
    (genuine : ∀ w h q, E (tip (P.variableAt (w,h))) q →
      ∃ (j : O) (v : Fin (2*F.half j+1)), w.1.val≠j ∧ Carries F j (Residual.protect (P.hue w.1)) ∧
        C.colour (physicalSite F long w) (F.site j v)=some (Residual.protect ((P.label w.1 h).val))) :
    DoubleWindows P ex := by
  have touch {w d} (hit : ex.atDouble w=some d) : Touch F long w d :=
    (doubleAt_iff F long w d).mp ((actual w).symm.trans hit)
  refine ⟨pair F,?_,?_,?_⟩
  · intro w d used b eq
    obtain ⟨t,atD⟩ := touch used
    have bad := F.colourDisjoint (distinctTypes F w.1 d) atD.symm (carriesProtected F w.1)
    apply bad
    rw [←hue,←eq]
    exact carriesPair F d b
  · intro i n d used k near h b label
    obtain ⟨t,atD⟩ := touch used
    have point : F.site d.val t=F.site i.val (index F long i n) := atD
    have near' : index F long i k=index F long i n-1 ∨ index F long i k=index F long i n ∨
        index F long i k=index F long i n+1 := by
      rcases near with before|same|after
      · left; rw [before,indexPrev]
      · right; left; rw [same]
      · right; right; rw [after,indexNext]
    constructor
    · intro w diff meet eq
      have diff' : i.val≠w.1.val := fun e => diff (Subtype.ext e)
      have atW : F.site w.1.val (index F long w.1 w.2)=F.site i.val (index F long i k) := meet.symm
      have shared : Carries F w.1.val (Residual.protect (pair F d b)) := by
        have common : pair F d b=protectedHue F w.1 := label.symm.trans (eq.trans (hue w.1))
        rw [common]; exact carriesProtected F w.1
      exact distinctTypes F w.1 d ((RimContacts.nearbyCircle C mc F frames (distinctTypes F i d) diff'
        (carriesPair F d b) shared _ _ _ _ point atW near').symm)
    · intro q edge
      obtain ⟨j,v,diff,share,wire⟩ := genuine _ h q edge
      have src : Carries F i.val (Residual.protect (P.hue i)) := by rw [hue]; exact carriesProtected F i
      have stop := RimContacts.windowNoLink C mc F frames diff src share (carriesPair F d b) t _ _ v point near'
      change C.colour (F.site i.val (index F long i k)) (F.site j v)=some (Residual.protect (P.label i h).val) at wire
      rw [label] at wire
      exact stop wire
  · intro i five u v d e iu iv ud ve
    obtain ⟨p,x⟩ := u
    obtain ⟨q,y⟩ := v
    change p=i at iu; change q=i at iv
    subst p; subst q
    obtain ⟨a,first⟩ := touch ud
    obtain ⟨b,second⟩ := touch ve
    exact Subtype.ext (RimContacts.oneDouble C mc F frames ((lengthEq F long i).symm.trans five)
      (distinctTypes F i d) (distinctTypes F i e) (protectedHue F i).isLt (carriesProtected F i)
      d.property.2 e.property.2 _ _ a b first second)

#print axioms PlanarTotal.Closure.SingleFamily.touchUnique
#print axioms PlanarTotal.Closure.SingleFamily.exclusions
#print axioms PlanarTotal.Closure.SingleFamily.toDoubleWindows

end PlanarTotal.Closure.SingleFamily
