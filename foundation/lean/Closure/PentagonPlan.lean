module

public import Closure.DoublePlan

@[expose] public section

namespace PlanarTotal.Closure.PentagonPlan

open SimpleGraph MaximalKempe RimRotation RotateBlank SingleFamily AuxiliaryPrograms DoublePlan
open PentagonSelection

def code (c : Nat) (h : Bool) (i : Fin 2) := Pentagon.digit c ((if h then 2 else 0)+i.val)
def side (e : Nat) (b : Bool) := if b then rightAt e else leftAt e
abbrev Active (num : Fin 2 → Nat) := {i : Fin 2 // num i≠0}

theorem checked {x y : Fin 32} {c : Nat} (legal : Pentagon.legal x.val y.val c=true) (h : Bool) :
    Pentagon.matching (if h then y.val else x.val) (code c h 0) (code c h 1)=true := by
  simp only [Pentagon.legal,Bool.and_eq_true] at legal
  cases h
  · exact legal.1.1.1
  · exact legal.1.1.2

theorem endsChecked (w : Nat) (num : Fin 2 → Nat)
    (ok : Pentagon.matching w (num 0) (num 1)=true) :
    (∀ (i : Active num) (b : Bool), Pentagon.near w (side (num i.val) b).val=true) ∧
    Function.Injective (fun p : Active num × Bool => side (num p.1.val) p.2) := by
  simp only [Pentagon.matching,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at ok
  obtain ⟨⟨left,right⟩,apart⟩ := ok
  have info (i : Active num) : Pentagon.left (num i.val)≠Pentagon.right (num i.val) ∧
      Pentagon.near w (Pentagon.left (num i.val))=true ∧
      Pentagon.near w (Pentagon.right (num i.val))=true := by
    obtain ⟨i,ne⟩ := i
    fin_cases i
    · have yes := left.resolve_left ne
      exact ⟨yes.1.1.2,yes.1.2,yes.2⟩
    · have yes := right.resolve_left ne
      exact ⟨yes.1.1.2,yes.1.2,yes.2⟩
  constructor
  · intro i b
    cases b
    · exact (info i).2.1
    · exact (info i).2.2
  · have across (nz : num 0≠0) (no : num 1≠0) (b a : Bool) : side (num 0) b≠side (num 1) a := by
      have separated := apart.resolve_left (fun either => either.elim nz no)
      intro eq
      have same := congrArg Fin.val eq
      cases b <;> cases a
      · exact separated.1.1.1 same
      · exact separated.1.1.2 same
      · exact separated.1.2 same
      · exact separated.2 same
    rintro ⟨i,b⟩ ⟨j,a⟩ eq
    by_cases same : i=j
    · subst j
      have ne := (info i).1
      have raw := congrArg Fin.val eq
      cases a <;> cases b <;> first | rfl | exact False.elim (ne raw) | exact False.elim (ne raw.symm)
    · obtain ⟨i,hi⟩ := i; obtain ⟨j,hj⟩ := j
      fin_cases i <;> fin_cases j <;> first | exact False.elim (same rfl) |
        exact False.elim (across hi hj _ _ eq) | exact False.elim (across hj hi _ _ eq.symm)

theorem nearFive : ∀ (m : Fin 32) (x : Fin 5), Pentagon.near m.val x.val=true →
    ∃ z : Fin 5, m.val.testBit z.val=true ∧ (x=z-1 ∨ x=z ∨ x=z+1) := by decide +kernel

variable {X O : Type*} {G : SimpleGraph X} (F : Family X (Fin 6) O) {selected : O → Prop}
variable (long : ∀ i : Singles F selected, 5≤2*F.half i.val+1) (d : Doubles F selected)
variable (C : Partial G (Fin 6)) (five : 2*F.half d.val+1=5)

noncomputable def plan [Fintype X] [DecidableEq X] [Fintype O] (mc : Maximum C)
    (fr : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
    (touch : ∃ x h, Contact F long d x h) : Plan F long d C := by
  classical
  let col := hues F d
  let pos := finCongr five.symm
  have meets : ∃ h x u, AtSite F long d five col h x u := by
    obtain ⟨x,h,u,atX,what⟩ := touch
    exact ⟨finTwoEquiv.symm h,pos.symm x,u,by simpa [pos] using atX,by simpa [col,hues] using what⟩
  let c := (unlikeUnoccupied F long d five col C mc fr meets).choose
  obtain ⟨legal,success⟩ := (unlikeUnoccupied F long d five col C mc fr meets).choose_spec
  let m (h : Bool) := mask F long d five col (finTwoEquiv.symm h)
  have accepted (h : Bool) : Pentagon.matching (m h).val (code c h 0) (code c h 1)=true := by
    cases h
    · exact checked legal false
    · exact checked legal true
  let ends (h : Bool) : Active (code c h) × Bool ↪ Coord F d :=
    ⟨fun p => pos (side (code c h p.1.val) p.2),pos.injective.comp (endsChecked _ _ (accepted h)).2⟩
  refine ⟨fun h => .inequalities (Paired (ends h)) (pairing _),slots F long d five col c,?_,?_⟩
  · rintro h x ⟨y,i,b,rfl,_⟩
    obtain ⟨z,bit,near⟩ := nearFive (m h) _ ((endsChecked _ _ (accepted h)).1 i b)
    obtain ⟨u,hit⟩ := (maskSpec F long d five col (finTwoEquiv.symm h) z).mp bit
    have act : Contact F long d (pos z) h := ⟨u,hit.1,by simpa [col,hues] using hit.2⟩
    apply freeNear F long d C mc fr act
    change pos (side (code c h i.val) b)=pos z-1 ∨ _ ∨ _
    rcases near with left|same|right
    · left; apply eq_sub_iff_add_eq.mpr
      change Fin.cast five.symm _+1=Fin.cast five.symm _
      rw [←OptionDirections.castNext,left,sub_add_cancel]
    · exact Or.inr (Or.inl (congrArg pos same))
    · right; right; rw [show (ends h) (i,b)=pos (side (code c h i.val) b) from rfl,right]
      exact OptionDirections.castNext five.symm z
  · intro rep label part apart clear obey
    have use (h : Bool) (i : Fin 2) (nonzero : code c h i≠0) :
        label (pos (leftAt (code c h i)))≠label (pos (rightAt (code c h i))) :=
      obey h _ _ ⟨⟨i,nonzero⟩,false,rfl,rfl⟩
    have all (n : Nat) (small : n<4) : let e := Pentagon.digit c n; e≠0 →
        (label ∘ pos) (leftAt e)≠(label ∘ pos) (rightAt e) := by
      interval_cases n
      · exact use false 0
      · exact use false 1
      · exact use true 0
      · exact use true 1
    obtain ⟨x,ne,empty⟩ := success rep (label ∘ pos) part apart clear all
    have fresh (z : Fin 5) (unused : ∀ h, ¬Occupied F long d five col rep h z) :
        Available F long d rep (pos z) := by
      intro i atZ
      obtain ⟨h,what⟩ := hueOfMeeting F long d atZ
      exact unused (finTwoEquiv.symm h) ⟨i,atZ,by simpa [col,hues] using what⟩
    have next : pos (x+1)=pos x+1 := OptionDirections.castNext five.symm x
    exact ⟨pos x,next ▸ ne,fresh x (fun h => (empty h).1),next ▸ fresh (x+1) (fun h => (empty h).2)⟩

#print axioms PlanarTotal.Closure.PentagonPlan.plan

end PlanarTotal.Closure.PentagonPlan
