module

public import Closure.PhysicalOptions
public import Closure.MarkedPartial
public import Closure.RimContacts

@[expose] public section

namespace PlanarTotal.Closure.SingleFamily

open SimpleGraph MaximalKempe RimRotation RotateBlank GenuineLinks OptionDirections

variable {X O : Type*} {G : SimpleGraph X} (F : Family X (Fin 6) O) (selected : O → Prop)

def Single (i : O) : Prop := ((F.first i).val<4 ∧ 4≤(F.second i).val) ∨
  ((F.second i).val<4 ∧ 4≤(F.first i).val)

abbrev Singles := {i : O // selected i ∧ Single F i}
abbrev Doubles := {i : O // selected i ∧ RimContacts.Double F i}

variable {selected}

def protectedHue (i : Singles F selected) : Fin 4 :=
  if h : (F.first i).val<4 then ⟨(F.first i).val,h⟩ else
    ⟨(F.second i).val,(i.property.2.resolve_left (fun s => h s.1)).1⟩

def outsideHue (i : Singles F selected) : Fin 6 :=
  if (F.first i).val<4 then F.second i else F.first i

theorem carriesProtected (i : Singles F selected) : Carries F i (Residual.protect (protectedHue F i)) := by
  by_cases h : (F.first i).val<4
  · left; apply Fin.ext; simp [protectedHue,h,Residual.protect]
  · right; apply Fin.ext; simp [protectedHue,h,Residual.protect]

theorem carriesOutside (i : Singles F selected) : Carries F i (outsideHue F i) := by
  by_cases h : (F.first i).val<4
  · right; simp [outsideHue,h]
  · left; simp [outsideHue,h]

theorem outside_ge (i : Singles F selected) : 4≤(outsideHue F i).val := by
  rcases i.property.2 with ab | ba
  · simpa [outsideHue,ab.1] using ab.2
  · simpa [outsideHue,not_lt.mpr ba.2] using ba.2

theorem distinctTypes (i : Singles F selected) (d : Doubles F selected) : i.val≠d.val := by
  intro eq
  have double : RimContacts.Double F i.val := eq ▸ d.property.2
  rcases i.property.2 with ab|ba
  · exact (not_lt.mpr ab.2) double.2
  · exact (not_lt.mpr ba.2) double.1

def halfOffset (i : Singles F selected) := F.half i.val-2
abbrev Sites := (i : Singles F selected) × Fin (2*halfOffset F i+5)

variable (long : ∀ i : Singles F selected, 5≤2*F.half i.val+1)

include long in
theorem lengthEq (i : Singles F selected) : 2*halfOffset F i+5=2*F.half i.val+1 := by
  have := long i; unfold halfOffset; omega

def index (i : Singles F selected) := finCongr (lengthEq F long i)

theorem indexNext (i : Singles F selected) (z : Fin (2*halfOffset F i+5)) :
    index F long i (z+1)=index F long i z+1 := castNext (lengthEq F long i) z

theorem indexPrev (i : Singles F selected) (z : Fin (2*halfOffset F i+5)) :
    index F long i (z-1)=index F long i z-1 := by
  apply eq_sub_iff_add_eq.mpr
  rw [←indexNext,sub_add_cancel]

def physicalSite (w : Sites F (selected:=selected)) := F.site w.1.val (index F long w.1 w.2)

/-- All options of the selected singles on the actual framed graph, with
the two ordinary hues 4 and 5 encoding the disjointness of equal-hue rims. -/
noncomputable def rims (C : Partial G (Fin 6))
    (frames : ∀ i, Frame C (F.site i) (F.first i) (F.second i)) :
    SingleRims G (Sigma.fst : Sites F (selected:=selected) → _) (halfOffset F) where
  option i := ⟨fun k => ⟨i,k⟩,fun _ _ eq => by simpa using eq⟩
  belongs _ _ := rfl
  all _ v eq := by cases v with | mk j k => change j=_ at eq; subst j; exact ⟨k,rfl⟩
  site := physicalSite F long
  simple i := (F.site i.val).injective.comp (index F long i).injective
  edge i k := by
    change G.Adj (F.site i.val (index F long i k)) (F.site i.val (index F long i (k+1)))
    rw [indexNext]; exact (frames _).along _
  outerHue i := decide ((outsideHue F i).val=5)
  apart i j diff same k l hit := by
    have oi := outside_ge F i
    have oj := outside_ge F j
    have hi := (outsideHue F i).isLt
    have hj := (outsideHue F j).isLt
    change decide ((outsideHue F i).val=5)=decide ((outsideHue F j).val=5) at same
    rw [decide_eq_decide] at same
    have eq : outsideHue F i=outsideHue F j := Fin.ext (by omega)
    exact F.colourDisjoint (fun e => diff (Subtype.ext e)) hit (carriesOutside F i) (eq ▸ carriesOutside F j)

#print axioms PlanarTotal.Closure.SingleFamily.rims

end PlanarTotal.Closure.SingleFamily
