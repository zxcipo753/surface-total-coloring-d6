module

public import Closure.AuxiliaryPrograms
public import Closure.PentagonSelection
public import Closure.WindowOccupancy

@[expose] public section

namespace PlanarTotal.Closure.DoublePlan

open SimpleGraph MaximalKempe RimRotation RotateBlank GenuineLinks SingleFamily AuxiliaryPrograms

variable {X O : Type*} {G : SimpleGraph X} (F : Family X (Fin 6) O) {selected : O → Prop}
variable (long : ∀ i : Singles F selected, 5≤2*F.half i.val+1) (d : Doubles F selected)

abbrev Coord := Fin (2*F.half d.val+1)

noncomputable def hues : Fin 2 ↪ Fin 4 := finTwoEquiv.toEmbedding.trans (complementary F d).val

def Contact (x : Coord F d) (h : Bool) := ∃ u : Sites F (selected:=selected),
  physicalSite F long u=F.site d.val x ∧ protectedHue F u.1=(complementary F d).val h

private theorem exhaust : ∀ a b c d e : Fin 4, a≠b → c≠d → c≠a → c≠b → d≠a → d≠b →
    e≠a → e≠b → e=c ∨ e=d := by decide +kernel

theorem hueOfMeeting {u : Sites F (selected:=selected)} {x : Coord F d}
    (atX : physicalSite F long u=F.site d.val x) :
    ∃ h : Bool, protectedHue F u.1=(complementary F d).val h := by
  let a := protectedPair F d
  let b := (complementary F d).val
  have apart (v : Bool) : protectedHue F u.1≠a v := by
    intro eq
    apply F.colourDisjoint (distinctTypes F u.1 d) atX (carriesProtected F u.1)
    rw [eq]; exact carriesPair F d _
  have covered := exhaust (a false) (a true) (b false) (b true) (protectedHue F u.1)
    (fun eq => Bool.false_ne_true (a.injective eq)) (fun eq => Bool.false_ne_true (b.injective eq))
    ((complementary F d).property _ _) ((complementary F d).property _ _)
    ((complementary F d).property _ _) ((complementary F d).property _ _) (apart false) (apart true)
  exact covered.elim (fun eq => ⟨false,eq⟩) (fun eq => ⟨true,eq⟩)

variable (C : Partial G (Fin 6))

theorem freeNear [Fintype X] [Fintype O] [DecidableEq X] (mc : Maximum C)
    (fr : ∀ i, Frame C (F.site i) (F.first i) (F.second i)) {x y : Coord F d} {h : Bool}
    (hit : Contact F long d x h) (near : y=x-1 ∨ y=x ∨ y=x+1) : Free F C (d,h) y := by
  obtain ⟨u,meet,hue⟩ := hit
  intro j n a _ ne ai aj
  have own := hue ▸ carriesProtected F u.1
  exact RimContacts.windowNoLink C mc F fr ne ai aj own (index F long u.1 u.2) x y n meet near

def Available (rep : Singles F selected → Sites F (selected:=selected)) (x : Coord F d) :=
  ∀ i, physicalSite F long (rep i)≠F.site d.val x

/-- Instructions for a double, fixed before selecting representatives. Both
hues act on the same site labels; the output avoids every selected single. -/
structure Plan where
  rules : Bool → Rule (Coord F d)
  slots : Fin 2 → Option (WindowSelection.PairOn F long d)
  free : ∀ h x, Uses (rules h) x → Free F C (d,h) x
  edge : ∀ (rep : Singles F selected → Sites F) (label : Coord F d → Bool),
    (∀ i, (rep i).1=i) → (∀ i j, i≠j → physicalSite F long (rep i)≠physicalSite F long (rep j)) →
    (∀ k p, slots k=some p → ¬((∃ i, rep i=p.first) ∧ ∃ j, rep j=p.second)) →
    (∀ h, Obeys (rules h) label) →
    ∃ x, label x≠label (x+1) ∧ Available F long d rep x ∧ Available F long d rep (x+1)

theorem changeOnRim {n : Nat} (label : Fin (n+1) → Bool)
    {u v} (opp : label u≠label v) : ∃ x, label x≠label (x+1) := by
  by_contra! all
  have same (k : Nat) (lt : k<n+1) : label ⟨k,lt⟩=label 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      let x : Fin (n+1) := ⟨k,by omega⟩
      have e : (⟨k+1,lt⟩ : Fin (n+1))=x+1 := by
        exact Fin.ext (Fin.val_add_one_of_lt' (i:=x) lt).symm
      rw [e,←all]; exact ih (by omega)
  exact opp ((same _ u.isLt).trans (same _ v.isLt).symm)

/-- Two genuinely free positions in each direction supply a physical
programme on a double disjoint from all singles. The two pairs may overlap. -/
noncomputable def disjoint (alone : ∀ (u : Sites F (selected:=selected)) (x : Coord F d),
    physicalSite F long u≠F.site d.val x)
    (available : ∀ h : Bool, ∃ s t : Coord F d, s≠t ∧ Free F C (d,h) s ∧ Free F C (d,h) t) :
    Plan F long d C := by
  choose s t distinct first second using available
  let pick (h : Bool) : Bool ↪ Coord F d := ⟨fun b => if b then t h else s h,by
    intro b c eq; have ne := distinct h; cases b <;> cases c <;> simp_all⟩
  refine ⟨fun h => Rule.request (pick h) h,fun _ => none,?_,?_⟩
  · rintro h x ⟨a,rfl⟩
    cases a
    · exact first h
    · exact second h
  · intro rep label _ _ _ obey
    obtain ⟨a,ha⟩ := obey false
    obtain ⟨b,hb⟩ := obey true
    obtain ⟨x,ne⟩ := changeOnRim label (fun same => Bool.false_ne_true ((ha.symm.trans same).trans hb))
    exact ⟨x,ne,fun i => alone (rep i) _,fun i => alone (rep i) _⟩

variable {E A : Type*}

def Paired (ends : E × Bool ↪ A) (x y : A) : Prop :=
  ∃ e b, ends (e,b)=x ∧ ends (e,!b)=y

theorem pairing (ends : E × Bool ↪ A) : PortSelection.Matching (Paired ends) := by
  constructor
  · rintro _ _ ⟨e,b,rfl,rfl⟩
    exact ⟨e,!b,rfl,by simp⟩
  · rintro _ _ _ ⟨e,b,rfl,rfl⟩ ⟨f,c,eq,rfl⟩
    exact congrArg (fun p : E × Bool => ends (p.1,!p.2)) (ends.injective eq).symm
  · rintro _ ⟨e,b,rfl,eq⟩
    have bad := congrArg Prod.snd (ends.injective eq)
    cases b <;> contradiction

#print axioms PlanarTotal.Closure.DoublePlan.freeNear
#print axioms PlanarTotal.Closure.DoublePlan.disjoint

end PlanarTotal.Closure.DoublePlan
