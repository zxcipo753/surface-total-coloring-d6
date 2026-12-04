module

public import CriticalPrograms

@[expose] public section

namespace PlanarTotal.PhysicalReadout

open PlanarTotal.MaximalKempe PlanarTotal.RimRotation PlanarTotal.RotateBlank PlanarTotal.GenuineLinks
open PlanarTotal.MarkedRotations PlanarTotal.TriangleInsertion PlanarTotal.SubfamilyMarks
open PlanarTotal.Closure PlanarTotal.Closure.SingleFamily PlanarTotal.Closure.Residual
variable {V I : Type*} {G : SimpleGraph V}
variable (F : Family V (Fin 6) I) {selected : I → Prop}
variable (long : ∀ i : Singles F selected, 5≤2*F.half i.val+1)

/-- The actual vertex and protected label selected by a single representative
or by a labelled end of the chosen rim edge on a double. -/
def Mark (rep : Singles F selected → Sites F (selected:=selected))
    (label : (d : Doubles F selected) → DoublePlan.Coord F d → Bool)
    (startAt : (d : Doubles F selected) → DoublePlan.Coord F d) (x : V) (a : Hue) :=
  (∃ i, x=physicalSite F long (rep i) ∧ a=protectedHue F i) ∨
  ∃ d n, (n=startAt d ∨ n=startAt d+1) ∧ x=F.site d.val n ∧ a=protectedPair F d (label d n)

private theorem setSingle (i : Singles F selected) (s : Fin (2*F.half i.val+1)) :
    ∃ P : Choice F, ∀ x c, At P i.val x c ↔ x=F.site i.val s ∧ c=protectedHue F i := by
  classical
  let r : Bool := decide ((F.first i.val).val<4)
  let P : Choice F := ⟨Function.update (fun j => (0 : Fin (2*F.half j+1))) i.val s, fun _ => r⟩
  have loc : P.secondEnd i.val=F.site i.val s := by
    change F.site i.val (Function.update (fun j => (0 : Fin (2*F.half j+1))) i.val s i.val+0)=_; simp
  have colours : P.firstHue i.val=outsideHue F i ∧ P.secondHue i.val=protect (protectedHue F i) := by
    by_cases first : (F.first i.val).val<4
    · simp [P,r,Choice.firstHue,Choice.secondHue,protectedHue,outsideHue,first,protect]
    · simp [P,r,Choice.firstHue,Choice.secondHue,protectedHue,outsideHue,first,protect]
  refine ⟨P,fun x c => ?_⟩
  have out : outsideHue F i≠protect c := by
    intro eq
    have value := congrArg Fin.val eq
    change (outsideHue F i).val=c.val at value
    have ge := outside_ge F i
    have lt := c.isLt; omega
  simp only [At,loc,colours.1,colours.2,out,and_false,false_or,protectInj.eq_iff]
  tauto

/-- Assemble one family of rotations from all single representatives and
all adjacent unequal-label double ends. Membership of a physical mark is
identified in its original vertex and hue. -/
theorem realize (classify : ∀ i, selected i → Single F i ∨ RimContacts.Double F i)
    (rep : Singles F selected → Sites F (selected:=selected))
    (belongs : ∀ i, (rep i).1=i) (label : (d : Doubles F selected) → DoublePlan.Coord F d → Bool)
    (startAt : (d : Doubles F selected) → DoublePlan.Coord F d)
    (unlike : ∀ d, label d (startAt d)≠label d (startAt d+1)) :
    ∃ P : Choice F, ∀ i, selected i → ∀ x a, At P i x a → Mark F long rep label startAt x a := by
  classical
  let original : Choice F := ⟨fun _ => 0,fun _ => false⟩
  have localChoice (i : I) : ∃ Q : Choice F, selected i → ∀ x a, At Q i x a → Mark F long rep label startAt x a := by
    by_cases active : selected i
    · rcases classify i active with single|double
      · let j : Singles F selected := ⟨i,active,single⟩
        have position : ∃ s, F.site i s=physicalSite F long (rep j) := by
          rcases h : rep j with ⟨u,t⟩
          have eq : u=j := by simpa only [h] using belongs j
          subst u
          exact ⟨index F long j t,rfl⟩
        obtain ⟨s,place⟩ := position
        obtain ⟨Q,atJ⟩ := setSingle F j s
        refine ⟨Q,fun _ x a mark => ?_⟩
        obtain ⟨atX,colour⟩ := (atJ _ _).mp mark
        exact .inl ⟨j,atX.trans place,colour⟩
      · let d : Doubles F selected := ⟨i,active,double⟩
        let s := startAt d
        let a := protectedPair F d (label d s)
        let b := protectedPair F d (label d (s+1))
        have own (v : Bool) : Carries F i (protect (protectedPair F d v)) := carriesPair F d _
        obtain ⟨Q,_,atI⟩ := setPair original i s (s+1) (.inl rfl) a b ((protectedPair F d).injective.ne (unlike d))
          (own _) (own _)
        refine ⟨Q,fun _ x c mark => ?_⟩
        rcases (atI _ _).mp mark with ⟨point,hue⟩|⟨point,hue⟩
        · exact .inr ⟨d,s,.inl rfl,point,hue⟩
        · exact .inr ⟨d,s+1,.inr rfl,point,hue⟩
    · exact ⟨original,fun yes => False.elim (active yes)⟩
  choose localP use using localChoice
  exact ⟨⟨fun i => (localP i).anchor i,fun i => (localP i).reverse i⟩,use⟩

/-- If the chosen physical labels are unique at each site and independent
within each hue, their actual rotations are compatible on the selected
subfamily. No independent prescription for the remaining rims is required. -/
theorem compatible (classify : ∀ i, selected i → Single F i ∨ RimContacts.Double F i)
    (rep : Singles F selected → Sites F (selected:=selected)) (belongs : ∀ i, (rep i).1=i)
    (label : (d : Doubles F selected) → DoublePlan.Coord F d → Bool)
    (startAt : (d : Doubles F selected) → DoublePlan.Coord F d)
    (unlike : ∀ d, label d (startAt d)≠label d (startAt d+1))
    (one : ∀ {x a b}, Mark F long rep label startAt x a → Mark F long rep label startAt x b → a=b)
    (indep : ∀ {x y a}, Mark F long rep label startAt x a → Mark F long rep label startAt y a → ¬G.Adj x y) :
    ∃ P : Choice F, CompatibleOn P G selected := by
  obtain ⟨P,includes⟩ := realize F long classify rep belongs label startAt unlike
  exact ⟨P,fun {i j _ _ _} si sj m n => one (includes i si _ _ m) (includes j sj _ _ n),
      fun {i j _ _ _} si sj m n => indep (includes i si _ _ m) (includes j sj _ _ n)⟩

#print axioms PlanarTotal.PhysicalReadout.realize
#print axioms PlanarTotal.PhysicalReadout.compatible

end PlanarTotal.PhysicalReadout
