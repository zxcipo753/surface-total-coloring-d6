module

public import Closure.FamilyPentagon
public import CirclePorts

@[expose] public section

namespace PlanarTotal.Closure.SingleFamily

open SimpleGraph MaximalKempe RimRotation RotateBlank GenuineLinks
open OptionDirections SelectionNetwork PortSelection

variable {X O V : Type*} {G : SimpleGraph X} (F : Family X (Fin 6) O) {selected : O → Prop}
variable (long : ∀ i : Singles F selected, 5≤2*F.half i.val+1) (C : Partial G (Fin 6))
variable (I : CirclePorts.Incidence V X O)

/-- The reading of the three terminals of a single in the shared incidence
table. Each occupied pin names a site and a protected colour on its own rim.
The link predicate is the original ordinary edge hue off the selected rims. -/
structure Table where
  variableAt : (Sites F (selected:=selected) × Fin 3) ↪ V
  label : ∀ i : Singles F selected, Fin 3 ≃ {a : Fin 4 // a≠protectedHue F i}
  reads : ∀ u h, I.read (tip (variableAt (u,h))) =
    some ⟨physicalSite F long u,u.1.val,(label u.1 h).val,protectedHue F u.1⟩
  tipOnly : ∀ d {p t}, p.var=variableAt d → I.read p=some t → p=tip (variableAt d)
  real : ∀ p t, I.read p=some t → selected t.owner ∧
    (∃ k, F.site t.owner k=t.site) ∧ Carries F t.owner (Residual.protect t.label)
  links : ∀ h x y, I.link h x y ↔
    C.colour x y=some (Residual.protect h) ∧ ∀ i, ¬OnRim (F.site i) x y

variable {F long C I}

def combined (I : CirclePorts.Incidence V X O) (aux : Pin V → Pin V → Prop) (p q : Pin V) :=
  CirclePorts.Wire I (fun _ => True) p q ∨ aux p q

/-- The genuine wires and the auxiliary wires give one matching if they
use disjoint pins. Overlap between circles at a physical site is allowed. -/
theorem combinedMatching (I : CirclePorts.Incidence V X O) {aux : Pin V → Pin V → Prop}
    (ma : Matching aux) (free : ∀ {p q r}, CirclePorts.Wire I (fun _ => True) p q → ¬aux p r) :
    Matching (combined I aux) := by
  have mg := CirclePorts.genuineMatching I (fun _ => True)
  exact ⟨fun {p q} edge => edge.elim (fun x => Or.inl (mg.sym x)) (fun x => Or.inr (ma.sym x)),
    fun {p q r} e f => by
      rcases e with g|a <;> rcases f with g'|a'
      · exact mg.unique g g'
      · exact False.elim (free g a')
      · exact False.elim (free g' a)
      · exact ma.unique a a',
    fun p e => e.elim (mg.noLoop p) (ma.noLoop p)⟩

variable {aux : Pin V → Pin V → Prop} (tab : Table F long C I)
variable (ma : Matching aux) (free : ∀ {p q r}, CirclePorts.Wire I (fun _ => True) p q → ¬aux p r)
variable (away : ∀ d {p q}, p.var=tab.variableAt d → ¬aux p q)
variable (frames : ∀ i, Frame C (F.site i) (F.first i) (F.second i))

include away in
theorem Table.firstWire {u h q} (edge : combined I aux (tip (tab.variableAt (u,h))) q) :
    ∃ j, I.read q=some j ∧ u.1.val≠j.owner ∧
      (tab.label u.1 h).val=j.hue ∧ protectedHue F u.1=j.label ∧
      I.link (tab.label u.1 h).val (physicalSite F long u) j.site := by
  rcases edge with ⟨i,j,read,remote,_,_,ne,hue,label,link⟩ | extra
  · have eq := Option.some.inj (read.symm.trans (tab.reads u h))
    subst i
    exact ⟨j,remote,ne,hue,label,link⟩
  · exact False.elim (away _ rfl extra)

/-- Construct the routing ports from the raw §6 table. Disjointness of single
colours and the absence of an outgoing wire in a coincident hue follow from
the original frames. -/
noncomputable def Table.ports : Ports (rims F long C frames) (combined I aux) where
  variableAt := tab.variableAt
  matching := combinedMatching I ma free
  varOwner _ _ eq := congrArg Prod.fst (tab.variableAt.injective eq)
  single := by
    intro k p q eq edge
    rcases edge with ⟨i,j,read,_,_⟩|extra
    · exact tab.tipOnly k eq read
    · exact False.elim (away _ eq extra)
  hue := protectedHue F
  label := tab.label
  different u v ne point eq := F.colourDisjoint (fun same => ne (Subtype.ext same)) point
    (carriesProtected F u.1) (eq ▸ carriesProtected F v.1)
  unwired u v h _ point same q edge := by
    change physicalSite F long u=physicalSite F long v at point
    obtain ⟨j,_,_,_,_,link⟩ := tab.firstWire away edge
    obtain ⟨ordinary,off⟩ := (tab.links _ _ _).mp link
    have seen : C.colour (F.site v.1.val (index F long v.1 v.2)) j.site=some (Residual.protect (protectedHue F v.1)) := by
      change C.colour (physicalSite F long v) j.site=_
      rw [←point,←same]; exact ordinary
    have own := carriesProtected F v.1
    have on := (frames v.1.val).covers _ _ (own.elim (fun e => .inl (e ▸ seen)) (fun e => .inr (e ▸ seen)))
    apply off v.1.val; rw [point]; exact on

private theorem sameProtected {i j : Singles F selected} (palette : SamePair F i.val j.val) :
    protectedHue F i=protectedHue F j := by
  apply Fin.ext
  rcases i.property.2 with left|right <;> rcases palette with ⟨f,s⟩|⟨f,s⟩
  · simp [protectedHue,left.1,←f]
  · simp [protectedHue,left.1,←s,←f,not_lt.mpr left.2]
  · simp [protectedHue,not_lt.mpr right.2,←f,←s]
  · simp [protectedHue,not_lt.mpr right.2,←s,right.1]

/-- The single-terminal incidence hypotheses used by the density proof hold
for the original edge relation and the shared static table. -/
theorem Table.hasSingleWires [Fintype X] [DecidableEq X] [Fintype O] (mc : Maximum C) :
    SingleWires F long C frames (tab.ports ma free away frames) := by
  refine ⟨fun _ => rfl,?_,?_⟩
  · intro u h q edge
    obtain ⟨j,read,ne,_,label,link⟩ := tab.firstWire away edge
    obtain ⟨sel,⟨k,atSite⟩,carries⟩ := tab.real q j read
    obtain ⟨colour,_⟩ := (tab.links _ _ _).mp link
    refine ⟨j.owner,k,sel,ne,?_,?_⟩
    · change Carries F j.owner (Residual.protect (protectedHue F u.1))
      rw [label]; exact carries
    · rw [atSite]; exact colour
  · intro u w diff palette h colour
    have eq := sameProtected (F:=F) palette
    have other : (tab.label u.1 h).val≠protectedHue F w.1 := eq ▸ (tab.label u.1 h).property
    let k := (tab.label w.1).symm ⟨(tab.label u.1 h).val,other⟩
    have endHue : (tab.label w.1 k).val=(tab.label u.1 h).val :=
      congrArg Subtype.val ((tab.label w.1).apply_symm_apply _)
    have ne : u.1.val≠w.1.val := fun e => diff (Subtype.ext e)
    have atW : Carries F w.1.val (Residual.protect (protectedHue F u.1)) := eq ▸ carriesProtected F w.1
    have off := offEveryRim C mc F frames ne (carriesProtected F u.1) atW
      (index F long u.1 u.2) (index F long w.1 w.2) (C.supported colour)
    exact ⟨k,Or.inl ⟨_,_,tab.reads u h,tab.reads w k,True.intro,True.intro,ne,endHue.symm,eq,
      (tab.links _ _ _).mpr ⟨colour,off⟩⟩⟩

/-- At a point occupied by a selected single, its owner determines the
surviving genuine pins. Elsewhere the doubles keep their pins. -/
noncomputable def selectedAt (rep : Singles F selected → Sites F (selected:=selected)) (x : X) : Option O := by
  classical
  exact if yes : ∃ i, physicalSite F long (rep i)=x then some yes.choose.val else none

def live (I : CirclePorts.Incidence V X O) (aux : Pin V → Pin V → Prop)
    (rep : Singles F selected → Sites F (selected:=selected)) (p q : Pin V) : Prop :=
  CirclePorts.Wire I (CirclePorts.Present I (selectedAt (F:=F) (long:=long) rep)) p q ∨ aux p q

private theorem actualChoice (rep : Singles F selected → Sites F (selected:=selected))
    (distinct : ∀ i j, i≠j → physicalSite F long (rep i)≠physicalSite F long (rep j)) (i) :
    selectedAt (F:=F) (long:=long) rep (physicalSite F long (rep i))=some i.val := by
  classical
  have yes : ∃ j, physicalSite F long (rep j)=physicalSite F long (rep i) := ⟨i,rfl⟩
  have eq : yes.choose=i := by by_contra ne; exact distinct _ _ ne yes.choose_spec
  simp [selectedAt,yes,eq]

open scoped Classical

include ma free away frames in
set_option maxHeartbeats 1000000 in
/-- The whole §7 selection and live §6 Boolean assignment for the actual
incidence table. The set of retained genuine wires depends on the very
representatives returned in the conclusion. -/
theorem Table.selectAndActivate [Fintype X] [DecidableEq X] [Fintype O] [Fintype V]
    (mc : Maximum C) (ex : Exclusions (Sigma.fst : Sites F (selected:=selected) → _) (Doubles F selected))
    (actual : ∀ w, ex.atDouble w=doubleAt F long w) (noFive : G.CliqueFree 5)
    (no33 : ¬Nonempty (K33Subdivision G)) (oneAux : OneWire aux)
    (freePos : ∀ {p q r}, CirclePorts.Wire I (fun _ => True) p q → ¬aux p.otherVal r)
    (tag : Pin V → Nat) (tags : Tags tag (combined I aux))
    (readTag : ∀ u h, tag (tip (tab.variableAt (u,h)))=CirclePorts.pairTag (tab.label u.1 h).val (protectedHue F u.1)) :
    ∃ (rep : Singles F selected → Sites F) (value : V → Bool),
      (∀ i, (rep i).1=i ∧ selectedAt (F:=F) (long:=long) rep (physicalSite F long (rep i))=some i.val) ∧
      (∀ i j, i≠j → physicalSite F long (rep i)≠physicalSite F long (rep j) ∧ ¬∃ d, s(rep i,rep j)∈ex.pairs d) ∧
      (∀ u h, (∃ i, rep i=u) → value (tab.variableAt (u,h))=true) ∧
      ∀ p q, live (F:=F) (long:=long) I aux rep p q → ¬(value p.var=p.val ∧ value q.var=q.val) := by
  let P := tab.ports ma free away frames
  have wires := tab.hasSingleWires ma free away frames mc
  let windows := toDoubleWindows F long C mc frames P wires.hue ex actual (by
    intro u h q edge
    obtain ⟨j,k,_,ne,share,colour⟩ := wires.starts u h q edge
    exact ⟨j,k,ne,share,colour⟩)
  have toStatic {keep : CirclePorts.Entry X O → Prop} {p q} (real : CirclePorts.Wire I keep p q) :
      CirclePorts.Wire I (fun _ => True) p q := by
    obtain ⟨s,t,rs,rt,_,_,rest⟩ := real
    exact ⟨s,t,rs,rt,True.intro,True.intro,rest⟩
  obtain ⟨rep,value,belongs,distinct,on,valid⟩ := P.selectPhysical windows
    (fun i five _ h full v who w hit => fullAt F long C frames P mc wires i five h full v who w hit)
    noFive no33 tag tags (by
      rintro ⟨u,h⟩ ⟨w,k⟩ same eq
      change u=w at same; subst w
      change tag (tip (tab.variableAt (u,h)))=tag (tip (tab.variableAt (u,k))) at eq
      rw [readTag,readTag] at eq
      exact Prod.ext rfl ((tab.label u.1).injective (Subtype.ext (CirclePorts.tagRules.2 _ _ _ eq))))
    (live (F:=F) (long:=long) I aux) (by
      intro f _ _
      refine ⟨fun {p q} e => e.elim (fun h => Or.inl (toStatic h)) Or.inr,?_,?_⟩
      · intro p q edge
        rcases edge with g|a
        · exact Or.inl ((CirclePorts.genuineMatching I _).sym g)
        · exact Or.inr (ma.sym a)
      · intro p q r e a
        let chosen := selectedAt (F:=F) (long:=long) f
        exact CirclePorts.addFreeWires (A:=CirclePorts.Wire I (CirclePorts.Present I chosen))
          (B:=aux) (CirclePorts.selectedOneWire I chosen) oneAux (fun g => freePos (toStatic g)) e a)
  exact ⟨rep,value,fun i => ⟨belongs i,actualChoice rep (fun i j ne => (distinct i j ne).1) i⟩,
    distinct,fun u h => on (u,h),valid⟩

#print axioms PlanarTotal.Closure.SingleFamily.combinedMatching
#print axioms PlanarTotal.Closure.SingleFamily.Table.ports
#print axioms PlanarTotal.Closure.SingleFamily.Table.hasSingleWires
#print axioms PlanarTotal.Closure.SingleFamily.Table.selectAndActivate

end PlanarTotal.Closure.SingleFamily
