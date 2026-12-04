module

public import Closure.FamilyWindows
public import Closure.FullPentagon
public import LinkConcentration

@[expose] public section

namespace PlanarTotal.Closure.SingleFamily

open SimpleGraph MaximalKempe RimRotation RotateBlank GenuineLinks LinkConcentration
open OptionDirections SelectionNetwork PortSelection

variable {X O V : Type*} {G : SimpleGraph X} (F : Family X (Fin 6) O) {selected : O → Prop}
variable (long : ∀ i : Singles F selected, 5≤2*F.half i.val+1)
variable (C : Partial G (Fin 6)) (frames : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
variable {E : Pin V → Pin V → Prop} (P : Ports (rims F long C frames) E)

def SamePair (i j : O) : Prop := (F.first i=F.first j ∧ F.second i=F.second j) ∨
    (F.first i=F.second j ∧ F.second i=F.first j)

/-- At a single terminal the first wire has a physical edge in the selected
family. An edge to a single with the same pair connects the two terminals
directly. These are statements about individual wires, regardless of traces. -/
structure SingleWires : Prop where
  hue : ∀ i, P.hue i=protectedHue F i
  starts : ∀ w h q, E (tip (P.variableAt (w,h))) q →
    ∃ (j : O) (v : Fin (2*F.half j+1)), selected j ∧ w.1.val≠j ∧
      Carries F j (Residual.protect (P.hue w.1)) ∧
      C.colour (physicalSite F long w) (F.site j v)=some (Residual.protect (P.label w.1 h).val)
  direct : ∀ u w : Sites F (selected:=selected), u.1≠w.1 → SamePair F u.1.val w.1.val → ∀ h,
    C.colour (physicalSite F long u) (physicalSite F long w)=some (Residual.protect (P.label u.1 h).val) →
    ∃ k, E (tip (P.variableAt (u,h))) (tip (P.variableAt (w,k)))

private theorem singleOfSame {i j} (one : Single F i) (same : SamePair F i j) : Single F j := by
  unfold Single at *
  rcases same with ⟨a,b⟩|⟨a,b⟩
  · rwa [←a,←b]
  · rw [←b,←a]; exact one.symm

private theorem carriesOfSame {i j h} (own : Carries F i h) (same : SamePair F i j) : Carries F j h := by
  rcases same with ⟨a,b⟩|⟨a,b⟩ <;> rcases own with e|e
  · exact .inl (e.trans a)
  · exact .inr (e.trans b)
  · exact .inr (e.trans a)
  · exact .inl (e.trans b)

/-- The only exchange used after concentration forbids two actual links
occupying consecutive positions on both identical-pair rims. -/
def NoCommonGap : Prop :=
    ∀ i j, i≠j → SamePair F i j → ∀ x x' y y', OnRim (F.site i) x x' →
      OnRim (F.site j) y y' → ∀ h, C.colour x y=some h → C.colour x' y'=some h → False

variable [Fintype X] [DecidableEq X] [Fintype O]

include frames in
theorem noCommonGap (mc : Maximum C) : NoCommonGap F C := by
  intro i j ne pair x x' y y' near far h first second
  obtain ⟨s,hs⟩ := hasSite near
  obtain ⟨t,ht⟩ := hasSite (onSymm near)
  obtain ⟨u,hu⟩ := hasSite far
  obtain ⟨v,hv⟩ := hasSite (onSymm far)
  subst x; subst x'; subst y; subst y'
  exact noAligned C mc F frames ne pair near first second far

/-- A full direction at any actual single pentagon consists entirely of
coincidences on one rim or entirely of direct links to one equal-pair rim.
The concentration used for this implication is a theorem on the original graph. -/
theorem fullAt (mc : Maximum C) (wires : SingleWires F long C frames P)
    (i : Singles F selected) (five : 2*halfOffset F i+5=5) (h : Fin 3)
    (full : Full Sigma.fst P.route i h) (v : Sites F (selected:=selected)) (who : v.1=i)
    (w : Sites F (selected:=selected)) (hit : P.route v h=some w) :
    FullDirection (G:=G) ((rims F long C frames).pentagon i five)
      ((rims F long C frames).physical w.1) (physicalSite F long v) (physicalSite F long w) := by
  classical
  have gap := noCommonGap F C frames mc
  let R := rims F long C frames
  let f := R.pentagon i five
  let pos := (finCongr five.symm).trans (index F long i)
  let src (s : Fin 5) : Sites F (selected:=selected) := ⟨i,Fin.cast five.symm s⟩
  let H := Residual.protect (P.label i h).val
  let a := Residual.protect (P.hue i)
  have own : Carries F i.val a := by dsimp [a]; rw [wires.hue]; exact carriesProtected F i
  have next (s : Fin 5) : pos (s+1)=pos s+1 := by
    change index F long i (Fin.cast five.symm (s+1))=_
    rw [castNext,indexNext]; rfl
  have along (s : Fin 5) : OnRim (F.site i.val) (f s) (f (s+1)) :=
    ⟨pos s,Or.inl ⟨rfl,congrArg (F.site i.val) (next s)⟩⟩
  choose dest used using fun s => full (src s) rfl
  have diff (s : Fin 5) : i≠(dest s).1 := ((P.route_iff _ _ _).mp (used s)).1
  obtain ⟨j,n⟩ := v
  change j=i at who; subst j
  let r := Fin.cast five n
  have mark : src r=⟨i,n⟩ := by simp [src,r]
  have atR : dest r=w := Option.some.inj ((used r).symm.trans (by rw [mark]; exact hit))
  suffices ans : FullDirection (G:=G) f (R.physical (dest r).1) (f r) (R.site (dest r)) by
    change FullDirection (G:=G) f (R.physical w.1) (R.site (⟨i,n⟩ : Sites F)) (R.site w)
    change FullDirection (G:=G) f (R.physical (dest r).1) (R.site (src r)) (R.site (dest r)) at ans
    rwa [mark,atR] at ans
  let wired (s : Fin 5) := decide (∃ q, E (tip (P.variableAt (src s,h))) q)
  have meet (s : Fin 5) (no : wired s=false) :
      f s=R.site (dest s) ∧ (P.label i h).val=P.hue (dest s).1 :=
    P.meetOfUnwired _ _ _ (used s) (of_decide_eq_false no)
  have link (s : Fin 5) (yes : wired s=true) :
      ∃ (t : O) (k : Fin (2*F.half t+1)), selected t ∧ i.val≠t ∧
        Carries F t a ∧ C.colour (f s) (F.site t k)=some H := by
    obtain ⟨q,edge⟩ := of_decide_eq_true yes
    exact wires.starts _ _ q edge
  have contactHue (s : Fin 5) (no : wired s=false) : Carries F (dest s).1.val H := by
    dsimp [H]; rw [(meet s no).2,wires.hue]; exact carriesProtected F _
  have separated (s t : Fin 5) (no : wired s=false) (yes : wired t=true)
      (near : pos t=pos s-1 ∨ pos t=pos s ∨ pos t=pos s+1) : False := by
    obtain ⟨j,k,_,ij,hj,edge⟩ := link t yes
    exact RimContacts.windowNoLink C mc F frames ij own hj (contactHue s no)
      (index F long (dest s).1 (dest s).2) (pos s) (pos t) k (meet s no).1.symm near edge
  have kind (s : Fin 5) : wired s=wired (s+1) := by
    cases e : wired s <;> cases t : wired (s+1)
    · rfl
    · exact False.elim (separated s (s+1) e t (.inr (.inr (next s))))
    · exact False.elim (separated (s+1) s t e (.inl (by rw [next,add_sub_cancel_right])))
    · rfl
  have same (s : Fin 5) := alongPentagon wired kind s r
  cases root : wired r with
  | false =>
    have no (s : Fin 5) : wired s=false := (same s).trans root
    have t (s : Fin 5) : (dest s).1=(dest r).1 := by
      apply Subtype.ext
      exact RimContacts.sameCircle C mc F frames ((lengthEq F long i).symm.trans five)
        (fun eq => diff s (Subtype.ext eq)) (fun eq => diff r (Subtype.ext eq))
        (contactHue s (no s)) (contactHue r root) (pos s) (pos r) _ _
        (meet s (no s)).1.symm (meet r root).1.symm
    apply FullDirection.contacts (meet r root).1
    · intro s
      obtain ⟨j,eq⟩ := R.all (dest r).1 (dest s) (t s)
      exact ⟨j,(meet s (no s)).1.trans (congrArg R.site eq).symm⟩
    · intro s j eq
      apply F.edgeDisjoint (fun e => diff r (Subtype.ext e)) (along s)
      refine ⟨index F long (dest r).1 j,?_⟩
      have ends := Sym2.eq_iff.mp eq
      change sameEdge (F.site (dest r).1.val (index F long (dest r).1 j))
        (F.site (dest r).1.val (index F long (dest r).1 (j+1))) (f s) (f (s+1)) at ends
      rw [indexNext] at ends
      exact ends
  | true =>
    have yes (s : Fin 5) : wired s=true := (same s).trans root
    have raw {s : Fin 5} {j : O} {k} (ne : i.val≠j) (hj : Carries F j a)
        (edge : C.colour (f s) (F.site j k)=some H) : LinksTo C F i.val H (pos s) j :=
      ⟨ne,k,edge,a,own,hj⟩
    have dense (s : Fin (2*F.half i.val+1)) : ∃ j, LinksTo C F i.val H s j := by
      obtain ⟨t,rfl⟩ := pos.surjective s
      obtain ⟨j,k,_,ij,hj,edge⟩ := link t (yes t)
      exact ⟨j,raw ij hj edge⟩
    obtain ⟨j,ij,palette,all⟩ := concentrated C mc F frames i.val H (pos r) (fun s _ => dense s)
    have links (s : Fin 5) : selected j ∧ ∃ k, C.colour (f s) (F.site j k)=some H := by
      obtain ⟨t,k,st,it,ht,edge⟩ := link s (yes s)
      have eq := all (pos s) t (raw it ht edge)
      subst t; exact ⟨st,k,edge⟩
    let target : Singles F selected := ⟨j,(links r).1,singleOfSame F i.property.2 palette⟩
    have distinct : i≠target := fun e => ij (congrArg Subtype.val e)
    have endpoints (s : Fin 5) : (dest s).1=target ∧ C.colour (f s) (R.site (dest s))=some H := by
      obtain ⟨k,edge⟩ := (links s).2
      let z : Sites F (selected:=selected) := ⟨target,(index F long target).symm k⟩
      have remote : R.site z=F.site j k := congrArg (F.site j) ((index F long target).apply_symm_apply k)
      have actual : C.colour (f s) (R.site z)=some H := by rw [remote]; exact edge
      obtain ⟨b,one⟩ := wires.direct (src s) z distinct palette h actual
      have route := (P.route_iff (src s) h z).mpr ⟨distinct,Or.inr ⟨b,.edge one⟩⟩
      have eq := Option.some.inj ((used s).symm.trans route)
      rw [eq]; exact ⟨rfl,actual⟩
    have toJ : (dest r).1.val=j := congrArg Subtype.val (endpoints r).1
    have disj : i.val≠(dest r).1.val := fun e => ij (e.trans toJ)
    have pair' : SamePair F i.val (dest r).1.val := toJ ▸ palette
    apply classifyFullPentagon R C H f dest (fun _ => true) r (fun _ => rfl)
      (fun s _ => (endpoints s).2) (fun _ e => Bool.noConfusion e)
      (fun _ => ⟨target,fun s => (endpoints s).1⟩) (fun _ e => Bool.noConfusion e)
    · intro _ s k point
      exact F.colourDisjoint disj point own (carriesOfSame F own pair')
    · intro _ s p q atP atQ near
      refine gap i.val (dest r).1.val disj pair' (f s) (f (s+1))
        (R.physical (dest r).1 p) (R.physical (dest r).1 q) (along s) ?_ H ?_ ?_
      · rcases near with next' | prev
        · refine ⟨index F long (dest r).1 p,Or.inl ⟨rfl,?_⟩⟩
          rw [←next']; exact congrArg (F.site _) (indexNext F long (dest r).1 p)
        · refine ⟨index F long (dest r).1 q,Or.inr ⟨?_,rfl⟩⟩
          rw [←prev]; exact congrArg (F.site _) (indexNext F long (dest r).1 q)
      · rw [atP]; exact (endpoints s).2
      · rw [atQ]; exact (endpoints (s+1)).2
    · intro e; exact Bool.noConfusion e

open scoped Classical

def conflicts (ex : Exclusions (Sigma.fst : Sites F (selected:=selected) → _) (Doubles F selected)) :=
  optionGraph Sigma.fst (physicalSite F long) Prod.fst P.variableAt E (fun u v => ∃ d, s(u,v)∈ex.pairs d)

set_option maxHeartbeats 1000000 in
/-- Subcubicity, the density bound on every induced union and an independent
choice on the same graph of physical options. All contact, concentration and
five-spoke bounds are derived on the original framed graph. -/
theorem densityAndTransversal (mc : Maximum C) (wires : SingleWires F long C frames P)
    (ex : Exclusions (Sigma.fst : Sites F (selected:=selected) → _) (Doubles F selected))
    (actual : ∀ w, ex.atDouble w=doubleAt F long w)
    (noFive : G.CliqueFree 5) (no33 : ¬Nonempty (K33Subdivision G)) :
    let J := conflicts F long C frames P ex
    (∀ v, J.degree v≤3) ∧
      (∀ S : Finset (Singles F selected), let t := Transversal.partUnion (Sigma.fst : Sites F → _) S
        2*(J.induce (↑t : Set _)).edgeFinset.card+18*S.card≤6*t.card) ∧
      ∃ rep : Singles F selected → Sites F, (∀ i, (rep i).1=i) ∧ ∀ i j, i≠j → ¬J.Adj (rep i) (rep j) := by
  let R := rims F long C frames
  let J := conflicts F long C frames P ex
  let windows := toDoubleWindows F long C mc frames P wires.hue ex actual (by
    intro u h q edge
    obtain ⟨j,k,_,ne,shared,colour⟩ := wires.starts u h q edge
    exact ⟨j,k,ne,shared,colour⟩)
  let routes : LocalRoutes J R ex := P.localRoutes windows (fun i five _ h full v who w hit =>
    fullAt F long C frames P mc wires i five h full v who w hit)
  obtain ⟨geom,_⟩ := physicalGeometry (J:=J) R routes noFive no33
  exact ⟨geom.subcubic,PartDensity.everyUnion J Sigma.fst (controlsExist geom).some geom.subcubic,optionTransversal geom⟩

#print axioms PlanarTotal.Closure.SingleFamily.fullAt
#print axioms PlanarTotal.Closure.SingleFamily.densityAndTransversal

end PlanarTotal.Closure.SingleFamily
