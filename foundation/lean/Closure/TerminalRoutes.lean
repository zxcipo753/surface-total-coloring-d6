module

public import Closure.PhysicalOptions
public import Closure.SelectionNetwork

@[expose] public section

namespace PlanarTotal.Closure.SelectionNetwork

open SimpleGraph Finset OptionDirections PlanarTotal.PortSelection

variable {V W I X A : Type*} {G : SimpleGraph X} {owner : W → I} {m : I → Nat}

/-- Three terminal directions per option. A coincidence uses the direction
named by the other option's protected hue and leaves that terminal unwired. -/
structure Ports (R : SingleRims G owner m) (E : Pin V → Pin V → Prop) where
  variableAt : W × Fin 3 → V
  matching : Matching E
  varOwner : ∀ i j, variableAt i=variableAt j → i.1=j.1
  single : ∀ i {p q}, p.var=variableAt i → E p q → p=tip (variableAt i)
  hue : I → Fin 4
  label : ∀ i, Fin 3 ≃ {a : Fin 4 // a≠hue i}
  different : ∀ u v, owner u≠owner v → R.site u=R.site v → hue (owner u)≠hue (owner v)
  unwired : ∀ u v h, owner u≠owner v → R.site u=R.site v → (label (owner u) h).val=hue (owner v) →
    ∀ q, ¬E (tip (variableAt (u,h))) q

variable {R : SingleRims G owner m} {E : Pin V → Pin V → Prop} (P : Ports R E)

def Ports.Partner (u : W) (h : Fin 3) (w : W) : Prop := owner u≠owner w ∧
  ((R.site u=R.site w ∧ (P.label (owner u) h).val=P.hue (owner w)) ∨
    ∃ k, Trace E (tip (P.variableAt (u,h))) (tip (P.variableAt (w,k))))

private theorem firstEdge {p q : Pin V} (trace : Trace E p q) : ∃ r, E p r := by
  induction trace with
  | edge edge => exact ⟨_,edge⟩
  | snoc _ _ ih => exact ih

theorem Ports.partnerUnique {u w z : W} {h : Fin 3} (uw : P.Partner u h w) (uz : P.Partner u h z) :
    w=z := by
  obtain ⟨diffW,first⟩ := uw
  obtain ⟨diffZ,second⟩ := uz
  rcases first with ⟨siteW,hueW⟩ | ⟨i,pathW⟩ <;> rcases second with ⟨siteZ,hueZ⟩ | ⟨j,pathZ⟩
  · apply otherAtSite R.site (R.outerHue ∘ owner)
      (fun _ _ a b => R.siteHueUnique a b) siteW.symm siteZ.symm
    · exact fun e => diffW (congrArg owner e.symm)
    · exact fun e => diffZ (congrArg owner e.symm)
  · obtain ⟨q,edge⟩ := firstEdge pathZ
    exact False.elim (P.unwired _ _ _ diffW siteW hueW q edge)
  · obtain ⟨q,edge⟩ := firstEdge pathW
    exact False.elim (P.unwired _ _ _ diffZ siteZ hueZ q edge)
  · exact traceOptionUnique P.matching Prod.fst P.variableAt P.varOwner P.single pathW pathZ

noncomputable def Ports.route (u : W) (h : Fin 3) : Option W := by
  classical exact if yes : ∃ w, P.Partner u h w then some yes.choose else none

theorem Ports.route_iff (u : W) (h : Fin 3) (w : W) : P.route u h=some w ↔ P.Partner u h w := by
  classical
  by_cases yes : ∃ z, P.Partner u h z
  · simp [route,yes]
    exact ⟨fun eq => eq ▸ yes.choose_spec,fun right => P.partnerUnique yes.choose_spec right⟩
  · have absent : ¬P.Partner u h w := fun hw => yes ⟨w,hw⟩
    simp [route,yes,absent]

/-- If the terminal of an occupied direction is unwired, its destination is
the actual coincident single option carrying that direction's hue. -/
theorem Ports.meetOfUnwired (u : W) (h : Fin 3) (w : W) (hit : P.route u h=some w)
    (absent : ¬∃ q, E (tip (P.variableAt (u,h))) q) :
    R.site u=R.site w ∧ (P.label (owner u) h).val=P.hue (owner w) := by
  rcases ((P.route_iff _ _ _).mp hit).2 with contact | ⟨_,trace⟩
  · exact contact
  · exact False.elim (absent (firstEdge trace))

/-- If an original site has neither a same-site option for this direction nor
an external wire at its terminal, the computed option route is empty. -/
theorem Ports.noRoute (u : W) (h : Fin 3)
    (noMeeting : ∀ w, owner u≠owner w → R.site u=R.site w → (P.label (owner u) h).val≠P.hue (owner w))
    (noEdge : ∀ q, ¬E (tip (P.variableAt (u,h))) q) : P.route u h=none := by
  cases eq : P.route u h with
  | none => rfl
  | some w =>
    obtain ⟨diff,why⟩ := (P.route_iff _ _ _).mp eq
    rcases why with ⟨site,hue⟩ | ⟨_,path⟩
    · exact False.elim (noMeeting _ diff site hue)
    · obtain ⟨q,edge⟩ := firstEdge path; exact False.elim (noEdge q edge)

private theorem coincidence {u w : W} (different : owner u≠owner w) (same : R.site u=R.site w) :
    ∃ h, P.route u h=some w := by
  let a : {a : Fin 4 // a≠P.hue (owner u)} := ⟨P.hue (owner w),(P.different _ _ different same).symm⟩
  let h := (P.label (owner u)).symm a
  have value : (P.label (owner u) h).val=P.hue (owner w) := congrArg Subtype.val ((P.label (owner u)).apply_symm_apply a)
  exact ⟨h,(P.route_iff _ _ _).mpr ⟨different,Or.inl ⟨same,value⟩⟩⟩

private theorem traceFrom {u w : W} (different : owner u≠owner w)
    (path : Conflict E Prod.fst P.variableAt u w) : ∃ h, P.route u h=some w := by
  obtain ⟨_,⟨a,h⟩,⟨b,k⟩,p,q,trace⟩ := path
  change a=u at p; change b=w at q; subst a; subst b
  exact ⟨h,(P.route_iff _ _ _).mpr ⟨different,Or.inr ⟨k,trace⟩⟩⟩

/-- Every dart of the static conflict graph gets an ordinary option route or
an actual exclusion pair, in either orientation of the undirected edge. -/
theorem Ports.covers (ex : Exclusions owner A)
    (d : (optionGraph owner R.site Prod.fst P.variableAt E (fun u v => ∃ k, s(u,v)∈ex.pairs k)).Dart) :
    (∃ k, s(d.fst,d.snd)∈ex.pairs k) ∨ ∃ h, P.route d.fst h=some d.snd := by
  obtain ⟨_,forward | backward⟩ := (SimpleGraph.fromRel_adj _ _ _).mp d.adj
  · obtain ⟨diff,site | extra | trace⟩ := forward
    · exact Or.inr (coincidence P diff site)
    · exact Or.inl extra
    · exact Or.inr (traceFrom P diff trace)
  · obtain ⟨diff,site | extra | trace⟩ := backward
    · exact Or.inr (coincidence P diff.symm site.symm)
    · obtain ⟨k,hk⟩ := extra
      exact Or.inl ⟨k,by simpa only [Sym2.eq_swap (a:=d.fst) (b:=d.snd)] using hk⟩
    · obtain ⟨ne,i,j,hi,hj,path⟩ := trace
      exact Or.inr (traceFrom P diff.symm ⟨ne.symm,j,i,hj,hi,reverseTrace P.matching path⟩)

#print axioms PlanarTotal.Closure.SelectionNetwork.Ports.partnerUnique
#print axioms PlanarTotal.Closure.SelectionNetwork.Ports.covers

end PlanarTotal.Closure.SelectionNetwork
