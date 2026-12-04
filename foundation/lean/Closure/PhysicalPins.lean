module

public import CriticalSelection

@[expose] public section

namespace PlanarTotal.Closure.PhysicalPins

open SimpleGraph MaximalKempe RimRotation RotateBlank GenuineLinks BlankAssignments
open CriticalFamily CriticalPrograms CriticalSelection SingleFamily AuxiliaryPrograms
open PortSelection Residual
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} (K : Configuration G)

private abbrev End := Singles K.family (Selected K) ⊕ DoubleSites K.family (selected:=Selected K)
private abbrev Starts := (d : Doubles K.family (Selected K)) → DoublePlan.Coord K.family d

private def owner (s : Assignment K) : End K → Index K.scheme.colouring
  | .inl i => (s.rep i).1.val
  | .inr u => u.1.val

private def coord (s : Assignment K) : (e : End K) → Fin (2*K.family.half (owner K s e)+1)
  | .inl i => index K.family (singleLong K) (s.rep i).1 (s.rep i).2
  | .inr u => u.2

private def point (s : Assignment K) (e : End K) := K.family.site (owner K s e) (coord K s e)

private def colour (s : Assignment K) : End K → Fin 4
  | .inl i => protectedHue K.family (s.rep i).1
  | .inr u => protectedPair K.family u.1 (labelOf K.family s.value u.1 u.2)

private def used (startAt : Starts K) : End K → Prop
  | .inl _ => True
  | .inr u => u.2=startAt u.1 ∨ u.2=startAt u.1+1

private theorem locate (s : Assignment K) (startAt : Starts K) {x a}
    (mark : PhysicalReadout.Mark K.family (singleLong K) s.rep (labelOf K.family s.value) startAt x a) :
    ∃ e, used K startAt e ∧ point K s e=x ∧ colour K s e=a := by
  rcases mark with ⟨i,atI,hue⟩|⟨d,n,atN,site,hue⟩
  · exact ⟨.inl i,trivial,atI.symm,(congrArg (protectedHue K.family) (s.belongs i).1).trans hue.symm⟩
  · exact ⟨.inr ⟨d,n⟩,atN,site.symm,hue.symm⟩

private theorem carries (s : Assignment K) (e : End K) :
    Carries K.family (owner K s e) (protect (colour K s e)) := by
  cases e with
  | inl i => exact carriesProtected K.family (s.rep i).1
  | inr u => exact carriesPair K.family u.1 _

private theorem sameCircle (s : Assignment K) (startAt : Starts K)
    (unlike : ∀ d, labelOf K.family s.value d (startAt d)≠labelOf K.family s.value d (startAt d+1))
    {e f : End K} (ue : used K startAt e) (uf : used K startAt f)
    (same : owner K s e=owner K s f) (hue : colour K s e=colour K s f) : point K s e=point K s f := by
  rcases e with i|⟨d,n⟩ <;> rcases f with j|⟨c,m⟩
  · have eq : i=j := (s.belongs i).1.symm.trans ((Subtype.ext same).trans (s.belongs j).1)
    cases eq; rfl
  · exact False.elim (distinctTypes K.family (s.rep i).1 c same)
  · exact False.elim (distinctTypes K.family (s.rep j).1 d same.symm)
  · have eq : d=c := Subtype.ext same
    subst c
    exact congrArg (K.family.site d.val)
      (CriticalSelection.sameEnd K.family d (labelOf K.family s.value d) _ n m (unlike d) ue uf hue)

private theorem outsidePair (d : Doubles K.family (Selected K)) {h : Fin 4}
    (outside : ¬Carries K.family d.val (protect h)) :
    ∃ t : Bool, (complementary K.family d).val t=h := by
  let a := protectedPair K.family d
  let b := (complementary K.family d).val
  have different (v : Bool) : h≠a v := fun eq => outside (eq ▸ carriesPair K.family d _)
  have all : ∀ p q r t z : Fin 4, p≠q → r≠t → r≠p → r≠q → t≠p → t≠q →
      z≠p → z≠q → r=z ∨ t=z := by decide +kernel
  have cover := all (a false) (a true) (b false) (b true) h
    (fun eq => Bool.false_ne_true (a.injective eq)) (fun eq => Bool.false_ne_true (b.injective eq))
    ((complementary K.family d).property _ _) ((complementary K.family d).property _ _)
    ((complementary K.family d).property _ _) ((complementary K.family d).property _ _) (different _) (different _)
  exact cover.elim (fun eq => ⟨false,eq⟩) (fun eq => ⟨true,eq⟩)

private noncomputable abbrev table :=
  incidence K.family (singleLong K) K.scheme.colouring K.frames (Channel K.family (selected:=Selected K))

private theorem enabled (s : Assignment K) (startAt : Starts K)
    (unoccupied : ∀ d n, n=startAt d ∨ n=startAt d+1 →
      DoublePlan.Available K.family (singleLong K) d s.rep n)
    (e : End K) (atEnd : used K startAt e) (h : Fin 4) (outside : ¬Carries K.family (owner K s e) (protect h)) :
    let row : CirclePorts.Entry V (Index K.scheme.colouring) := ⟨point K s e,owner K s e,h,colour K s e⟩
    ∃ p, (table K).read p=some row ∧
      CirclePorts.Present (table K) (selectedAt (F:=K.family) (long:=singleLong K) s.rep) row ∧
      s.value p.var=p.val := by
  classical
  dsimp only
  rcases e with i|⟨d,n⟩
  · let u := s.rep i
    have diff : h≠protectedHue K.family u.1 := fun eq => outside (eq ▸ carriesProtected K.family u.1)
    let k := (singleDir K.family u.1).symm ⟨h,diff⟩
    have dir : (singleDir K.family u.1 k).val=h :=
      congrArg Subtype.val ((singleDir K.family u.1).apply_symm_apply ⟨h,diff⟩)
    refine ⟨tip (terminalVar K.family (u,k)),?_,Or.inl ?_,s.terminals u k ⟨i,rfl⟩⟩
    · change some (CirclePorts.Entry.mk _ _ (singleDir K.family u.1 k).val _) = some ⟨_,_,h,_⟩
      rw [dir]
      rfl
    · exact (s.belongs i).2.trans (congrArg (fun j : Singles K.family (Selected K) => some j.val) (s.belongs i).1.symm)
  · obtain ⟨t,dir⟩ := outsidePair K d outside
    let b := labelOf K.family s.value d n
    let p : Pin (Var K.family (selected:=Selected K)) := ⟨.inl (.inr ⟨d,n⟩),t,b⟩
    refine ⟨p,?_,Or.inr ⟨?_,?_⟩,rfl⟩
    · change some (CirclePorts.Entry.mk _ _ ((complementary K.family d).val t) _) = some ⟨_,_,h,_⟩
      rw [dir]
      rfl
    · have clear : ¬∃ i, physicalSite K.family (singleLong K) (s.rep i)=K.family.site d.val n :=
        fun ⟨i,eq⟩ => unoccupied d n atEnd i eq
      change selectedAt (F:=K.family) (long:=singleLong K) s.rep (K.family.site d.val n)=none
      simp [selectedAt,clear]
    · let pair := protectedPair K.family d
      exact ⟨pair false,pair true,fun eq => Bool.false_ne_true (pair.injective eq),
        carriesPair K.family d _,carriesPair K.family d _⟩

/-- Protected marks of the same colour form an independent set in the
original graph, using the one representative selection and assignment
that generated all the double edges. -/
theorem independent [DecidableEq V] [DecidableRel G.Adj] (bound : ∀ v, G.degree v≤6)
    (s : Assignment K) (startAt : (d : Doubles K.family (Selected K)) → DoublePlan.Coord K.family d)
    (chosen : ∀ d, labelOf K.family s.value d (startAt d)≠labelOf K.family s.value d (startAt d+1) ∧
      DoublePlan.Available K.family (singleLong K) d s.rep (startAt d) ∧
      DoublePlan.Available K.family (singleLong K) d s.rep (startAt d+1))
    {x y : V} {a : Fin 4}
    (left : PhysicalReadout.Mark K.family (singleLong K) s.rep (labelOf K.family s.value) startAt x a)
    (right : PhysicalReadout.Mark K.family (singleLong K) s.rep (labelOf K.family s.value) startAt y a) :
    ¬G.Adj x y := by
  intro adjacent
  obtain ⟨e,ue,xp,he⟩ := locate K s startAt left
  obtain ⟨f,uf,yp,hf⟩ := locate K s startAt right
  have sameHue := he.trans hf.symm
  have edge : G.Adj (point K s e) (point K s f) := by rwa [xp,yp]
  by_cases same : owner K s e=owner K s f
  · exact edge.ne (sameCircle K s startAt (fun d => (chosen d).1) ue uf same sameHue)
  have ce := carries K s e
  have cf : Carries K.family (owner K s f) (protect (colour K s e)) := sameHue ▸ carries K s f
  obtain ⟨k,lower,link,avoids⟩ := rankedLink bound K.scheme K.maximal K.ranked K.family K.frames
    same ce cf (coord K s e) (coord K s f) edge
  let h : Fin 4 := ⟨k.val,lt_trans lower (colour K s e).isLt⟩
  have lift : protect h=k := Fin.ext rfl
  have outsideE : ¬Carries K.family (owner K s e) (protect h) := by
    rw [lift]; exact avoids _ (coord K s e) (.inl rfl)
  have outsideF : ¬Carries K.family (owner K s f) (protect h) := by
    rw [lift]; exact avoids _ (coord K s f) (.inr rfl)
  have free (d) (n) (atEnd : n=startAt d ∨ n=startAt d+1) :
      DoublePlan.Available K.family (singleLong K) d s.rep n := by
    rcases atEnd with rfl|rfl
    · exact (chosen d).2.1
    · exact (chosen d).2.2
  obtain ⟨p,rp,liveP,setP⟩ := enabled K s startAt free e ue h outsideE
  obtain ⟨q,rq,liveQ,setQ⟩ := enabled K s startAt free f uf h outsideF
  have genuine : OffLink K.family K.scheme.colouring h (point K s e) (point K s f) :=
    ⟨lift.symm ▸ link,offEveryRim K.scheme.colouring K.maximal K.family K.frames same ce cf
      (coord K s e) (coord K s f) edge⟩
  exact s.genuine p q ⟨_,_,rp,rq,liveP,liveQ,same,rfl,sameHue,genuine⟩ ⟨setP,setQ⟩

#print axioms PlanarTotal.Closure.PhysicalPins.independent

end PlanarTotal.Closure.PhysicalPins
