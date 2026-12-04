module

public import LinkConcentration
public import MarkedRotations
public import TriangleIsolation

@[expose] public section

namespace PlanarTotal.TriangleInsertion

open PlanarTotal.MaximalKempe PlanarTotal.RimRotation PlanarTotal.RotateBlank
open PlanarTotal.RankedFrames PlanarTotal.GenuineLinks PlanarTotal.LinkConcentration
open PlanarTotal.MarkedRotations PlanarTotal.Closure.Residual
variable {V I : Type*} {G : SimpleGraph V} {F : Family V (Fin 6) I}

/-- The protected mark of one chosen rim at one physical site. -/
def At (P : Choice F) (j : I) (z : V) (a : Hue) :=
  (z=P.firstEnd j ∧ P.firstHue j=protect a) ∨ (z=P.secondEnd j ∧ P.secondHue j=protect a)

def OneAt (P : Choice F) (active : I → Prop) := ∀ {j l z a b}, active j → active l →
  At P j z a → At P l z b → a=b

def Ban (C : Partial G (Fin 6)) (P : Choice F) (active : I → Prop) (i : I)
    (s : Fin (2*F.half i+1)) (a : Hue) (h : Fin 6) :=
  ∃ j z, active j ∧ At P j z a ∧ C.colour (F.site i s) z=some h

def Blocked (P : Choice F) (active : I → Prop) (G : SimpleGraph V) (i : I) (s : Fin (2*F.half i+1)) (a : Hue) :=
  ∃ j z, active j ∧ At P j z a ∧ G.Adj (F.site i s) z

theorem protectInj : Function.Injective protect := fun _ _ same => Fin.ext (congrArg (fun c : Fin 6 => c.val) same)

theorem locate {P : Choice F} {j z a} (m : At P j z a) :
    (∃ n, F.site j n=z) ∧ Carries F j (protect a) := by
  rcases m with ⟨rfl,h⟩|⟨rfl,h⟩
  · refine ⟨⟨P.anchor j+finish _,rfl⟩,?_⟩
    unfold Choice.firstHue at h
    split at h <;> first | exact Or.inr h.symm | exact Or.inl h.symm
  · refine ⟨⟨P.anchor j+start _,rfl⟩,?_⟩
    unfold Choice.secondHue at h
    split at h <;> first | exact Or.inl h.symm | exact Or.inr h.symm

theorem marksOnOne {P : Choice F} {j x y a b} (left : At P j x a) (right : At P j y b) :
    (a=b → x=y) ∧ (a≠b → OnRim (F.site j) x y) := by
  have diff : P.firstHue j≠P.secondHue j := by
    cases h : P.reverse j <;> simp [Choice.firstHue,Choice.secondHue,h,F.distinct j,(F.distinct j).symm]
  have rim : OnRim (F.site j) (P.firstEnd j) (P.secondEnd j) := closureOn _ _
  rcases left with ⟨rfl,a'⟩|⟨rfl,a'⟩ <;> rcases right with ⟨rfl,b'⟩|⟨rfl,b'⟩
  · exact ⟨fun _ => rfl,fun ne => False.elim (ne (protectInj (a'.symm.trans b')))⟩
  · exact ⟨fun eq => False.elim (diff (a'.trans ((congrArg protect eq).trans b'.symm))),fun _ => rim⟩
  · exact ⟨fun eq => False.elim (diff (b'.trans ((congrArg protect eq.symm).trans a'.symm))),fun _ => onSymm rim⟩
  · exact ⟨fun _ => rfl,fun ne => False.elim (ne (protectInj (a'.symm.trans b')))⟩

private theorem third {k : ℕ} (tri : k=1) {s t : Fin (2*k+1)} (st : s≠t) :
    (∃ gap, ∀ w, w≠gap → w=s ∨ w=t) ∧ (s+1=t ∨ t+1=s) := by
  subst k
  exact (show ∀ s t : Fin 3, s≠t → (∃ gap, ∀ w, w≠gap → w=s ∨ w=t) ∧ (s+1=t ∨ t+1=s) by decide) s t st

/-- For a fixed ordinary link hue, all bans at a triangular source amount
to at most one (site, protected label), even if different circles can occur
at a remote physical site. Only the marks on active other circles are fixed. -/
theorem oneBanPerHue [Fintype V] [DecidableEq V] [Fintype I] (C : Partial G (Fin 6)) (mc : Maximum C)
    (F : Family V (Fin 6) I) (fr : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
    (P : Choice F) (active : I → Prop) (one : OneAt P active) (i : I) (out : ¬active i) (tri : F.half i=1)
    {a b : Hue} (ai : Carries F i (protect a)) (bi : Carries F i (protect b)) {s t h}
    (bs : Ban C P active i s a h) (bt : Ban C P active i t b h) : s=t ∧ a=b := by
  classical
  obtain ⟨j,x,jA,markX,first⟩ := bs
  obtain ⟨l,y,lA,markY,second⟩ := bt
  by_cases st : s=t
  · subst t
    have xy := C.proper first second
    exact ⟨rfl,one jA lA markX (xy ▸ markY)⟩
  obtain ⟨⟨m,rfl⟩,aj⟩ := locate markX
  obtain ⟨⟨n,rfl⟩,bl⟩ := locate markY
  have ij : i≠j := fun eq => out (eq ▸ jA)
  have il : i≠l := fun eq => out (eq ▸ lA)
  have sj : LinksTo C F i h s j := ⟨ij,m,first,protect a,ai,aj⟩
  have tl : LinksTo C F i h t l := ⟨il,n,second,protect b,bi,bl⟩
  obtain ⟨⟨gap,others⟩,next⟩ := third tri st
  obtain ⟨target,_,pair,same⟩ := concentrated C mc F fr i h gap (by
    intro w skip
    rcases others w skip with rfl|rfl
    · exact ⟨j,sj⟩
    · exact ⟨l,tl⟩)
  have ej := same s j sj
  have el := same t l tl
  subst j; subst l
  have two := marksOnOne markX markY
  by_cases ab : a=b
  · have xy := two.1 ab
    have eq := C.proper ((C.symmetric _ _).trans first) (xy ▸ (C.symmetric _ _).trans second)
    exact False.elim (st ((F.site i).injective eq))
  · have near : OnRim (F.site i) (F.site i s) (F.site i t) := by
      rcases next with e|e
      · exact ⟨s,Or.inl ⟨rfl,congrArg (F.site i) e.symm⟩⟩
      · exact ⟨t,Or.inr ⟨congrArg (F.site i) e.symm,rfl⟩⟩
    exact False.elim (noAligned C mc F fr ij pair near first second (two.2 ab))

theorem witnessed [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype I]
    (bound : ∀ x, G.degree x≤6) (S : Scheme G) (mc : Maximum S.colouring) (rank : ∀ B, Valid B → ¬Better (ranks G) B S)
    (F : Family V (Fin 6) I) (fr : ∀ i, Frame S.colouring (F.site i) (F.first i) (F.second i))
    (P : Choice F) (active : I → Prop) (i : I) (out : ¬active i) {s a} (ai : Carries F i (protect a))
    (bad : Blocked P active G i s a) : ∃ h, h<protect a ∧ ¬Carries F i h ∧ Ban S.colouring P active i s a h := by
  obtain ⟨j,z,jA,mark,edge⟩ := bad
  obtain ⟨⟨m,rfl⟩,aj⟩ := locate mark
  have ij : i≠j := fun eq => out (eq ▸ jA)
  obtain ⟨h,early,col,avoids⟩ := rankedLink bound S mc rank F fr ij ai aj s m edge
  exact ⟨h,early,avoids i s (Or.inl rfl),j,F.site j m,jA,mark,col⟩

private theorem orderCount : ∀ a b : Hue, a≠b →
    (Finset.univ.filter fun h : Fin 6 => h.val<4 ∧ h≠protect a ∧ h≠protect b).card=2 := by decide +kernel

private theorem alternatives : ∀ B : Finset (Fin 3 × Bool), B.card≤2 →
    2≤(Finset.univ.filter fun (s : Fin 3 × Fin 3) => s.1≠s.2 ∧ (s.1,false)∉B ∧ (s.2,true)∉B).card := by
  decide +kernel

/-- With colours and marks fixed on all other active circles, at least two
ordered placements on a double-protected triangle avoid all adjacency bans.
In the isolated ranked family none of the three sites lies on an active rim. -/
theorem twoDoublePlacements [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype I]
    (bound : ∀ x, G.degree x≤6) (S : Scheme G) (mc : Maximum S.colouring) (rank : ∀ B, Valid B → ¬Better (ranks G) B S)
    (F : Family V (Fin 6) I) (fr : ∀ i, Frame S.colouring (F.site i) (F.first i) (F.second i))
    (P : Choice F) (active : I → Prop) (one : OneAt P active) (i : I) (out : ¬active i) (tri : F.half i=1)
    (a b : Hue) (ab : a≠b) (ai : Carries F i (protect a)) (bi : Carries F i (protect b)) :
    let ix (n : Fin 3) := Fin.cast (show 3=2*F.half i+1 by omega) n
    ∃ u v : Fin 3 × Fin 3, u≠v ∧
      (u.1≠u.2 ∧ ¬Blocked P active G i (ix u.1) a ∧ ¬Blocked P active G i (ix u.2) b) ∧
      (v.1≠v.2 ∧ ¬Blocked P active G i (ix v.1) a ∧ ¬Blocked P active G i (ix v.2) b) := by
  classical
  let ix (n : Fin 3) := Fin.cast (show 3=2*F.half i+1 by omega) n
  let label (d : Bool) := if d then b else a
  let B := Finset.univ.filter fun pt : Fin 3 × Bool => Blocked P active G i (ix pt.1) (label pt.2)
  let palette := Finset.univ.filter fun h : Fin 6 => h.val<4 ∧ h≠protect a ∧ h≠protect b
  have own (c : Bool) : Carries F i (protect (label c)) := by cases c <;> first | exact ai | exact bi
  have possible (e : ↑B) : ∃ h : ↑palette, Ban S.colouring P active i (ix e.val.1) (label e.val.2) h.val := by
    obtain ⟨h,early,skip,ban⟩ := witnessed bound S mc rank F fr P active i out (own e.val.2) (Finset.mem_filter.mp e.property).2
    have hh : h.val<4 := lt_trans early (show (protect (label e.val.2)).val<4 from (label e.val.2).isLt)
    exact ⟨⟨h,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh,fun eq => skip (eq ▸ ai),fun eq => skip (eq ▸ bi)⟩⟩,ban⟩
  choose pick banned using possible
  have inject : Function.Injective pick := by
    intro e f eq
    obtain ⟨same,colour⟩ := oneBanPerHue S.colouring mc F fr P active one i out tri (own e.val.2) (own f.val.2)
      (banned e) (eq ▸ banned f)
    apply Subtype.ext
    have vals := congrArg (fun n : Fin (2*F.half i+1) => n.val) same
    change e.val.1.val=f.val.1.val at vals
    have indices : e.val.1=f.val.1 := Fin.ext vals
    apply Prod.ext indices
    cases de : e.val.2 <;> cases df : f.val.2 <;> simp_all [label,Ne.symm ab]
  have limit := Fintype.card_le_of_injective pick inject
  rw [Fintype.card_coe,Fintype.card_coe,show palette.card=2 from orderCount a b ab] at limit
  have opts := alternatives B limit
  obtain ⟨u,hu,v,hv,diff⟩ := Finset.one_lt_card.mp (show 1<_ from opts)
  refine ⟨u,v,diff,?_,?_⟩
  · simpa [B,label,ix] using (Finset.mem_filter.mp hu).2
  · simpa [B,label,ix] using (Finset.mem_filter.mp hv).2

#print axioms PlanarTotal.TriangleInsertion.oneBanPerHue
#print axioms PlanarTotal.TriangleInsertion.twoDoublePlacements

/-- If a fixed protected hue is blocked at all three sites of a triangular
source, three distinct earlier ordinary hues witness those three bans. -/
theorem blockedSingle [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype I]
    (bound : ∀ x, G.degree x≤6) (S : Scheme G) (mc : Maximum S.colouring) (rank : ∀ B, Valid B → ¬Better (ranks G) B S)
    (F : Family V (Fin 6) I) (fr : ∀ i, Frame S.colouring (F.site i) (F.first i) (F.second i))
    (P : Choice F) (active : I → Prop) (one : OneAt P active) (i : I) (out : ¬active i) (tri : F.half i=1)
    (a : Hue) (ai : Carries F i (protect a)) (all : ∀ n, Blocked P active G i n a) :
    a.val=3 ∧ ∃ f : Fin (2*F.half i+1) ↪ Fin a.val,
      ∀ n, Ban S.colouring P active i n a ⟨(f n).val,by have := (f n).isLt; have := a.isLt; omega⟩ := by
  classical
  have possible (n : Fin (2*F.half i+1)) : ∃ d : Fin a.val,
      Ban S.colouring P active i n a ⟨d.val,by have := d.isLt; have := a.isLt; omega⟩ := by
    obtain ⟨h,early,_,ban⟩ := witnessed bound S mc rank F fr P active i out ai (all n)
    exact ⟨⟨h.val,early⟩,ban⟩
  choose f each using possible
  have inj : Function.Injective f := by
    intro n m same
    have colour : (⟨(f n).val,by have := (f n).isLt; have := a.isLt; omega⟩ : Fin 6)=
        ⟨(f m).val,by have := (f m).isLt; have := a.isLt; omega⟩ := Fin.ext (congrArg (fun d : Fin a.val => d.val) same)
    exact (oneBanPerHue S.colouring mc F fr P active one i out tri ai ai (each n) (colour ▸ each m)).1
  have size := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin,tri] at size
  exact ⟨by have := a.isLt; omega,⟨f,inj⟩,each⟩

#print axioms PlanarTotal.TriangleInsertion.blockedSingle

end PlanarTotal.TriangleInsertion
