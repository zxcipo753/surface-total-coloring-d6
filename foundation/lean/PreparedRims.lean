module

public import OddRimGap
public import KempeTransport
public import RimEscape
public import TriangleIsolation

@[expose] public section

namespace PlanarTotal.PreparedRims

open PlanarTotal.MaximalKempe PlanarTotal.TriangleRefill PlanarTotal.RimRotation
open PlanarTotal.RotateBlank PlanarTotal.RankedFrames PlanarTotal.RetagRotation
open PlanarTotal.TriangleIsolation PlanarTotal.OddRimGap PlanarTotal.KempeTransport
open PlanarTotal.RimEscape PlanarTotal.Closure
variable {V I : Type*} {G : SimpleGraph V} {k : ℕ}

private def flipped (a p h : Fin 6) := decide (a=p ∨ a=h)
private def nearHue (a b p h : Fin 6) := if flipped a p h then b else a
private def farHue (a b p h : Fin 6) := if flipped a p h then a else b

private theorem orientation (a b p h : Fin 6) (ab : a≠b) :
    Inactive p h (nearHue a b p h) ∨
    ((farHue a b p h=p ∧ nearHue a b p h=h) ∨ (farHue a b p h=h ∧ nearHue a b p h=p)) := by
  by_cases ap : a=p <;> by_cases ah : a=h <;> by_cases bp : b=p <;> by_cases bh : b=h <;>
    simp_all [nearHue,farHue,flipped,Inactive]

private theorem sourceOrder {a b p h : Fin 6} (ab : a≠b) (own : p=a ∨ p=b) (ha : h≠a) (hb : h≠b) :
    farHue a b p h=p ∧ Inactive p h (nearHue a b p h) := by
  rcases own with rfl|rfl <;> simp [nearHue,farHue,flipped,Inactive,ab,ab.symm,ha.symm,hb.symm]

private theorem geom (site : Fin (2*k+1) ↪ V) (n : Fin (2*k+1)) :
    shift site (n+1) (finish k)=site n ∧ shift site (n+1) (start k+1)=site (n+2) := by
  constructor
  · change site (n+1+finish k)=site n
    have e : 1+finish k=0 := (add_comm ..).trans (endStep k)
    rw [add_assoc,e,add_zero]
  · change site (n+1+(0+1))=site (n+2)
    rw [zero_add,add_assoc]
    apply congrArg (fun m => site (n+m))
    apply Fin.ext
    simp [Fin.val_add,Nat.add_mod_mod,Nat.mod_add_mod]

private theorem zeroShift (site : Fin (2*k+1) ↪ V) : shift site 0=site := by
  ext n; change site (0+n)=_; simp

private theorem triReverse {C : Partial G (Fin 6)} {u v a b} :
    Triangular C u v a b → Triangular C v u b a := fun ⟨z,x,y⟩ => ⟨z,y,x⟩

private theorem readyReverse {S : Scheme G} {p h u v} : Ready S p h u v → Ready S p h v u := by
  rintro (⟨a,b⟩|(⟨a,b⟩|⟨a,b⟩)|f|r)
  · exact .inl ⟨b,a⟩
  · exact .inr (.inl (.inr ⟨b,a⟩))
  · exact .inr (.inl (.inl ⟨b,a⟩))
  · exact .inr (.inr (.inr f))
  · exact .inr (.inr (.inl r))

/-- The plane obstructions let us protect every long blank simultaneously,
before selecting the source endpoint. A second rotation is confined to
the source triangle. The resulting escaping component and every prepared
blank refer to the same actual colouring. -/
theorem prepare [Fintype V] [DecidableEq V] [Fintype I]
    (C : Partial G (Fin 6)) (F : Family V (Fin 6) I)
    (frames : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
    (cover : ∀ x y, G.Adj x y → C.colour x y=none →
      ∃ i, sameEdge x y (F.site i (start _)) (F.site i (finish _)))
    (noFive : G.CliqueFree 5) (noUtility : ¬Nonempty (K33Subdivision G))
    (t : I) (triangle : F.half t=1) (p h : Fin 6)
    (own : p=F.first t ∨ p=F.second t) (ha : h≠F.first t) (hb : h≠F.second t) :
    ∃ (S : Scheme G) (x y z : V), Valid S ∧ (∀ w, weight S.colouring w=weight C w) ∧
      triangles S=(Finset.univ.filter fun i => F.half i=1).card ∧
      G.Adj x y ∧ S.colouring.colour x y=none ∧ ¬(bicolour S.colouring p h).Reachable x y ∧
      S.tag x y=p ∧ Inactive p h (S.tag y x) ∧
      S.colouring.colour x z=some (S.tag y x) ∧ S.colouring.colour y z=some p ∧
      ∀ u v, G.Adj u v → S.colouring.colour u v=none →
        ¬Triangular S.colouring u v (S.tag u v) (S.tag v u) → Ready S p h u v := by
  classical
  have pick (i : I) (long : 2≤F.half i) := safeSite long (F.site i) (frames i).along noFive noUtility
  let anchor (i : I) : Fin (2*F.half i+1) := if long : 2≤F.half i then (pick i long).choose+1 else 0
  let flip (i : I) := flipped (F.first i) p h
  let a (i : I) := nearHue (F.first i) (F.second i) p h
  let b (i : I) := farHue (F.first i) (F.second i) p h
  have zero : anchor t=0 := by simp [anchor,triangle]
  obtain ⟨base,_,_,baseFrames,_,_,off0,_⟩ := completeRotation C F frames cover anchor flip
  have baseT : Frame base.colouring (F.site t) (a t) (b t) := by
    simpa only [zero,zeroShift,a,b,nearHue,farHue,flip] using baseFrames t
  obtain ⟨bt,quiet⟩ := sourceOrder (F.distinct t) own ha hb
  change b t=p at bt
  change Inactive p h (a t) at quiet
  obtain ⟨n,only⟩ := escapeSite (h:=h) base.colouring (F.site t) baseT (Or.inr bt.symm)
  let chosen := Function.update anchor t n
  let site (i : I) := shift (F.site i) (chosen i)
  have rt : chosen t=n := by simp [chosen]
  have rest {i : I} (it : i≠t) : chosen i=anchor i := by simp [chosen,it]
  obtain ⟨S,valid,weights,fr,tags,count,off,blanks⟩ := completeRotation C F frames cover chosen flip
  have frame (i : I) : Frame S.colouring (site i) (a i) (b i) := fr i
  have offT (u v : V) (out : ¬OnRim (F.site t) u v) : S.colouring.colour u v=base.colouring.colour u v := by
    by_cases someRim : ∃ j, OnRim (F.site j) u v
    · obtain ⟨j,rim⟩ := someRim
      have jt : j≠t := fun eq => out (eq ▸ rim)
      have old : Frame base.colouring (site j) (a j) (b j) := by
        simpa only [site,rest jt,a,b,nearHue,farHue,flip] using baseFrames j
      exact agreeOnRim S.colouring base.colouring (site j) (frame j) old ((shiftRim ..).mpr rim)
    · have nowhere : ∀ j, ¬OnRim (F.site j) u v := fun j r => someRim ⟨j,r⟩
      exact (off _ _ nowhere).trans (off0 _ _ nowhere).symm
  let x := site t (start _)
  let y := site t (finish _)
  let z := site t (start _+1)
  have xOld : x=F.site t n := by change F.site t (chosen t+0)=_; simp [rt]
  have edge : G.Adj x y := by simpa only [x,y,endStep] using ((frame t).along (finish _)).symm
  have blank : S.colouring.colour x y=none := (S.colouring.symmetric _ _).trans (frame t).blank
  have yp : S.tag x y=p := (tags t).2.trans bt
  have xq : S.tag y x=a t := (tags t).1
  have free : Missing S.colouring (F.site t n) p :=
    xOld ▸ yp ▸ (valid x).1 y ((PlanarTotal.BlankAssignments.memBlank _).mpr ⟨edge,blank⟩)
  have noH (u v : V) (rim : OnRim (F.site t) u v) : S.colouring.colour u v≠some h := by
    intro hit
    rcases edgeCases S.colouring (site t) (frame t) ((shiftRim ..).mpr rim) with ⟨_,no⟩|left|right
    · simp [hit] at no
    · exact quiet.2 (Option.some.inj (left.symm.trans hit))
    · exact (fun hp : h=p => own.elim (fun e => ha (hp.trans e)) (fun e => hb (hp.trans e)))
        ((Option.some.inj (hit.symm.trans right)).trans bt)
  have agree (u v : V) (out : ¬OnRim (F.site t) u v) :
      (bicolour S.colouring h p).Adj u v ↔ (bicolour base.colouring h p).Adj u v := by
    simp only [bicolour,offT u v out]
  let side := (exterior base.colouring (F.site t) h p).Reachable (F.site t n)
  have closed {u v : V} (e : (bicolour S.colouring p h).Adj u v) : side u ↔ side v :=
    closedExterior base.colouring S.colouring (F.site t) h p n only agree noH free (e.elim Or.inr Or.inl)
  have separated : ¬(bicolour S.colouring p h).Reachable x y := by
    intro reached
    have inX : side x := xOld.symm ▸ (show side (F.site t n) from .rfl)
    have inY := (sameAlong side closed reached).mp inX
    have iden := only (chosen t+finish _) inY
    exact edge.ne (xOld.trans (congrArg (F.site t) iden).symm)
  refine ⟨S,x,y,z,valid,weights,count,edge,blank,separated,yp, xq.symm ▸ quiet,
    xq.symm ▸ firstExit (frame t),bt ▸ farExit (frame t) triangle,?_⟩
  have per (j : I) :
      let u := site j (start _); let v := site j (finish _)
      Triangular S.colouring u v (S.tag u v) (S.tag v u) ∨ Ready S p h u v := by
    dsimp only
    have tagsU : S.tag (site j (start _)) (site j (finish _))=b j := (tags j).2
    have tagsV : S.tag (site j (finish _)) (site j (start _))=a j := (tags j).1
    by_cases short : F.half j=1
    · left
      rw [tagsU,tagsV]
      exact (triangleAtFrame _ _ (frame j)).mpr short
    · right
      have pos := positive (frame j)
      have long : 2≤F.half j := by omega
      have jt : j≠t := fun e => short (e ▸ triangle)
      have g := geom (F.site j) (pick j long).choose
      have anchorJ : chosen j=(pick j long).choose+1 := by rw [rest jt]; simp [anchor,long]
      have gap : ¬G.Adj (site j (finish _)) (site j (start _+1)) := by
        simpa only [site,anchorJ,g.1,g.2] using (pick j long).choose_spec
      rcases orientation (F.first j) (F.second j) p h (F.distinct j) with offHue|both
      · apply Or.inr (Or.inr (Or.inl ?_))
        exact ⟨tagsV.symm ▸ offHue,site j (start _+1),tagsV.symm ▸ firstExit (frame j),gap⟩
      · apply Or.inr (Or.inl ?_)
        rw [tagsU,tagsV]; exact both
  intro u v adj none' wasNot
  obtain ⟨j,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := blanks u v adj none'
  · rcases per j with tr|ok
    · exact False.elim (wasNot (triReverse tr))
    · exact readyReverse ok
  · exact (per j).resolve_left wasNot

#print axioms PlanarTotal.PreparedRims.prepare

end PlanarTotal.PreparedRims
