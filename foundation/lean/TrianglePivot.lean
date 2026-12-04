module

public import RankedFrames

@[expose] public section

namespace PlanarTotal.TrianglePivot

open PlanarTotal.MaximalKempe PlanarTotal.TriangleRefill PlanarTotal.BlankAssignments PlanarTotal.RankedFrames
variable {V K : Type*} {G : SimpleGraph V}

private noncomputable def erase (C : Partial G K) (u v : V) : Partial G K := by
  classical
  refine { colour := fun i j => if sameEdge u v i j then none else C.colour i j
           symmetric := ?_, supported := ?_, proper := ?_ }
  · intro i j
    simp only [propext (sameSymm u v i j),C.symmetric i j]
  · intro x y c e
    split at e
    · contradiction
    · exact C.supported e
  · intro x y z c e f
    split at e
    · contradiction
    split at f
    · contradiction
    exact C.proper e f

/-- Pivot one existing edge of hue h at y onto the blank xy. -/
structure Pivot [Fintype V] (C D : Partial G K) (x y t : V) (h : K) : Prop where
  move : ∀ i j, (sameEdge x y i j → D.colour i j=some h) ∧
    (sameEdge y t i j → D.colour i j=none) ∧
    (¬sameEdge x y i j → ¬sameEdge y t i j → D.colour i j=C.colour i j)
  rank : ∀ w, weight D w=weight C w
  released : Missing D t h

theorem pivotEdge [Fintype V] (C : Partial G K) {x y t : V} {h : K}
    (xy : G.Adj x y) (blank : C.colour x y=none) (free : Missing C x h)
    (yt : C.colour y t=some h) : ∃ D, Pivot C D x y t h := by
  classical
  have tx : t≠x := fun e => free y ((C.symmetric x y).trans (e ▸ yt))
  have ty : t≠y := (C.supported yt).ne.symm
  let B := erase C y t
  have erased (i j) (e : sameEdge y t i j) : B.colour i j=none := by simp [B,erase,e]
  have both : Missing B y h ∧ Missing B t h := by
    have left : Missing B y h := by
      intro s hit
      change (if sameEdge y t y s then none else C.colour y s)=some h at hit
      split at hit
      · contradiction
      · rename_i outside
        exact outside (Or.inl ⟨rfl,C.proper hit yt⟩)
    have right : Missing B t h := by
      intro s hit
      change (if sameEdge y t t s then none else C.colour t s)=some h at hit
      split at hit
      · contradiction
      · rename_i outside
        exact outside (Or.inr ⟨rfl,C.proper hit ((C.symmetric _ _).trans yt)⟩)
    exact ⟨left,right⟩
  have clear : Missing B x h := by
    intro s hit
    change (if sameEdge y t x s then none else C.colour x s)=some h at hit
    split at hit
    · contradiction
    · exact free s hit
  let D := paintEdge B xy h clear both.1
  have disjoint {i j} (a : sameEdge x y i j) (b : sameEdge y t i j) : False := by
    have n := xy.ne
    rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases b with ⟨_,_⟩|⟨_,_⟩ <;> grind
  refine ⟨D,?_,?_,?_⟩
  · intro i j
    exact ⟨fun e => by simp [D,paintEdge,e],fun e => by
      have skip : ¬sameEdge x y i j := fun a => disjoint a e
      simp [D,paintEdge,skip,erased _ _ e],
      fun a b => by simp [D,paintEdge,B,erase,a,b]⟩
  · intro w
    have outside : ¬sameEdge y t x y := fun e => disjoint (Or.inl ⟨rfl,rfl⟩) e
    have oldBlank : B.colour x y=none := by simp [B,erase,outside,blank]
    have liftBlank := erased y t (Or.inl ⟨rfl,rfl⟩)
    let old := paintEdge B (C.supported yt) h both.1 both.2
    have equal (i j) : old.colour i j=C.colour i j := by
      by_cases e : sameEdge y t i j
      · have was : C.colour i j=some h := by
          rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact yt
          · exact (C.symmetric _ _).trans yt
        simp [old,paintEdge,e,was]
      · simp [old,paintEdge,B,erase,e]
    have oldW : weight old w=weight C w := by simp [weight,equal]
    exact (weightPaint B xy h clear both.1 oldBlank w).trans
      ((weightPaint B (C.supported yt) h both.1 both.2 liftBlank w).symm.trans oldW)
  · intro s bad
    have outside : ¬sameEdge x y t s := fun e => e.elim (fun l => tx l.1) (fun l => ty l.1)
    exact both.2 s (by simpa [D,paintEdge,outside] using bad)

private theorem origin [Fintype V] {C D : Partial G K} {x y t i j : V} {h c : K}
    (move : Pivot C D x y t h) (hit : D.colour i j=some c) :
    C.colour i j=some c ∨ (sameEdge x y i j ∧ c=h) := by
  classical
  by_cases a : sameEdge x y i j
  · exact Or.inr ⟨a,Option.some.inj (hit.symm.trans ((move.move i j).1 a))⟩
  by_cases b : sameEdge y t i j
  · rw [(move.move i j).2.1 b] at hit; contradiction
  · exact Or.inl ((move.move i j).2.2 a b ▸ hit)

private def TriAt [Fintype V] (S : Scheme G) (x y : V) := G.Adj x y ∧ S.colouring.colour x y=none ∧
  Triangular S.colouring x y (S.tag x y) (S.tag y x)

private noncomputable def raw [Fintype V] (S : Scheme G) : Finset (V×V) := by
  classical exact Finset.univ.filter fun e => Fintype.equivFin V e.1 < Fintype.equivFin V e.2 ∧ TriAt S e.1 e.2

private theorem rawCount [Fintype V] (S : Scheme G) : (raw S).card=triangles S := by
  classical
  let set := Finset.univ.filter fun i : Index S.colouring =>
    Triangular S.colouring i.1.1 i.1.2 (S.tag i.1.1 i.1.2) (S.tag i.1.2 i.1.1)
  let em : Index S.colouring ↪ V×V := ⟨Subtype.val,Subtype.val_injective⟩
  have eq : raw S=set.map em := by
    ext e
    rw [Finset.mem_map]
    constructor
    · intro h
      obtain ⟨order,adj,blank,tr⟩ := (Finset.mem_filter.mp h).2
      exact ⟨⟨e,adj,blank,order⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,tr⟩,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.2.2.2,i.2.1,i.2.2.1,(Finset.mem_filter.mp hi).2⟩
  rw [eq,Finset.card_map]; rfl

private theorem triSymm [Fintype V] (S : Scheme G) {a b : V} (h : TriAt S a b) : TriAt S b a := by
  obtain ⟨adj,blank,z,l,r⟩ := h
  exact ⟨adj.symm,(S.colouring.symmetric b a).trans blank,z,r,l⟩

private theorem strictDrop [Fintype V] (S T : Scheme G) {x y : V} (old : TriAt S x y) (removed : ¬TriAt T x y)
    (noNew : ∀ i j, TriAt T i j → TriAt S i j) : triangles T < triangles S := by
  classical
  rw [←rawCount,←rawCount]
  apply Finset.card_lt_card
  have sub : raw T ⊆ raw S := by
    intro e he
    obtain ⟨ord,tri⟩ := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ord,noNew _ _ tri⟩
  refine lt_of_le_of_ne sub ?_
  intro equal
  have opposite : Fintype.equivFin V x ≠ Fintype.equivFin V y := (Fintype.equivFin V).injective.ne old.1.ne
  rcases lt_or_gt_of_ne opposite with f|b
  · have inS : (x,y)∈raw S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,f,old⟩
    exact removed ((Finset.mem_filter.mp (equal.symm ▸ inS)).2.2)
  · have inS : (y,x)∈raw S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,triSymm S old⟩
    exact removed (triSymm T ((Finset.mem_filter.mp (equal.symm ▸ inS)).2.2))

#print axioms PlanarTotal.TrianglePivot.pivotEdge


/-- If h is missing at x, only a reservation of h at x or an opposite
reservation of h on a blank at y can obstruct this pivot. The constructed
competitor has a globally valid tag table and strictly fewer triangles. -/
theorem pivotDecreases [Fintype V] [DecidableEq V] (S : Scheme G) (valid : Valid S) (maximal : Maximum S.colouring)
    {x y z : V} (edge : G.Adj x y) (blank : S.colouring.colour x y=none)
    (xz : S.colouring.colour x z=some (S.tag y x)) (yz : S.colouring.colour y z=some (S.tag x y))
    (h : Fin 6) (hx : Missing S.colouring x h)
    (localFree : ∀ u∈blankN S.colouring x, S.tag x u≠h)
    (farFree : ∀ u∈blankN S.colouring y, S.tag u y≠h) :
    ∃ T : Scheme G, Valid T ∧ (∀ w, weight T.colouring w=weight S.colouring w) ∧ triangles T<triangles S := by
  classical
  let C := S.colouring
  have yxBlank := (C.symmetric y x).trans blank
  have xyBlank := (memBlank C).mpr ⟨edge,blank⟩
  obtain ⟨t,yt⟩ : ∃ t, C.colour y t=some h := by
    by_contra! none
    exact noCommonMissing C maximal edge blank h hx none
  have tx : t≠x := fun e => hx y ((C.symmetric _ _).trans (e ▸ yt))
  have ty : t≠y := (C.supported yt).ne.symm
  have tz : t≠z := fun e => (localFree y xyBlank) (Option.some.inj ((e ▸ yt).symm.trans yz)).symm
  have xne := edge.ne
  have yne := (C.supported yz).ne
  have xzNe := (C.supported xz).ne
  obtain ⟨D,move⟩ := pivotEdge C edge blank hx yt
  let prev (u v : V) := if u=y then Equiv.swap x t v else v
  let T : Scheme G := ⟨D,fun u v => if u=t ∧ v=y then h else S.tag u (prev u v)⟩
  have unchanged {u v : V} (a : ¬sameEdge x y u v) (b : ¬sameEdge y t u v) : prev u v=v := by
    by_cases ey : u=y
    · subst u
      have nt : v≠t := fun eq => b (Or.inl ⟨rfl,eq⟩)
      have nx : v≠x := fun eq => a (Or.inr ⟨rfl,eq⟩)
      simp [prev,Equiv.swap_apply_of_ne_of_ne nx nt]
    · simp [prev,ey]
  have ordinary {u v : V} (a : ¬sameEdge x y u v) (b : ¬sameEdge y t u v) : T.tag u v=S.tag u v := by
    have notNew : ¬(u=t ∧ v=y) := fun eq => b (Or.inr eq)
    simp [T,notNew,unchanged a b]
  have oldPort {u v : V} (new' : v∈blankN D u) (notFresh : ¬(u=t ∧ v=y)) : prev u v∈blankN C u := by
    obtain ⟨adj,none⟩ := (memBlank D).mp new'
    have a : ¬sameEdge x y u v := fun on => by rw [(move.move u v).1 on] at none; contradiction
    by_cases b : sameEdge y t u v
    · rcases b with ⟨ey,et⟩|e
      · subst u; subst v
        simpa [prev] using (show x∈blankN C y from (memBlank C).mpr ⟨edge.symm,yxBlank⟩)
      · exact False.elim (notFresh e)
    · rw [unchanged a b]
      exact (memBlank C).mpr ⟨adj,(move.move u v).2.2 a b ▸ none⟩
  have oldMiss {u v : V} (new' : v∈blankN D u) (notFresh : ¬(u=t ∧ v=y)) : Missing C u (T.tag u v) := by
    simpa [T,notFresh] using (valid u).1 _ (oldPort new' notFresh)
  have fresh : T.tag t y=h := by simp [T]
  have yTag : T.tag y t=S.tag y x := by simp [T,prev,ty.symm]
  have validT : Valid T := by
    intro u
    constructor
    · intro v isNew
      change v∈blankN D u at isNew
      by_cases atFresh : u=t ∧ v=y
      · obtain ⟨rfl,rfl⟩ := atFresh
        exact fresh.symm ▸ move.released
      have m := oldMiss isNew atFresh
      intro s hit
      rcases origin move hit with old|⟨on,colour⟩
      · exact m _ old
      · rcases on with ⟨rfl,_⟩|⟨rfl,_⟩
        · exact localFree _ (oldPort isNew atFresh) (by simpa [T,atFresh] using colour)
        · exact m t (colour.symm ▸ yt)
    · intro v nv w nw eq
      change v∈blankN D u at nv
      change w∈blankN D u at nw
      by_cases vf : u=t ∧ v=y
      · obtain ⟨ut,vy⟩ := vf
        subst u; subst v
        by_contra ne
        have other : ¬(t=t ∧ w=y) := fun p => ne p.2.symm
        have m := oldMiss nw other
        exact m y ((fresh.symm.trans eq) ▸ (C.symmetric t y).trans yt)
      by_cases wf : u=t ∧ w=y
      · obtain ⟨ut,wy⟩ := wf
        subst u; subst w
        have m := oldMiss nv vf
        exact False.elim (m y ((eq.trans fresh).symm ▸ (C.symmetric t y).trans yt))
      have e : S.tag u (prev u v)=S.tag u (prev u w) := by simpa [T,vf,wf] using eq
      have zEq := (valid u).2 _ (oldPort nv vf) _ (oldPort nw wf) e
      by_cases atY : u=y
      · simp [prev,atY] at zEq; exact zEq
      · simpa [prev,atY] using zEq
  have oldXY : TriAt S x y := ⟨edge,blank,z,xz,yz⟩
  have dyx : D.colour y x=some h := (move.move _ _).1 (Or.inr ⟨rfl,rfl⟩)
  have dxz : D.colour x z=some (S.tag y x) := by
    have a : ¬sameEdge x y x z := by simp [sameEdge,xne,yne.symm]
    have b : ¬sameEdge y t x z := by simp [sameEdge,xne,tx.symm]
    exact ((move.move _ _).2.2 a b).trans xz
  have noYT : ¬TriAt T y t := by
    rintro ⟨_,_,s,ys,ts⟩
    change D.colour y s=some (T.tag t y) at ys
    change D.colour t s=some (T.tag y t) at ts
    rw [fresh] at ys; rw [yTag] at ts
    have same := D.proper ys dyx
    subst s
    exact tz (D.proper ((D.symmetric _ _).trans ts) dxz)
  have oldWitness {u v s : V} (old : v∈blankN C u) (hit : D.colour u s=some (S.tag v u)) :
      C.colour u s=some (S.tag v u) := by
    rcases origin move hit with was|⟨on,eq⟩
    · exact was
    rcases on with ⟨ux,_⟩|⟨uy,_⟩
    · subst u
      obtain ⟨adj,uncol⟩ := (memBlank C).mp old
      have oldAtV := (memBlank C).mpr ⟨adj.symm,(C.symmetric v x).trans uncol⟩
      exact False.elim (noCommonMissing C maximal adj uncol h hx (eq ▸ (valid v).1 _ oldAtV))
    · subst u
      exact False.elim (farFree v old eq)
  have inherited (u v : V) (tri : TriAt T u v) : TriAt S u v := by
    by_cases b : sameEdge y t u v
    · rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact False.elim (noYT tri)
      · exact False.elim (noYT (triSymm T tri))
    obtain ⟨adj,empty,s,us,vs⟩ := tri
    change D.colour u v=none at empty
    have a : ¬sameEdge x y u v := fun on => by rw [(move.move _ _).1 on] at empty; contradiction
    have orig := (move.move u v).2.2 a b ▸ empty
    have backwards {l m} (no : ¬sameEdge l m u v) : ¬sameEdge l m v u := fun e => no ((sameSymm ..).mpr e)
    rw [ordinary (backwards a) (backwards b)] at us
    rw [ordinary a b] at vs
    exact ⟨adj,orig,s,oldWitness ((memBlank C).mpr ⟨adj,orig⟩) us,
      oldWitness ((memBlank C).mpr ⟨adj.symm,(C.symmetric _ _).trans orig⟩) vs⟩
  have gone : ¬TriAt T x y := by
    intro bad
    have newH := (move.move x y).1 (Or.inl ⟨rfl,rfl⟩)
    have stays := bad.2.1
    change D.colour x y=none at stays
    rw [newH] at stays; contradiction
  exact ⟨T,validT,move.rank,strictDrop S T oldXY gone inherited⟩

/-- In a triangle-minimizing ranked state, a missing exterior hue at x
forces one of two explicit reservations on other blank edges. -/
theorem pivotObstruction [Fintype V] [DecidableEq V] (S : Scheme G) (valid : Valid S)
    (maximal : Maximum S.colouring)
    (minimum : ∀ T : Scheme G, Valid T → (∀ w, weight T.colouring w=weight S.colouring w) → triangles S≤triangles T)
    {x y z : V} (xy : G.Adj x y) (blank : S.colouring.colour x y=none)
    (xz : S.colouring.colour x z=some (S.tag y x)) (yz : S.colouring.colour y z=some (S.tag x y))
    (h : Fin 6) (hp : h≠S.tag x y) (hx : Missing S.colouring x h) :
    (∃ u∈blankN S.colouring x, u≠y ∧ S.tag x u=h) ∨
      (∃ u∈blankN S.colouring y, u≠x ∧ S.tag u y=h) := by
  classical
  by_contra! no
  have local' u (hu : u∈blankN S.colouring x) : S.tag x u≠h := by
    by_cases eq : u=y
    · simpa [eq] using hp.symm
    · exact no.1 u hu eq
  have far' u (hu : u∈blankN S.colouring y) : S.tag u y≠h := by
    by_cases eq : u=x
    · simpa [eq] using hp.symm
    · exact no.2 u hu eq
  obtain ⟨T,vt,rank,drop⟩ := pivotDecreases S valid maximal xy blank xz yz h hx local' far'
  exact (not_lt_of_ge (minimum T vt rank)) drop

#print axioms PlanarTotal.TrianglePivot.pivotDecreases
#print axioms PlanarTotal.TrianglePivot.pivotObstruction


/-- Exchange two missing colours in the assignment at one vertex and keep
every edge colour fixed. The only possible new triangle belongs to the
other blank which formerly reserved h there. -/
theorem swapDecreases [Fintype V] [DecidableEq V] (S : Scheme G) (valid : Valid S)
    {x y z : V} (xy : G.Adj x y) (blank : S.colouring.colour x y=none)
    (xz : S.colouring.colour x z=some (S.tag y x)) (yz : S.colouring.colour y z=some (S.tag x y))
    (h : Fin 6) (hp : h≠S.tag x y) (hx : Missing S.colouring x h)
    (safe : ∀ u∈blankN S.colouring x, S.tag x u=h →
      ¬Triangular S.colouring x u (S.tag x y) (S.tag u x)) :
    ∃ T : Scheme G, Valid T ∧ T.colouring=S.colouring ∧ triangles T<triangles S := by
  classical
  let p := S.tag x y
  let perm := Equiv.swap p h
  let T : Scheme G := ⟨S.colouring, fun u v => if u=x then perm (S.tag u v) else S.tag u v⟩
  have isBlank := (memBlank S.colouring).mpr ⟨xy,blank⟩
  have freeP := (valid x).1 y isBlank
  have validT : Valid T := by
    intro u
    by_cases here : u=x
    · subst u
      constructor
      · intro v hv
        change v∈blankN S.colouring x at hv
        have old := (valid x).1 _ hv
        by_cases vp : S.tag x v=p
        · simpa [T,perm,vp] using hx
        by_cases vh : S.tag x v=h
        · simpa [T,perm,vh,p] using freeP
        · simpa [T,perm,Equiv.swap_apply_of_ne_of_ne vp vh] using old
      · intro v hv w hw eq
        exact (valid x).2 _ hv _ hw (perm.injective (by simpa only [T,ite_true] using eq))
    · simpa [T,here] using valid u
  have gone : ¬TriAt T x y := by
    rintro ⟨_,_,w,u,v⟩
    have first : S.colouring.colour x w=some (S.tag y x) := by simpa [T,xy.ne.symm] using u
    have next : S.colouring.colour y w=some h := by simpa [T,perm,p] using v
    have same := S.colouring.proper first xz
    exact hp (Option.some.inj ((same ▸ next).symm.trans yz))
  have atX {u : V} (tri : TriAt T x u) : TriAt S x u := by
    have xu := tri.1
    have cell := (memBlank S.colouring).mpr ⟨xu,tri.2.1⟩
    by_cases sameP : S.tag x u=p
    · have uy := (valid x).2 u cell y isBlank sameP
      exact False.elim (gone (uy ▸ tri))
    by_cases sameH : S.tag x u=h
    · apply False.elim (safe u cell sameH ?_)
      simpa [T,perm,p,xu.ne.symm,sameH] using tri.2.2
    · exact ⟨xu,tri.2.1,by simpa [T,perm,Equiv.swap_apply_of_ne_of_ne sameP sameH,xu.ne.symm] using tri.2.2⟩
  have noNew (u v) (tri : TriAt T u v) : TriAt S u v := by
    by_cases ux : u=x
    · subst u; exact atX tri
    by_cases vx : v=x
    · subst v; exact triSymm S (atX (triSymm T tri))
    · exact ⟨tri.1,tri.2.1,by simpa [T,ux,vx] using tri.2.2⟩
  exact ⟨T,validT,rfl,strictDrop S T ⟨xy,blank,z,xz,yz⟩ gone noNew⟩

/-- At a minimizing triangle, an exterior hue missing at its blank end
must be reserved by another blank there. Exchanging their reservations
would make that other blank triangular with the old triangle's colour. -/
theorem swapObstruction [Fintype V] [DecidableEq V] (S : Scheme G) (valid : Valid S)
    (minimum : ∀ T : Scheme G, Valid T → (∀ w, weight T.colouring w=weight S.colouring w) → triangles S≤triangles T)
    {x y z : V} (xy : G.Adj x y) (blank : S.colouring.colour x y=none)
    (xz : S.colouring.colour x z=some (S.tag y x)) (yz : S.colouring.colour y z=some (S.tag x y))
    (h : Fin 6) (hp : h≠S.tag x y) (hx : Missing S.colouring x h) :
    ∃ u∈blankN S.colouring x, u≠y ∧ S.tag x u=h ∧
      Triangular S.colouring x u (S.tag x y) (S.tag u x) := by
  classical
  by_contra! n
  have safe u (hu : u∈blankN S.colouring x) (tag : S.tag x u=h) :=
    n u hu (fun eq => hp ((eq ▸ tag).symm)) tag
  obtain ⟨T,vt,same,drop⟩ := swapDecreases S valid xy blank xz yz h hp hx safe
  exact (not_lt_of_ge (minimum T vt (fun w => congrArg (fun D => weight D w) same))) drop

#print axioms PlanarTotal.TrianglePivot.swapDecreases
#print axioms PlanarTotal.TrianglePivot.swapObstruction

/-- When a second blank at the triangle end is prepared with its opposite
exit going to v, one chord test suffices for the exchange of reservations.
The edge colouring of the whole graph is preserved. -/
theorem sharedSiteSwap [Fintype V] [DecidableEq V] (S : Scheme G) (valid : Valid S)
    {x y z u v : V} (xy : G.Adj x y) (blank : S.colouring.colour x y=none)
    (xz : S.colouring.colour x z=some (S.tag y x)) (yz : S.colouring.colour y z=some (S.tag x y))
    (xu : G.Adj x u) (blankU : S.colouring.colour x u=none) (distinct : u≠y)
    (exitU : S.colouring.colour x v=some (S.tag u x))
    (noChord : S.colouring.colour u v≠some (S.tag x y)) :
    ∃ T : Scheme G, Valid T ∧ T.colouring=S.colouring ∧ triangles T<triangles S := by
  classical
  have bu := (memBlank S.colouring).mpr ⟨xu,blankU⟩
  have by' := (memBlank S.colouring).mpr ⟨xy,blank⟩
  apply swapDecreases S valid xy blank xz yz (S.tag x u)
      (fun eq => distinct ((valid x).2 _ bu _ by' eq)) ((valid x).1 _ bu)
  intro i bi eq
  have same := (valid x).2 _ bi _ bu eq
  subst i
  exact fun tr => noChord ((triangleTest _ exitU).mp tr)

#print axioms PlanarTotal.TrianglePivot.sharedSiteSwap

/-- Count actual unoriented blanks when a recolouring removes one triangular
blank and every triangle in its output was already counted in the input. -/
theorem dropAtBlank [Fintype V] (S T : Scheme G) {x y : V}
    (edge : G.Adj x y) (blank : S.colouring.colour x y=none)
    (old : Triangular S.colouring x y (S.tag x y) (S.tag y x))
    (gone : ¬Triangular T.colouring x y (T.tag x y) (T.tag y x))
    (noNew : ∀ i j, G.Adj i j → T.colouring.colour i j=none →
      Triangular T.colouring i j (T.tag i j) (T.tag j i) →
      S.colouring.colour i j=none ∧ Triangular S.colouring i j (S.tag i j) (S.tag j i)) :
    triangles T<triangles S :=
  strictDrop S T ⟨edge,blank,old⟩ (fun tri => gone tri.2.2)
    (fun i j tri => ⟨tri.1,noNew i j tri.1 tri.2.1 tri.2.2⟩)

#print axioms PlanarTotal.TrianglePivot.dropAtBlank

end PlanarTotal.TrianglePivot
