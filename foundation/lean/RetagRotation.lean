module

public import RankedFrames

@[expose] public section

namespace PlanarTotal.RetagRotation

open PlanarTotal.MaximalKempe PlanarTotal.TriangleRefill PlanarTotal.RimRotation
open PlanarTotal.RotateBlank PlanarTotal.BlankAssignments PlanarTotal.RankedFrames
variable {V K I : Type*} {G : SimpleGraph V} {k : ℕ}

theorem shiftRim (site : Fin (2*k+1) ↪ V) (r : Fin (2*k+1)) (x y : V) :
    OnRim (shift site r) x y ↔ OnRim site x y := by
  constructor
  · rintro ⟨i,h⟩
    refine ⟨r+i,?_⟩
    change sameEdge (site (r+i)) (site (r+(i+1))) x y at h
    rwa [add_assoc]
  · rintro ⟨i,h⟩
    refine ⟨i-r,?_⟩
    change sameEdge (site (r+(i-r))) (site (r+(i-r+1))) x y
    have eq : r+(i-r)=i := by abel
    rwa [←add_assoc r (i-r) 1,eq]

private theorem leftLayer (site : Fin (2*k+1) ↪ V) (j : ℕ) (hj : j<2*k) (off : Bool)
    (parity : j%2=off.toNat) :
    (site ⟨j,by omega⟩,site ⟨j+1,by omega⟩)∈layer site off := by
  refine leg.mpr ⟨⟨j/2,by omega⟩,false,congrArg site (Fin.ext ?_),congrArg site (Fin.ext ?_)⟩ <;>
    simp only [index,Bool.toNat_false,Bool.not_false,Bool.toNat_true,Nat.add_zero] <;> omega

private theorem rotatedFrame [Fintype V] [DecidableEq V] (C : Partial G K)
    (site : Fin (2*k+1) ↪ V) {a b : K} (ab : a≠b) (frame : Frame C site a b)
    (r : Fin (2*k+1)) (rev : Bool) :
    let l := if rev then b else a
    let m := if rev then a else b
    ∃ D : Partial G K, Frame D (shift site r) l m ∧
      Assigned D (shift site r (finish k)) (shift site r (start k)) l m ∧
      (∀ x y, ¬OnRim site x y → D.colour x y=C.colour x y) ∧ (∀ w, weight D w=weight C w) ∧
      ∀ x y, OnRim site x y → ∀ c, D.colour x y=some c → c=a ∨ c=b := by
  classical
  obtain ⟨D,put,off,size,hues,eval⟩ := rotateFrameExplicit C site ab frame r rev
  refine ⟨D,⟨?_,put.blank,?_,?_⟩,put,off,size,?_⟩
  · intro i
    change G.Adj (site (r+i)) (site (r+(i+1)))
    rw [←add_assoc]; exact frame.along _
  · intro j hj
    rw [eval]
    by_cases even : j%2=0
    · have hit := leftLayer (shift site r) j hj false (by simpa using even)
      have no : (shift site r ⟨j,by omega⟩,shift site r ⟨j+1,by omega⟩) ∉ layer (shift site r) true := disjointLegs hit
      simp [even,hit,no]
    · have hit := leftLayer (shift site r) j hj true (by simp; omega)
      simp [even,hit]
  · intro i t h
    apply (shiftRim site r _ _).mpr
    by_contra notOn
    rw [off _ _ notOn] at h
    apply notOn (frame.covers (r+i) t ?_)
    change C.colour (site (r+i)) t = _ ∨ C.colour (site (r+i)) t = _ at h
    cases rev <;> simp at h <;> tauto
  · intro x y h c hit
    have facts := hues x y h
    rw [hit] at facts
    cases rev <;> simp at facts <;> tauto

private def turned (F : Family V K I) (r : (i : I) → Fin (2*F.half i+1)) (rev : I → Bool) :
    Family V K I where
  half := F.half
  site i := shift (F.site i) (r i)
  first i := if rev i then F.second i else F.first i
  second i := if rev i then F.first i else F.second i
  distinct i := by cases rev i <;> simp [F.distinct i,(F.distinct i).symm]
  edgeDisjoint := by
    intro i j ij x y h eq
    exact F.edgeDisjoint ij ((shiftRim _ _ _ _).mp h) ((shiftRim _ _ _ _).mp eq)
  colourDisjoint := by
    intro i j ij l m eq c a b
    apply F.colourDisjoint ij (show F.site i (r i+l)=F.site j (r j+m) from eq) (c:=c)
    · cases h : rev i <;> simp [h] at a <;> tauto
    · cases h : rev j <;> simp [h] at b <;> tauto

/-- The whole family retains its alternating paths after simultaneous rotation.
Both the assigned blank ends and every edge of every new frame are recovered. -/
private theorem rotateWithFrames [Fintype V] [DecidableEq V] [Fintype I]
    (C : Partial G K) (F : Family V K I) (frames : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
    (r : (i : I) → Fin (2*F.half i+1)) (rev : I → Bool) :
    let A := turned F r rev
    ∃ D : Partial G K, (∀ i, Frame D (A.site i) (A.first i) (A.second i)) ∧
      (∀ i, Request F D i (r i) (rev i)) ∧ (∀ w, weight D w=weight C w) ∧
      ∀ s t, (∀ i, ¬OnRim (F.site i) s t) → D.colour s t=C.colour s t := by
  classical
  let A := turned F r rev
  have run (S : Finset I) : ∃ D : Partial G K,
      (∀ j∉S, Frame D (F.site j) (F.first j) (F.second j)) ∧
      (∀ j∈S, Frame D (A.site j) (A.first j) (A.second j) ∧ Request F D j (r j) (rev j)) ∧
      (∀ w, weight D w=weight C w) ∧
      ∀ s t, (∀ i∈S, ¬OnRim (F.site i) s t) → D.colour s t=C.colour s t := by
    induction S using Finset.induction_on with
    | empty => exact ⟨C,fun j _ => frames j,by simp,fun _ => rfl,fun _ _ _ => rfl⟩
    | insert i S hi ih =>
      obtain ⟨B,wait,done',size,exterior⟩ := ih
      obtain ⟨D,current,put,off,rank,palette⟩ := rotatedFrame B (F.site i) (F.distinct i) (wait i hi) (r i) (rev i)
      have offA (s t) (n : ¬OnRim (A.site i) s t) := off s t (fun h => n ((shiftRim _ _ _ _).mpr h))
      have colA (s t) (on : OnRim (A.site i) s t) (c : K) (hit : D.colour s t=some c) :
          c=A.first i ∨ c=A.second i := by
        have old := palette s t ((shiftRim _ _ _ _).mp on) c hit
        cases h : rev i <;> simp [A,turned,h] <;> tauto
      refine ⟨D,?_,?_,fun w => (rank w).trans (size w),?_⟩
      · intro j outside
        have ne : i≠j := fun e => outside (e ▸ Finset.mem_insert_self ..)
        exact (otherCircles B D F ne off palette).1 (wait j (fun hj => outside (Finset.mem_insert_of_mem hj)))
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|old
        · exact ⟨current,put⟩
        · have ne : i≠j := fun eq => hi (eq ▸ old)
          exact ⟨(otherCircles B D A ne offA colA).1 (done' j old).1,
                 (otherCircles B D F ne off palette).2 _ _ (done' j old).2⟩
      · intro s t clear
        exact (off s t (clear i (Finset.mem_insert_self ..))).trans
          (exterior s t (fun j hj => clear j (Finset.mem_insert_of_mem hj)))
  obtain ⟨D,_,done',rank,off⟩ := run Finset.univ
  exact ⟨D,fun i => (done' i (Finset.mem_univ _)).1,fun i => (done' i (Finset.mem_univ _)).2,
    rank,fun s t n => off s t (fun i _ => n i)⟩

private def lastSite (F : Family V K I) (i : I) : V := F.site i (finish _)
private def firstSite (F : Family V K I) (i : I) : V := F.site i (start _)

private def owns (F : Family V K I) (i : I) (x y : V) := sameEdge (lastSite F i) (firstSite F i) x y

private theorem onOwned (F : Family V K I) {i : I} {x y : V} (o : owns F i x y) : OnRim (F.site i) x y := by
  refine ⟨finish _,?_⟩
  rwa [endStep]

private theorem uniqueOwner (F : Family V K I) {i j : I} {x y : V} (o : owns F i x y) (p : owns F j x y) : i=j :=
  by_contra fun ne => F.edgeDisjoint ne (onOwned F o) (onOwned F p)

private theorem symEdge {a b x y : V} (o : sameEdge a b x y) : s(a,b)=s(x,y) := by
  rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact Sym2.eq_swap

private theorem tagTriangle (C : Partial G K) {a b : K} {x y : V} :
    Triangular C x y a b ↔ Triangular C y x b a := by
  constructor <;> rintro ⟨z,h,j⟩ <;> exact ⟨z,j,h⟩

/-- Assemble a scheme from an entire set of prescribed, framed blanks.
The proof counts unoriented edges, including when several blanks have a common end. -/
private theorem schemeOfFrames [Fintype V] [DecidableEq V] [Fintype I] (C : Partial G (Fin 6)) (F : Family V (Fin 6) I)
    (fr : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
    (assn : ∀ i, Assigned C (lastSite F i) (firstSite F i) (F.first i) (F.second i))
    (cover : ∀ x y, G.Adj x y → C.colour x y=none → ∃ i, owns F i x y) :
    ∃ T : Scheme G, T.colouring=C ∧ Valid T ∧
      (∀ i, T.tag (lastSite F i) (firstSite F i)=F.first i ∧ T.tag (firstSite F i) (lastSite F i)=F.second i) ∧
      triangles T=(Finset.univ.filter fun i => F.half i=1).card := by
  classical
  let tag (x y : V) := if e : ∃ i, owns F i x y then
      if x=lastSite F e.choose then F.first e.choose else F.second e.choose else 0
  have atOwner {i x y} (o : owns F i x y) :
      tag x y=if x=lastSite F i then F.first i else F.second i := by
    have yes : ∃ j, owns F j x y := ⟨i,o⟩
    have iden := uniqueOwner F yes.choose_spec o
    simp [tag,yes,iden]
  have ends (i : I) : tag (lastSite F i) (firstSite F i)=F.first i ∧ tag (firstSite F i) (lastSite F i)=F.second i := by
    have f := atOwner (i:=i) (x:=lastSite F i) (y:=firstSite F i) (Or.inl ⟨rfl,rfl⟩)
    have s := atOwner (i:=i) (x:=firstSite F i) (y:=lastSite F i) (Or.inr ⟨rfl,rfl⟩)
    exact ⟨by simpa using f,by simpa [(assn i).adj.ne.symm] using s⟩
  have tagged {i x y} (o : owns F i x y) : tag x y=F.first i ∨ tag x y=F.second i := by
    rw [atOwner o]; split <;> simp
  let T : Scheme G := ⟨C,tag⟩
  have valid : Valid T := by
    intro x
    constructor
    · intro y hy
      obtain ⟨adj,blank⟩ := (memBlank C).mp hy
      obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := cover _ _ adj blank
      · change Missing C _ (tag _ _); rw [(ends i).1]; exact (assn i).left
      · change Missing C _ (tag _ _); rw [(ends i).2]; exact (assn i).right
    · intro y hy z hz eq
      obtain ⟨a,b⟩ := (memBlank C).mp hy
      obtain ⟨c,d⟩ := (memBlank C).mp hz
      obtain ⟨i,oi⟩ := cover _ _ a b
      obtain ⟨j,oj⟩ := cover _ _ c d
      have ij : i=j := by
        by_contra ne
        obtain ⟨l,lx⟩ := hasSite (onOwned F oi)
        obtain ⟨m,mx⟩ := hasSite (onOwned F oj)
        change tag x y=tag x z at eq
        exact F.colourDisjoint ne (lx.trans mx.symm) (tagged oi) (eq ▸ tagged oj)
      subst j
      have distinct := (assn i).adj.ne
      unfold owns sameEdge at oi oj
      rcases oi with ⟨h,h'⟩|⟨h,h'⟩ <;> rcases oj with ⟨k,k'⟩|⟨k,k'⟩ <;> grind
  refine ⟨T,rfl,valid,ends,?_⟩
  let owner (e : Index C) := (cover e.1.1 e.1.2 e.2.1 e.2.2.1).choose
  have isOwner (e : Index C) : owns F (owner e) e.1.1 e.1.2 := (cover _ _ e.2.1 e.2.2.1).choose_spec
  have test (e : Index C) : Triangular C e.1.1 e.1.2 (tag e.1.1 e.1.2) (tag e.1.2 e.1.1) ↔ F.half (owner e)=1 := by
    let i := owner e
    have equiv := triangleAtFrame C (F.site i) (fr i)
    have facts := ends i
    change Triangular C (firstSite F i) (lastSite F i) (F.second i) (F.first i) ↔ F.half i=1 at equiv
    have o : owns F i e.1.1 e.1.2 := isOwner e
    rcases o with ⟨eq,eq'⟩ | ⟨eq,eq'⟩
    · rw [eq,eq',facts.1,facts.2,tagTriangle]; exact equiv
    · rw [eq,eq',facts.2,facts.1]; exact equiv
  change (Finset.univ.filter fun e : Index C => Triangular C e.1.1 e.1.2 (tag e.1.1 e.1.2) (tag e.1.2 e.1.1)).card=_
  apply Finset.card_bij (fun e _ => owner e)
  · intro e h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(test e).mp (Finset.mem_filter.mp h).2⟩
  · intro e _ d _ eq
    apply edgeIndex C
    have h := (symEdge (isOwner e)).symm
    rw [eq] at h
    exact h.trans (symEdge (isOwner d))
  · intro i hi
    obtain ⟨e,oe⟩ := covered C (assn i).adj (assn i).blank
    have same := uniqueOwner F (isOwner e) (i:=owner e) (j:=i) oe
    exact ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(test e).mpr (same ▸ (Finset.mem_filter.mp hi).2)⟩,same⟩

/-- Simultaneously relocate every blank of a specified complete family, with
either orientation. The resulting full scheme has exactly the requested tags,
the same weight for every class and exactly one triangle for each triangular rim. -/
theorem completeRotation [Fintype V] [DecidableEq V] [Fintype I]
    (C : Partial G (Fin 6)) (F : Family V (Fin 6) I)
    (frames : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
    (cover : ∀ x y, G.Adj x y → C.colour x y=none →
      ∃ i, sameEdge x y (F.site i (start _)) (F.site i (finish _)))
    (r : (i : I) → Fin (2*F.half i+1)) (rev : I → Bool) :
    let site i := shift (F.site i) (r i)
    let a i := if rev i then F.second i else F.first i
    let b i := if rev i then F.first i else F.second i
    ∃ T : Scheme G, Valid T ∧ (∀ w, weight T.colouring w=weight C w) ∧
      (∀ i, Frame T.colouring (site i) (a i) (b i)) ∧
      (∀ i, T.tag (site i (finish _)) (site i (start _))=a i ∧ T.tag (site i (start _)) (site i (finish _))=b i) ∧
      triangles T=(Finset.univ.filter fun i => F.half i=1).card ∧
      (∀ x y, (∀ i, ¬OnRim (F.site i) x y) → T.colouring.colour x y=C.colour x y) ∧
      ∀ x y, G.Adj x y → T.colouring.colour x y=none → ∃ i, sameEdge (site i (finish _)) (site i (start _)) x y := by
  classical
  let A := turned F r rev
  obtain ⟨D,fr,assn,weightEq,off⟩ := rotateWithFrames C F frames r rev
  have all (x y : V) (adj : G.Adj x y) (blank : D.colour x y=none) : ∃ i, owns A i x y := by
    have seen : ∃ i, OnRim (F.site i) x y := by
      by_contra! outside
      obtain ⟨i,e⟩ := cover x y adj ((off x y outside).symm.trans blank)
      apply outside i
      apply onOwned F (i:=i)
      rcases e with ⟨a,b⟩|⟨a,b⟩
      · exact Or.inr ⟨a.symm,b.symm⟩
      · exact Or.inl ⟨b.symm,a.symm⟩
    obtain ⟨i,res⟩ := seen
    have on : OnRim (A.site i) x y := (shiftRim _ _ _ _).mpr res
    rcases edgeCases D _ (fr i) on with ⟨e,_⟩|first|second
    · exact ⟨i,e⟩
    · simp [blank] at first
    · simp [blank] at second
  obtain ⟨T,exactC,ok,ends,num⟩ := schemeOfFrames D A fr assn all
  exact ⟨T,ok,exactC ▸ weightEq,exactC ▸ fr,ends,num,exactC ▸ off,exactC ▸ all⟩

#print axioms PlanarTotal.RetagRotation.completeRotation

end PlanarTotal.RetagRotation
