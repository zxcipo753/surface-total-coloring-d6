module

public import TrianglePivot

@[expose] public section

namespace PlanarTotal.GenuineLinks

open PlanarTotal.MaximalKempe PlanarTotal.TriangleRefill PlanarTotal.RimRotation
open PlanarTotal.RotateBlank PlanarTotal.RankedFrames
variable {V K I : Type*} {G : SimpleGraph V}

def Carries (F : Family V K I) (i : I) (h : K) := h=F.first i ∨ h=F.second i

/-- Choose the preceding rim edge as the blank and expose a prescribed
hue at either one of its two ends, independently at each rim. -/
theorem exposeEnds [Fintype V] [DecidableEq V] [Fintype I] (C : Partial G K) (F : Family V K I)
    (frames : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
    (r : (i : I) → Fin (2*F.half i+1)) (left : I → Bool) (want : I → K) :
    ∃ D : Partial G K, (∀ i, Carries F i (want i) →
      Missing D (if left i then F.site i (r i-1) else F.site i (r i)) (want i)) ∧
      (∀ i, D.colour (F.site i (r i-1)) (F.site i (r i))=none) ∧
      (∀ w, weight D w=weight C w) ∧ (Maximum C → Maximum D) ∧
      ∀ x y, (∀ i, ¬OnRim (F.site i) x y) → D.colour x y=C.colour x y := by
  classical
  let rev i := if left i then decide (want i=F.second i) else decide (want i=F.first i)
  obtain ⟨D,assn,rank,maximum,off⟩ := rotateFamily C F frames r rev
  have loc i : shift (F.site i) (r i) (start _)=F.site i (r i) := by change F.site i (r i+0)=_; simp
  have prev i : shift (F.site i) (r i) (finish _)=F.site i (r i-1) := by
    apply congrArg (F.site i); apply eq_sub_iff_add_eq.mpr
    change (r i+finish (F.half i))+1=r i
    rw [add_assoc,endStep]; simp [start]
  refine ⟨D,?_,fun i => by simpa only [loc,prev] using (assn i).blank,rank,maximum,off⟩
  intro i carry
  have la := (assn i).left
  have ra := (assn i).right
  rw [prev] at la; rw [loc] at ra
  cases e : left i
  · rcases carry with a|b
    · simpa [rev,e,a] using ra
    · simpa [rev,e,b,(F.distinct i).symm] using ra
  · rcases carry with a|b
    · simpa [rev,e,a,F.distinct i] using la
    · simpa [rev,e,b] using la

#print axioms PlanarTotal.GenuineLinks.exposeEnds

/-- Expose one prescribed hue at each chosen site. The preceding rim edge
is blank independently of the requested hue. All classes keep their weights. -/
theorem exposeSites [Fintype V] [DecidableEq V] [Fintype I] (C : Partial G K) (F : Family V K I)
    (frames : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
    (r : (i : I) → Fin (2*F.half i+1)) (want : I → K) :
    ∃ D : Partial G K, (∀ i, Carries F i (want i) → Missing D (F.site i (r i)) (want i)) ∧
      (∀ i, D.colour (F.site i (r i-1)) (F.site i (r i))=none) ∧
      (∀ w, weight D w=weight C w) ∧ (Maximum C → Maximum D) ∧
      ∀ x y, (∀ i, ¬OnRim (F.site i) x y) → D.colour x y=C.colour x y := by
  simpa only [Bool.false_eq_true,ite_false] using exposeEnds C F frames r (fun _ => false) want

private theorem differentSites (F : Family V K I) {i j : I} (ne : i≠j) {a : K}
    (ai : Carries F i a) (aj : Carries F j a) (u v) : F.site i u≠F.site j v :=
  fun hit => F.colourDisjoint ne hit ai aj

/-- A potential conflict between two distinct rims sharing a label cannot
lie on any selected rim. A third rim would allow its entire blank to be filled. -/
theorem offEveryRim [Fintype V] [DecidableEq V] [Fintype I] (C : Partial G K) (mc : Maximum C) (F : Family V K I)
    (frames : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
    {i j : I} (ij : i≠j) {a : K} (ai : Carries F i a) (aj : Carries F j a) (u v)
    (edge : G.Adj (F.site i u) (F.site j v)) (k : I) : ¬OnRim (F.site k) (F.site i u) (F.site j v) := by
  classical
  intro on
  have ki : k≠i := by
    rintro rfl
    obtain ⟨m,eq⟩ := hasSite (onSymm on)
    exact differentSites F ij ai aj m v eq
  have kj : k≠j := by
    rintro rfl
    obtain ⟨m,eq⟩ := hasSite on
    exact differentSites F ij ai aj u m eq.symm
  obtain ⟨n,orientation⟩ := on
  let r := Function.update (Function.update (Function.update (fun d : I => (0 : Fin (2*F.half d+1))) k (n+1)) i u) j v
  obtain ⟨D,miss,closed,_,optimal,_⟩ := exposeSites C F frames r (fun _ => a)
  have atI : r i=u := by simp [r,ij]
  have atJ : r j=v := by simp [r]
  have atK : r k=n+1 := by simp [r,ki,kj]
  have blank := closed k
  rw [atK,add_sub_cancel_right] at blank
  have done' : D.colour (F.site i u) (F.site j v)=none := by
    rcases orientation with ⟨eq,eq'⟩|⟨eq,eq'⟩
    · rw [eq,eq']; exact blank
    · rw [eq,eq']; exact (D.symmetric _ _).trans blank
  exact noCommonMissing D (optimal mc) edge done' a (atI ▸ miss i ai) (atJ ▸ miss j aj)

private theorem paintDelta [Fintype V] (C : Partial G K) {x y} (xy : G.Adj x y) (a h : K)
    (mx : Missing C x a) (my : Missing C y a) (old : C.colour x y=some h) (w : K → ℕ) :
    weight (paintEdge C xy a mx my) w + 2*w h = weight C w + 2*w a := by
  classical
  let add (c : K) (e : V×V) := (if e=(x,y) then w c else 0)+(if e=(y,x) then w c else 0)
  have both (c : K) : ∑ e : V×V, add c e=2*w c := by simp [add,Finset.sum_add_distrib]; omega
  have pt (e : V×V) : ((paintEdge C xy a mx my).colour e.1 e.2).elim 0 w + add h e =
      (C.colour e.1 e.2).elim 0 w + add a e := by
    rcases e with ⟨s,t⟩
    by_cases f : s=x ∧ t=y
    · obtain ⟨rfl,rfl⟩ := f
      simp [add,paintEdge,sameEdge,old,xy.ne,Nat.add_comm]
    by_cases b : s=y ∧ t=x
    · obtain ⟨rfl,rfl⟩ := b
      have back := (C.symmetric _ _).trans old
      simp [add,paintEdge,sameEdge,back,xy.ne.symm,Nat.add_comm]
    · have no : ¬sameEdge x y s t := not_or.mpr ⟨f,b⟩
      simp [paintEdge,no,add,Prod.mk.injEq,f,b]
  have summed := Finset.sum_congr (s₁:=Finset.univ) rfl (fun e _ => pt e)
  simpa only [Finset.sum_add_distrib,both,weight] using summed

private theorem firstGain {X : Type*} (f : Fin 6 → X → ℕ) {A B : X} {a : Fin 6}
    (gain : f a A<f a B) (before : ∀ d<a, f d B=f d A) (l : List (Fin 6))
    (sorted : l.Pairwise (·<·)) (contains : a∈l) : Better (l.map f) B A := by
  induction l with
  | nil => simp at contains
  | cons d l ih =>
    rcases List.mem_cons.mp contains with eq | inside
    · exact Or.inl (eq ▸ gain)
    · have order := List.pairwise_cons.mp sorted
      exact Or.inr ⟨before _ (order.1 _ inside),ih order.2 inside⟩

/-- A one-for-one hue improvement at equal total cardinality beats the
lexicographic six-class objective, for the numeric order used by the extremum. -/
theorem gainsEarlier [Fintype V] (S T : Scheme G) {a h : Fin 6} (order : a<h)
    (counts : ∀ w, weight T.colouring w+2*w h=weight S.colouring w+2*w a) : Better (ranks G) T S := by
  have total := counts (fun _ => 1)
  refine Or.inr ⟨?_,?_⟩
  · change (used T.colouring).card=(used S.colouring).card
    rw [weightOne,weightOne]; omega
  · apply firstGain (a:=a) (fun d (B : Scheme G) => weight B.colouring (fun c => if c=d then 1 else 0))
    · have eq := counts (fun c => if c=a then 1 else 0)
      simp [Ne.symm (ne_of_lt order)] at eq
      omega
    · intro d early
      have eq := counts (fun c => if c=d then 1 else 0)
      simpa [Ne.symm (ne_of_lt early),Ne.symm (ne_of_lt (lt_trans early order))] using eq
    · decide
    · exact List.mem_finRange a

/-- Every physical edge between two selected rims sharing a hue carries an
earlier hue. Every rim through either endpoint excludes the link hue. -/
theorem rankedLink [Fintype V] [DecidableEq V] [Fintype I] [DecidableRel G.Adj]
    (bound : ∀ x, G.degree x≤6) (S : Scheme G) (mc : Maximum S.colouring)
    (rank : ∀ B, Valid B → ¬Better (ranks G) B S) (F : Family V (Fin 6) I)
    (frames : ∀ i, Frame S.colouring (F.site i) (F.first i) (F.second i))
    {i j : I} (ij : i≠j) {a : Fin 6} (ai : Carries F i a) (aj : Carries F j a) (u v)
    (edge : G.Adj (F.site i u) (F.site j v)) :
    ∃ h<a, S.colouring.colour (F.site i u) (F.site j v)=some h ∧
      ∀ k l, (F.site k l=F.site i u ∨ F.site k l=F.site j v) → ¬Carries F k h := by
  classical
  let x := F.site i u
  let y := F.site j v
  have avoid := offEveryRim S.colouring mc F frames ij ai aj u v edge
  let r := Function.update (Function.update (fun d : I => (0 : Fin (2*F.half d+1))) i u) j v
  obtain ⟨D,miss,_,mass,optimal,off⟩ := exposeSites S.colouring F frames r (fun _ => a)
  have mx : Missing D x a := by simpa [x,r,ij] using miss i ai
  have my : Missing D y a := by simpa [y,r] using miss j aj
  have stay : D.colour x y=S.colouring.colour x y := off x y avoid
  cases old : S.colouring.colour x y with
  | none => exact False.elim (noCommonMissing D (optimal mc) edge (stay.trans old) a mx my)
  | some h =>
    have used' : D.colour x y=some h := stay.trans old
    have ne : h≠a := fun eq => mx y (eq ▸ used')
    have earlier : h<a := by
      by_contra! ge
      have lt := lt_of_le_of_ne ge (Ne.symm ne)
      obtain ⟨B,eq,ok⟩ := chooseTags (paintEdge D edge a mx my) bound
      apply rank B ok (gainsEarlier S B lt ?_)
      intro w; rw [eq,←mass w]; exact paintDelta D edge a h mx my used' w
    refine ⟨h,earlier,rfl,?_⟩
    intro k l site hue
    rcases site with same|same
    · apply avoid k
      have hit : S.colouring.colour (F.site k l) y=some h := same ▸ old
      have res := (frames k).covers l y (by rcases hue with eq|eq <;> simp_all [x,y])
      exact same ▸ res
    · apply avoid k
      have back : S.colouring.colour y x=some h := (S.colouring.symmetric _ _).trans old
      have hit : S.colouring.colour (F.site k l) x=some h := same ▸ back
      have res := (frames k).covers l x (by rcases hue with eq|eq <;> simp_all [x,y])
      exact onSymm (same ▸ res)

#print axioms PlanarTotal.GenuineLinks.exposeSites
#print axioms PlanarTotal.GenuineLinks.offEveryRim
#print axioms PlanarTotal.GenuineLinks.gainsEarlier
#print axioms PlanarTotal.GenuineLinks.rankedLink

private theorem localPairFree (C : Partial G K) (F : Family V K I)
    (frames : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
    {x y : V} {h : K} (edge : C.colour x y=some h) (off : ∀ i, ¬OnRim (F.site i) x y)
    {i : I} {n} (atX : F.site i n=x) (owns : Carries F i h) : False := by
  have hit : C.colour (F.site i n) y=some h := atX ▸ edge
  have on := (frames i).covers n y (by rcases owns with e|e <;> [exact Or.inl (e ▸ hit); exact Or.inr (e ▸ hit)])
  exact off i (atX ▸ on)

/-- At a contact with an h-bearing rim, neither neighbouring site of the
source can send an h-coloured link to a rim sharing a source colour. -/
theorem contactBlocksLink [Fintype V] [DecidableEq V] [Fintype I] (C : Partial G K) (mc : Maximum C)
    (F : Family V K I) (frames : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
    {i j k : I} (ij : i≠j) {a h : K} (ai : Carries F i a) (aj : Carries F j a) (hk : Carries F k h)
    (m : Fin (2*F.half k+1)) (s : Fin (2*F.half i+1)) (t : Fin (2*F.half j+1))
    (neighbour : OnRim (F.site i) (F.site k m) (F.site i s)) :
    C.colour (F.site i s) (F.site j t)≠some h := by
  classical
  intro hue
  let x := F.site k m
  let y := F.site i s
  let z := F.site j t
  have yz : G.Adj y z := C.supported hue
  have off := offEveryRim C mc F frames ij ai aj s t yz
  have freeI := fun carries => localPairFree C F frames hue off (i:=i) (n:=s) rfl carries
  have freeJ := fun carries => localPairFree C F frames ((C.symmetric _ _).trans hue) (fun i p => off i (onSymm p)) (i:=j) (n:=t) rfl carries
  have ki : k≠i := fun e => freeI (e ▸ hk)
  have kj : k≠j := fun e => freeJ (e ▸ hk)
  have ah : a≠h := fun e => freeI (e ▸ ai)
  obtain ⟨n,orientation⟩ := neighbour
  have near : G.Adj x y := by
    change G.Adj (F.site k m) (F.site i s)
    rcases orientation with ⟨e,f⟩|⟨e,f⟩ <;> rw [e,f]
    · exact (frames i).along n
    · exact ((frames i).along n).symm
  let r := Function.update (Function.update (Function.update (fun d : I => (0 : Fin (2*F.half d+1))) i (n+1)) j t) k m
  let left d := decide (d=i ∧ y=F.site i n)
  let want d := if d=k then h else a
  obtain ⟨B,miss,bl,_,optimal,stay⟩ := exposeEnds C F frames r left want
  have ri : r i=n+1 := by simp [r,ij,Ne.symm ki]
  have rj : r j=t := by simp [r,Ne.symm kj]
  have rk : r k=m := by simp [r]
  have mx : Missing B x h := by simpa [x,left,want,ki,rk] using miss k (by simpa [want] using hk)
  have mz : Missing B z a := by simpa [z,left,want,Ne.symm ij,Ne.symm kj,rj] using miss j (by simpa [want,Ne.symm kj] using aj)
  have info := miss i (by simpa [want,Ne.symm ki] using ai)
  have before := bl i
  rw [ri,add_sub_cancel_right] at before
  have blankAndMissing : B.colour x y=none ∧ Missing B y a := by
    rcases orientation with ⟨e,f⟩|⟨e,f⟩
    · have later : y≠F.site i n := fun eq => near.ne (e.trans eq.symm)
      exact ⟨by simpa only [x,y,e,f] using before,by simpa [left,later,ri,want,Ne.symm ki,←f,y] using info⟩
    · have earlier : y=F.site i n := f
      have yes : left i=true := by simp [left,earlier]
      exact ⟨by simpa only [x,y,e,f] using ((B.symmetric _ _).trans before),
        by rw [earlier]; simpa [yes,ri,want,Ne.symm ki] using info⟩
  obtain ⟨D,move⟩ := PlanarTotal.TrianglePivot.pivotEdge B near blankAndMissing.1 mx ((stay y z off).trans hue)
  have still {w} (missing : Missing B w a) : Missing D w a := by
    intro v edge
    by_cases p : sameEdge x y w v
    · exact ah (Option.some.inj (edge.symm.trans ((move.move w v).1 p)))
    by_cases q : sameEdge y z w v
    · have no := (move.move w v).2.1 q; simp [edge] at no
    · exact missing v (((move.move w v).2.2 p q).symm.trans edge)
  have maxD : Maximum D := by
    intro E
    have same : (used D).card=(used B).card := by rw [weightOne,weightOne,move.rank]
    rw [same]; exact optimal mc E
  exact noCommonMissing D maxD yz ((move.move y z).2.1 (Or.inl ⟨rfl,rfl⟩)) a (still blankAndMissing.2) (still mz)

#print axioms PlanarTotal.GenuineLinks.contactBlocksLink

end PlanarTotal.GenuineLinks
