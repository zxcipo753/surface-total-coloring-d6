module

public import RimRotation
public import SelectedRim

@[expose] public section

namespace PlanarTotal.RotateBlank

open PlanarTotal.MaximalKempe PlanarTotal.TriangleRefill PlanarTotal.RimRotation PlanarTotal.SelectedRim
variable {V K : Type*} {G : SimpleGraph V} {k : ℕ}

def shift (site : Fin (2*k+1) ↪ V) (r : Fin (2*k+1)) : Fin (2*k+1) ↪ V :=
  (Equiv.addLeft r).toEmbedding.trans site

def OnRim (site : Fin (2*k+1) ↪ V) (x y : V) := ∃ i, sameEdge (site i) (site (i+1)) x y

theorem onSymm {site : Fin (2*k+1) ↪ V} {x y : V} (h : OnRim site x y) : OnRim site y x := by
  obtain ⟨i,e⟩ := h
  exact ⟨i,(sameSymm ..).mp e⟩

theorem step (i : Fin (2*k+1)) (h : i.val < 2*k) : (i+1).val = i.val+1 :=
  Fin.val_add_one_of_lt h

theorem endStep (k : ℕ) : finish k + 1 = start k := Fin.last_add_one _

private theorem pairStep (f : Bool) (i : Fin k) : index k f i false + 1 = index k f i true := by
  apply Fin.ext
  have bound : (index k f i false).val < 2*k := by
    have := i.isLt
    have bit : f.toNat ≤ 1 := by cases f <;> decide
    simp only [index,Bool.toNat_false,Nat.add_zero]; omega
  rw [step _ bound]
  simp [index]

private theorem splitIndex (i : Fin (2*k+1)) (hi : i.val < 2*k) :
    ∃ (f : Bool) (j : Fin k), index k f j false = i := by
  let j : Fin k := ⟨i.val/2,by omega⟩
  by_cases even : i.val%2=0
  · refine ⟨false,j,Fin.ext ?_⟩
    simp [index,j]; omega
  · refine ⟨true,j,Fin.ext ?_⟩
    simp [index,j]; omega

theorem allEdges (site : Fin (2*k+1) ↪ V) (r : Fin (2*k+1)) (R : V → V → Prop)
    (sym : ∀ {x y}, R x y → R y x) (along : ∀ i, R (site i) (site (i+1))) :
    (∀ f {x y}, (x,y)∈layer (shift site r) f → R x y) ∧
      R (shift site r (finish k)) (shift site r (start k)) := by
  have shifted (i : Fin (2*k+1)) : R (shift site r i) (shift site r (i+1)) := by
    change R (site (r+i)) (site (r+(i+1)))
    rw [←add_assoc]; exact along _
  constructor
  · rintro f x y e
    obtain ⟨i,p,h,j⟩ := leg.mp e
    have yes := shifted (index k f i false)
    rw [pairStep] at yes
    cases p
    · exact h ▸ j ▸ yes
    · exact h ▸ j ▸ sym yes
  · simpa only [endStep] using shifted (finish k)

private theorem onlyClosure (site : Fin (2*k+1) ↪ V) {x y : V} (on : OnRim site x y)
    (no : ∀ f, (x,y) ∉ layer site f) :
    sameEdge (site (finish k)) (site (start k)) x y := by
  obtain ⟨i,dir⟩ := on
  by_cases last : i=finish k
  · simpa [last,endStep] using dir
  have hi : i.val < 2*k := by
    have diff : i.val≠2*k := fun e => last (Fin.ext e)
    have := i.isLt; omega
  obtain ⟨f,j,eq⟩ := splitIndex i hi
  have next := pairStep f j
  rw [eq] at next
  have yes : (site i,site (i+1))∈layer site f := leg.mpr ⟨j,false,congrArg site eq,(congrArg site next).symm⟩
  rcases dir with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact False.elim (no f yes)
  · exact False.elim (no f (reflect yes))

private noncomputable def strip (C : Partial G K) (site : Fin (2*k+1) ↪ V) : Partial G K := by
  classical
  refine { colour := fun x y => if OnRim site x y then none else C.colour x y
           symmetric := ?_, supported := ?_, proper := ?_ }
  · intro x y
    by_cases on : OnRim site x y
    · simp [on,onSymm on]
    · have back : ¬OnRim site y x := fun e => on (onSymm e)
      simp [on,back,C.symmetric x y]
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

structure Frame (C : Partial G K) (site : Fin (2*k+1) ↪ V) (a b : K) : Prop where
  along : ∀ i, G.Adj (site i) (site (i+1))
  blank : C.colour (site (finish k)) (site (start k)) = none
  colour : ∀ j (h : j<2*k), C.colour (site ⟨j,by omega⟩) (site ⟨j+1,by omega⟩) =
    some (if j%2=0 then a else b)
  covers : ∀ i t, (C.colour (site i) t=some a ∨ C.colour (site i) t=some b) → OnRim site (site i) t

private theorem ready (C : Partial G K) (site : Fin (2*k+1) ↪ V) {a b : K} (frame : Frame C site a b)
    (r : Fin (2*k+1)) : Cleared (strip C site) (shift site r) a b := by
  classical
  let L := strip C site
  have along (i) : OnRim site (site i) (site (i+1)) := ⟨i,Or.inl ⟨rfl,rfl⟩⟩
  have blank := allEdges site r (fun x y => L.colour x y=none) (fun {x y} h => (L.symmetric y x).trans h)
    (fun i => by simp [L,strip,along i])
  have edges := allEdges site r G.Adj (fun h => h.symm) frame.along
  refine ⟨edges.1,edges.2,blank.1,blank.2,?_⟩
  intro i
  have missing (d : K) (member : d=a ∨ d=b) : Missing L (site (r+i)) d := by
    intro y hit
    change (if OnRim site (site (r+i)) y then none else C.colour (site (r+i)) y)=some d at hit
    split at hit
    · contradiction
    · rename_i outside
      apply outside
      apply frame.covers
      rcases member with rfl|rfl
      · exact Or.inl hit
      · exact Or.inr hit
  exact ⟨missing a (.inl rfl),missing b (.inr rfl)⟩

private theorem oldLeg (C : Partial G K) (site : Fin (2*k+1) ↪ V) {a b : K} (frame : Frame C site a b)
    {f : Bool} {x y : V} (on : (x,y) ∈ layer site f) : C.colour x y=some (if f then b else a) := by
  obtain ⟨i,p,first,last⟩ := leg.mp on
  have hi : 2*i.val+f.toNat<2*k := by
    have := i.isLt
    have bit : f.toNat ≤ 1 := by cases f <;> decide
    omega
  have e := frame.colour (2*i.val+f.toNat) hi
  have colour : C.colour (site (index k f i false)) (site (index k f i true)) = some (if f then b else a) := by
    cases f <;> simpa [index,Nat.add_mod] using e
  cases p
  · exact first ▸ last ▸ colour
  · exact first ▸ last ▸ (C.symmetric _ _).trans colour

/-- On a framed rim, every edge is either the original closing blank
or carries one of the two frame colours. -/
theorem edgeCases (C : Partial G K) (site : Fin (2*k+1) ↪ V) {a b : K} (frame : Frame C site a b)
    {x y : V} (on : OnRim site x y) :
    (sameEdge (site (finish k)) (site (start k)) x y ∧ C.colour x y=none) ∨
    C.colour x y=some a ∨ C.colour x y=some b := by
  classical
  by_cases f : (x,y)∈layer site false
  · exact Or.inr (Or.inl (oldLeg C site frame f))
  by_cases t : (x,y)∈layer site true
  · exact Or.inr (Or.inr (oldLeg C site frame t))
  have close := onlyClosure site on (by intro d; cases d <;> assumption)
  refine Or.inl ⟨close,?_⟩
  rcases close with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact frame.blank
  · exact (C.symmetric _ _).trans frame.blank

open scoped Classical in
/-- A frame drawn from a coloured rim can move its blank to any cyclic
anchor and reverse its two assignments, preserving every colour count. -/
theorem rotateFrameExplicit [Fintype V] [DecidableEq V] (C : Partial G K) (site : Fin (2*k+1) ↪ V)
    {a b : K} (ab : a≠b) (frame : Frame C site a b) (r : Fin (2*k+1)) (rev : Bool) :
    let left := if rev then b else a
    let right := if rev then a else b
    ∃ D : Partial G K, Assigned D (shift site r (finish k)) (shift site r (start k)) left right ∧
      (∀ x y, ¬OnRim site x y → D.colour x y=C.colour x y) ∧ (∀ w, weight D w=weight C w) ∧
      (∀ x y, OnRim site x y → D.colour x y=none ∨ D.colour x y=some left ∨ D.colour x y=some right) ∧
      ∀ x y, D.colour x y = if (x,y)∈layer (shift site r) true then some right else
        if (x,y)∈layer (shift site r) false then some left else
        if OnRim site x y then none else C.colour x y := by
  classical
  let L := strip C site
  have init := ready C site frame 0
  have idsite : shift site 0=site := by ext i; change site (0+i)=site i; simp
  rw [idsite] at init
  obtain ⟨old,_,vals,rank⟩ := realizeRotation L site a b ab init
  have same (x y : V) : old.colour x y=C.colour x y := by
    rw [vals]
    by_cases t : (x,y)∈layer site true
    · simpa [t] using (oldLeg C site frame t).symm
    by_cases f : (x,y)∈layer site false
    · simpa [t,f] using (oldLeg C site frame f).symm
    simp only [t,f,ite_false]
    by_cases on : OnRim site x y
    · have close := onlyClosure site on (by intro v; cases v <;> assumption)
      have blank : C.colour x y = none := by
        rcases close with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact frame.blank
        · exact (C.symmetric _ _).trans frame.blank
      simp [L,strip,on,blank]
    · simp [L,strip,on]
  have ranks (w : K → ℕ) : weight C w = weight L w + 2*k*(w a + w b) := by
    rw [←rank]; simp [weight,same]
  have setup := ready C site frame r
  have wrap {a' b' : K} (ne : a'≠b') (prepared : Cleared L (shift site r) a' b')
      (permutation : ∀ w : K → ℕ, w a'+w b'=w a+w b) :
      ∃ D : Partial G K, Assigned D (shift site r (finish k)) (shift site r (start k)) a' b' ∧
        (∀ x y, ¬OnRim site x y → D.colour x y=C.colour x y) ∧ (∀ w, weight D w=weight C w) ∧
        (∀ x y, OnRim site x y → D.colour x y=none ∨ D.colour x y=some a' ∨ D.colour x y=some b') ∧
        ∀ x y, D.colour x y = if (x,y)∈layer (shift site r) true then some b' else
          if (x,y)∈layer (shift site r) false then some a' else
          if OnRim site x y then none else C.colour x y := by
    obtain ⟨D,res,eval,counts⟩ := realizeRotation L _ a' b' ne prepared
    refine ⟨D,res,?_,fun w => (counts w).trans (by rw [permutation,ranks]),?_,?_⟩
    rotate_left 2
    · intro x y
      simpa only [L,strip] using eval x y
    swap
    · intro x y on
      rw [eval]
      by_cases t : (x,y)∈layer (shift site r) true <;> by_cases f : (x,y)∈layer (shift site r) false <;>
        simp [t,f,L,strip,on]
    intro x y outside
    have inside := (allEdges site r (OnRim site) onSymm (fun i => ⟨i,Or.inl ⟨rfl,rfl⟩⟩)).1
    have no (f : Bool) : (x,y) ∉ layer (shift site r) f := fun e => outside (inside f e)
    rw [eval]; simp [no,L,strip,outside]
  cases rev
  · exact wrap ab setup (fun _ => rfl)
  · exact wrap ab.symm ⟨setup.edges,setup.closure,setup.blank,setup.atClosure,fun i => (setup.missing i).symm⟩
      (fun _ => Nat.add_comm _ _)

theorem rotateFrame [Fintype V] [DecidableEq V] (C : Partial G K) (site : Fin (2*k+1) ↪ V)
    {a b : K} (ab : a≠b) (frame : Frame C site a b) (r : Fin (2*k+1)) (rev : Bool) :
    let left := if rev then b else a
    let right := if rev then a else b
    ∃ D : Partial G K, Assigned D (shift site r (finish k)) (shift site r (start k)) left right ∧
      (∀ x y, ¬OnRim site x y → D.colour x y=C.colour x y) ∧ (∀ w, weight D w=weight C w) ∧
      ∀ x y, OnRim site x y → D.colour x y=none ∨ D.colour x y=some left ∨ D.colour x y=some right := by
  classical
  obtain ⟨D,res,off,rank,palette,_⟩ := rotateFrameExplicit C site ab frame r rev
  exact ⟨D,res,off,rank,palette⟩

#print axioms PlanarTotal.RotateBlank.rotateFrame

theorem weightOne [Fintype V] (C : Partial G K) : (used C).card=weight C (fun _ => 1) := by
  classical
  have point (e : V×V) : (C.colour e.1 e.2).elim 0 (fun _ => 1) =
      (if (C.colour e.1 e.2).isSome then 1 else 0 : ℕ) := by cases C.colour e.1 e.2 <;> rfl
  simp [used,weight,point]

/-- Starting with an actual maximum partial edge colouring and a single
assigned blank, rotate onto any edge of its selected cycle in either order.
The whole graph remains properly coloured, maximal and equal in every
weighted colour count. The statement supplies the odd cycle order. -/
theorem rotateBlank [Fintype V] [DecidableEq V] [DecidableEq K] (C : Partial G K) (mc : Maximum C)
    {x y : V} {a b : K} (res : Assigned C x y a b) :
    ∃ k : ℕ, 0 < k ∧ ∃ site : Fin (2*k+1) ↪ V, site (start k)=x ∧ site (finish k)=y ∧
      Frame C site b a ∧ ∀ (r : Fin (2*k+1)) (rev : Bool), ∃ D : Partial G K, Maximum D ∧
        Assigned D (shift site r (finish k)) (shift site r (start k))
          (if rev then a else b) (if rev then b else a) ∧
        (∀ s t, ¬OnRim site s t → D.colour s t=C.colour s t) ∧ ∀ w, weight D w=weight C w := by
  classical
  obtain ⟨w,path,⟨k,twice⟩,bound,_,colours,cover⟩ := selectedRim C mc res
  have length : w.length=2*k := by omega
  let site : Fin (2*k+1) ↪ V := {
    toFun := fun i => w.getVert i.val
    inj' := fun i j e => Fin.ext (path.getVert_injOn
      (by change i.val≤w.length; have := i.isLt; omega)
      (by change j.val≤w.length; have := j.isLt; omega) e) }
  have atStart : site (start k)=x := w.getVert_zero
  have atEnd : site (finish k)=y := by change w.getVert (2*k)=_; rw [←length,w.getVert_length]
  have frame : Frame C site b a := by
    refine ⟨?_,by rw [atEnd,atStart,C.symmetric,res.blank],?_,?_⟩
    · intro i
      by_cases last : i=finish k
      · rw [last,endStep,atStart,atEnd]; exact res.adj.symm
      · have diff : i.val ≠ 2*k := fun h => last (Fin.ext h)
        have hi : i.val<2*k := by have := i.isLt; omega
        change G.Adj (w.getVert i.val) (w.getVert (i+1).val)
        rw [step i hi]
        exact bicolour_le C a b (w.adj_getVert_succ (by omega))
    · intro j hj
      exact colours j (by omega)
    · intro i t edge
      have here : t ∈ w.toSubgraph.neighborSet (w.getVert i.val) := by
        rw [cover i.val (by have := i.isLt; omega)]
        exact edge.symm
      obtain ⟨j,eq,hj⟩ := w.toSubgraph_adj_iff.mp here
      let l : Fin (2*k+1) := ⟨j,by omega⟩
      refine ⟨l,?_⟩
      change sameEdge (w.getVert j) (w.getVert (l+1).val) (w.getVert i.val) t
      rw [step l (by change j<2*k; omega)]
      change sameEdge (w.getVert j) (w.getVert (j+1)) (w.getVert i.val) t
      simp only [Sym2.eq,Sym2.rel_iff',Prod.mk.injEq,Prod.swap_prod_mk] at eq
      unfold sameEdge
      rcases eq with ⟨h,l⟩|⟨h,l⟩
      · exact Or.inl ⟨h.symm,l.symm⟩
      · exact Or.inr ⟨l.symm,h.symm⟩
  have ba : b≠a := fun eq => noCommonMissing C mc res.adj res.blank a res.left (eq ▸ res.right)
  refine ⟨k,by omega,site,atStart,atEnd,frame,?_⟩
  intro r rev
  obtain ⟨D,assigned,off,rank,_⟩ := rotateFrame C site ba frame r rev
  have sameCount : (used D).card=(used C).card := by rw [weightOne,weightOne,rank]
  exact ⟨D,fun F => sameCount ▸ mc F,assigned,off,rank⟩

#print axioms PlanarTotal.RotateBlank.rotateBlank

/-- An indexed family may have common physical sites. Its rim edges are
disjoint and the pairs of colours at a common site are disjoint. -/
structure Family (V K I : Type*) where
  half : I → ℕ
  site : (i : I) → Fin (2*half i+1) ↪ V
  first : I → K
  second : I → K
  distinct : ∀ i, first i ≠ second i
  edgeDisjoint : ∀ {i j}, i ≠ j → ∀ {s t}, OnRim (site i) s t → ¬OnRim (site j) s t
  colourDisjoint : ∀ {i j}, i ≠ j → ∀ {l m}, site i l=site j m → ∀ {c},
    (c=first i ∨ c=second i) → ¬(c=first j ∨ c=second j)

variable {I : Type*}

def Request (F : Family V K I) (C : Partial G K) (i : I) (r : Fin (2*F.half i+1)) (rev : Bool) :=
  Assigned C (shift (F.site i) r (finish (F.half i))) (shift (F.site i) r (start (F.half i)))
    (if rev then F.second i else F.first i) (if rev then F.first i else F.second i)

theorem hasSite {site : Fin (2*k+1) ↪ V} {s t : V} (on : OnRim site s t) : ∃ i, site i=s := by
  obtain ⟨i,⟨eq,_⟩|⟨eq,_⟩⟩ := on
  · exact ⟨i,eq.symm⟩
  · exact ⟨i+1,eq.symm⟩

theorem closureOn (site : Fin (2*k+1) ↪ V) (r : Fin (2*k+1)) :
    OnRim site (shift site r (finish k)) (shift site r (start k)) := by
  refine ⟨r+finish k,Or.inl ⟨rfl,?_⟩⟩
  change site (r+start k)=site (r+finish k+1)
  rw [add_assoc,endStep]

theorem otherCircles (C D : Partial G K) (F : Family V K I) {i j : I} (ij : i≠j)
    (off : ∀ s t, ¬OnRim (F.site i) s t → D.colour s t=C.colour s t)
    (applied : ∀ s t, OnRim (F.site i) s t → ∀ c, D.colour s t=some c → c=F.first i ∨ c=F.second i) :
    (Frame C (F.site j) (F.first j) (F.second j) → Frame D (F.site j) (F.first j) (F.second j)) ∧
    ∀ r rev, Request F C j r rev → Request F D j r rev := by
  have sameEdge' {s t} (old : OnRim (F.site j) s t) := off s t (fun e => F.edgeDisjoint ij e old)
  have sameColour (m : Fin (2*F.half j+1)) (t : V) (c : K) (member : c=F.first j ∨ c=F.second j)
      (hit : D.colour (F.site j m) t=some c) : C.colour (F.site j m) t=some c := by
    by_cases on : OnRim (F.site i) (F.site j m) t
    · obtain ⟨l,eq⟩ := hasSite on
      exact False.elim (F.colourDisjoint ij eq (applied _ t on c hit) member)
    · exact (off _ _ on) ▸ hit
  constructor
  · intro frame
    refine ⟨frame.along,?_,?_,?_⟩
    · have on : OnRim (F.site j) (F.site j (finish _)) (F.site j (start _)) :=
        ⟨finish _,Or.inl ⟨rfl,by rw [endStep]⟩⟩
      exact (sameEdge' on).trans frame.blank
    · intro n hn
      let l : Fin (2*F.half j+1) := ⟨n,by omega⟩
      have nxt : l+1=⟨n+1,by omega⟩ := Fin.ext (step l hn)
      exact (sameEdge' ⟨l,Or.inl ⟨rfl,congrArg (F.site j) nxt.symm⟩⟩).trans (frame.colour n hn)
    · intro u t pair
      apply frame.covers u t
      rcases pair with h|h
      · exact Or.inl (sameColour u t _ (.inl rfl) h)
      · exact Or.inr (sameColour u t _ (.inr rfl) h)
  · intro r rev assigned
    refine ⟨assigned.adj,(sameEdge' (closureOn _ r)).trans assigned.blank,?_,?_⟩
    · intro t hit
      apply assigned.left t
      exact sameColour (r+finish _) t _ (by cases rev <;> simp) hit
    · intro t hit
      apply assigned.right t
      exact sameColour (r+start _) t _ (by cases rev <;> simp) hit

/-- Rotate a prescribed subfamily and keep every waiting circle in its
original frame. Requests on shared vertices remain valid throughout. -/
theorem rotateSubfamily [Fintype V] [DecidableEq V] (C : Partial G K) (F : Family V K I)
    (frames : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
    (r : (i : I) → Fin (2*F.half i+1)) (rev : I → Bool)
    (S : Finset I) : ∃ D : Partial G K,
      (∀ j∉S, Frame D (F.site j) (F.first j) (F.second j)) ∧ (∀ j∈S, Request F D j (r j) (rev j)) ∧
      (∀ w, weight D w=weight C w) ∧ ∀ s t, (∀ i∈S, ¬OnRim (F.site i) s t) → D.colour s t=C.colour s t := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨C,fun j _ => frames j,by simp,fun _ => rfl,fun _ _ _ => rfl⟩
  | insert i S hi ih =>
    obtain ⟨B,waiting,done',size,exterior⟩ := ih
    obtain ⟨D,put,off,rank,paint⟩ := rotateFrame B (F.site i) (F.distinct i) (waiting i hi) (r i) (rev i)
    have actual (s t) (on : OnRim (F.site i) s t) (c : K) (hit : D.colour s t=some c) :
        c=F.first i ∨ c=F.second i := by
      have p := paint s t on
      rw [hit] at p
      cases h : rev i <;> simp [h] at p <;> tauto
    refine ⟨D,?_,?_,fun w => (rank w).trans (size w),?_⟩
    · intro j outside
      have ne : j≠i := fun eq => outside (eq ▸ Finset.mem_insert_self ..)
      have old : j∉S := fun hj => outside (Finset.mem_insert_of_mem hj)
      exact (otherCircles B D F ne.symm off actual).1 (waiting j old)
    · intro j member
      rcases Finset.mem_insert.mp member with rfl | old
      · exact put
      · have ne : i≠j := fun eq => hi (eq ▸ old)
        exact (otherCircles B D F ne off actual).2 _ _ (done' j old)
    · intro s t clear
      exact (off s t (clear i (Finset.mem_insert_self ..))).trans
        (exterior s t (fun j hj => clear j (Finset.mem_insert_of_mem hj)))

/-- Simultaneously realize arbitrarily prescribed blank positions and orders
on all members of a finite family. An induction preserves the requests
already installed, including at vertices shared with a later circle. -/
theorem rotateFamily [Fintype V] [DecidableEq V] [Fintype I] (C : Partial G K) (F : Family V K I)
    (frames : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
    (r : (i : I) → Fin (2*F.half i+1)) (rev : I → Bool) :
    ∃ D : Partial G K,
      (∀ i, Assigned D (shift (F.site i) (r i) (finish (F.half i)))
        (shift (F.site i) (r i) (start (F.half i)))
        (if rev i then F.second i else F.first i) (if rev i then F.first i else F.second i)) ∧
      (∀ w, weight D w=weight C w) ∧ (Maximum C → Maximum D) ∧
      ∀ s t, (∀ i, ¬OnRim (F.site i) s t) → D.colour s t=C.colour s t := by
  classical
  obtain ⟨D,_,done',size,exterior⟩ := rotateSubfamily C F frames r rev Finset.univ
  refine ⟨D,fun i => done' i (Finset.mem_univ _),size,?_,fun s t h => exterior s t (fun i _ => h i)⟩
  intro mc B
  have same : (used D).card=(used C).card := by rw [weightOne,weightOne,size]
  rw [same]; exact mc B

#print axioms PlanarTotal.RotateBlank.rotateFamily

end PlanarTotal.RotateBlank
