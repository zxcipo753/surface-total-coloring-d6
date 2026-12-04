module

public import RotateBlank

@[expose] public section

namespace PlanarTotal.DisjointRims

open PlanarTotal.MaximalKempe PlanarTotal.TriangleRefill PlanarTotal.RimRotation PlanarTotal.RotateBlank
variable {V K : Type*} {G : SimpleGraph V} {k : ℕ}

def Site (site : Fin (2*k+1) ↪ V) (x : V) := ∃ i, site i=x

private def exterior (B : SimpleGraph V) (site : Fin (2*k+1) ↪ V) : SimpleGraph V where
  Adj u v := B.Adj u v ∧ ¬OnRim site u v
  symm.symm _ _ h := ⟨h.1.symm,fun ⟨i,e⟩ => h.2 ⟨i,(sameSymm ..).mpr e⟩⟩
  loopless.irrefl _ h := h.1.ne rfl

private theorem frontier (B : SimpleGraph V) (site : Fin (2*k+1) ↪ V) {u t : V}
    (walk : B.Reachable u t) (target : Site site t) :
    ∃ z, Site site z ∧ (exterior B site).Reachable u z := by
  classical
  by_contra! blocked
  have reach {v : V} (p : B.Reachable u v) : (exterior B site).Reachable u v := by
    rw [B.reachable_iff_reflTransGen] at p
    induction p with
    | refl => exact .rfl
    | @tail x y _ e ih =>
      have step : (exterior B site).Adj x y := ⟨e,fun on => blocked x (hasSite on) ih⟩
      exact ih.trans step.reachable
  exact blocked t target (reach walk)

/-- If a second assigned blank shares hue h with a framed rim and its
other hue q is outside the rim pair, then a path from its h-missing end
can meet the rim only if that end is already on it. -/
theorem missingEndOnRim [Fintype V] [DecidableEq V] [DecidableEq K] (C : Partial G K) (mc : Maximum C)
    (site : Fin (2*k+1) ↪ V) {a b h q : K} (ab : a≠b) (frame : Frame C site a b)
    (shared : h=a ∨ h=b) (qa : q≠a) (qb : q≠b) {u v t : V} (res : Assigned C u v h q)
    (hit : (bicolour C h q).Reachable u t) (atSite : Site site t) : Site site u := by
  classical
  by_contra outside
  obtain ⟨z,⟨j,ej⟩,prefixPath⟩ := frontier _ site hit atSite
  let rev := decide (h=a)
  have desired : (if rev then a else b)=h := by
    rcases shared with rfl|rfl <;> simp [rev,ab.symm]
  obtain ⟨D,assigned,off,rank,paint⟩ := rotateFrame C site ab frame j rev
  have startAt : shift site j (start k)=z := by change site (j+0)=z; simpa using ej
  have freeZ : Missing D z h := by simpa only [startAt,desired] using assigned.right
  have eq : (used D).card=(used C).card := by rw [weightOne,weightOne,rank]
  have md : Maximum D := fun F => eq ▸ mc F
  have allU (y : V) : D.colour u y=C.colour u y := off _ _ (fun on => outside (hasSite on))
  have freeU : Missing D u h := fun y => (allU y) ▸ res.left y
  have blank := (allU v).trans res.blank
  have freeV : Missing D v q := by
    intro y key
    by_cases on : OnRim site v y
    · have test := paint v y on
      rw [key] at test
      cases e : rev <;> simp [e,qa,qb] at test
    · exact res.right y ((off v y on) ▸ key)
  let B := bicolour D h q
  have pz : B.Reachable u z := prefixPath.mono (by
    intro x y e
    have edge := e.1
    change C.colour x y=some h ∨ C.colour x y=some q at edge
    change D.colour x y=some h ∨ D.colour x y=some q
    rw [off x y e.2]; exact edge)
  have pv := blankConnected D md res.adj blank h q freeU freeV
  have zu : z≠u := fun e => outside ⟨j,ej.trans e⟩
  have zv : z≠v := fun e => noCommonMissing D md res.adj blank h freeU (e ▸ freeZ)
  exact degreeTwoEnds B (fun w => (bidegrees D h q w).1) pz pv zu zv res.adj.ne
    ((bidegrees D h q z).2 (.inl freeZ)) ((bidegrees D h q u).2 (.inl freeU))
    ((bidegrees D h q v).2 (.inr freeV))

/-- Each of the two rim colours is absent from the alternating path at only
its assigned end. This statement allows arbitrary extra colours outside the rim. -/
theorem uniqueMissing (C : Partial G K) (site : Fin (2*k+1) ↪ V) {a b : K} (frame : Frame C site a b)
    (i : Fin (2*k+1)) :
    (Missing C (site i) a → i=finish k) ∧ (Missing C (site i) b → i=start k) := by
  have align {j} (h : j<2*k) : C.colour (site ⟨j,by omega⟩) (site ⟨j+1,by omega⟩) =
      some (if j%2=0 then a else b) := frame.colour j h
  have lim := i.isLt
  constructor
  · intro m
    apply Fin.ext
    change i.val=2*k
    by_contra ne
    have hi : i.val<2*k := by omega
    by_cases even : i.val%2=0
    · exact m _ (by simpa only [even,ite_true] using align hi)
    · have h := align (j:=i.val-1) (by omega)
      -- At odd index the incoming edge has even index.
      have ev : (i.val-1)%2=0 := by omega
      simp only [ev,ite_true] at h
      have same : (⟨i.val-1+1,by omega⟩ : Fin (2*k+1))=i := Fin.ext (by change i.val-1+1=i.val; omega)
      rw [same] at h
      exact m _ ((C.symmetric _ _).trans h)
  · intro m
    apply Fin.ext
    change i.val=0
    by_contra ne
    by_cases even : i.val%2=0
    · have h := align (j:=i.val-1) (by omega)
      have odd : (i.val-1)%2≠0 := by omega
      simp only [odd,ite_false] at h
      have same : (⟨i.val-1+1,by omega⟩ : Fin (2*k+1))=i := Fin.ext (by change i.val-1+1=i.val; omega)
      rw [same] at h
      exact m _ ((C.symmetric _ _).trans h)
    · have hi : i.val<2*k := by omega
      exact m _ (by simpa only [even,ite_false] using align hi)

/-- With identical pairs the two blank edges of one two-colour component
have identical unordered endpoints. This uses only maximum cardinality
and the endpoint degrees in the actual graph. -/
theorem equalPairBlank [Fintype V] [DecidableEq K] (C : Partial G K) (mc : Maximum C) {a b : K}
    {u v x y : V} (f : Assigned C u v a b) (g : Assigned C x y a b)
    (meet : (bicolour C a b).Reachable u x) :
    (u=x ∧ v=y) ∨ (u=y ∧ v=x) := by
  let B := bicolour C a b
  have uv := blankConnected C mc f.adj f.blank a b f.left f.right
  have xy := blankConnected C mc g.adj g.blank a b g.left g.right
  have belongs {t} (rt : B.Reachable u t) (dt : B.degree t≤1) : t=u ∨ t=v := by
    by_contra! h
    exact degreeTwoEnds B (fun w => (bidegrees C a b w).1) rt uv h.1 h.2 f.adj.ne
      dt ((bidegrees C a b u).2 (.inl f.left)) ((bidegrees C a b v).2 (.inr f.right))
  have xEnds := belongs meet ((bidegrees C a b x).2 (.inl g.left))
  have yEnds := belongs (meet.trans xy) ((bidegrees C a b y).2 (.inr g.right))
  have := g.adj.ne
  rcases xEnds with h|h <;> rcases yEnds with e|e <;> grind

#print axioms PlanarTotal.DisjointRims.missingEndOnRim
#print axioms PlanarTotal.DisjointRims.uniqueMissing
#print axioms PlanarTotal.DisjointRims.equalPairBlank

private theorem frameReach (C : Partial G K) (site : Fin (2*k+1) ↪ V) {a b h q : K} (frame : Frame C site a b)
    (first : a=h ∨ a=q) (second : b=h ∨ b=q) {x y : V} (hx : Site site x) (hy : Site site y) :
    (bicolour C h q).Reachable x y := by
  let B := bicolour C h q
  have go (n : ℕ) (bound : n<2*k+1) : B.Reachable (site (start k)) (site ⟨n,bound⟩) := by
    induction n with
    | zero => exact .rfl
    | succ n ih =>
      have small : n<2*k := by omega
      have e := frame.colour n small
      have adj : B.Adj (site ⟨n,by omega⟩) (site ⟨n+1,bound⟩) := by
        change C.colour _ _=some h ∨ C.colour _ _=some q
        split at e
        · rcases first with eq|eq
          · exact Or.inl (e.trans (congrArg some eq))
          · exact Or.inr (e.trans (congrArg some eq))
        · rcases second with eq|eq
          · exact Or.inl (e.trans (congrArg some eq))
          · exact Or.inr (e.trans (congrArg some eq))
      exact (ih (by omega)).trans adj.reachable
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  exact (go i.val i.isLt).symm.trans (go j.val j.isLt)

structure Blank (V K : Type*) where
  u : V
  v : V
  a : K
  b : K

def Blank.edge (e : Blank V K) : Sym2 V := s(e.u,e.v)
def Blank.mark (e : Blank V K) (x : V) (c : K) := (x=e.u ∧ c=e.a) ∨ (x=e.v ∧ c=e.b)
def Blank.has (e : Blank V K) (c : K) := c=e.a ∨ c=e.b

private theorem orient (C : Partial G K) (e : Blank V K) (valid : Assigned C e.u e.v e.a e.b)
    {c : K} (colour : e.has c) : ∃ u v q, Assigned C u v c q ∧ e.mark u c ∧
      s(u,v)=e.edge ∧ (∀ d, e.has d ↔ d=c ∨ d=q) := by
  rcases colour with rfl|rfl
  · exact ⟨e.u,e.v,e.b,valid,Or.inl ⟨rfl,rfl⟩,rfl,fun _ => Iff.rfl⟩
  · exact ⟨e.v,e.u,e.a,⟨valid.adj.symm,(C.symmetric _ _).trans valid.blank,valid.right,valid.left⟩,
      Or.inr ⟨rfl,rfl⟩,Sym2.eq_swap,fun _ => or_comm⟩

/-- Every family of distinct actual blanks with injective missing-colour
assignments at each vertex gives frames with disjoint edges and disjoint
colour pairs at every shared site. -/
theorem constructFamily [Fintype V] [DecidableEq V] [DecidableEq K] {I : Type*}
    (C : Partial G K) (mc : Maximum C) (blanks : I → Blank V K)
    (valid : ∀ i, Assigned C (blanks i).u (blanks i).v (blanks i).a (blanks i).b)
    (distinct : Function.Injective (fun i => (blanks i).edge))
    (injectiveEnds : ∀ {i j}, i≠j → ∀ x c, (blanks i).mark x c → ¬(blanks j).mark x c) :
    ∃ F : Family V K I, (∀ i, Frame C (F.site i) (F.first i) (F.second i)) ∧
      ∀ i, F.site i (start _)= (blanks i).u ∧ F.site i (finish _)= (blanks i).v ∧
        F.first i=(blanks i).b ∧ F.second i=(blanks i).a := by
  classical
  choose k pos site starts ends frames _ using fun i => rotateBlank C mc (valid i)
  have markedSite (i : I) {x c} (m : (blanks i).mark x c) : Site (site i) x := by
    rcases m with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact ⟨_,starts i⟩
    · exact ⟨_,ends i⟩
  have atColour {i j : I} (ij : i≠j) {l m} (contact : site i l=site j m) {h : K}
      (atI : (blanks i).has h) (atJ : (blanks j).has h) : False := by
    obtain ⟨x,y,p,ei,mx,ex,pi⟩ := orient C (blanks i) (valid i) atI
    obtain ⟨u,v,q,ej,mu,eu,pj⟩ := orient C (blanks j) (valid j) atJ
    have ri := frameReach C (site i) (frames i)
      ((pi _).mp (Or.inr rfl)) ((pi _).mp (Or.inl rfl)) (markedSite i mx) (show Site (site i) (site j m) from ⟨l,contact⟩)
    have rj := frameReach C (site j) (frames j)
      ((pj _).mp (Or.inr rfl)) ((pj _).mp (Or.inl rfl)) (markedSite j mu) (show Site (site j) (site j m) from ⟨m,rfl⟩)
    by_cases same : p=q
    · subst q
      rcases equalPairBlank C mc ei ej (ri.trans rj.symm) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ij (distinct (ex.symm.trans eu))
      · exact ij (distinct (ex.symm.trans (Sym2.eq_swap.trans eu)))
    have qh : q≠h := fun eq => noCommonMissing C mc ej.adj ej.blank h ej.left (eq ▸ ej.right)
    have outside : ¬(blanks i).has q := fun hh => ((pi q).mp hh).elim qh (fun qp => same qp.symm)
    have localNE : (blanks i).b ≠ (blanks i).a := fun eq => noCommonMissing C mc (valid i).adj (valid i).blank _
      (valid i).left (eq ▸ (valid i).right)
    obtain ⟨t,whereU⟩ := missingEndOnRim C mc (site i) localNE (frames i) atI.symm
      (fun eq => outside (Or.inr eq)) (fun eq => outside (Or.inl eq)) ej rj ⟨l,contact⟩
    have missing : Missing C (site i t) h := whereU.symm ▸ ej.left
    apply injectiveEnds ij u h _ mu
    rcases atI with ha|hb
    · have last := (uniqueMissing C (site i) (frames i) t).2 (ha ▸ missing)
      exact Or.inl ⟨whereU.symm.trans ((congrArg (site i) last).trans (starts i)),ha⟩
    · have last := (uniqueMissing C (site i) (frames i) t).1 (hb ▸ missing)
      exact Or.inr ⟨whereU.symm.trans ((congrArg (site i) last).trans (ends i)),hb⟩
  have original {i s t} (c : sameEdge (site i (finish _)) (site i (start _)) s t) : s(s,t)=(blanks i).edge := by
    rw [ends,starts] at c
    rcases c with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Sym2.eq_swap
    · rfl
  let F : Family V K I := {
    half := k, site := site, first := fun i => (blanks i).b, second := fun i => (blanks i).a
    distinct := fun i eq => noCommonMissing C mc (valid i).adj (valid i).blank _ (valid i).left (eq ▸ (valid i).right)
    colourDisjoint := fun {i j} h {l m} e {c} p q => atColour h e p.symm q.symm
    edgeDisjoint := by
      intro i j ne s t ri rj
      obtain ⟨l,el⟩ := hasSite ri
      obtain ⟨m,em⟩ := hasSite rj
      have contact := el.trans em.symm
      have classify (n : I) (r : OnRim (site n) s t) : (s(s,t)=(blanks n).edge ∧ C.colour s t=none) ∨
          ∃ c, (blanks n).has c ∧ C.colour s t=some c := by
        rcases edgeCases C (site n) (frames n) r with ⟨old,blank⟩|alpha|beta
        · exact Or.inl ⟨original old,blank⟩
        · exact Or.inr ⟨_,Or.inr rfl,alpha⟩
        · exact Or.inr ⟨_,Or.inl rfl,beta⟩
      rcases classify i ri with ⟨edge,blank⟩|⟨c,hc,paint⟩ <;> rcases classify j rj with ⟨edge',blank'⟩|⟨d,hd,paint'⟩
      · exact ne (distinct (edge.symm.trans edge'))
      · rw [blank] at paint'; contradiction
      · rw [blank'] at paint; contradiction
      · exact atColour ne contact hc ((Option.some.inj (paint.symm.trans paint')).symm ▸ hd) }
  exact ⟨F,frames,fun i => ⟨starts i,ends i,rfl,rfl⟩⟩

#print axioms PlanarTotal.DisjointRims.constructFamily

end PlanarTotal.DisjointRims
