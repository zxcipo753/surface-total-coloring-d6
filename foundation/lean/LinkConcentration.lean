module

public import RimEscape
public import Closure.CycleCore

@[expose] public section

namespace PlanarTotal.LinkConcentration

open PlanarTotal.MaximalKempe PlanarTotal.TriangleRefill PlanarTotal.RimRotation
open PlanarTotal.RotateBlank PlanarTotal.GenuineLinks PlanarTotal.RimEscape
variable {V K I : Type*} {G : SimpleGraph V}

private theorem repaintUsed [Fintype V] (C : Partial G K) {x u} (e : G.Adj x u) {p h : K}
    (mx : Missing C x p) (mu : Missing C u p) (old : C.colour x u=some h) :
    used (paintEdge C e p mx mu)=used C := by
  classical
  ext cell
  obtain ⟨s,t⟩ := cell
  simp only [used,Finset.mem_filter_univ]
  change (if sameEdge x u s t then some p else C.colour s t).isSome=true ↔ (C.colour s t).isSome=true
  by_cases on : sameEdge x u s t
  · rcases on with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp [sameEdge,old]
    · simp [sameEdge,(C.symmetric _ _).trans old]
  · simp [on]

private theorem fourExposed [Fintype V] (D : Partial G K) (optimal : Maximum D) {x y u v : V} {p q h : K}
    (pq : p≠q) (uy : u≠y) (put : Assigned D x y p q) (du : Missing D u p) (dv : Missing D v q)
    (ux : D.colour x u=some h) (vy : D.colour y v=some h) : False := by
  classical
  have xu := D.supported ux
  have ph : p≠h := fun e => put.left u (e.symm ▸ ux)
  have qh : q≠h := fun e => put.right v (e.symm ▸ vy)
  let A := paintEdge D xu p put.left du
  have skip : ¬sameEdge x u y v := by
    rintro (⟨e,_⟩|⟨e,_⟩)
    · exact put.adj.ne e.symm
    · exact uy e.symm
  have other : A.colour y v=some h := by simpa [A,paintEdge,skip] using vy
  have empty : A.colour x y=none := by
    have sv : ¬sameEdge x u x y := by
      rintro (⟨_,e⟩|⟨e,_⟩)
      · exact uy e.symm
      · exact xu.ne e
    simpa [A,paintEdge,sv] using put.blank
  have free : Missing A x h := by
    intro w hit
    change (if sameEdge x u x w then some p else D.colour x w)=some h at hit
    split at hit
    · exact ph (Option.some.inj hit)
    · rename_i no
      exact no (Or.inl ⟨rfl,D.proper hit ux⟩)
  have keep {w} (old : Missing D w q) : Missing A w q := by
    intro z hit
    change (if sameEdge x u w z then some p else D.colour w z)=some q at hit
    split at hit
    · exact pq (Option.some.inj hit)
    · exact old z hit
  have maximum : Maximum A := by
    intro E
    rw [show used A=used D from repaintUsed D xu put.left du ux]
    exact optimal E
  exact noPivotGain A maximum qh put.adj empty free other (keep put.right) (keep dv)

/-- Neighbouring source sites with same-hue links to two different targets
cannot have distinct representatives in their two palette intersections. -/
theorem adjacentTargets [Fintype V] [DecidableEq V] [Fintype I] (C : Partial G K) (mc : Maximum C)
    (F : Family V K I) (fr : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
    {i j l : I} (ij : i≠j) (il : i≠l) (jl : j≠l) {p q h : K}
    (pi' : Carries F i p) (qi : Carries F i q) (pj : Carries F j p) (ql : Carries F l q)
    (s t : Fin (2*F.half i+1)) (m : Fin (2*F.half j+1)) (n : Fin (2*F.half l+1))
    (near : OnRim (F.site i) (F.site i s) (F.site i t))
    (first : C.colour (F.site i s) (F.site j m)=some h) (second : C.colour (F.site i t) (F.site l n)=some h) : p=q := by
  classical
  by_contra pq
  have pair : (p=F.first i ∧ q=F.second i) ∨ (p=F.second i ∧ q=F.first i) := by
    rcases pi' with e|e <;> rcases qi with f|f <;> grind
  let x := F.site i s
  let y := F.site i t
  let u := F.site j m
  let v := F.site l n
  have xu : G.Adj x u := C.supported first
  have yv : G.Adj y v := C.supported second
  have offX := offEveryRim C mc F fr ij pi' pj s m xu
  have offY := offEveryRim C mc F fr il qi ql t n yv
  let S : Finset I := {j,l}
  let r := Function.update (Function.update (fun d : I => (0 : Fin (2*F.half d+1))) j m) l n
  let want d := if d=j then p else q
  let rev d := decide (want d=F.first d)
  obtain ⟨B,waiting,done',size,off⟩ := rotateSubfamily C F fr r rev S
  have opens d (ind : d∈S) (carry : Carries F d (want d)) : Missing B (F.site d (r d)) (want d) := by
    have old := (done' d ind).right
    have place : shift (F.site d) (r d) (start _)=F.site d (r d) := by change F.site d (r d+0)=_; simp
    rw [place] at old
    rcases carry with c|c
    · simpa [rev,c] using old
    · simpa [rev,c,(F.distinct d).symm] using old
  have pu : Missing B u p := by simpa [u,r,want,jl] using opens j (by simp [S]) (by simpa [want] using pj)
  have qv : Missing B v q := by simpa [v,r,want,Ne.symm jl] using opens l (by simp [S]) (by simpa [want,Ne.symm jl] using ql)
  obtain ⟨D,put,stay,weightD,_⟩ := turnEdge B (F.site i) (F.distinct i) (waiting i (by simp [S,ij,il])) near pair
  have outU w (on : OnRim (F.site i) u w) : False := by
    obtain ⟨g,eq⟩ := hasSite on; exact F.colourDisjoint ij eq pi' pj
  have outV w (on : OnRim (F.site i) v w) : False := by
    obtain ⟨g,eq⟩ := hasSite on; exact F.colourDisjoint il eq qi ql
  have du : Missing D u p := fun w hit => pu w ((stay u w (outU w)).symm.trans hit)
  have dv : Missing D v q := fun w hit => qv w ((stay v w (outV w)).symm.trans hit)
  have ux : D.colour x u=some h := (stay x u (offX i)).trans ((off x u (fun d _ => offX d)).trans first)
  have vy : D.colour y v=some h := (stay y v (offY i)).trans ((off y v (fun d _ => offY d)).trans second)
  have optimal : Maximum D := by
    intro E
    have same : (used D).card=(used C).card := by rw [weightOne,weightOne,weightD,size]
    rw [same]; exact mc E
  exact fourExposed D optimal pq (fun eq => F.colourDisjoint ij eq.symm pi' pj) put du dv ux vy

#print axioms PlanarTotal.LinkConcentration.adjacentTargets

private theorem rimFacts {k : ℕ} (positive : 0<k) (site : Fin (2*k+1) ↪ V) (gap : Fin (2*k+1)) :
    (∀ s, ∃ t, t≠gap ∧ OnRim site (site s) (site t)) ∧
    ∀ P : Fin (2*k+1) → Prop,
      (∀ s t, s≠gap → t≠gap → OnRim site (site s) (site t) → P s → P t) →
      ∀ u v, u≠gap → v≠gap → P u → P v := by
  classical
  cases k with
  | zero => omega
  | succ n =>
    let H := SimpleGraph.cycleGraph (2*n+3)
    let R : PlanarTotal.Closure.Lists.Rim H (2*n) := ⟨Function.Embedding.refl _,fun _ _ => Iff.rfl⟩
    have rim {s t : Fin (2*n+3)} (adj : H.Adj s t) : OnRim site (site s) (site t) := by
      rcases SimpleGraph.cycleGraph_adj.mp adj with e|e
      · have eq : s=t+1 := by rw [sub_eq_iff_eq_add] at e; simpa [add_comm] using e
        exact ⟨t,Or.inr ⟨congrArg site eq,rfl⟩⟩
      · have eq : t=s+1 := by rw [sub_eq_iff_eq_add] at e; simpa [add_comm] using e
        exact ⟨s,Or.inl ⟨rfl,congrArg site eq⟩⟩
    have linked : PlanarTotal.Closure.Lists.Linked H (Finset.univ.erase gap) := by
      have all : R.sites=Finset.univ := Finset.eq_univ_of_forall fun v => Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩
      have identity : R.site gap=gap := rfl
      have conn := R.linkedErase gap
      apply (show R.sites.erase (R.site gap)=Finset.univ.erase gap by ext z; simp only [Finset.mem_erase,all,identity]) ▸ conn
    constructor
    · intro s
      by_contra! stuck
      have incl : H.neighborFinset s ⊆ {gap} := by
        intro t ht; apply Finset.mem_singleton.mpr
        by_contra diff
        exact stuck t diff (rim ((H.mem_neighborFinset ..).mp ht))
      have bound := Finset.card_le_card incl
      rw [H.card_neighborFinset_eq_degree, show H.degree s=2 from SimpleGraph.cycleGraph_degree_three_le,
        Finset.card_singleton] at bound
      omega
    · intro P step u v uo vo atU
      by_contra notV
      let U := Finset.univ.erase gap
      let T := U.filter P
      have uMem : u∈T := by simp [T,U,uo,atU]
      have vMem : v∈U := by simp [U,vo]
      obtain ⟨s,hs,t,ht,no,adj⟩ := linked T (Finset.filter_subset ..) ⟨u,uMem⟩ ⟨v,vMem,by simp [T,notV]⟩
      obtain ⟨sMem,atS⟩ := Finset.mem_filter.mp hs
      exact no (Finset.mem_filter.mpr ⟨ht,step s t (Finset.mem_erase.mp sMem).1 (Finset.mem_erase.mp ht).1 (rim adj) atS⟩)

/-- A physical edge of the specified hue to the indicated other circle,
with at least one hue shared by the two circle palettes. -/
def LinksTo (C : Partial G K) (F : Family V K I) (i : I) (h : K) (s : Fin (2*F.half i+1)) (j : I) :=
  i≠j ∧ ∃ m, C.colour (F.site i s) (F.site j m)=some h ∧ ∃ a, Carries F i a ∧ Carries F j a

private theorem passes [Fintype V] [DecidableEq V] [Fintype I] (C : Partial G K) (mc : Maximum C)
    (F : Family V K I) (fr : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
    {i j l : I} {a h : K} {s t} (sj : LinksTo C F i h s j) (tl : LinksTo C F i h t l)
    (near : OnRim (F.site i) (F.site i s) (F.site i t)) (ai : Carries F i a) (aj : Carries F j a) : Carries F l a := by
  classical
  by_cases eq : j=l
  · exact eq ▸ aj
  obtain ⟨ij,m,x,_⟩ := sj
  obtain ⟨il,n,y,b,bi,bl⟩ := tl
  have same := adjacentTargets C mc F fr ij il eq ai bi aj bl s t m n near x y
  exact same.symm ▸ bl

private theorem fullForces [Fintype V] [DecidableEq V] [Fintype I] (C : Partial G K) (mc : Maximum C)
    (F : Family V K I) (fr : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
    {i j l : I} {h : K} {s t} (sj : LinksTo C F i h s j) (tl : LinksTo C F i h t l)
    (near : OnRim (F.site i) (F.site i s) (F.site i t))
    (full : Carries F j (F.first i) ∧ Carries F j (F.second i)) : j=l := by
  classical
  by_contra ne
  obtain ⟨ij,m,x,_⟩ := sj
  obtain ⟨il,n,y,b,bi,bl⟩ := tl
  have f := adjacentTargets C mc F fr ij il ne (Or.inl rfl) bi full.1 bl s t m n near x y
  have g := adjacentTargets C mc F fr ij il ne (Or.inr rfl) bi full.2 bl s t m n near x y
  exact F.distinct i (f.trans g.symm)

/-- When the given link hue occurs at every site with at most one exception,
all links of that hue from the source end on a single other circle, with
the identical unordered palette. The conclusion quantifies over every possible
interpretation of a physical link at a shared site, including the omitted site. -/
theorem concentrated [Fintype V] [DecidableEq V] [DecidableEq K] [Fintype I]
    (C : Partial G K) (mc : Maximum C) (F : Family V K I)
    (fr : ∀ i, Frame C (F.site i) (F.first i) (F.second i)) (i : I) (h : K) (gap : Fin (2*F.half i+1))
    (dense : ∀ s, s≠gap → ∃ j, LinksTo C F i h s j) :
    ∃ j, i≠j ∧ ((F.first i=F.first j ∧ F.second i=F.second j) ∨
      (F.first i=F.second j ∧ F.second i=F.first j)) ∧
      ∀ s l, LinksTo C F i h s l → l=j := by
  classical
  have pos : 0<F.half i := by
    by_contra! zero
    have last : finish (F.half i)+1=finish (F.half i) := by
      have nul : F.half i=0 := by omega
      rw [nul]; decide
    exact ((fr i).along (finish _)).ne (congrArg (F.site i) last.symm)
  obtain ⟨neighbour,uniform⟩ := rimFacts pos (F.site i) gap
  obtain ⟨base,baseNe,_⟩ := neighbour gap
  let pick s := if yes : ∃ j, LinksTo C F i h s j then yes.choose else i
  have link {s} (away : s≠gap) : LinksTo C F i h s (pick s) := by
    have yes := dense s away
    simpa [pick,yes] using yes.choose_spec
  have baseLink := link baseNe
  obtain ⟨key,edge,c,ci,cb⟩ := baseLink.2
  have noH : ¬Carries F i h := by
    intro own
    have on := (fr i).covers base _ (by rcases own with e|e <;> [exact Or.inl (e ▸ edge);exact Or.inr (e ▸ edge)])
    exact offEveryRim C mc F fr baseLink.1 ci cb base key (C.supported edge) i on
  have same {d} (di : Carries F i d) {s} (away : s≠gap) : Carries F (pick s) d ↔ Carries F (pick base) d := by
    have extend := uniform (fun v => Carries F (pick v) d)
      (fun _ _ ls lt adj owns => passes C mc F fr (link ls) (link lt) adj di owns)
    exact ⟨extend s base away baseNe,extend base s baseNe away⟩
  have full : Carries F (pick base) (F.first i) ∧ Carries F (pick base) (F.second i) := by
    by_contra notBoth
    have single : ∃ p a, ((p=F.first i ∧ a=F.second i) ∨ (p=F.second i ∧ a=F.first i)) ∧
        Carries F (pick base) a ∧ ¬Carries F (pick base) p := by
      by_cases f : Carries F (pick base) (F.first i)
      · exact ⟨_,_,Or.inr ⟨rfl,rfl⟩,f,fun s => notBoth ⟨f,s⟩⟩
      · rcases ci with eq|eq
        · exact False.elim (f (eq ▸ cb))
        · exact ⟨_,_,Or.inl ⟨rfl,rfl⟩,eq ▸ cb,f⟩
    obtain ⟨p,a,pair,yes,no⟩ := single
    have pi' : Carries F i p := pair.elim (fun e => Or.inl e.1) (fun e => Or.inr e.1)
    have ai : Carries F i a := pair.elim (fun e => Or.inr e.2) (fun e => Or.inl e.2)
    obtain ⟨n,trap⟩ := singletonGap C mc F fr i pair noH
    obtain ⟨s,sn,near⟩ := neighbour n
    obtain ⟨ij,t,spoke,_⟩ := link sn
    exact trap s near _ ij ((same ai sn).mpr yes) (fun got => no ((same pi' sn).mp got)) t spoke
  have eqTarget {s} (away : s≠gap) : pick s=pick base := by
    apply uniform (fun w => pick w=pick base) _ base s baseNe away rfl
    intro u v uo vo near atU
    have f := fullForces C mc F fr (link uo) (link vo) near (atU ▸ full)
    exact f.symm.trans atU
  have palettes : (F.first i=F.first (pick base) ∧ F.second i=F.second (pick base)) ∨
      (F.first i=F.second (pick base) ∧ F.second i=F.first (pick base)) := by
    have diff := F.distinct i
    rcases full.1 with f|f <;> rcases full.2 with s|s <;> grind
  refine ⟨pick base,baseLink.1,palettes,?_⟩
  intro s l actual
  obtain ⟨t,away,near⟩ := neighbour s
  have unchanged := eqTarget away
  have f := fullForces C mc F fr (link away) actual (onSymm near) (unchanged ▸ full)
  exact f.symm.trans unchanged

#print axioms PlanarTotal.LinkConcentration.concentrated

/-- Two same-hue spokes between equal-palette disjoint rims cannot be
consecutive on both rims. This rules out an aligned pair on the original
graph without an embedding assumption. -/
theorem noAligned [Fintype V] [DecidableEq V] [Fintype I] (C : Partial G K) (mc : Maximum C)
    (F : Family V K I) (fr : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
    {i j : I} (ij : i≠j)
    (pair : (F.first i=F.first j ∧ F.second i=F.second j) ∨ (F.first i=F.second j ∧ F.second i=F.first j))
    {s t : Fin (2*F.half i+1)} {m n : Fin (2*F.half j+1)} {h : K}
    (near : OnRim (F.site i) (F.site i s) (F.site i t))
    (first : C.colour (F.site i s) (F.site j m)=some h) (second : C.colour (F.site i t) (F.site j n)=some h) :
    ¬OnRim (F.site j) (F.site j m) (F.site j n) := by
  classical
  intro far
  have pj : Carries F j (F.first i) := pair.elim (fun e => Or.inl e.1) (fun e => Or.inr e.1)
  have qj : Carries F j (F.second i) := pair.elim (fun e => Or.inr e.2) (fun e => Or.inl e.2)
  have offX := offEveryRim C mc F fr ij (Or.inl rfl) pj s m (C.supported first)
  have offY := offEveryRim C mc F fr ij (Or.inr rfl) qj t n (C.supported second)
  obtain ⟨B,target,offJ,sizeJ,huesJ⟩ := turnEdge C (F.site j) (F.distinct j) (fr j) far pair
  have waiting := (otherCircles C B F ij.symm offJ huesJ).1 (fr i)
  obtain ⟨D,put,offI,sizeI,_⟩ := turnEdge B (F.site i) (F.distinct i) waiting near (Or.inl ⟨rfl,rfl⟩)
  have disjoint (u : Fin (2*F.half i+1)) (v : Fin (2*F.half j+1)) : F.site i u≠F.site j v :=
    fun eq => F.colourDisjoint ij eq (Or.inl rfl) pj
  have out (v : Fin (2*F.half j+1)) (z : V) (on : OnRim (F.site i) (F.site j v) z) : False := by
    obtain ⟨u,eq⟩ := hasSite on; exact disjoint u v eq
  have maximum : Maximum D := by
    intro E
    have same : (used D).card=(used C).card := by rw [weightOne,weightOne,sizeI,sizeJ]
    rw [same]; exact mc E
  exact fourExposed D maximum (F.distinct i) (Ne.symm (disjoint t m)) put
    (fun w hit => target.left w ((offI _ w (out m w)).symm.trans hit))
    (fun w hit => target.right w ((offI _ w (out n w)).symm.trans hit))
    ((offI _ _ (offX i)).trans ((offJ _ _ (offX j)).trans first))
    ((offI _ _ (offY i)).trans ((offJ _ _ (offY j)).trans second))

#print axioms PlanarTotal.LinkConcentration.noAligned

end PlanarTotal.LinkConcentration
