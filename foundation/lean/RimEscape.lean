module

public import GenuineLinks
public import ExteriorKempe

@[expose] public section

namespace PlanarTotal.RimEscape

open PlanarTotal.MaximalKempe PlanarTotal.TriangleRefill PlanarTotal.RimRotation
open PlanarTotal.RotateBlank PlanarTotal.GenuineLinks PlanarTotal.ExteriorKempe PlanarTotal.TrianglePivot
variable {V K I : Type*} {G : SimpleGraph V} {k : ℕ}

/-- The actual two-hue exterior, with just the edges of one rim removed.
Chords between two of its sites remain in this graph. -/
def exterior (C : Partial G K) (site : Fin (2*k+1) ↪ V) (h p : K) : SimpleGraph V where
  Adj x y := (bicolour C h p).Adj x y ∧ ¬OnRim site x y
  symm.symm _ _ hit := ⟨hit.1.symm,fun rev => hit.2 (onSymm rev)⟩
  loopless.irrefl _ hit := hit.1.ne rfl

/-- An odd rim has a site whose actual exterior two-hue component meets
no other site of that rim. Isolated sites and same-rim chords are included. -/
theorem escapeSite [Fintype V] [DecidableEq V] [DecidableEq K]
    (C : Partial G K) (site : Fin (2*k+1) ↪ V) {a b h p : K} (frame : Frame C site a b)
    (member : p=a ∨ p=b) :
    ∃ n, ∀ m, (exterior C site h p).Reachable (site n) (site m) → m=n := by
  classical
  let H := exterior C site h p
  let _ : DecidableRel H.Adj := Classical.decRel _
  let s := Finset.univ.map site
  have card : s.card=2*k+1 := by simp [s]
  have thin (x : V) : H.degree x≤2 :=
    (H.degree_le_of_le (v:=x) (show H≤bicolour C h p from fun _ _ hit => hit.1)).trans (bidegrees C h p x).1
  have small (n : Fin (2*k+1)) : H.degree (site n)≤1 := by
    change (H.neighborFinset (site n)).card≤1
    apply Finset.card_le_one_iff.mpr
    have same {y} (adj : H.Adj (site n) y) : C.colour (site n) y=some h := by
      rcases adj.1 with e|e
      · exact e
      · apply False.elim (adj.2 (frame.covers n y ?_))
        rcases member with f|f
        · exact Or.inl (f ▸ e)
        · exact Or.inr (f ▸ e)
    intro y z hy hz
    exact C.proper (same ((H.mem_neighborFinset ..).mp hy)) (same ((H.mem_neighborFinset ..).mp hz))
  by_cases isolate : ∃ n, H.degree (site n)=0
  · obtain ⟨n,zero⟩ := isolate
    refine ⟨n,fun m reach => ?_⟩
    by_contra diff
    change H.Reachable (site n) (site m) at reach
    exact (Nat.ne_of_gt (reach.degree_pos_left (site.injective.ne (Ne.symm diff)))) zero
  · have one x (hx : x∈s) : H.degree x=1 := by
      obtain ⟨n,_,rfl⟩ := Finset.mem_map.mp hx
      have nz : H.degree (site n)≠0 := fun z => isolate ⟨n,z⟩
      have le := small n
      omega
    obtain ⟨x,hx,_,_,_,_,only,_⟩ := oddEscape H thin s (card ▸ (show Odd (2*k+1) from ⟨k,rfl⟩)) one
    obtain ⟨n,_,rfl⟩ := Finset.mem_map.mp hx
    exact ⟨n,fun m r => site.injective (only (site m) (Finset.mem_map.mpr ⟨m,Finset.mem_univ _,rfl⟩) r)⟩

/-- The escaping exterior component is closed even in the full rotated graph. -/
theorem closedExterior (C D : Partial G K) (site : Fin (2*k+1) ↪ V) (h p : K)
    (n : Fin (2*k+1)) (only : ∀ m, (exterior C site h p).Reachable (site n) (site m) → m=n)
    (agree : ∀ x y, ¬OnRim site x y → ((bicolour D h p).Adj x y ↔ (bicolour C h p).Adj x y))
    (avoid : ∀ x y, OnRim site x y → D.colour x y≠some h) (free : Missing D (site n) p) :
    let side := (exterior C site h p).Reachable (site n)
    ∀ {x y}, (bicolour D h p).Adj x y → (side x ↔ side y) := by
  let H := exterior C site h p
  let side := H.Reachable (site n)
  have next {x y} (adj : (bicolour D h p).Adj x y) (sx : side x) : side y := by
    by_cases on : OnRim site x y
    · obtain ⟨m,mx⟩ := hasSite on
      have r : H.Reachable (site n) (site m) := mx ▸ sx
      have atN : x=site n := mx.symm.trans (congrArg site (only m r))
      rcases adj with hit|hit
      · exact False.elim (avoid x y on hit)
      · exact False.elim (free y (atN ▸ hit))
    · exact sx.trans (show H.Adj x y from ⟨(agree x y on).mp adj,on⟩).reachable
  dsimp only
  intro x y adj
  exact ⟨next adj,next adj.symm⟩

/-- A new colouring may change the alternating source rim and rims avoiding
the two active hues. Its actual exterior then has the same two-hue graph.
Switch the entire original exterior component, now closed in the full graph. -/
theorem release [Fintype V] [DecidableEq K] (C D : Partial G K) (site : Fin (2*k+1) ↪ V) (h p : K)
    (n : Fin (2*k+1)) (only : ∀ m, (exterior C site h p).Reachable (site n) (site m) → m=n)
    (agree : ∀ x y, ¬OnRim site x y → ((bicolour D h p).Adj x y ↔ (bicolour C h p).Adj x y))
    (avoid : ∀ x y, OnRim site x y → D.colour x y≠some h) (free : Missing D (site n) p) :
    ∃ B : Partial G K, used B=used D ∧ Missing B (site n) h ∧
      (∀ m, m≠n → ∀ y, B.colour (site m) y=D.colour (site m) y) ∧
      (∀ x y, B.colour x y=none ↔ D.colour x y=none) ∧
      ∀ c, c≠h → c≠p → ∀ x, Missing D x c → Missing B x c := by
  classical
  let H := exterior C site h p
  let side := H.Reachable (site n)
  have closed {x y} (adj : (bicolour D h p).Adj x y) : side x ↔ side y :=
    closedExterior C D site h p n only agree avoid free adj
  let B := switch D h p side closed
  have source : side (site n) := .rfl
  refine ⟨B,by ext e; simp [B,used,switch],?_,?_,?_,?_⟩
  · intro y hit
    obtain ⟨c,edge,eq⟩ := Option.map_eq_some_iff.mp hit
    change switchAt side h p (site n) c=h at eq
    rw [show switchAt side h p (site n)=Equiv.swap h p by simp [switchAt,source]] at eq
    have cp := (Equiv.swap h p).injective (eq.trans (Equiv.swap_apply_right h p).symm)
    exact free y (cp ▸ edge)
  · intro m diff y
    have out : ¬side (site m) := fun s => diff (only m s)
    simp [B,switch,switchAt,out]
  · intro x y; simp [B,switch]
  · intro c ch cp x miss y hit
    obtain ⟨d,edge,image⟩ := Option.map_eq_some_iff.mp hit
    change switchAt side h p x d=c at image
    have keeps : switchAt side h p x c=c := by
      by_cases inside : side x <;> simp [switchAt,inside,Equiv.swap_apply_of_ne_of_ne ch cp]
    exact miss y ((switchAt side h p x).injective (image.trans keeps.symm) ▸ edge)

#print axioms PlanarTotal.RimEscape.escapeSite
#print axioms PlanarTotal.RimEscape.release

private theorem paletteOfRotation {C : Partial G K} {site : Fin (2*k+1) ↪ V} {a b : K}
    (frame : Frame C site a b) {x y c} (on : OnRim site x y) (hit : C.colour x y=some c) : c=a ∨ c=b := by
  rcases edgeCases C site frame on with ⟨_,none⟩|first|second
  · simp [hit] at none
  · exact .inl (Option.some.inj (hit.symm.trans first))
  · exact .inr (Option.some.inj (hit.symm.trans second))

/-- Put the blank on the specified oriented rim edge, prescribing exactly
the missing colour at each end, including when the orientation is reversed. -/
theorem turnEdge [Fintype V] [DecidableEq V] (C : Partial G K) (site : Fin (2*k+1) ↪ V)
    {f s p a : K} (fs : f≠s) (frame : Frame C site f s) {x y : V} (on : OnRim site x y)
    (pair : (p=f ∧ a=s) ∨ (p=s ∧ a=f)) : ∃ D : Partial G K,
      Assigned D x y p a ∧ (∀ u v, ¬OnRim site u v → D.colour u v=C.colour u v) ∧
      (∀ w, weight D w=weight C w) ∧ ∀ u v, OnRim site u v → ∀ c, D.colour u v=some c → c=f ∨ c=s := by
  classical
  obtain ⟨n,where'⟩ := on
  have next : shift site (n+1) (start _)=site (n+1) := by change site (n+1+0)=_; simp
  have prev : shift site (n+1) (finish _)=site n := by
    change site (n+1+finish k)=_
    have eq := endStep k
    have zero : finish k+1=0 := eq
    rw [add_assoc,add_comm 1,zero,add_zero]
  have go (b : Bool) (a' b' : K) (left : (if b then s else f)=a') (right : (if b then f else s)=b') :
      ∃ D : Partial G K, Assigned D (site n) (site (n+1)) a' b' ∧
        (∀ u v, ¬OnRim site u v → D.colour u v=C.colour u v) ∧ (∀ w, weight D w=weight C w) ∧
        ∀ u v, OnRim site u v → ∀ c, D.colour u v=some c → c=f ∨ c=s := by
    obtain ⟨D,assigned,off,size,pal⟩ := rotateFrame C site fs frame (n+1) b
    refine ⟨D,by simpa only [prev,next,left,right] using assigned,off,size,?_⟩
    intro u v rim c edge
    have hit := pal u v rim
    rw [edge] at hit
    cases b <;> simp at hit <;> tauto
  rcases where' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact go false _ _ rfl rfl
    · exact go true _ _ rfl rfl
  · have swap (D : Partial G K) (put : Assigned D (site n) (site (n+1)) a p) :
        Assigned D (site (n+1)) (site n) p a :=
      ⟨put.adj.symm,(D.symmetric _ _).trans put.blank,put.right,put.left⟩
    have back : ∃ b : Bool, (if b then s else f)=a ∧ (if b then f else s)=p := by
      rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨true,rfl,rfl⟩
      · exact ⟨false,rfl,rfl⟩
    obtain ⟨b,l,r⟩ := back
    obtain ⟨D,put,off,rank,pal⟩ := go b a p l r
    exact ⟨D,swap D put,off,rank,pal⟩

theorem noPivotGain [Fintype V] (C : Partial G K) (mc : Maximum C) {x y z : V} {h a : K}
    (ah : a≠h) (xy : G.Adj x y) (blank : C.colour x y=none) (free : Missing C x h)
    (yz : C.colour y z=some h) (ay : Missing C y a) (az : Missing C z a) : False := by
  obtain ⟨D,move⟩ := pivotEdge C xy blank free yz
  have keep {w} (missing : Missing C w a) : Missing D w a := by
    intro v edge
    by_cases p : sameEdge x y w v
    · exact ah (Option.some.inj (edge.symm.trans ((move.move w v).1 p)))
    by_cases q : sameEdge y z w v
    · have no := (move.move w v).2.1 q
      simp [edge] at no
    · exact missing v (((move.move w v).2.2 p q).symm.trans edge)
  have mD : Maximum D := by
    intro E
    have same : (used D).card=(used C).card := by rw [weightOne,weightOne,move.rank]
    rw [same]; exact mc E
  exact noCommonMissing D mD (C.supported yz) ((move.move y z).2.1 (Or.inl ⟨rfl,rfl⟩)) a (keep ay) (keep az)

/-- Some source site has no cyclic neighbour that sends an h-link to a
target carrying a but not p. The source pair is {p,a}. This supplies the
singleton-intersection branch of the concentration argument for every odd
rim length, in a maximum colouring on the original graph. -/
theorem singletonGap [Fintype V] [DecidableEq V] [DecidableEq K] [Fintype I]
    (C : Partial G K) (mc : Maximum C) (F : Family V K I)
    (frames : ∀ i, Frame C (F.site i) (F.first i) (F.second i)) (i : I) {a p h : K}
    (pair : (p=F.first i ∧ a=F.second i) ∨ (p=F.second i ∧ a=F.first i))
    (exteriorHue : ¬Carries F i h) :
    ∃ n, ∀ s, OnRim (F.site i) (F.site i n) (F.site i s) →
      ∀ j, i≠j → Carries F j a → ¬Carries F j p →
        ∀ t, C.colour (F.site i s) (F.site j t)≠some h := by
  classical
  have pSource : Carries F i p := pair.elim (fun w => Or.inl w.1) (fun w => Or.inr w.1)
  have aSource : Carries F i a := pair.elim (fun w => Or.inr w.2) (fun w => Or.inl w.2)
  have ah : a≠h := fun eq => exteriorHue (eq ▸ aSource)
  have ap : a≠p := by
    rcases pair with ⟨pf,as'⟩|⟨ps,af⟩
    · rw [pf,as']; exact (F.distinct i).symm
    · rw [ps,af]; exact F.distinct i
  obtain ⟨n,only⟩ := escapeSite C (F.site i) (h:=h) (frames i) pSource
  refine ⟨n,?_⟩
  intro s near j ij target notP t link
  let x := F.site i n
  let y := F.site i s
  let z := F.site j t
  have yz : G.Adj y z := C.supported link
  have everywhere := offEveryRim C mc F frames ij aSource target s t yz
  have notH : ¬Carries F j h := by
    intro own
    have reverse : C.colour z y=some h := (C.symmetric _ _).trans link
    have on := (frames j).covers t y (by rcases own with eq|eq <;> [exact Or.inl (eq ▸ reverse); exact Or.inr (eq ▸ reverse)])
    exact everywhere j (onSymm on)
  let flip := decide (a=F.first j)
  obtain ⟨U,tag,offJ,sizeJ,palJ⟩ := rotateFrame C (F.site j) (F.distinct j) (frames j) t flip
  have localJ u v (on : OnRim (F.site j) u v) c (e : U.colour u v=some c) : Carries F j c := by
    have old := palJ u v on
    rw [e] at old
    unfold Carries
    cases f : flip <;> simp [f] at old <;> tauto
  have zs : shift (F.site j) t (start _)=z := by change F.site j (t+0)=z; simp [z]
  have az : Missing U z a := by
    have free := tag.right; rw [zs] at free
    rcases target with eq|eq
    · simpa [flip,eq] using free
    · simpa [flip,eq,(F.distinct j).symm] using free
  have pairSame (u v) : (bicolour U h p).Adj u v ↔ (bicolour C h p).Adj u v := by
    by_cases on : OnRim (F.site j) u v
    · apply iff_of_false
      · rintro (e|e)
        · exact notH (localJ u v on _ e)
        · exact notP (localJ u v on _ e)
      · rintro (e|e)
        · exact notH (paletteOfRotation (frames j) on e)
        · exact notP (paletteOfRotation (frames j) on e)
    · change (_=some h ∨ _=some p) ↔ (_=some h ∨ _=some p)
      rw [offJ u v on]
  have frameI := (otherCircles C U F ij.symm offJ localJ).1 (frames i)
  obtain ⟨D,put,offI,sizeI,huesI⟩ := turnEdge U (F.site i) (F.distinct i) frameI near pair
  have outZ (w : V) (on : OnRim (F.site i) z w) : False := by
    obtain ⟨m,eq⟩ := hasSite on
    exact F.colourDisjoint ij eq aSource target
  have azD : Missing D z a := fun w edge => az w ((offI z w (outZ w)).symm.trans edge)
  have equal (u v) (out : ¬OnRim (F.site i) u v) :
      (bicolour D h p).Adj u v ↔ (bicolour C h p).Adj u v := by
    change (D.colour u v=some h ∨ D.colour u v=some p) ↔ _
    rw [offI u v out]; exact pairSame u v
  obtain ⟨B,usedEq,miss,other,blanks,keep⟩ := release C D (F.site i) h p n only equal
    (fun u v on e => exteriorHue (huesI u v on h e)) put.left
  have maxB : Maximum B := by
    intro E
    have same : (used D).card=(used C).card := by rw [weightOne,weightOne,sizeI,sizeJ]
    rw [usedEq,same]; exact mc E
  have sn : s≠n := fun eq => put.adj.ne (congrArg (F.site i) eq.symm)
  have still : B.colour y z=some h :=
    (other s sn z).trans ((offI y z (everywhere i)).trans ((offJ y z (everywhere j)).trans link))
  exact noPivotGain B maxB ah put.adj ((blanks x y).mpr put.blank) miss still
    (keep a ah ap y put.right) (keep a ah ap z azD)

#print axioms PlanarTotal.RimEscape.singletonGap

end PlanarTotal.RimEscape
