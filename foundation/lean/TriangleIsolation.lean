module

public import TrianglePivot
public import RetagRotation

@[expose] public section

namespace PlanarTotal.TriangleIsolation

open PlanarTotal.MaximalKempe PlanarTotal.TriangleRefill PlanarTotal.RimRotation
open PlanarTotal.RotateBlank PlanarTotal.BlankAssignments PlanarTotal.RankedFrames
open PlanarTotal.RetagRotation PlanarTotal.TrianglePivot
variable {V K I : Type*} {G : SimpleGraph V} {k : ℕ}

theorem positive {C : Partial G K} {site : Fin (2*k+1) ↪ V} {a b : K}
    (frame : Frame C site a b) : 0<k := by
  by_contra! zero
  have one : k=0 := by omega
  subst k
  exact (frame.along 0).ne (congrArg site (by decide))

theorem firstExit {C : Partial G K} {site : Fin (2*k+1) ↪ V} {a b : K}
    (frame : Frame C site a b) : C.colour (site (start k)) (site (start k+1))=some a := by
  have pos := positive frame
  have next : start k+1=(⟨1,by omega⟩ : Fin (2*k+1)) := Fin.ext (by rw [step _ (by change 0<2*k; omega)]; rfl)
  rw [next]
  simpa [start] using frame.colour 0 (by omega)

theorem farExit {C : Partial G K} {site : Fin (2*k+1) ↪ V} {a b : K}
    (frame : Frame C site a b) (tri : k=1) : C.colour (site (finish k)) (site (start k+1))=some b := by
  subst k
  exact (C.symmetric _ _).trans (by simpa [finish,start] using frame.colour 1 (by decide))

private theorem triangleClique (site : Fin (2*k+1) ↪ V) (tri : k=1)
    (i j : Fin (2*k+1)) (different : site i≠site j) : OnRim site (site i) (site j) := by
  subst k
  have all : ∀ i j : Fin 3, i≠j → j=i+1 ∨ i=j+1 := by decide
  rcases all i j (fun h => different (congrArg site h)) with h|h
  · exact ⟨i,Or.inl ⟨rfl,congrArg site h⟩⟩
  · exact ⟨j,Or.inr ⟨congrArg site h,rfl⟩⟩

theorem agreeOnRim (C D : Partial G K) (site : Fin (2*k+1) ↪ V) {a b : K}
    (left : Frame C site a b) (right : Frame D site a b) {x y : V} (on : OnRim site x y) :
    C.colour x y=D.colour x y := by
  have eq (i : Fin (2*k+1)) : C.colour (site i) (site (i+1))=D.colour (site i) (site (i+1)) := by
    by_cases same : i=finish k
    · simpa [same,endStep] using left.blank.trans right.blank.symm
    · have hi : i.val<2*k := by
        have idiff : i.val≠2*k := fun h => same (Fin.ext h)
        have := i.isLt; omega
      have move : i+1=⟨i.val+1,by omega⟩ := Fin.ext (step i hi)
      rw [move]
      exact (left.colour _ hi).trans (right.colour _ hi).symm
  obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := on
  · exact eq i
  · exact (C.symmetric _ _).trans ((eq i).trans (D.symmetric _ _))

private theorem commonStart [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (S : Scheme G) (F : Family V (Fin 6) I)
    (minimum : ∀ T : Scheme G, Valid T → (∀ w, weight T.colouring w=weight S.colouring w) → triangles S≤triangles T)
    (frames : ∀ i, Frame S.colouring (F.site i) (F.first i) (F.second i))
    (cover : ∀ x y, G.Adj x y → S.colouring.colour x y=none → ∃ i, sameEdge x y (F.site i (start _)) (F.site i (finish _)))
    (count : triangles S=(Finset.univ.filter fun i => F.half i=1).card)
    (r : (i : I) → Fin (2*F.half i+1)) {t j : I} (tj : t≠j) (triangle : F.half t=1)
    (meet : shift (F.site t) (r t) (start _)=shift (F.site j) (r j) (start _)) : False := by
  classical
  let site (i : I) := shift (F.site i) (r i)
  let x := site t (start _)
  let y := site t (finish _)
  let z := site t (start _+1)
  let u := site j (finish _)
  let v := site j (start _+1)
  let turn (b : Bool) (i : I) := if i=t then b else false
  choose T valid sizes newFrames tags number outside _ using fun b : Bool => completeRotation S.colouring F frames cover r (turn b)
  have xAtU : x=site j (start _) := meet
  have blT b : (T b).colouring.colour x y=none := ((T b).colouring.symmetric _ _).trans (newFrames b t).blank
  have xy : G.Adj x y := by simpa only [endStep] using ((newFrames false t).along (finish _)).symm
  have blU b : (T b).colouring.colour x u=none := by
    rw [xAtU]; exact ((T b).colouring.symmetric _ _).trans (newFrames b j).blank
  have xu : G.Adj x u := by rw [xAtU]; simpa only [endStep] using ((newFrames false j).along (finish _)).symm
  have onU : OnRim (F.site j) x u := by rw [xAtU]; exact onSymm (closureOn _ _)
  have onT : OnRim (F.site t) x y := onSymm (closureOn _ _)
  have uy : u≠y := fun h => F.edgeDisjoint tj onT (h ▸ onU)
  have notOnTriangle : ¬OnRim (F.site t) u v := by
    intro on
    obtain ⟨m,hm⟩ := hasSite on
    have n : F.site t (r t+start _)=x := rfl
    have edge := triangleClique (F.site t) triangle (r t+start _) m (by rw [n,hm]; exact xu.ne)
    rw [n,hm] at edge
    exact F.edgeDisjoint tj edge onU
  have stable : (T false).colouring.colour u v=(T true).colouring.colour u v := by
    by_cases all : ∀ i, ¬OnRim (F.site i) u v
    · exact (outside false _ _ all).trans (outside true _ _ all).symm
    · push Not at all
      obtain ⟨i,on⟩ := all
      have ne : i≠t := fun h => notOnTriangle (h ▸ on)
      have f := newFrames false i
      have g := newFrames true i
      simp only [turn,ne,ite_false,Bool.false_eq_true] at f g
      exact agreeOnRim _ _ _ f g ((shiftRim _ _ _ _).mpr on)
  have impossible (b : Bool) (chord : (T b).colouring.colour u v≠some ((T b).tag x y)) : False := by
    have xz : (T b).colouring.colour x z=some ((T b).tag y x) := by
      change (T b).colouring.colour _ _=some ((T b).tag (site t (finish _)) (site t (start _)))
      rw [(tags b t).1]; exact firstExit (newFrames b t)
    have yz : (T b).colouring.colour y z=some ((T b).tag x y) := by
      change (T b).colouring.colour _ _=some ((T b).tag (site t (start _)) (site t (finish _)))
      rw [(tags b t).2]; exact farExit (newFrames b t) triangle
    have xv : (T b).colouring.colour x v=some ((T b).tag u x) := by
      rw [xAtU]; change (T b).colouring.colour _ _=some ((T b).tag (site j (finish _)) (site j (start _)))
      rw [(tags b j).1]; exact firstExit (newFrames b j)
    obtain ⟨A,ok,unchanged,decrease⟩ := sharedSiteSwap (T b) (valid b) xy (blT b) xz yz xu (blU b) uy xv chord
    have le := minimum A ok (fun w => unchanged ▸ sizes b w)
    rw [number b,←count] at decrease
    exact (not_lt_of_ge le) decrease
  by_cases safe : (T false).colouring.colour u v≠some ((T false).tag x y)
  · exact impossible false safe
  · apply impossible true
    intro colour
    have both := Option.some.inj ((not_not.mp safe).symm.trans (stable.trans colour))
    have f : (T false).tag x y=F.second t := by simpa [x,y,site,turn] using (tags false t).2
    have g : (T true).tag x y=F.first t := by simpa [x,y,site,turn] using (tags true t).2
    exact (F.distinct t) (g.symm.trans (both.symm.trans f))

/-- A triangular member of the complete selected family in a scheme with
minimum triangle count at its edge-colour weights has no site on any other member. -/
theorem isolated [Fintype V] [DecidableEq V] [Fintype I] (S : Scheme G) (F : Family V (Fin 6) I)
    (minimum : ∀ T : Scheme G, Valid T → (∀ w, weight T.colouring w=weight S.colouring w) → triangles S≤triangles T)
    (frames : ∀ i, Frame S.colouring (F.site i) (F.first i) (F.second i))
    (cover : ∀ x y, G.Adj x y → S.colouring.colour x y=none → ∃ i, sameEdge x y (F.site i (start _)) (F.site i (finish _)))
    (count : triangles S=(Finset.univ.filter fun i => F.half i=1).card)
    {t j : I} (tj : t≠j) (triangle : F.half t=1) (n m) : F.site t n≠F.site j m := by
  classical
  let r := Function.update (Function.update (fun i : I => (0 : Fin (2*F.half i+1))) j m) t n
  intro eq
  apply commonStart S F minimum frames cover count r tj triangle
  change F.site t (r t+0)=F.site j (r j+0)
  simpa [r,Ne.symm tj] using eq

#print axioms PlanarTotal.TriangleIsolation.isolated

/-- Every hue outside a minimizing triangle's pair actually occurs at each
of its three sites. Its edge leads to a vertex outside the triangle. -/
theorem exteriorAtEverySite [Fintype V] [DecidableEq V] [Fintype I] (S : Scheme G) (F : Family V (Fin 6) I)
    (minimum : ∀ T : Scheme G, Valid T → (∀ w, weight T.colouring w=weight S.colouring w) → triangles S≤triangles T)
    (frames : ∀ i, Frame S.colouring (F.site i) (F.first i) (F.second i))
    (cover : ∀ x y, G.Adj x y → S.colouring.colour x y=none → ∃ i, sameEdge x y (F.site i (start _)) (F.site i (finish _)))
    (count : triangles S=(Finset.univ.filter fun i => F.half i=1).card)
    {t : I} (triangle : F.half t=1) (n) (h : Fin 6) (ha : h≠F.first t) (hb : h≠F.second t) :
    ∃ w, S.colouring.colour (F.site t n) w=some h ∧ ∀ m, F.site t m≠w := by
  classical
  let r := Function.update (fun i : I => (0 : Fin (2*F.half i+1))) t n
  let site (i : I) := shift (F.site i) (r i)
  let x := site t (start _)
  let y := site t (finish _)
  let z := site t (start _+1)
  have xOld : x=F.site t n := by change F.site t (r t+0)=_; simp [r]
  have sole {i} (m : Fin (2*F.half i+1)) (common : F.site i m=x) : i=t := by
    by_contra different
    exact isolated S F minimum frames cover count (Ne.symm different) triangle n m (xOld.symm.trans common.symm)
  have found : ∃ w, S.colouring.colour x w=some h := by
    by_contra! missing
    obtain ⟨T,valid,size,fr,tags,num,off,blanks⟩ := completeRotation S.colouring F frames cover r (fun _ => false)
    simp only [Bool.false_eq_true,ite_false] at fr tags
    have still : Missing T.colouring x h := by
      intro w edge
      by_cases hit : OnRim (F.site t) x w
      · rcases edgeCases T.colouring (site t) (fr t) ((shiftRim _ _ _ _).mpr hit) with ⟨_,none⟩|a|b
        · simp [edge] at none
        · exact ha (Option.some.inj (edge.symm.trans a))
        · exact hb (Option.some.inj (edge.symm.trans b))
      · apply missing w ((off x w ?_).symm.trans edge)
        intro i on
        obtain ⟨s,same⟩ := hasSite on
        exact hit (sole s same ▸ on)
    have xy : G.Adj x y := by simpa only [endStep] using ((fr t).along (finish _)).symm
    have blank : T.colouring.colour x y=none := (T.colouring.symmetric _ _).trans (fr t).blank
    have xz : T.colouring.colour x z=some (T.tag y x) := by
      have e : T.tag y x=F.first t := (tags t).1
      rw [e]; exact firstExit (fr t)
    have yz : T.colouring.colour y z=some (T.tag x y) := by
      have e : T.tag x y=F.second t := (tags t).2
      rw [e]; exact farExit (fr t) triangle
    have minT (B : Scheme G) (ok : Valid B) (same : ∀ w, weight B.colouring w=weight T.colouring w) :
        triangles T≤triangles B := by
      rw [num,←count]
      exact minimum B ok (fun w => (same w).trans (size w))
    obtain ⟨u,bu,ne,_,_⟩ := swapObstruction T valid minT xy blank xz yz h (fun e => hb (e.trans (tags t).2)) still
    obtain ⟨adj,b⟩ := (memBlank T.colouring).mp bu
    obtain ⟨i,where'⟩ := blanks _ _ adj b
    rcases where' with ⟨a,b⟩|⟨a,b⟩
    · have eq := sole (r i+finish _) a.symm
      subst i
      exact xy.ne a
    · have eq := sole (r i+start _) a.symm
      subst i
      exact ne b
  obtain ⟨w,edge⟩ := found
  rw [xOld] at edge
  refine ⟨w,edge,?_⟩
  intro m name
  have ne : F.site t n≠F.site t m := by rw [name]; exact (S.colouring.supported edge).ne
  have rim := triangleClique (F.site t) triangle n m ne
  rw [name] at rim
  rcases edgeCases S.colouring _ (frames t) rim with ⟨_,none⟩|a|b
  · simp [edge] at none
  · exact ha (Option.some.inj (edge.symm.trans a))
  · exact hb (Option.some.inj (edge.symm.trans b))

#print axioms PlanarTotal.TriangleIsolation.exteriorAtEverySite

private theorem twoNeighbours (k : ℕ) (one : k=1) (i : Fin (2*k+1)) : i-1≠i+1 := by
  subst k
  exact (show ∀ j : Fin 3, j-1≠j+1 by decide) i

private theorem degreeFromExits [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (C : Partial G (Fin 6)) (site : Fin (2*k+1) ↪ V) {a b : Fin 6}
    (frame : Frame C site a b) (one : k=1) (n : Fin (2*k+1))
    (exits : ∀ h : Fin 6, h≠a → h≠b → ∃ w, C.colour (site n) w=some h ∧ ∀ m, site m≠w) :
    6≤G.degree (site n) := by
  classical
  let outside := {c : Fin 6 // c≠a ∧ c≠b}
  choose w colour away using fun h : outside => exits h.val h.property.1 h.property.2
  let near := site (n-1)
  let far := site (n+1)
  have distinct : near≠far := site.injective.ne (twoNeighbours k one n)
  let neighbour (c : Fin 6) : V :=
    if ha : c=a then near else if hb : c=b then far else w ⟨c,ha,hb⟩
  have hit (c : Fin 6) : G.Adj (site n) (neighbour c) := by
    dsimp only [neighbour]; split
    · simpa [near] using (frame.along (n-1)).symm
    · split
      · exact frame.along n
      · exact C.supported (colour _)
  have inj : Function.Injective neighbour := by
    intro c d same
    unfold neighbour at same
    split at same <;> rename_i hc
    · split at same
      · exact hc.trans ‹d=a›.symm
      · split at same
        · exact (distinct same).elim
        · exact (away _ (n-1) same).elim
    · split at same <;> rename_i hc'
      · split at same
        · exact (distinct same.symm).elim
        · split at same
          · exact hc'.trans ‹d=b›.symm
          · exact (away _ (n+1) same).elim
      · split at same
        · exact (away _ (n-1) same.symm).elim
        · split at same
          · exact (away _ (n+1) same.symm).elim
          · exact Option.some.inj ((colour ⟨c,hc,hc'⟩).symm.trans (same ▸ colour _))
  let f (c : Fin 6) : ↑(G.neighborFinset (site n)) := ⟨neighbour c,(G.mem_neighborFinset ..).mpr (hit c)⟩
  have bound := Fintype.card_le_of_injective f (fun _ _ eq => inj (congrArg Subtype.val eq))
  simpa only [Fintype.card_fin,Fintype.card_coe,G.card_neighborFinset_eq_degree] using bound

/-- For every finite graph of maximum degree at most six the required ranked
scheme exists on the original graph. Its triangular rims have only degree-six
sites and are vertex-disjoint from every other rim of the complete family. -/
theorem isolatedExtremum [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (bound : ∀ x, G.degree x≤6) :
    ∃ (S : Scheme G) (F : Family V (Fin 6) (Index S.colouring)), Valid S ∧ Maximum S.colouring ∧
      (∀ B, Valid B → ¬Better (ranks G) B S) ∧
      (∀ i, Frame S.colouring (F.site i) (F.first i) (F.second i)) ∧
      (∀ x y, G.Adj x y → S.colouring.colour x y=none → ∃ i, sameEdge x y (F.site i (start _)) (F.site i (finish _))) ∧
      (∀ {t j}, t≠j → F.half t=1 → ∀ n m, F.site t n≠F.site j m) ∧
      (∀ {t}, F.half t=1 → ∀ n, G.degree (F.site t n)=6) ∧
      ∀ {t}, F.half t=1 → ∀ n h, h≠F.first t → h≠F.second t →
        ∃ w, S.colouring.colour (F.site t n) w=some h ∧ ∀ m, F.site t m≠w := by
  classical
  obtain ⟨S,valid,mc,rank,minimum⟩ := extremum (G:=G) bound
  obtain ⟨F,fr,_,count,cover⟩ := exactFrames S valid mc
  have exits := @exteriorAtEverySite _ _ G _ _ _ S F minimum fr cover count
  refine ⟨S,F,valid,mc,rank,fr,cover,fun ne one => isolated S F minimum fr cover count ne one,?_,?_⟩
  · intro t one n
    exact Nat.le_antisymm (bound _) (degreeFromExits S.colouring (F.site t) (fr t) one n (exits one n))
  · exact exits

#print axioms PlanarTotal.TriangleIsolation.isolatedExtremum

end PlanarTotal.TriangleIsolation
