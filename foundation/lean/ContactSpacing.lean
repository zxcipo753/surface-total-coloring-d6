module

public import RotateBlank

@[expose] public section

namespace PlanarTotal.ContactSpacing

open PlanarTotal.MaximalKempe PlanarTotal.TriangleRefill PlanarTotal.RimRotation PlanarTotal.RotateBlank
variable {V K : Type*} {G : SimpleGraph V} {k : ℕ}

private theorem commonMatching (site : Fin (2*k+1) ↪ V) (r : Fin (2*k+1)) :
    layer (shift site (r+1)) false = layer (shift site r) true := by
  have move (i : Fin k) (p : Bool) :
      (shift site (r+1)) (index k false i p)=(shift site r) (index k true i p) := by
    change site (r+1+index k false i p)=site (r+index k true i p)
    rw [add_assoc]; congr 2
    rw [add_comm (1 : Fin (2*k+1)) (index k false i p)]; apply Fin.ext
    have limit : (index k false i p).val<2*k := by
      have := i.isLt; have bit : p.toNat ≤ 1 := by cases p <;> decide
      simp only [index,Bool.toNat_false,Nat.add_zero]; omega
    rw [step _ limit]
    simp [index]; omega
  ext e
  rcases e with ⟨x,y⟩
  simp only [leg,move]

private theorem protectedMissing (C D : Partial G K) (site : Fin (2*k+1) ↪ V) {a b h : K}
    (ha : h≠a) (hb : h≠b) (off : ∀ x y, ¬OnRim site x y → D.colour x y=C.colour x y)
    (on : ∀ x y, OnRim site x y → D.colour x y=none ∨ D.colour x y=some a ∨ D.colour x y=some b)
    {u : V} (before : Missing C u h) : Missing D u h := by
  classical
  intro y bad
  by_cases hit : OnRim site u y
  · have t := on _ _ hit
    simp [bad,ha,hb] at t
  · exact before _ ((off _ _ hit) ▸ bad)

/-- A maximum colouring cannot have a common missing exterior hue at two
successive sites of any selected rim. The two sites can lie on other rims. -/
theorem neighbours [Fintype V] [DecidableEq V] (C : Partial G K) (mc : Maximum C)
    (site : Fin (2*k+1) ↪ V) {a b h : K} (ab : a≠b) (ha : h≠a) (hb : h≠b)
    (frame : Frame C site a b) (r : Fin (2*k+1))
    (mx : Missing C (shift site r (finish k)) h) (my : Missing C (shift site r (start k)) h) : False := by
  obtain ⟨D,res,off,rank,on⟩ := rotateFrame C site ab frame r false
  have same : (used D).card=(used C).card := by rw [weightOne,weightOne,rank]
  exact noCommonMissing D (fun F => same ▸ mc F) res.adj res.blank h
    (protectedMissing C D site ha hb off on mx) (protectedMissing C D site ha hb off on my)

/-- A maximum colouring cannot have the same exterior hue missing at the
two cyclic neighbours of one site. The proof constructs the two different
blank placements with the same complete two-colour graph. -/
theorem distanceTwo [Fintype V] [DecidableEq V] [DecidableEq K] (C : Partial G K) (mc : Maximum C)
    (site : Fin (2*k+1) ↪ V) {a b h : K} (ab : a≠b) (ha : h≠a) (hb : h≠b)
    (frame : Frame C site a b) (r : Fin (2*k+1))
    (mx : Missing C (shift site r (finish k)) h) (mz : Missing C (shift site (r+1) (start k)) h) : False := by
  classical
  obtain ⟨D,s,off,rank,palette,eval⟩ := rotateFrameExplicit C site ab frame r false
  obtain ⟨D',s',off',rank',palette',eval'⟩ := rotateFrameExplicit C site ab frame (r+1) true
  have middle : (shift site (r+1)) (finish k)=(shift site r) (start k) := by
    change site (r+1+finish k)=site (r+start k)
    rw [add_assoc,add_comm (1 : Fin (2*k+1)) (finish k),endStep]
  rw [middle] at s'
  have maxD : Maximum D := by intro F; rw [weightOne D,rank,←weightOne C]; exact mc F
  have maxD' : Maximum D' := by intro F; rw [weightOne D',rank',←weightOne C]; exact mc F
  have pure := (allEdges site r (OnRim site) onSymm (fun i => ⟨i,Or.inl ⟨rfl,rfl⟩⟩)).1
  have pure' := (allEdges site (r+1) (OnRim site) onSymm (fun i => ⟨i,Or.inl ⟨rfl,rfl⟩⟩)).1
  have sameGraph : bicolour D b h=bicolour D' b h := by
    ext x y
    change (D.colour x y=some b ∨ D.colour x y=some h) ↔ (D'.colour x y=some b ∨ D'.colour x y=some h)
    rw [eval,eval',commonMatching]
    by_cases on : OnRim site x y
    · by_cases e : (x,y)∈layer (shift site r) true
      · have other : (x,y)∉layer (shift site (r+1)) true := by
          intro hit
          have old : (x,y)∈layer (shift site (r+1)) false := (commonMatching site r).symm ▸ e
          exact disjointLegs old hit
        simp [e,other]
      · by_cases f : (x,y)∈layer (shift site r) false <;> by_cases g : (x,y)∈layer (shift site (r+1)) true <;>
          simp [on,e,f,g,ab,ha.symm]
    · have no (f : Bool) : (x,y)∉layer (shift site r) f := fun e => on (pure f e)
      have no' (f : Bool) : (x,y)∉layer (shift site (r+1)) f := fun e => on (pure' f e)
      simp [on,no,no']
  have equality := twoBlankTargets D D' maxD maxD' s.adj.symm s'.adj ((D.symmetric _ _).trans s.blank) s'.blank b h
    s.right s'.left (protectedMissing C D site ha hb off palette mx)
    (protectedMissing C D' site hb ha off' palette' mz) sameGraph
  have ind := site.injective equality
  change r+finish k=(r+1)+start k at ind
  change r+finish k=(r+1)+0 at ind
  rw [add_zero] at ind
  have eq := congrArg Fin.val (add_left_cancel ind)
  have pos : 0<k := by
    by_contra! z
    have zero : k=0 := by omega
    have close : finish k+1=finish k := by subst k; decide
    exact (frame.along (finish k)).ne (congrArg site close.symm)
  have one : (1 : Fin (2*k+1)).val=1 := by
    change 1%(2*k+1)=1
    exact Nat.mod_eq_of_lt (by omega)
  rw [one] at eq; change 2*k=1 at eq; omega

#print axioms PlanarTotal.ContactSpacing.neighbours
#print axioms PlanarTotal.ContactSpacing.distanceTwo

/-- Two different h-bearing members of one compatible family cannot
contact a third rim one or two cyclic steps apart. Both outside rotations
are made in one actual maximum colouring before comparing the middle rim. -/
theorem separatedContacts [Fintype V] [DecidableEq V] [DecidableEq K] {I : Type*}
    (C : Partial G K) (mc : Maximum C) (F : Family V K I)
    (frames : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
    {i j l : I} (ij : i≠j) (il : i≠l) (jl : j≠l) {h : K}
    (hj : h=F.first j ∨ h=F.second j) (hl : h=F.first l ∨ h=F.second l)
    (u : Fin (2*F.half j+1)) (v : Fin (2*F.half l+1)) (r : Fin (2*F.half i+1))
    (contact : F.site j u=shift (F.site i) r (finish _))
    (close : F.site l v=shift (F.site i) r (start _) ∨ F.site l v=shift (F.site i) (r+1) (start _)) : False := by
  classical
  let pick (s : I) : Fin (2*F.half s+1) :=
    if eq : s=j then eq.symm ▸ u else if eq' : s=l then eq'.symm ▸ v else 0
  let rev (s : I) := decide (h=F.first s)
  let S : Finset I := {j,l}
  obtain ⟨D,waiting,put,rank,_⟩ := rotateSubfamily C F frames pick rev S
  have maxD : Maximum D := by intro B; rw [weightOne D,rank,←weightOne C]; exact mc B
  have fi := waiting i (by simp [S,ij,il])
  have atS {s : I} (mem : s∈S) (member : h=F.first s ∨ h=F.second s) :
      Missing D (F.site s (pick s)) h := by
    have col : (if rev s then F.first s else F.second s)=h := by
      rcases member with eq|eq
      · rw [←eq]; simp [rev,←eq]
      · have other : h≠F.first s := eq ▸ (F.distinct s).symm
        simp [rev,other,eq.symm]
    have atZero : shift (F.site s) (pick s) (start _)=F.site s (pick s) := by
      change F.site s (pick s+0)=F.site s (pick s); rw [add_zero]
    simpa only [atZero,col] using (put s mem).right
  have jPick : pick j=u := by simp [pick]
  have lPick : pick l=v := by simp [pick,jl.symm]
  have mj := atS (s:=j) (by simp [S]) hj
  have ml := atS (s:=l) (by simp [S]) hl
  rw [jPick,contact] at mj
  rw [lPick] at ml
  have shared : F.site j u=F.site i (r+finish _) := contact
  have outside := F.colourDisjoint ij.symm shared hj
  have ha : h≠F.first i := fun e => outside (.inl e)
  have hb : h≠F.second i := fun e => outside (.inr e)
  rcases close with c|c
  · exact neighbours D maxD _ (F.distinct i) ha hb fi r mj (c ▸ ml)
  · exact distanceTwo D maxD _ (F.distinct i) ha hb fi r mj (c ▸ ml)

#print axioms PlanarTotal.ContactSpacing.separatedContacts

end PlanarTotal.ContactSpacing
