module

public import BlankAssignments

@[expose] public section

namespace PlanarTotal.RankedFrames

open PlanarTotal.MaximalKempe PlanarTotal.TriangleRefill PlanarTotal.RimRotation
open PlanarTotal.RotateBlank PlanarTotal.BlankAssignments
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

structure Scheme (G : SimpleGraph V) where
  colouring : Partial G (Fin 6)
  tag : V → V → Fin 6

def Valid (S : Scheme G) := ∀ x,
  (∀ y∈blankN S.colouring x, Missing S.colouring x (S.tag x y)) ∧
  ∀ y∈blankN S.colouring x, ∀ z∈blankN S.colouring x, S.tag x y=S.tag x z → y=z

private noncomputable def encode (S : Scheme G) (valid : Valid S) (x : V) :
    ↑(blankN S.colouring x) ↪ ↑(misses S.colouring x) where
  toFun y := ⟨S.tag x y.val,(memMiss _).mpr ((valid x).1 _ y.property)⟩
  inj' y z eq := Subtype.ext ((valid x).2 _ y.property _ z.property (congrArg Subtype.val eq))

theorem chooseTags [DecidableRel G.Adj] (C : Partial G (Fin 6)) (bound : ∀ x, G.degree x ≤ 6) :
    ∃ S : Scheme G, S.colouring=C ∧ Valid S := by
  classical
  let e (x : V) := (localAssignment C x (by simpa using bound x)).some
  let S : Scheme G := ⟨C,fun x y => if p : y∈blankN C x then (e x ⟨y,p⟩).val else 0⟩
  refine ⟨S,rfl,?_⟩
  intro x
  constructor
  · intro y py
    change y ∈ blankN C x at py
    simpa [S,py] using (memMiss C).mp (e x ⟨y,py⟩).property
  · intro y py z pz eq
    change y ∈ blankN C x at py
    change z ∈ blankN C x at pz
    simp [S, py, pz] at eq
    exact eq

/-- Number of actual blank edges whose two opposite colour exits meet. -/
noncomputable def triangles (S : Scheme G) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Index S.colouring =>
    Triangular S.colouring i.1.1 i.1.2 (S.tag i.1.1 i.1.2) (S.tag i.1.2 i.1.1)).card

private theorem trianglesBound (S : Scheme G) : triangles S ≤ Fintype.card (V×V) := by
  classical
  exact (Finset.card_le_univ _).trans (Fintype.card_le_of_injective (fun i : Index S.colouring => i.val)
    Subtype.val_injective)

def Better {A : Type*} : List (A → ℕ) → A → A → Prop
  | [], _, _ => False
  | f::fs, y, x => f x < f y ∨ (f y=f x ∧ Better fs y x)

noncomputable def ranks (G : SimpleGraph V) : List (Scheme G → ℕ) :=
  (fun S => (used S.colouring).card) :: (List.finRange 6).map fun a S =>
    weight S.colouring (fun c => if c=a then 1 else 0)

private noncomputable def rewards (G : SimpleGraph V) : List (Scheme G → ℕ) :=
  ranks G ++ [fun S => Fintype.card (V×V) - triangles S]

private theorem pick {A : Type*} (fs : List (A → ℕ)) (s : Finset A) (present : s.Nonempty) :
    ∃ x∈s, ∀ y∈s, ¬Better fs y x := by
  classical
  induction fs generalizing s with
  | nil => obtain ⟨x,h⟩ := present; exact ⟨x,h,fun _ _ => id⟩
  | cons f fs ih =>
    obtain ⟨z,hz,top⟩ := s.exists_max_image f present
    let t := s.filter fun y => f y=f z
    obtain ⟨x,hx,no⟩ := ih t ⟨z,Finset.mem_filter.mpr ⟨hz,rfl⟩⟩
    obtain ⟨xs,xe⟩ := Finset.mem_filter.mp hx
    refine ⟨x,xs,?_⟩
    rintro y ys (gain|⟨eq,step⟩)
    · exact (not_lt_of_ge (top y ys)) (xe ▸ gain)
    · exact no y (Finset.mem_filter.mpr ⟨ys,eq.trans xe⟩) step

private theorem betterAppend {A : Type*} (fs gs : List (A → ℕ)) {y x : A} (h : Better fs y x) :
    Better (fs++gs) y x := by
  induction fs with
  | nil => exact False.elim h
  | cons f fs ih =>
    rcases h with h|⟨e,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨e,ih h⟩

private theorem equalPrefix {A : Type*} (fs gs : List (A → ℕ)) {y x : A} (eq : ∀ f∈fs, f y=f x)
    (h : Better gs y x) : Better (fs++gs) y x := by
  induction fs with
  | nil => exact h
  | cons f fs ih => exact Or.inr ⟨eq f (.head _),ih (fun g hg => eq g (.tail _ hg))⟩

private def emptyColouring (G : SimpleGraph V) : Partial G (Fin 6) :=
  ⟨fun _ _ => none,fun _ _ => rfl,fun h => by contradiction,fun h _ => by contradiction⟩

private theorem schemesFinite : Finite (Scheme G) := by
  apply Finite.of_injective (fun S : Scheme G => (S.colouring.colour,S.tag))
  rintro ⟨⟨f,_,_,_⟩,s⟩ ⟨⟨g,_,_,_⟩,t⟩ eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  rfl

/-- Choose an actual six-colour partial edge colouring and all of its
missing-colour assignments together. It maximizes the coloured edge count
and the six class sizes in order, then minimizes triangular blanks. -/
theorem extremum [DecidableRel G.Adj] (bound : ∀ x, G.degree x ≤ 6) :
    ∃ S : Scheme G, Valid S ∧ Maximum S.colouring ∧
      (∀ T, Valid T → ¬Better (ranks G) T S) ∧
      ∀ T : Scheme G, Valid T → (∀ w : Fin 6 → ℕ, weight T.colouring w=weight S.colouring w) → triangles S ≤ triangles T := by
  classical
  let _ : Finite (Scheme G) := schemesFinite
  let _ : Fintype (Scheme G) := Fintype.ofFinite _
  let s := Finset.univ.filter (Valid (G:=G))
  obtain ⟨initial,_,ok⟩ := chooseTags (emptyColouring G) bound
  obtain ⟨S,hs,best⟩ := pick (rewards G) s ⟨initial,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok⟩⟩
  have optimal {T : Scheme G} (t : Valid T) := best T (Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩)
  refine ⟨S,(Finset.mem_filter.mp hs).2,?_,fun T t h => optimal t (betterAppend _ _ h),?_⟩
  · intro C
    obtain ⟨T,rfl,t⟩ := chooseTags C bound
    by_contra! gain
    exact optimal t (Or.inl gain)
  · intro T t same
    by_contra! fewer
    have boundT := trianglesBound T
    have boundS := trianglesBound S
    have gain : Fintype.card (V×V)-triangles S < Fintype.card (V×V)-triangles T := by omega
    apply optimal t (equalPrefix (ranks G) _ ?_ (Or.inl gain))
    intro f hf
    rcases List.mem_cons.mp hf with rfl|m
    · change (used T.colouring).card=(used S.colouring).card
      rw [weightOne,weightOne,same]
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
      exact same _

omit [Fintype V] in
theorem triangleAtFrame {K : Type*} {k : ℕ} (C : Partial G K) (site : Fin (2*k+1) ↪ V)
    {a b : K} (frame : Frame C site a b) : Triangular C (site (start k)) (site (finish k)) b a ↔ k=1 := by
  have pos : 0 < k := by
    by_contra! zero
    have same : finish k+1=finish k := by
      have eq : k=0 := by omega
      subst k; decide
    exact (frame.along (finish k)).ne (congrArg site same.symm)
  let first : Fin (2*k+1) := ⟨1,by omega⟩
  let last : Fin (2*k+1) := ⟨2*k-1,by omega⟩
  have next : C.colour (site (start k)) (site first)=some a := by simpa [start,first] using frame.colour 0 (by omega)
  have prev : C.colour (site (finish k)) (site last)=some b := by
    have old := frame.colour (2*k-1) (by omega)
    have odd : (2*k-1)%2≠0 := by omega
    have atEnd : (⟨2*k-1+1,by omega⟩ : Fin (2*k+1))=finish k := Fin.ext (by change 2*k-1+1=2*k; omega)
    rw [atEnd] at old
    simpa only [odd,ite_false] using (C.symmetric _ _).trans old
  rw [triangleTest C next]
  constructor
  · intro h
    have e := congrArg Fin.val (site.injective (C.proper h prev))
    change 1=2*k-1 at e; omega
  · intro one
    have eq : first=last := Fin.ext (by change 1=2*k-1; omega)
    rw [eq]; exact prev

/-- Given the *same* scheme that was optimized, extract exactly its frames.
The number of optimized triangular blanks equals the count of length-three
frames, one per unordered edge. -/
theorem exactFrames [DecidableEq V] (S : Scheme G) (valid : Valid S) (mc : Maximum S.colouring) :
    ∃ F : Family V (Fin 6) (Index S.colouring),
      (∀ i, Frame S.colouring (F.site i) (F.first i) (F.second i)) ∧
      (∀ i, F.site i (start _)=i.1.1 ∧ F.site i (finish _)=i.1.2 ∧
        F.first i=S.tag i.1.2 i.1.1 ∧ F.second i=S.tag i.1.1 i.1.2) ∧
      triangles S=(Finset.univ.filter (fun i => F.half i=1)).card ∧
      ∀ x y, G.Adj x y → S.colouring.colour x y=none →
        ∃ i, sameEdge x y (F.site i (start _)) (F.site i (finish _)) := by
  classical
  obtain ⟨F,frames,ends,all⟩ := specifiedFrames S.colouring mc (encode S valid)
  refine ⟨F,frames,ends,?_,all⟩
  unfold triangles; congr 1; ext i
  simp only [Finset.mem_filter_univ]
  have h := triangleAtFrame S.colouring (F.site i) (frames i)
  obtain ⟨start',end',a,b⟩ := ends i
  change F.first i=S.tag i.1.2 i.1.1 at a
  change F.second i=S.tag i.1.1 i.1.2 at b
  simpa only [start',end',a,b] using h

#print axioms PlanarTotal.RankedFrames.extremum
#print axioms PlanarTotal.RankedFrames.exactFrames

end PlanarTotal.RankedFrames
