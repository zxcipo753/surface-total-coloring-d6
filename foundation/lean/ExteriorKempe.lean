module

public import TriangleRefill

@[expose] public section

namespace PlanarTotal.ExteriorKempe

open PlanarTotal.MaximalKempe PlanarTotal.TriangleRefill
variable {V K : Type*} {G : SimpleGraph V}

/-- An odd set of ends in a graph of maximum degree two contains the unique
specified end of a path ending outside the set. The assertion is about a
single whole component and applies to disconnected exterior graphs. -/
theorem oddEscape [Fintype V] (B : SimpleGraph V) [DecidableRel B.Adj]
    (thin : ∀ v, B.degree v ≤ 2) (s : Finset V) (odd : Odd s.card)
    (ends : ∀ x ∈ s, B.degree x = 1) :
    ∃ x ∈ s, ∃ y ∉ s, B.degree y = 1 ∧ B.Reachable x y ∧
      (∀ z ∈ s, B.Reachable x z → z=x) ∧ ∃ w : B.Walk x y, w.IsPath := by
  classical
  let inside (v : V) := ∃ x∈s, B.Reachable x v
  have closed {u v} (e : B.Adj u v) (hu : inside u) : inside v := by
    obtain ⟨a,ha,r⟩ := hu
    exact ⟨a,ha,r.trans e.reachable⟩
  let H : SimpleGraph V := {
    Adj := fun u v => B.Adj u v ∧ inside u
    symm := ⟨fun _ _ h => ⟨h.1.symm,closed h.1 h.2⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  let _ : DecidableRel H.Adj := Classical.decRel _
  have deg (v : V) : H.degree v = if inside v then B.degree v else 0 := by
    by_cases yes : inside v
    · simp only [yes,ite_true]
      change (H.neighborFinset v).card = (B.neighborFinset v).card
      congr 1
      ext u
      simp only [SimpleGraph.mem_neighborFinset]
      exact ⟨And.left,fun h => ⟨h,yes⟩⟩
    · simp only [yes,ite_false]
      change (H.neighborFinset v).card=0
      simp only [Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem,SimpleGraph.mem_neighborFinset]
      exact fun _ h => yes h.2
  have existsEnd : ∃ y, inside y ∧ y∉s ∧ B.degree y=1 := by
    by_contra! no
    have eq : (Finset.univ.filter fun v => Odd (H.degree v)) = s := by
      ext v
      rw [Finset.mem_filter_univ,deg]
      by_cases r : inside v
      · simp only [r,ite_true]
        constructor
        · intro d
          by_contra out
          have n := no v r out
          have bound := thin v
          obtain ⟨k,hk⟩ := d
          omega
        · intro hv
          simp [ends v hv]
      · simp only [r,ite_false]
        have out : v ∉ s := fun h => r ⟨v,h,.rfl⟩
        simp [out]
    have even := H.even_card_odd_degree_vertices
    rw [eq] at even
    exact (Nat.not_even_iff_odd.mpr odd) even
  obtain ⟨y,⟨x,hx,r⟩,hy,dy⟩ := existsEnd
  refine ⟨x,hx,y,hy,dy,r,?_,r.exists_isPath⟩
  intro z hz rz
  by_contra ne
  exact degreeTwoEnds B thin rz r ne (fun e => hy (e ▸ hz)) (fun e => hy (e ▸ hx))
    (le_of_eq (ends z hz)) (le_of_eq (ends x hx)) (le_of_eq dy)

/-- Starting with a simple path, stop at its first site on any of a family
of active rims. The prefix preserves simplicity. -/
theorem firstHit (B : SimpleGraph V) (marked : V → Prop) {x y : V} (w : B.Walk x y) (simple : w.IsPath) :
    (∀ t ∈ w.support, ¬ marked t) ∨
    ∃ z, marked z ∧ ∃ a : B.Walk x z, ∃ b : B.Walk z y, w=a.append b ∧
      a.IsPath ∧ ∀ t ∈ a.support, t≠z → ¬ marked t := by
  classical
  induction w with
  | nil =>
    rename_i x
    by_cases m : marked x
    · exact Or.inr ⟨x,m,.nil,.nil,rfl,.nil,by simp⟩
    · exact Or.inl (by simpa using m)
  | @cons x u y edge tail ih =>
    by_cases m : marked x
    · exact Or.inr ⟨x,m,.nil,.cons edge tail,rfl,.nil,by simp⟩
    rcases ih simple.of_cons with clean | ⟨z,mz,a,b,split,_,clear⟩
    · left
      intro t ht
      rcases List.mem_cons.mp ht with rfl | h
      · exact m
      · exact clean _ h
    · have eq : (.cons edge tail : B.Walk x y) = (SimpleGraph.Walk.cons edge a).append b := by rw [split]; rfl
      have simpPrefix := (eq ▸ simple).of_append_left
      refine Or.inr ⟨z,mz,.cons edge a,b,eq,simpPrefix,?_⟩
      intro t ht ne
      rcases List.mem_cons.mp ht with rfl | inA
      · exact m
      · exact clear t inA ne

#print axioms PlanarTotal.ExteriorKempe.oddEscape
#print axioms PlanarTotal.ExteriorKempe.firstHit

noncomputable def incidence (C : Partial G K) (x : V) (a : K) : ℤ := by
  classical exact if Missing C x a then 0 else 1

noncomputable def classMass [Fintype V] (C : Partial G K) (a : K) : ℤ :=
  ∑ x, incidence C x a

/-- Class mass counts each coloured edge in both orientations, in the
same convention as the triangle refill. -/
theorem classMass_eq_weight [Fintype V] [DecidableEq K] (C : Partial G K) (a : K) :
    classMass C a = (weight C (fun c => if c=a then 1 else 0) : ℕ) := by
  classical
  unfold classMass weight
  rw [Fintype.sum_prod_type,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  have value (y : V) :
      (C.colour x y).elim 0 (fun c => if c=a then 1 else 0) =
        (if C.colour x y=some a then 1 else 0 : ℕ) := by
    cases e : C.colour x y <;> simp
  simp_rw [value]
  by_cases missing : Missing C x a
  · have zero (y : V) : C.colour x y ≠ some a := missing y
    simp [incidence,missing,zero]
  · obtain ⟨y,hy⟩ : ∃ y, C.colour x y=some a := by simpa [Missing] using missing
    have only (t : V) : C.colour x t = some a ↔ t=y :=
      ⟨fun h => C.proper h hy,fun h => h ▸ hy⟩
    simp [incidence,missing,only]

private theorem missingSwitch [DecidableEq K] (C : Partial G K) (a b : K) (side : V → Prop)
    (closed : ∀ {x y}, (bicolour C a b).Adj x y → (side x ↔ side y)) (x : V) (c : K) :
    Missing (switch C a b side closed) x c ↔ Missing C x ((switchAt side a b x).symm c) := by
  constructor
  · intro miss y e
    apply miss y
    change (C.colour x y).map _ = some c
    simp [e]
  · intro miss y e
    obtain ⟨d,hd,img⟩ := Option.map_eq_some_iff.mp e
    exact miss y (((switchAt side a b x).eq_symm_apply.mpr img) ▸ hd)

/-- Whole-component switch on an actual two-colour path. For every hue the
change in class size is the sum of the two endpoint contributions. The
statement identifies every recoloured edge and every new missing colour. -/
theorem switchCounts [Fintype V] [DecidableEq K] (C : Partial G K) (a b : K) {x y : V}
    (xy : x ≠ y) (r : (bicolour C a b).Reachable x y)
    (dx : (bicolour C a b).degree x ≤ 1) (dy : (bicolour C a b).degree y ≤ 1) :
    let side := (bicolour C a b).Reachable x
    ∃ D : Partial G K, used D = used C ∧
      (∀ i j, D.colour i j = (C.colour i j).map (switchAt side a b i)) ∧
      (∀ i c, Missing D i c ↔ Missing C i ((switchAt side a b i).symm c)) ∧
      ∀ c, classMass D c - classMass C c =
        incidence C x (Equiv.swap a b c) - incidence C x c +
        (incidence C y (Equiv.swap a b c) - incidence C y c) := by
  classical
  let B := bicolour C a b
  let side := B.Reachable x
  have closed {i j} (e : B.Adj i j) : side i ↔ side j :=
    ⟨fun h => h.trans e.reachable,fun h => h.trans e.symm.reachable⟩
  let D := switch C a b side closed
  refine ⟨D,by ext e; simp [D,used,switch],fun _ _ => rfl,missingSwitch C a b side closed,?_⟩
  intro c
  let diff (s : V) := incidence C s (Equiv.swap a b c) - incidence C s c
  have row (s : V) : incidence D s c = incidence C s ((switchAt side a b s).symm c) := by
    unfold incidence
    rw [propext (missingSwitch C a b side closed s c)]
  have noMiss (s : V) (here : side s) (sx : s ≠ x) (sy : s ≠ y) :
      ¬Missing C s a ∧ ¬Missing C s b := by
    apply not_or.mp
    intro lacks
    exact degreeTwoEnds B (fun t => (bidegrees C a b t).1) here r sx sy xy
      ((bidegrees C a b s).2 lacks) dx dy
  have point (s : V) : incidence D s c - incidence C s c =
      (if s=x then diff x else 0) + (if s=y then diff y else 0) := by
    rw [row]
    by_cases sx : s=x
    · subst s
      have inside : side x := .rfl
      simp [diff,switchAt,inside,xy]
    by_cases sy : s=y
    · subst s
      have inside : side y := r
      simp [diff,switchAt,inside,xy.symm]
    simp only [sx,sy,ite_false,add_zero]
    by_cases here : side s
    · obtain ⟨hasA,hasB⟩ := noMiss s here sx sy
      by_cases ca : c=a
      · subst c
        simp [switchAt,here,incidence,hasA,hasB]
      by_cases cb : c=b
      · subst c
        simp [switchAt,here,incidence,hasA,hasB]
      · simp [switchAt,here,Equiv.swap_apply_of_ne_of_ne ca cb]
    · simp [switchAt,here]
  change (∑ s, incidence D s c) - (∑ s, incidence C s c) = diff x + diff y
  rw [←Finset.sum_sub_distrib]
  simp_rw [point]
  simp [Finset.sum_add_distrib]

#print axioms PlanarTotal.ExteriorKempe.classMass_eq_weight
#print axioms PlanarTotal.ExteriorKempe.switchCounts

end PlanarTotal.ExteriorKempe
