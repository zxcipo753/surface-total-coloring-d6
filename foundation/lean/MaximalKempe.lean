module

public import Mathlib.Tactic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

/- A partial edge-colouring on an actual simple graph. Colouring ordered pairs
symmetrically counts each coloured undirected edge twice when maximizing. -/
namespace PlanarTotal.MaximalKempe

variable {V K : Type*} {G : SimpleGraph V}

structure Partial (G : SimpleGraph V) (K : Type*) where
  colour : V → V → Option K
  symmetric : ∀ x y, colour x y = colour y x
  supported : ∀ {x y c}, colour x y = some c → G.Adj x y
  proper : ∀ {x y z c}, colour x y = some c → colour x z = some c → y = z

def Missing (C : Partial G K) (x : V) (c : K) := ∀ y, C.colour x y ≠ some c

def bicolour (C : Partial G K) (a b : K) : SimpleGraph V where
  Adj x y := C.colour x y = some a ∨ C.colour x y = some b
  symm.symm x y h := by simpa only [←C.symmetric x y] using h
  loopless.irrefl x h := by rcases h with h | h <;> exact G.loopless.irrefl x (C.supported h)

def sameEdge (u v x y : V) := (x=u ∧ y=v) ∨ (x=v ∧ y=u)

theorem sameSymm (u v x y : V) : sameEdge u v x y ↔ sameEdge u v y x := by
  unfold sameEdge; tauto

/-- Paint one edge with a colour currently missing at its two ends. -/
noncomputable def paintEdge (C : Partial G K) {u v : V} (uv : G.Adj u v) (c : K)
    (mu : Missing C u c) (mv : Missing C v c) : Partial G K := by
  classical
  refine { colour := fun x y => if sameEdge u v x y then some c else C.colour x y
           symmetric := ?_, supported := ?_, proper := ?_ }
  · intro x y
    rw [propext (sameSymm u v x y), C.symmetric x y]
  · intro x y k h
    split at h
    · rename_i edge
      rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact uv
      · exact uv.symm
    · exact C.supported h
  · intro x y z k h₁ h₂
    split at h₁ <;> split at h₂ <;> rename_i e₁ e₂
    · have ne := uv.ne
      rcases e₁ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases e₂ with ⟨h,rfl⟩ | ⟨h,rfl⟩ <;> grind
    · have ck := Option.some.inj h₁
      subst k
      rcases e₁ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact False.elim (mu _ h₂)
      · exact False.elim (mv _ h₂)
    · have ck := Option.some.inj h₂
      subst k
      rcases e₂ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact False.elim (mu _ h₁)
      · exact False.elim (mv _ h₁)
    · exact C.proper h₁ h₂

noncomputable def used [Fintype V] (C : Partial G K) : Finset (V×V) := by
  classical exact Finset.univ.filter fun e => (C.colour e.1 e.2).isSome

def Maximum [Fintype V] (C : Partial G K) := ∀ D : Partial G K, (used D).card ≤ (used C).card

/-- A blank edge in a maximum partial colouring cannot have a common missing colour. -/
theorem noCommonMissing [Fintype V] (C : Partial G K) (maximal : Maximum C) {u v : V}
    (uv : G.Adj u v) (blank : C.colour u v = none) (c : K) (mu : Missing C u c) (mv : Missing C v c) : False := by
  classical
  let D := paintEdge C uv c mu mv
  have incl : used C ⊆ used D := by
    intro e he
    simp only [used, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    change (if sameEdge u v e.1 e.2 then some c else C.colour e.1 e.2).isSome = true
    split <;> simp_all
  have new : (u,v) ∈ used D := by simp [used, D, paintEdge, sameEdge]
  have old : (u,v) ∉ used C := by simp [used, blank]
  exact (not_lt_of_ge (maximal D)) (Finset.card_lt_card (lt_of_le_of_ne incl
    (fun eq => old (eq ▸ new))))

noncomputable def switchAt [DecidableEq K] (side : V → Prop) (a b : K) (x : V) : K ≃ K := by
  classical exact if side x then Equiv.swap a b else Equiv.refl K

/-- Swap two colours on any union of their connected components. -/
noncomputable def switch [DecidableEq K] (C : Partial G K) (a b : K) (side : V → Prop)
    (closed : ∀ {x y}, (bicolour C a b).Adj x y → (side x ↔ side y)) : Partial G K := by
  classical
  refine { colour := fun x y => (C.colour x y).map (switchAt side a b x)
           symmetric := ?_, supported := ?_, proper := ?_ }
  · intro x y
    rw [←C.symmetric x y]
    cases e : C.colour x y with
    | none => rfl
    | some c =>
      by_cases active : c=a ∨ c=b
      · have h : (bicolour C a b).Adj x y := active.elim (fun h => Or.inl (h ▸ e)) (fun h => Or.inr (h ▸ e))
        simp only [Option.map_some, switchAt, propext (closed h)]
      · obtain ⟨ha,hb⟩ := not_or.mp active
        by_cases sx : side x <;> by_cases sy : side y <;>
          simp [switchAt, sx, sy, Equiv.swap_apply_of_ne_of_ne ha hb]
  · intro x y c h
    obtain ⟨d, hd, _⟩ := Option.map_eq_some_iff.mp h
    exact C.supported hd
  · intro x y z c hy hz
    obtain ⟨i, yi, hi⟩ := Option.map_eq_some_iff.mp hy
    obtain ⟨j, zj, hj⟩ := Option.map_eq_some_iff.mp hz
    have eq := (switchAt side a b x).injective (hi.trans hj.symm)
    exact C.proper yi (eq.symm ▸ zj)

/-- Missing opposite colours at a blank force a connecting path in this same
whole-graph partial edge-colouring. No assumption on vertex colours occurs. -/
theorem blankConnected [Fintype V] [DecidableEq K] (C : Partial G K) (maximal : Maximum C)
    {u v : V} (uv : G.Adj u v) (blank : C.colour u v = none) (a b : K)
    (ma : Missing C u a) (mb : Missing C v b) : (bicolour C a b).Reachable u v := by
  classical
  let B := bicolour C a b
  let side := B.Reachable u
  have closed {x y} (h : B.Adj x y) : side x ↔ side y :=
    ⟨fun hx => hx.trans h.reachable, fun hy => hy.trans h.symm.reachable⟩
  by_contra outside
  let D := switch C a b side closed
  have eq : used D = used C := by ext e; simp [used, D, switch]
  have maxD : Maximum D := by intro F; rw [eq]; exact maximal F
  have stillBlank : D.colour u v = none := by simp [D, switch, blank]
  have inU : side u := .rfl
  have missU : Missing D u b := by
    intro y h
    obtain ⟨c, hc, image⟩ := Option.map_eq_some_iff.mp h
    change switchAt side a b u c = b at image
    simp [switchAt, inU] at image
    have ca := (Equiv.swap a b).injective (image.trans (Equiv.swap_apply_left a b).symm)
    exact ma _ (ca ▸ hc)
  have missV : Missing D v b := by
    intro y h
    have h' : (C.colour v y).map (switchAt side a b v) = some b := h
    have notV : ¬side v := outside
    simp [switchAt, notV, mb y] at h'
  exact noCommonMissing D maxD uv stillBlank b missU missV

#print axioms PlanarTotal.MaximalKempe.noCommonMissing
#print axioms PlanarTotal.MaximalKempe.blankConnected


instance [DecidableEq K] (C : Partial G K) (a b : K) : DecidableRel (bicolour C a b).Adj :=
  fun x y => inferInstanceAs (Decidable (C.colour x y = some a ∨ C.colour x y = some b))

theorem bidegrees [Fintype V] [DecidableEq K] (C : Partial G K) (a b : K) (x : V) :
    (bicolour C a b).degree x ≤ 2 ∧
    ((Missing C x a ∨ Missing C x b) → (bicolour C a b).degree x ≤ 1) := by
  classical
  let row (c : K) := Finset.univ.filter fun y => C.colour x y = some c
  have small (c : K) : (row c).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro y z hy hz
    exact C.proper (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2
  have empty {c : K} (h : Missing C x c) : row c = ∅ := by
    ext y; simp [row, h y]
  have eq : (bicolour C a b).neighborFinset x = row a ∪ row b := by
    ext y
    rw [SimpleGraph.mem_neighborFinset]
    simp [row, bicolour]
  rw [←SimpleGraph.card_neighborFinset_eq_degree, eq]
  constructor
  · have bound := Finset.card_union_le (row a) (row b)
    have := small a; have := small b; omega
  · rintro (ha | hb)
    · simpa [empty ha] using small b
    · simpa [empty hb] using small a

private theorem fewEnds {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (connected : H.Connected) (thin : ∀ w, H.degree w ≤ 2) {x y z : W}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : H.degree x ≤ 1) (hy : H.degree y ≤ 1) (hz : H.degree z ≤ 1) : False := by
  classical
  let loss (w : W) := 2-H.degree w
  have sum : (∑ w, loss w) + (∑ w, H.degree w) = 2*Fintype.card W := by
    rw [←Finset.sum_add_distrib]
    calc
      _ = ∑ _w : W, 2 := Finset.sum_congr rfl fun w _ => Nat.sub_add_cancel (thin w)
      _ = _ := by simp [Nat.mul_comm]
  have atThree : 3 ≤ ∑ w ∈ ({x,y,z} : Finset W), loss w := by
    simp [xy, xz, yz, loss]; omega
  have upper : (∑ w ∈ ({x,y,z} : Finset W), loss w) ≤ ∑ w, loss w :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have edges := connected.card_vert_le_card_edgeSet_add_one
  simp only [Nat.card_eq_fintype_card, ← H.edgeFinset_card] at edges
  have twice := H.sum_degrees_eq_twice_card_edges
  omega

/-- A connected component of a graph of maximum degree two has at most two
distinct vertices of degree at most one. -/
theorem degreeTwoEnds [Fintype V] (B : SimpleGraph V) [DecidableRel B.Adj]
    (thin : ∀ v, B.degree v ≤ 2) {x y z : V} (rx : B.Reachable y x) (rz : B.Reachable y z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : B.degree x ≤ 1) (hy : B.degree y ≤ 1) (hz : B.degree z ≤ 1) : False := by
  classical
  let comp := B.connectedComponentMk y
  let H := comp.toSimpleGraph
  have memX : x ∈ comp.supp := SimpleGraph.ConnectedComponent.sound rx.symm
  have memY : y ∈ comp.supp := rfl
  have memZ : z ∈ comp.supp := SimpleGraph.ConnectedComponent.sound rz.symm
  let X : comp := ⟨x,memX⟩
  let Y : comp := ⟨y,memY⟩
  let Z : comp := ⟨z,memZ⟩
  have deg (w : comp) : H.degree w = B.degree w.val := by
    have neighbours : B.neighborSet w.val ⊆ comp.supp :=
      fun _ hv => (comp.mem_supp_congr_adj hv).mp w.property
    have raw := B.degree_induce_of_neighborSet_subset (s:=comp.supp) (v:=w) neighbours
    rw [←SimpleGraph.ncard_neighborSet, ←SimpleGraph.ncard_neighborSet] at raw ⊢
    exact raw
  exact fewEnds H comp.connected_toSimpleGraph (fun w => (deg w) ▸ thin w.val)
    (x:=X) (y:=Y) (z:=Z) (fun e => xy (congrArg Subtype.val e))
    (fun e => xz (congrArg Subtype.val e)) (fun e => yz (congrArg Subtype.val e))
    ((deg X) ▸ hx) ((deg Y) ▸ hy) ((deg Z) ▸ hz)

/-- Two maximum colourings, with the same two-colour graph, cannot expose
one common centre towards two different ends as separate blanks. This is the
component obstruction used by the distance-two contact lemma. -/
theorem twoBlankTargets [Fintype V] [DecidableEq K] (C D : Partial G K)
    (mc : Maximum C) (md : Maximum D) {x y z : V} (yx : G.Adj y x) (yz : G.Adj y z)
    (blankX : C.colour y x = none) (blankZ : D.colour y z = none) (p h : K)
    (cy : Missing C y p) (dy : Missing D y p) (cx : Missing C x h) (dz : Missing D z h)
    (sameGraph : bicolour C p h = bicolour D p h) : x = z := by
  classical
  by_contra xz
  let B := bicolour C p h
  have rx : B.Reachable y x := blankConnected C mc yx blankX p h cy cx
  have rz : B.Reachable y z := by rw [show B = bicolour D p h from sameGraph]; exact blankConnected D md yz blankZ p h dy dz
  have atZ : B.degree z ≤ 1 := by
    have hit := (bidegrees D p h z).2 (Or.inr dz)
    rw [←SimpleGraph.ncard_neighborSet] at hit ⊢
    rw [show B = bicolour D p h from sameGraph]
    exact hit
  exact degreeTwoEnds B (fun w => (bidegrees C p h w).1) rx rz yx.ne.symm xz yz.ne
    ((bidegrees C p h x).2 (Or.inr cx)) ((bidegrees C p h y).2 (Or.inl cy)) atZ

#print axioms PlanarTotal.MaximalKempe.twoBlankTargets

end PlanarTotal.MaximalKempe
