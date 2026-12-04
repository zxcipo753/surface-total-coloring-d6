module

public import Closure.Explosion
public import SubcubicDensity
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

@[expose] public section

namespace PlanarTotal.Closure.SurfaceFilling

open SimpleGraph Finset Chains
open PlanarTotal.SubcubicDensity (potential)

universe u v
variable {V : Type u} {W : Type v} [Fintype W] [DecidableEq W]

/-- A face in the independence complex of G, written in a fixed ambient alphabet.
Using the same alphabet allows chain addition after restricting to an induced subgraph. -/
def IndepFace (G : SimpleGraph V) (f : V ↪ W) (s : Finset W) : Prop :=
  (∀ w ∈ s, ∃ v, f v=w) ∧ ∀ u v, f u∈s → f v∈s → ¬G.Adj u v

omit [Fintype W] in
private theorem addIsolated (G : SimpleGraph V) (f : V ↪ W) {x : V} (hx : ∀ v, ¬G.Adj x v)
    (s : Finset W) (valid : IndepFace G f s) : IndepFace G f (insert (f x) s) := by
  constructor
  · intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact ⟨x,rfl⟩
    · exact valid.1 w hw
  · intro u v hu hv edge
    rcases Finset.mem_insert.mp hu with eq | hu
    · exact hx _ ((f.injective eq) ▸ edge)
    rcases Finset.mem_insert.mp hv with eq | hv
    · exact hx _ ((f.injective eq) ▸ edge.symm)
    · exact valid.2 u v hu hv edge

variable [Fintype V] [DecidableEq V]

abbrev without (G : SimpleGraph V) (x y : V) := G.deleteEdges (({s(x,y)} : Finset (Sym2 V)) : Set (Sym2 V))

omit [Fintype V] [DecidableEq V] in
private theorem without_adj (G : SimpleGraph V) {x y u v : V} :
    (without G x y).Adj u v ↔ G.Adj u v ∧ ¬((u=x ∧ v=y) ∨ (u=y ∧ v=x)) := by
  simp [without]

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
private theorem keepFace (G : SimpleGraph V) (f : V ↪ W) (x y : V) (s : Finset W)
    (face : IndepFace (without G x y) f s) (absent : ¬(f x ∈ s ∧ f y ∈ s)) : IndepFace G f s := by
  refine ⟨face.1, ?_⟩
  intro u v hu hv edge
  apply face.2 u v hu hv
  refine (without_adj G).mpr ⟨edge, ?_⟩
  rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact absent ⟨hu,hv⟩
  · exact absent ⟨hv,hu⟩

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def remainder (x y : V) : Finset V := (G.neighborFinset x ∪ G.neighborFinset y)ᶜ

@[simp] theorem mem_remainder {x y u : V} : u ∈ remainder G x y ↔ ¬G.Adj x u ∧ ¬G.Adj y u := by
  simp [remainder, SimpleGraph.mem_neighborFinset]

abbrev inclusion (t : Finset V) (f : V ↪ W) : (↑t : Set V) ↪ W :=
  (Function.Embedding.subtype (fun x : V => x ∈ t)).trans f

omit [Fintype W] in
private theorem takeFace (f : V ↪ W) {x y : V} (s : Finset W) (hx : f x ∉ s) (hy : f y ∉ s)
    (face : IndepFace (without G x y) f (insert (f x) (insert (f y) s))) :
    IndepFace (G.induce (↑(remainder G x y) : Set V)) (inclusion (remainder G x y) f) s := by
  have old (w : W) (hw : w∈s) : w ∈ insert (f x) (insert (f y) s) := by simp [hw]
  constructor
  · intro w hw
    obtain ⟨v,rfl⟩ := face.1 w (old _ hw)
    have vx : v ≠ x := fun e => hx (e ▸ hw)
    have vy : v ≠ y := fun e => hy (e ▸ hw)
    have away (q : V) (hq : q=x ∨ q=y) : ¬G.Adj q v := by
      intro adj
      have hasQ : f q ∈ insert (f x) (insert (f y) s) := by rcases hq with rfl | rfl <;> simp
      exact face.2 q v hasQ (old _ hw) ((without_adj G).mpr ⟨adj, by simp [vx,vy]⟩)
    exact ⟨⟨v,(mem_remainder G).mpr ⟨away x (Or.inl rfl), away y (Or.inr rfl)⟩⟩,rfl⟩
  · intro u v hu hv edge
    have notX : u.val ≠ x := fun e => hx (e ▸ (show f u.val ∈ s from hu))
    have notY : u.val ≠ y := fun e => hy (e ▸ (show f u.val ∈ s from hu))
    exact face.2 u.val v.val (old _ hu) (old _ hv) ((without_adj G).mpr ⟨edge, by simp [notX,notY]⟩)

omit [Fintype W] in
private theorem restoreFace (f : V ↪ W) (x y q : V) (hq : q=x ∨ q=y) (s : Finset W)
    (face : IndepFace (G.induce (↑(remainder G x y) : Set V)) (inclusion (remainder G x y) f) s) :
    IndepFace G f (insert (f q) s) := by
  have inside {u : V} (h : f u ∈ s) : u ∈ remainder G x y := by
    obtain ⟨v,hv⟩ := face.1 _ h
    have eq : v.val = u := f.injective hv
    exact eq ▸ v.property
  have away {u : V} (h : f u∈s) : ¬G.Adj q u := by
    obtain ⟨a,b⟩ := (mem_remainder G).mp (inside h)
    rcases hq with rfl | rfl <;> assumption
  constructor
  · intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact ⟨q,rfl⟩
    · obtain ⟨v, e⟩ := face.1 w hw; exact ⟨v.val,e⟩
  · intro u v hu hv edge
    rcases Finset.mem_insert.mp hu with eq | us
    · have uq := f.injective eq; subst u
      rcases Finset.mem_insert.mp hv with eq | vs
      · have vq := f.injective eq; subst v; exact G.loopless.irrefl _ edge
      · exact away vs edge
    rcases Finset.mem_insert.mp hv with eq | vs
    · have vq := f.injective eq; subst v; exact away us edge.symm
    · exact face.2 ⟨u,inside us⟩ ⟨v,inside vs⟩ us vs edge

omit [DecidableEq V] in
theorem degree_induced_le (t : Finset V) (u : (↑t : Set V)) :
    (G.induce (↑t : Set V)).degree u ≤ G.degree u.val := by
  rw [←SimpleGraph.card_neighborSet_eq_degree, ←SimpleGraph.card_neighborSet_eq_degree]
  apply Fintype.card_le_of_injective (fun v => (⟨v.val.val,v.property⟩ : G.neighborSet u.val))
  intro a b eq; exact Subtype.ext (Subtype.ext (congrArg (fun p : G.neighborSet u.val => p.val) eq))

private theorem fillingAux (m : Nat) : ∀ (V : Type u) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V ↪ W),
    Fintype.card V + G.edgeFinset.card = m → (∀ v, G.degree v ≤ 3) →
    ∀ k : Nat, 9*(k : ℤ) ≤ potential G + 8 → Fills (IndepFace G f) k := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V instV eqV G adjG f mass sub k pot
    cases k with
    | zero => intro j hj; omega
    | succ k =>
      rcases isEmpty_or_nonempty V with empty | nonempty
      · have := empty
        have size : Fintype.card V = 0 := Fintype.card_eq_zero
        unfold potential at pot; rw [size] at pot; omega
      · have := nonempty
        by_cases iso : ∃ x, ∀ y, ¬G.Adj x y
        · obtain ⟨x,hx⟩ := iso
          exact fillsCone _ (f x) (addIsolated G f hx) _
        obtain ⟨x,minimal⟩ := G.exists_minimal_degree_vertex
        obtain ⟨y,xy⟩ : ∃ y, G.Adj x y := by
          by_contra! no; exact iso ⟨x,no⟩
        let D := without G x y
        let t := remainder G x y
        let K := G.induce (↑t : Set V)
        have min (v) : G.degree x ≤ G.degree v := minimal ▸ G.minDegree_le_degree v
        have shrink : D.edgeFinset.card + 1 = G.edgeFinset.card := by
          have e : s(x,y) ∈ G.edgeFinset := G.mem_edgeFinset.mpr xy
          change (G.deleteEdges _).edgeFinset.card+1 = _
          rw [G.edgeFinset_deleteEdges, Finset.sdiff_singleton_eq_erase, Finset.card_erase_add_one e]
        have recD := ih (Fintype.card V + D.edgeFinset.card) (by omega) V D f rfl
          (fun v => (SimpleGraph.degree_le_of_le (G.deleteEdges_le _)).trans (sub v))
          (k+1) (by unfold potential at pot ⊢; omega)
        have tn : t.card < Fintype.card V := Finset.card_lt_univ_of_notMem (x:=y) (by
          change y ∉ remainder G x y; simp [xy])
        have sizeT : Fintype.card (↑t : Set V) = t.card := Fintype.card_coe _
        have sizeK : K.edgeFinset.card ≤ G.edgeFinset.card := by
          change (G.induce (↑t : Set V)).edgeFinset.card ≤ _
          rw [←G.card_filter_edgeFinset_toFinset_subset t]
          exact Finset.card_filter_le _ _
        have potK := PlanarTotal.SubcubicDensity.potentialAfterExplosion G xy min sub
        change potential G ≤ 9+potential K at potK
        have recK := ih (Fintype.card (↑t : Set V) + K.edgeFinset.card) (by omega) (↑t : Set V) K
          (inclusion t f) rfl (fun v => (degree_induced_le G t v).trans (sub v.val)) k (by omega)
        apply fillsOfDeleteExplode (IndepFace G f) (IndepFace D f) (IndepFace K (inclusion t f)) (f.injective.ne xy.ne)
        · intro s ok; exact ⟨ok.1, fun u v hu hv ed => ok.2 u v hu hv ((without_adj G).mp ed).1⟩
        · exact fun _ face ⟨hx, hy⟩ => face.2 x y hx hy xy
        · exact keepFace G f x y
        · exact takeFace G f
        · exact restoreFace G f x y x (Or.inl rfl)
        · exact restoreFace G f x y y (Or.inr rfl)
        · exact recD
        · exact recK

/-- Subcubic density gives actual fillings of all augmented cycles of the
specified cardinalities, in any ambient alphabet. -/
theorem subcubicFillsWithSlack (f : V ↪ W) (sub : ∀ v, G.degree v ≤ 3) (k : Nat)
    (pot : 9*(k : ℤ) ≤ potential G + 8) : Fills (IndepFace G f) k :=
  fillingAux _ V G f rfl sub k pot

#print axioms PlanarTotal.Closure.SurfaceFilling.subcubicFillsWithSlack

end PlanarTotal.Closure.SurfaceFilling
