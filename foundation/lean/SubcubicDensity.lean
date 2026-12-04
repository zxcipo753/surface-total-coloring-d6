module

public import Mathlib.Tactic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

/- The independence-complex edge-explosion estimate needed in §7, for actual
finite simple graphs. All edges incident to either removed neighbourhood are
counted exactly once in the touched graph. -/
namespace PlanarTotal.SubcubicDensity

open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

def touched (G : SimpleGraph V) (s : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x ∈ s ∨ y ∈ s)
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl x h := G.loopless.irrefl x h.1

instance (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) : DecidableRel (touched G s).Adj :=
  fun x y => inferInstanceAs (Decidable (G.Adj x y ∧ (x ∈ s ∨ y ∈ s)))

private theorem touchedDegree (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V)
    {v : V} (hv : v ∈ s) : (touched G s).degree v = G.degree v := by
  change ((touched G s).neighborFinset v).card = (G.neighborFinset v).card
  congr 1
  ext w
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
  change (G.Adj v w ∧ (v ∈ s ∨ w ∈ s)) ↔ G.Adj v w
  simp [hv]

private theorem countBound {t d dy e : Nat} (d₃ : d ≤ 3) (y₃ : dy ≤ 3)
    (size : t ≤ d+dy) (atY : dy ≤ e) (twice : t*d + dy ≤ 2*e+d) : 3*t ≤ 9+e := by
  interval_cases d <;> simp_all <;> omega

/-- For every neighbour y of a vertex x of minimum degree, exploding xy costs
at most nine units of the potential three times the order minus the size. -/
theorem minimumExplosion (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V}
    (xy : G.Adj x y) (min : ∀ v, G.degree x ≤ G.degree v) (sub : ∀ v, G.degree v ≤ 3) :
    let t := G.neighborFinset x ∪ G.neighborFinset y
    3*t.card ≤ 9 + (touched G t).edgeFinset.card := by
  let t := G.neighborFinset x ∪ G.neighborFinset y
  let H := touched G t
  change 3*t.card ≤ 9+H.edgeFinset.card
  have hy : y ∈ t := mem_union_left _ ((G.mem_neighborFinset x y).mpr xy)
  have eqy : H.degree y = G.degree y := touchedDegree G t hy
  have atY : G.degree y ≤ H.edgeFinset.card := by
    rw [←eqy]; exact H.degree_le_card_edgeFinset y
  have size : t.card ≤ G.degree x + G.degree y := Finset.card_union_le _ _
  have low : (t.erase y).card * G.degree x ≤ ∑ z ∈ t.erase y, H.degree z := by
    calc
      _ = ∑ _z ∈ t.erase y, G.degree x := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro z hz
        change G.degree x ≤ (touched G t).degree z
        rw [touchedDegree G t (Finset.mem_of_mem_erase hz)]
        exact min z
  have allDeg : ∑ z ∈ t, H.degree z ≤ 2*H.edgeFinset.card := by
    rw [←H.sum_degrees_eq_twice_card_edges]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have addDeg := Finset.sum_erase_add t (fun z => H.degree z) hy
  have addCard := Finset.card_erase_add_one hy
  have mul : t.card * G.degree x = (t.erase y).card * G.degree x + G.degree x := by
    conv_lhs => rw [←addCard, Nat.add_mul, Nat.one_mul]
  have twice : t.card * G.degree x + G.degree y ≤ 2*H.edgeFinset.card + G.degree x := by omega
  exact countBound (sub x) (sub y) size atY twice

#print axioms PlanarTotal.SubcubicDensity.minimumExplosion


/-- The edge count in the induced complement and the count of all hit edges
partition the edge set of the original simple graph. -/
private theorem sizeSplit (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) :
    (G.induce (↑(sᶜ) : Set V)).edgeFinset.card + (touched G s).edgeFinset.card = G.edgeFinset.card := by
  classical
  have hit : (touched G s).edgeFinset = G.edgeFinset.filter (fun e => ¬e.toFinset ⊆ sᶜ) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_filter, SimpleGraph.mem_edgeSet,
        Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_compl]
      change (G.Adj x y ∧ (x ∈ s ∨ y ∈ s)) ↔ G.Adj x y ∧ ¬(x ∉ s ∧ y ∉ s)
      tauto
  rw [←G.card_filter_edgeFinset_toFinset_subset sᶜ, hit]
  exact Finset.card_filter_add_card_filter_not _

def potential (G : SimpleGraph V) [DecidableRel G.Adj] : ℤ :=
  3*(Fintype.card V : ℤ) - (G.edgeFinset.card : ℤ)

/-- The potential bound for the actual induced graph remaining after an explosion. -/
theorem potentialAfterExplosion (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V}
    (xy : G.Adj x y) (min : ∀ v, G.degree x ≤ G.degree v) (sub : ∀ v, G.degree v ≤ 3) :
    let t := G.neighborFinset x ∪ G.neighborFinset y
    potential G ≤ 9 + potential (G.induce (↑(tᶜ) : Set V)) := by
  let t := G.neighborFinset x ∪ G.neighborFinset y
  have cost : 3*t.card ≤ 9+(touched G t).edgeFinset.card := minimumExplosion G xy min sub
  have edges := sizeSplit G t
  have verts : (tᶜ).card + t.card = Fintype.card V := Finset.card_compl_add_card t
  change 3*(Fintype.card V : ℤ) - (G.edgeFinset.card : ℤ) ≤
    9 + (3*(Fintype.card (↑(tᶜ) : Set V) : ℤ) - ((G.induce (↑(tᶜ) : Set V)).edgeFinset.card : ℤ))
  have remain : Fintype.card (↑(tᶜ) : Set V) = (tᶜ).card := Fintype.card_coe _
  rw [remain]
  omega

#print axioms PlanarTotal.SubcubicDensity.potentialAfterExplosion

end PlanarTotal.SubcubicDensity
