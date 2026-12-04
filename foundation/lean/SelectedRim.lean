module

public import TriangleRefill
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

@[expose] public section

namespace PlanarTotal.SelectedRim

open PlanarTotal.MaximalKempe PlanarTotal.TriangleRefill
variable {V K : Type*} {G : SimpleGraph V}

theorem bicolour_le (C : Partial G K) (a b : K) : bicolour C a b ≤ G := by
  intro x y e
  rcases e with e|e <;> exact C.supported e

/-- All active-colour incidences at a vertex of this path belong to the
path. This permits cutting out the entire rim before rotating its blank. -/
private theorem fullPath [Fintype V] (B : SimpleGraph V) [DecidableRel B.Adj]
    {x y : V} (w : B.Walk x y) (path : w.IsPath) (ne : x≠y) (thin : ∀t, B.degree t ≤ 2)
    (dx : B.degree x ≤ 1) (dy : B.degree y ≤ 1) (i : ℕ) (hi : i≤w.length) :
    w.toSubgraph.neighborSet (w.getVert i) = B.neighborSet (w.getVert i) := by
  classical
  have nn : ¬w.Nil := fun h => ne h.eq
  apply Set.eq_of_subset_of_ncard_le (fun _ h => w.toSubgraph.adj_sub h)
  change (B.neighborSet (w.getVert i)).ncard ≤ (w.toSubgraph.neighborSet (w.getVert i)).ncard
  rw [B.ncard_neighborSet]
  by_cases start : i=0
  · subst i
    rw [w.getVert_zero,path.neighborSet_toSubgraph_startpoint nn,Set.ncard_singleton]
    exact dx
  by_cases done' : i=w.length
  · subst i
    rw [w.getVert_length,path.neighborSet_toSubgraph_endpoint nn,Set.ncard_singleton]
    exact dy
  rw [path.ncard_neighborSet_toSubgraph_internal_eq_two start (by omega)]
  exact thin _

/-- A blank with assigned opposite missing colours has an even alternating
path. Closing it gives a simple odd cycle in the actual graph. Every
incident edge in either colour at a rim vertex belongs to this path. -/
theorem selectedRim [Fintype V] [DecidableEq K] (C : Partial G K) (mc : Maximum C)
    {x y : V} {a b : K} (reserve : Assigned C x y a b) :
    ∃ w : (bicolour C a b).Walk x y, w.IsPath ∧ Even w.length ∧ 2≤w.length ∧
      (.cons reserve.adj.symm (w.mapLe (bicolour_le C a b)) : G.Walk y y).IsCycle ∧
      (∀ i < w.length, C.colour (w.getVert i) (w.getVert (i+1)) =
        some (if i%2=0 then b else a)) ∧
      (∀ i ≤ w.length, w.toSubgraph.neighborSet (w.getVert i) =
        (bicolour C a b).neighborSet (w.getVert i)) := by
  classical
  let B := bicolour C a b
  obtain ⟨w,path⟩ := (blankConnected C mc reserve.adj reserve.blank a b reserve.left reserve.right).exists_isPath
  have positive : 0 < w.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp (fun h => reserve.adj.ne h.eq)
  have coloured (i : ℕ) (hi : i < w.length) :
      C.colour (w.getVert i) (w.getVert (i+1)) = some (if i%2=0 then b else a) := by
    induction i with
    | zero =>
      have e := w.adj_getVert_succ hi
      change C.colour _ _ = some a ∨ C.colour _ _ = some b at e
      exact e.resolve_left (by simpa only [w.getVert_zero] using reserve.left (w.getVert 1))
    | succ i ih =>
      have prev := (C.symmetric (w.getVert (i+1)) (w.getVert i)).trans (ih (by omega))
      have e := w.adj_getVert_succ hi
      change C.colour _ _ = some a ∨ C.colour _ _ = some b at e
      have ne : w.getVert i ≠ w.getVert (i+2) := by
        intro eq
        have bad := path.getVert_injOn (by change i ≤ w.length; omega)
          (by change i+2 ≤ w.length; omega) eq
        omega
      by_cases even : i%2=0
      · have odd : (i+1)%2≠0 := by omega
        simp only [even,ite_true] at prev
        simpa only [odd,ite_false] using e.resolve_right (fun h => ne (C.proper prev h))
      · have even' : (i+1)%2=0 := by omega
        simp only [even,ite_false] at prev
        simpa only [even',ite_true] using e.resolve_left (fun h => ne (C.proper prev h))
  have even : Even w.length := by
    rw [Nat.even_iff]
    by_contra bad
    have eq : (w.length-1)%2=0 := by omega
    have last := coloured (w.length-1) (by omega)
    rw [show w.length-1+1=w.length by omega,w.getVert_length] at last
    simp only [eq,ite_true] at last
    exact reserve.right _ ((C.symmetric _ _).trans last)
  have minLen : 2≤w.length := by obtain ⟨k,hk⟩ := even; omega
  have closed : (.cons reserve.adj.symm (w.mapLe (bicolour_le C a b)) : G.Walk y y).IsCycle := by
    apply (SimpleGraph.Walk.cons_isCycle_iff _ _).mpr
    refine ⟨path.mapLe _,?_⟩
    intro h
    have mem : s(y,x) ∈ w.edges := by simpa using h
    have edge : B.Adj y x := w.edges_subset_edgeSet mem
    have old := (C.symmetric y x).trans reserve.blank
    rcases edge with he | he <;> simp [old] at he
  exact ⟨w,path,even,minLen,closed,coloured,fullPath B w path reserve.adj.ne
    (fun t => (bidegrees C a b t).1) ((bidegrees C a b x).2 (.inl reserve.left)) ((bidegrees C a b y).2 (.inr reserve.right))⟩

#print axioms PlanarTotal.SelectedRim.selectedRim

end PlanarTotal.SelectedRim
