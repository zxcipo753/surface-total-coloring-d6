module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Paths

@[expose] public section

namespace PlanarTotal.Closure

open SimpleGraph

/-- Vertex and edge colours share one palette. The line graph accounts for every pair
of distinct incident edges, and the last field accounts for both ends of every edge. -/
structure TotalColouring {V : Type*} (G : SimpleGraph V) (palette : Type*) where
  vertex : G.Coloring palette
  edge : G.lineGraph.Coloring palette
  incidence : ∀ (v : V) (e : G.edgeSet), v ∈ e.val → vertex v ≠ edge e

/-- A subdivision of K₃,₃ with six distinct branch vertices and nine simple paths.
Two different paths can meet only at an endpoint prescribed by their indices. -/
structure K33Subdivision {V : Type*} (G : SimpleGraph V) where
  branch : (Fin 3 ⊕ Fin 3) ↪ V
  path (i j : Fin 3) : G.Path (branch (.inl i)) (branch (.inr j))
  intersection : ∀ {i j k l : Fin 3}, (i,j) ≠ (k,l) → ∀ v : V,
    v ∈ (path i j).val.support → v ∈ (path k l).val.support →
    (i = k ∧ v = branch (.inl i)) ∨ (j = l ∧ v = branch (.inr j))

/-- The first end-to-end target as a proposition, for finite graphs at any fixed universe.
The degree bound uses the number of neighbours, including graphs with isolated vertices. -/
def FirstTarget.{u} : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    (∀ v, (G.neighborSet v).ncard ≤ 6) → G.Colorable 4 → G.CliqueFree 5 →
    (¬Nonempty (K33Subdivision G)) → Nonempty (TotalColouring G (Fin 8))

/-- Four-vertex-colourability supplies the ordinary K₅ exclusion. -/
theorem firstTarget_iff.{u} : FirstTarget.{u} ↔
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
      (∀ v, (G.neighborSet v).ncard ≤ 6) → G.Colorable 4 →
      (¬Nonempty (K33Subdivision G)) → Nonempty (TotalColouring G (Fin 8)) := by
  constructor
  · intro solve V _ G degree colours avoid
    exact solve V G degree colours (colours.cliqueFree (by decide)) avoid
  · intro solve V _ G degree colours _ avoid
    exact solve V G degree colours avoid

#print axioms PlanarTotal.Closure.firstTarget_iff

end PlanarTotal.Closure
