module

public import Mathlib.Tactic

@[expose] public section

/- Extending one global assignment by simultaneous boundary choices. Directed
   implications are closed under contraposition on complementary literals. -/
namespace PlanarTotal.Simultaneous

open Relation

variable {L : Type*}

structure Model (opp : L → L) (arc : L → L → Prop) where
  holds : L → Prop
  opposite : ∀ s, holds (opp s) ↔ ¬holds s
  step : ∀ {x y}, arc x y → holds x → holds y

private theorem through {opp : L → L} {arc : L → L → Prop} (m : Model opp arc)
    {x y} (path : ReflTransGen arc x y) : m.holds x → m.holds y := by
  induction path with
  | refl => exact id
  | tail _ e ih => exact fun h => m.step e (ih h)

private theorem reversePath {opp : L → L} {arc : L → L → Prop}
    (reverse : ∀ {u v}, arc u v → arc (opp v) (opp u))
    {x y} (path : ReflTransGen arc x y) : ReflTransGen arc (opp y) (opp x) := by
  induction path with
  | refl => exact .refl
  | tail _ e ih => exact ih.head (reverse e)

/-- For an already satisfiable system of binary clauses, a set of requests
extends to one common model exactly when no request implies the opposite of
another request. The two requests in this test may be identical. -/
theorem extend_iff {opp : L → L} (invol : Function.Involutive opp) {arc : L → L → Prop}
    (reverse : ∀ {u v}, arc u v → arc (opp v) (opp u)) (base : Model opp arc)
    (ask : L → Prop) :
    (∃ m : Model opp arc, ∀ a, ask a → m.holds a) ↔
    ∀ a b, ask a → ask b → ¬ReflTransGen arc a (opp b) := by
  classical
  constructor
  · rintro ⟨m, all⟩ a b ua ub path
    exact (m.opposite b).mp (through m path (all a ua)) (all b ub)
  · intro compatible
    let force (v : L) := ∃ a, ask a ∧ ReflTransGen arc a v
    have closed {x y} (e : arc x y) (h : force x) : force y := by
      obtain ⟨a, ha, path⟩ := h
      exact ⟨a, ha, path.tail e⟩
    have consistent (x : L) (fx : force x) (fy : force (opp x)) : False := by
      obtain ⟨a, ha, path⟩ := fx
      obtain ⟨b, hb, rev⟩ := fy
      have back := reversePath reverse rev
      rw [invol] at back
      exact compatible a b ha hb (path.trans back)
    let val (x : L) := force x ∨ (¬force (opp x) ∧ base.holds x)
    let m : Model opp arc := {
      holds := val
      opposite := fun x => by
        dsimp [val]
        rw [invol, base.opposite]
        by_cases h : force x
        · simp only [h, not_true_eq_false, false_and, or_false, true_or, iff_false]
          exact consistent x h
        · by_cases k : force (opp x) <;> simp [h, k]
      step := fun {x y} e h => by
        obtain fx | ⟨good, old⟩ := h
        · exact Or.inl (closed e fx)
        · refine Or.inr ⟨fun fy => good (closed (reverse e) fy), base.step e old⟩ }
    exact ⟨m, fun a ha => Or.inl ⟨a, ha, .refl⟩⟩

#print axioms PlanarTotal.Simultaneous.extend_iff

end PlanarTotal.Simultaneous
