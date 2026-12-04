module

public import Closure.Chains

@[expose] public section

namespace PlanarTotal.Closure.Chains

open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem Carried.mono {A B : Finset V → Prop} {j} {f : Chain V}
    (valid : Carried A j f) (incl : ∀ s, A s → B s) : Carried B j f := by
  intro s hs
  obtain ⟨size, face⟩ := valid s hs
  exact ⟨size, incl s face⟩

omit [Fintype V] [DecidableEq V] in
theorem Carried.add {A : Finset V → Prop} {j} {f g : Chain V}
    (hf : Carried A j f) (hg : Carried A j g) : Carried A j (f+g) := by
  intro s h
  by_cases a : f s = 0
  · exact hg s (by simpa [a] using h)
  · exact hf s a

omit [Fintype V] in
theorem Carried.cone {A B : Finset V → Prop} {j} {f : Chain V}
    (hf : Carried A j f) (v : V) (join : ∀ s, A s → B (insert v s)) :
    Carried B (j+1) (cone v f) := by
  intro s h
  by_cases has : v ∈ s
  · have hs : f (s.erase v) ≠ 0 := by simpa [Chains.cone, has] using h
    obtain ⟨hc,ha⟩ := hf _ hs
    exact ⟨by have := Finset.card_erase_add_one has; omega, by simpa [has] using join _ ha⟩
  · simp [Chains.cone, has] at h

/-- Isolated-vertex (cone) case of the filling argument. -/
theorem fillsCone (A : Finset V → Prop) (v : V) (join : ∀ s, A s → A (insert v s)) (k : Nat) :
    Fills A k := by
  intro j _ z hz cycle
  exact ⟨cone v z, hz.cone _ join, by rw [boundary_cone, cycle, cone_zero, add_zero]⟩

private def discard (a b : V) (f : Chain V) (s : Finset V) : ZMod 2 :=
  if a ∈ s ∧ b ∈ s then 0 else f s

omit [Fintype V] in
private theorem discardEq {a b : V} (ab : a ≠ b) (f : Chain V) :
    discard a b f = f + cone a (cone b (strip b (strip a f))) := by
  funext s
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;>
    simp [discard, cone, strip, ha, hb, ab.symm, CharTwo.add_self_eq_zero]

omit [Fintype V] in
private theorem stripInvisible {A : Finset V → Prop} {j} {z : Chain V} (hz : Carried A j z)
    {a b : V} (never : ∀ s, A s → ¬(a ∈ s ∧ b ∈ s)) : strip b (strip a z) = 0 := by
  funext s
  by_cases hb : b ∈ s
  · simp [strip, hb]
  by_cases ha : a ∈ insert b s
  · simp [strip, hb, ha]
  simp [strip, hb, ha]
  by_contra nz
  exact never _ (hz _ nz).2 ⟨Finset.mem_insert_self _ _, by simp⟩

omit [Fintype V] in
private theorem stripCarried {D E : Finset V → Prop} {j} {f : Chain V} (hf : Carried D (j+2) f)
    {a b : V} (ab : a ≠ b) (take : ∀ s, a ∉ s → b ∉ s → D (insert a (insert b s)) → E s) :
    Carried E j (strip b (strip a f)) := by
  intro s nz
  by_cases hb : b ∈ s
  · simp [strip, hb] at nz
  by_cases ha : a ∈ s
  · simp [strip, hb, ha] at nz
  have present : f (insert a (insert b s)) ≠ 0 := by simpa [strip, hb, ha, ab] using nz
  obtain ⟨count, face⟩ := hf _ present
  exact ⟨by simpa [Finset.card_insert_of_notMem, ha, hb, ab] using count, take s ha hb face⟩

omit [Fintype V] in
private theorem discardCarried {D A : Finset V → Prop} {j} {f : Chain V} (hf : Carried D j f)
    (a b : V) (keep : ∀ s, D s → ¬(a∈s ∧ b∈s) → A s) : Carried A j (discard a b f) := by
  intro s nz
  by_cases both : a∈s ∧ b∈s
  · simp [discard, both] at nz
  obtain ⟨count, face⟩ := hf s (by simpa [discard, both] using nz)
  exact ⟨count, keep s face both⟩

/-- Edge deletion and explosion over the augmented F₂ chains. A is the original
family, D permits the edge ends together, and E avoids their two neighbourhoods. -/
theorem fillsOfDeleteExplode (A D E : Finset V → Prop) {a b : V} (ab : a ≠ b)
    (incl : ∀ s, A s → D s) (never : ∀ s, A s → ¬(a∈s ∧ b∈s))
    (keep : ∀ s, D s → ¬(a∈s ∧ b∈s) → A s)
    (take : ∀ s, a ∉ s → b ∉ s → D (insert a (insert b s)) → E s)
    (joinA : ∀ s, E s → A (insert a s)) (joinB : ∀ s, E s → A (insert b s))
    (k : Nat) (del : Fills D k) (expl : Fills E (k-1)) : Fills A k := by
  intro j hj z hz cycle
  obtain ⟨u, hu, du⟩ := del j hj z (hz.mono incl) cycle
  cases j with
  | zero =>
    refine ⟨u, ?_, du⟩
    intro s hs
    obtain ⟨count, face⟩ := hu _ hs
    refine ⟨count, keep s face (fun ⟨ha,hb⟩ => ?_)⟩
    exact ab ((Finset.card_le_one_iff.mp (by omega : s.card ≤ 1)) ha hb)
  | succ j =>
    let short := strip b (strip a u)
    have sc : boundary short = 0 := by
      change boundary (strip b (strip a u)) = 0
      rw [←strip_boundary, ←strip_boundary, du, stripInvisible hz never]
    obtain ⟨w, hw, dw⟩ := expl j (by omega) short (stripCarried hu ab take) sc
    refine ⟨u + boundary (cone a (cone b w)), ?_, by simp [du]⟩
    have clean : u + boundary (cone a (cone b w)) = discard a b u + cone b w + cone a w := by
      rw [boundary_doubleCone, dw, discardEq ab]
      dsimp [short]; ac_rfl
    rw [clean]
    exact ((discardCarried hu a b keep).add (hw.cone _ joinB)).add (hw.cone _ joinA)

#print axioms PlanarTotal.Closure.Chains.fillsOfDeleteExplode

end PlanarTotal.Closure.Chains
