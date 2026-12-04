module

public import Mathlib.Tactic
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace PlanarTotal.Closure.Chains

open Finset
open scoped BigOperators

/-- The coefficient of a finite face, with the empty face in cardinality zero. -/
abbrev Chain (V : Type*) := Finset V → ZMod 2

variable {V : Type*} [DecidableEq V]

/-- Strip a vertex from every face containing it. -/
def strip (x : V) (f : Chain V) (s : Finset V) : ZMod 2 :=
  if x ∈ s then 0 else f (insert x s)

/-- Adjoin a vertex to every face which does not already contain it. -/
def cone (x : V) (f : Chain V) (s : Finset V) : ZMod 2 :=
  if x ∈ s then f (s.erase x) else 0

def boundaryOn (t : Finset V) (f : Chain V) : Chain V := ∑ x ∈ t, strip x f

def boundary [Fintype V] (f : Chain V) : Chain V := boundaryOn univ f

omit [DecidableEq V] in
@[simp] theorem add_twice (f : Chain V) : f+f=0 := by
  funext s; exact CharTwo.add_self_eq_zero (f s)

@[simp] theorem strip_zero (x : V) : strip x (0 : Chain V) = 0 := by
  funext s; simp [strip]

@[simp] theorem cone_zero (x : V) : cone x (0 : Chain V) = 0 := by
  funext s; simp [cone]

@[simp] theorem strip_add (x : V) (f g : Chain V) : strip x (f+g) = strip x f + strip x g := by
  funext s; by_cases h : x ∈ s <;> simp [strip, h]

@[simp] theorem cone_add (x : V) (f g : Chain V) : cone x (f+g) = cone x f + cone x g := by
  funext s; by_cases h : x ∈ s <;> simp [cone, h]

@[simp] theorem strip_self (x : V) (f : Chain V) : strip x (strip x f)=0 := by
  funext s; by_cases h : x ∈ s <;> simp [strip, h]

theorem strip_comm (x y : V) (f : Chain V) : strip x (strip y f) = strip y (strip x f) := by
  by_cases eq : x=y
  · simp [eq]
  funext s; by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;>
    simp [strip, hx, hy, eq, Ne.symm eq, Finset.insert_comm]

theorem strip_cone_ne {x y : V} (hne : x ≠ y) (f : Chain V) :
    strip y (cone x f) = cone x (strip y f) := by
  funext s; by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;>
    simp [strip, cone, hx, hy, hne, hne.symm, Finset.erase_insert_of_ne]

theorem strip_cone_self (x : V) (f : Chain V) : strip x (cone x f) + cone x (strip x f) = f := by
  funext s; by_cases h : x ∈ s <;> simp [strip, cone, h]

@[simp] theorem boundaryOn_add (t : Finset V) (f g : Chain V) :
    boundaryOn t (f+g)=boundaryOn t f+boundaryOn t g := by simp [boundaryOn, sum_add_distrib]

@[simp] theorem boundaryOn_zero (t : Finset V) : boundaryOn t (0 : Chain V) = 0 := by
  simp [boundaryOn]

@[simp] theorem boundaryOn_insert {x : V} {t : Finset V} (h : x ∉ t) (f : Chain V) :
    boundaryOn (insert x t) f = strip x f + boundaryOn t f := by simp [boundaryOn, h]

theorem strip_boundaryOn (x : V) (t : Finset V) (f : Chain V) :
    strip x (boundaryOn t f) = boundaryOn t (strip x f) := by
  induction t using Finset.induction_on with
  | empty => simp [boundaryOn]
  | @insert y t h ih => simp [h, ih, strip_comm x y]

theorem cone_boundaryOn {x : V} {t : Finset V} (h : x ∉ t) (f : Chain V) :
    cone x (boundaryOn t f) = boundaryOn t (cone x f) := by
  induction t using Finset.induction_on with
  | empty => simp [boundaryOn]
  | @insert y t hy ih =>
    have both : x ≠ y ∧ x ∉ t := by simpa using h
    obtain ⟨ne, no⟩ := both
    simp [hy, ih no, strip_cone_ne ne]

@[simp] theorem boundaryOn_twice (t : Finset V) (f : Chain V) :
    boundaryOn t (boundaryOn t f) = 0 := by
  induction t using Finset.induction_on with
  | empty => simp [boundaryOn]
  | @insert y t h ih => simp [h, ih, strip_boundaryOn]

@[simp] theorem boundary_twice [Fintype V] (f : Chain V) : boundary (boundary f)=0 := by
  exact boundaryOn_twice _ _

@[simp] theorem boundary_add [Fintype V] (f g : Chain V) :
    boundary (f+g)=boundary f+boundary g := boundaryOn_add _ _ _

@[simp] theorem boundary_zero [Fintype V] : boundary (0 : Chain V)=0 := boundaryOn_zero _

theorem strip_boundary [Fintype V] (x : V) (f : Chain V) :
    strip x (boundary f)=boundary (strip x f) := strip_boundaryOn _ _ _

theorem boundary_cone [Fintype V] (x : V) (f : Chain V) :
    boundary (cone x f)=f+cone x (boundary f) := by
  have h : x ∉ (Finset.univ : Finset V).erase x := Finset.notMem_erase x _
  have eq := Finset.insert_erase (Finset.mem_univ x)
  unfold boundary
  rw [←eq, boundaryOn_insert h, boundaryOn_insert h, cone_add, cone_boundaryOn h]
  have self := strip_cone_self x f
  calc
    _ = (strip x (cone x f) + cone x (strip x f)) + (cone x (strip x f) + boundaryOn (univ.erase x) (cone x f)) := by
      rw [add_assoc, ←add_assoc (cone x (strip x f)), add_twice, zero_add]
    _ = _ := by rw [self]

/-- Adjoining both ends of a deleted edge separates the cancellation term
from the two faces that contain just one of its ends. -/
theorem boundary_doubleCone [Fintype V] (x y : V) (f : Chain V) :
    boundary (cone x (cone y f)) = cone y f + cone x f + cone x (cone y (boundary f)) := by
  rw [boundary_cone, boundary_cone, cone_add, add_assoc]

/-- A homogeneous chain with support restricted to the indicated family of faces. -/
def Carried (ok : Finset V → Prop) (j : Nat) (f : Chain V) : Prop :=
  ∀ s, f s ≠ 0 → s.card = j ∧ ok s

/-- The augmented filling condition through face cardinality k-1. -/
def Fills [Fintype V] (ok : Finset V → Prop) (k : Nat) : Prop :=
  ∀ j < k, ∀ z : Chain V, Carried ok j z → boundary z = 0 →
    ∃ b, Carried ok (j+1) b ∧ boundary b = z

#print axioms PlanarTotal.Closure.Chains.boundary_twice
#print axioms PlanarTotal.Closure.Chains.boundary_doubleCone

end PlanarTotal.Closure.Chains
