module

public import Mathlib.Tactic

@[expose] public section

/- A list-colouring criterion for the paths of double-site variables in §6.
   A boundary terminal supplies one forbidden colour, or is unconstrained. -/
namespace PlanarTotal.Propagation

variable {α : Type*} [DecidableEq α]

structure ColourPair (α : Type*) where
  first : α
  second : α
  different : first ≠ second

def ColourPair.permits (p : ColourPair α) (a : α) : Prop := a = p.first ∨ a = p.second

def separate (l r : Option α) : Prop := ∀ a, l = some a → r ≠ some a

/-- For a fixed right boundary, a two-colour list either forces its one legal
colour, or permits both and sends no prohibition to the next vertex. -/
def send (p : ColourPair α) (r : Option α) : Option α :=
  if r = some p.first then some p.second
  else if r = some p.second then some p.first else none

def message (ps : List (ColourPair α)) (r : Option α) : Option α :=
  ps.foldr send r

/-- An explicit sequence with one permitted colour per site and distinct
colours across every path edge, including the two optional boundary edges. -/
def fits (l : Option α) : List (ColourPair α) → Option α → List α → Prop
  | [], r, [] => separate l r
  | p :: ps, r, a :: as => p.permits a ∧ l ≠ some a ∧ fits (some a) ps r as
  | _, _, _ => False

private theorem localStep (p : ColourPair α) (l r : Option α) :
    (∃ a, p.permits a ∧ l ≠ some a ∧ r ≠ some a) ↔ separate l (send p r) := by
  have ne := p.different
  by_cases ha : r = some p.first
  · simp [ColourPair.permits, send, ha, separate, ne]
    grind
  by_cases hb : r = some p.second
  · simp [ColourPair.permits, send, hb, separate, ne.symm]
    grind
  · simp [ColourPair.permits, send, ha, hb, separate]
    by_cases h : l = some p.first
    · exact Or.inr (by simp [h, ne])
    · exact Or.inl h

/-- The criterion is exact and yields a colouring of every site, even when
the lists change along the path. A path of length zero tests a direct link. -/
theorem colourPath (ps : List (ColourPair α)) (l r : Option α) :
    (∃ colours, fits l ps r colours) ↔ separate l (message ps r) := by
  induction ps generalizing l with
  | nil =>
    constructor
    · rintro ⟨colours, h⟩
      cases colours with
      | nil => exact h
      | cons => exact False.elim h
    · exact fun h => ⟨[], h⟩
  | cons p ps ih =>
    rw [show message (p::ps) r = send p (message ps r) from rfl, ←localStep]
    constructor
    · rintro ⟨colours, ok⟩
      cases colours with
      | nil => exact False.elim ok
      | cons a as =>
        obtain ⟨pa, la, tail⟩ := ok
        have distinct := (ih (some a)).mp ⟨as, tail⟩
        exact ⟨a, pa, la, distinct a rfl⟩
    · rintro ⟨a, pa, la, endOK⟩
      have h : separate (some a) (message ps r) := by simpa [separate] using endOK
      obtain ⟨as, tail⟩ := (ih (some a)).mpr h
      exact ⟨a::as, pa, la, tail⟩

/-- Each step of a surviving conflict enters in one colour of the pair and
leaves in the other. This is the trace used in the terminal graph. -/
inductive Trace : List (ColourPair α) → α → α → Prop
  | nil (c : α) : Trace [] c c
  | fromFirst {ps p r} : Trace ps r p.first → Trace (p::ps) r p.second
  | fromSecond {ps p r} : Trace ps r p.second → Trace (p::ps) r p.first

private theorem sendTrace (p : ColourPair α) (v : Option α) (c : α) :
    send p v = some c ↔
    (v = some p.first ∧ c = p.second) ∨ (v = some p.second ∧ c = p.first) := by
  have ne := p.different
  by_cases a : v = some p.first <;> by_cases b : v = some p.second <;>
    simp_all [send, eq_comm]

theorem trace_iff (ps : List (ColourPair α)) (r c : α) :
    Trace ps r c ↔ message ps (some r) = some c := by
  induction ps generalizing c with
  | nil =>
    constructor
    · intro h; cases h; rfl
    · intro h; change some r = some c at h; cases Option.some.inj h; exact .nil _
  | cons p ps ih =>
    change _ ↔ send p (message ps (some r)) = some c
    rw [sendTrace]
    constructor
    · intro h
      cases h with
      | fromFirst ht => exact Or.inl ⟨(ih _).mp ht, rfl⟩
      | fromSecond ht => exact Or.inr ⟨(ih _).mp ht, rfl⟩
    · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
      · exact .fromFirst ((ih _).mpr h)
      · exact .fromSecond ((ih _).mpr h)

theorem noColouring_iff_trace (ps : List (ColourPair α)) (l r : α) :
    (¬∃ colours, fits (some l) ps (some r) colours) ↔ Trace ps r l := by
  rw [colourPath, trace_iff]
  simp [separate]

#print axioms PlanarTotal.Propagation.colourPath
#print axioms PlanarTotal.Propagation.noColouring_iff_trace

end PlanarTotal.Propagation
