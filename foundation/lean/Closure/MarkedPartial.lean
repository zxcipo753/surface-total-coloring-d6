module

public import Closure.Residual
public import MaximalKempe

@[expose] public section

namespace PlanarTotal.Closure.Residual

open Finset SimpleGraph
open PlanarTotal.MaximalKempe (Partial Missing)

variable {V : Type*} {G : SimpleGraph V}

/-- Ordinary colours 0 through 3 are protected, leaving ordinary colours 4 and 5. -/
def protect (a : Hue) : Fin 6 := ⟨a.val,by have := a.isLt; omega⟩

private def outer : Finset (Fin 6) := {4,5}

private theorem splitHue (h : Fin 6) : h∈outer ∨ ∃ a : Hue, h=protect a := by
  by_cases low : h.val<4
  · exact Or.inr ⟨⟨h.val,low⟩,rfl⟩
  · left
    have eq : h=4 ∨ h=5 := by
      have bound := h.isLt
      by_cases v : h.val=4
      · exact Or.inl (Fin.ext v)
      · exact Or.inr (Fin.ext (by change h.val=5; omega))
    simpa [outer] using eq

def residualGraph (C : Partial G (Fin 6)) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬∃ a : Hue, C.colour x y=some (protect a)
  symm.symm x y h := ⟨h.1.symm,by simpa only [←C.symmetric x y] using h.2⟩
  loopless.irrefl x h := G.loopless.irrefl x h.1

private def edgeValue (C : Partial G (Fin 6)) : Sym2 V → Option (Fin 6) :=
  Sym2.lift ⟨C.colour,C.symmetric⟩

private noncomputable def retained (C : Partial G (Fin 6)) (e : G.edgeSet) : Hue := by
  classical exact if h : ∃ a, edgeValue C e.val=some (protect a) then h.choose else 0

private theorem retainedValue (C : Partial G (Fin 6)) (e : G.edgeSet) (outside : e.val∉(residualGraph C).edgeSet) :
    edgeValue C e.val=some (protect (retained C e)) := by
  classical
  have h : ∃ a : Hue, edgeValue C e.val=some (protect a) := by
    rcases e with ⟨⟨x,y⟩,edge⟩
    by_contra h
    exact outside ⟨edge,h⟩
  simpa [retained,h] using h.choose_spec

private def capacity (m : Option Hue) : Finset (Fin 6) := match m with
  | none => outer
  | some a => insert (protect a) outer

/-- A six-colour partial edge colouring with compatible rotated blank-end
assignments yields an eight-total-colouring. The residual graph, its degree
bounds, the four inner edge lists and the final colours are all constructed. -/
theorem eightFromRotated [Fintype V] [DecidableEq V] (C : Partial G (Fin 6))
    (base : G.Coloring Hue) (reserve : V → V → Fin 6) (mark : V → Option Hue)
    (missing : ∀ {x y}, G.Adj x y → C.colour x y=none → Missing C x (reserve x y))
    (unique : ∀ {x y z}, G.Adj x y → G.Adj x z → C.colour x y=none →
      C.colour x z=none → reserve x y=reserve x z → y=z)
    (recorded : ∀ {x y a}, G.Adj x y → C.colour x y=none → reserve x y=protect a → mark x=some a)
    (safe : ∀ {x a}, mark x=some a → Missing C x (protect a))
    (indep : ∀ {x y}, G.Adj x y → ∀ a, mark x=some a → mark y≠some a) :
    Nonempty (TotalColouring G (Fin 8)) := by
  classical
  let Q := residualGraph C
  let label (x y : V) := (C.colour x y).getD (reserve x y)
  have inject (x : V) : Set.InjOn (label x) (G.neighborSet x) := by
    intro y hy z hz eq
    cases ey : C.colour x y with
    | none =>
      cases ez : C.colour x z with
      | none => exact unique hy hz ey ez (by simpa [label,ey,ez] using eq)
      | some b =>
        have same : reserve x y=b := by simpa [label,ey,ez] using eq
        exact False.elim (missing hy ey z (same.symm ▸ ez))
    | some a =>
      cases ez : C.colour x z with
      | none =>
        have same : a=reserve x z := by simpa [label,ey,ez] using eq
        exact False.elim (missing hz ez y (same ▸ ey))
      | some b =>
        have same : a=b := by simpa [label,ey,ez] using eq
        exact C.proper ey (same.symm ▸ ez)
  have cover {x y : V} (xy : Q.Adj x y) : label x y∈capacity (mark x) := by
    rcases splitHue (label x y) with one | ⟨a,h⟩
    · cases m : mark x <;> simp [capacity,one]
    cases ey : C.colour x y with
    | some b =>
      have same : b=protect a := by simpa [label,ey] using h
      exact False.elim (xy.2 ⟨a,ey.trans (congrArg some same)⟩)
    | none =>
      have atMark : mark x=some a := recorded xy.1 ey (by simpa [label,ey] using h)
      simp [capacity,atMark,h]
  have count (x : V) : Q.degree x ≤ (capacity (mark x)).card := by
    change (Q.neighborFinset x).card ≤ _
    apply Finset.card_le_card_of_injOn (label x)
    · intro y hy; exact cover ((Q.mem_neighborFinset _ _).mp hy)
    · intro y hy z hz eq
      exact inject x ((Q.mem_neighborFinset _ _).mp hy).1 ((Q.mem_neighborFinset _ _).mp hz).1 eq
  have endpoint {e : G.edgeSet} (off : e.val∉Q.edgeSet) {x : V} (hx : x∈e.val) :
      C.colour x (Sym2.Mem.other hx)=some (protect (retained C e)) := by
    have same := retainedValue C e off
    change edgeValue C s(x,Sym2.Mem.other hx)=_
    rw [Sym2.other_spec hx]; exact same
  apply eightFromMarks Q G (fun _ _ h => h.1) base mark (retained C) indep
  · intro e d he hd adj equality
    obtain ⟨different,x,xe,xd⟩ := lineGraph_adj_iff_exists.mp adj
    have eqEnd := C.proper (endpoint he xe) (equality.symm ▸ endpoint hd xd)
    apply different
    apply Subtype.ext
    calc
      e.val = s(x,Sym2.Mem.other xe) := (Sym2.other_spec xe).symm
      _ = s(x,Sym2.Mem.other xd) := by rw [eqEnd]
      _ = d.val := Sym2.other_spec xd
  · intro e off v hv hm; exact safe hm _ (endpoint off hv)
  · intro x; have bound := count x
    cases h : mark x with
    | none => rw [h] at bound; exact bound.trans (by decide)
    | some a =>
      rw [h] at bound
      exact bound.trans (by change (insert (protect a) outer).card ≤ 3
                            exact (Finset.card_insert_le _ _).trans (by decide))
  · intro x hm
    have bound := count x; rw [hm] at bound; exact bound.trans (by decide)

#print axioms PlanarTotal.Closure.Residual.eightFromRotated

end PlanarTotal.Closure.Residual
