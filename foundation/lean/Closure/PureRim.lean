module

public import Closure.LineRim

@[expose] public section

namespace PlanarTotal.Closure.Residual

open Finset SimpleGraph Lists
variable {V : Type*} [Fintype V] [DecidableEq V] {Q : SimpleGraph V} [DecidableRel Q.Adj]
variable {n : Nat}

omit [Fintype V] [DecidableEq V] [DecidableRel Q.Adj] in
/-- Equal two-element edge lists force both original endpoints to be unmarked
and their base colours outside the list. -/
private theorem missingBase (base : V → Hue) (mark : V → Option Hue) {x y : V} (xy : Q.Adj x y)
    {T : Finset Hue} (eq : innerList Q base mark ⟨s(x,y),xy⟩=T) (two : T.card=2) : base x∉T := by
  rw [←eq, endsList] at two ⊢
  let A := forbidden base mark x
  let B := forbidden base mark y
  have size := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (A ∪ B))
  have full : (univ : Finset Hue).card=4 := by decide
  have b : B.card≤1 := by by_cases h : mark y=none <;> simp [B,forbidden,h]
  have cap := Finset.card_union_le A B
  change (univ \ (A ∪ B)).card=2 at two
  have ax : A.card≠0 := by omega
  by_cases h : mark x=none
  · simp [forbidden,h]
  · simp [A,forbidden,h] at ax

/-- Pure cycles retain the actual relationship between forbidden inner
colours and the proper original vertex colouring. No parity oracle is needed. -/
theorem pureRimLists (F : CycleCopy Q n) (base : Q.Coloring Hue) (mark : V → Option Hue) :
    ∃ f, Painted Q.lineGraph (innerList Q base mark) (lineRim F).sites f := by
  classical
  let R := lineRim F
  apply fromActualUniform Q.lineGraph R.sites ⟨R.site 0,R.member 0⟩ R.linked
    (fun x hx => by obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx; exact R.linkedErase i)
    (innerList Q base mark)
  · intro T same bound
    by_cases three : 3≤T.card
    · obtain ⟨f,valid,_⟩ := R.threeColours T three; exact ⟨f,valid⟩
    have b := bound (R.site 0) (R.member 0)
    rw [R.internalDegree] at b
    have two : T.card=2 := by omega
    obtain ⟨embed⟩ : Nonempty ((↑Tᶜ : Type _) ↪ (↑T : Type _)) :=
      Function.Embedding.nonempty_of_card_le (by simp [two])
    have outside (i : Fin (n+3)) : base (F i)∈Tᶜ := by
      apply Finset.mem_compl.mpr
      exact missingBase base mark (F.toHom.map_adj ((cycleSteps i (i+1)).mpr (Or.inr rfl)))
        (same _ (R.member i)) two
    let value (i : Fin (n+3)) := (embed ⟨base (F i),outside i⟩).val
    let f := Function.extend R.site value (fun _ => 0)
    have atSite (i) : f (R.site i) = value i := R.site.injective.extend_apply _ _ _
    refine ⟨f,?_,?_⟩
    · intro e he; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      rw [atSite]; exact (embed _).property
    · intro e he d hd edge
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hd
      rw [atSite,atSite]
      intro eq
      exact base.valid (F.toHom.map_adj ((R.adjacent i j).mp edge))
        (congrArg Subtype.val (embed.injective (Subtype.ext eq)))
  · intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    rw [R.internalDegree]
    let x := F i
    let y := F (i+1)
    change 2 ≤ (innerList Q base mark ⟨s(x,y), _⟩).card
    rw [endsList]
    have atMost (v : V) : (forbidden base mark v).card≤1 := by
      by_cases h : mark v=none <;> simp [forbidden,h]
    have one := atMost x; have other := atMost y
    have uni := Finset.card_union_le (forbidden base mark x) (forbidden base mark y)
    have rest := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (forbidden base mark x ∪ forbidden base mark y))
    have four : (univ : Finset Hue).card=4 := by decide
    omega

#print axioms PlanarTotal.Closure.Residual.pureRimLists

end PlanarTotal.Closure.Residual
