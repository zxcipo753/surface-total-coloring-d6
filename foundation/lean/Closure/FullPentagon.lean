module

public import Closure.PhysicalOptions
public import MaximalKempe

@[expose] public section

namespace PlanarTotal.Closure.OptionDirections

open SimpleGraph PlanarTotal.MaximalKempe
variable {V W I K : Type*} {G : SimpleGraph V} {owner : W → I} {m : I → Nat}

theorem alongPentagon {A : Type*} (p : Fin 5 → A) (step : ∀ k, p k=p (k+1)) (i j : Fin 5) :
    p i=p j := by
  have one : p 0=p 1 := step 0
  have two : p 1=p 2 := step 1
  have three : p 2=p 3 := step 2
  have four : p 3=p 4 := step 3
  have all (k : Fin 5) : p 0=p k := by
    fin_cases k
    · rfl
    · exact one
    · exact one.trans two
    · exact (one.trans two).trans three
    · exact ((one.trans two).trans three).trans four
  exact (all i).symm.trans (all j)

/-- Classify a full direction on an actual pentagon. A change of kind across
neighbouring sites is ruled out locally. Contact targets agree on neighbouring
contacts. The concentration lemma is needed only in the all-link case.
Injectivity of the five destination sites follows from properness of the
one ordinary edge hue in the original graph. -/
theorem classifyFullPentagon (R : SingleRims G owner m) (C : Partial G K) (hue : K)
    (f : Fin 5 ↪ V) (dest : Fin 5 → W) (isLink : Fin 5 → Bool) (r : Fin 5)
    (sameKind : ∀ i, isLink i=isLink (i+1))
    (link : ∀ i, isLink i=true → C.colour (f i) (R.site (dest i))=some hue)
    (meet : ∀ i, isLink i=false → f i=R.site (dest i))
    (concentrated : (∀ i, isLink i=true) → ∃ t, ∀ i, owner (dest i)=t)
    (contactNext : ∀ i, isLink i=false → isLink (i+1)=false → owner (dest i)=owner (dest (i+1)))
    (apart : isLink r=true → ∀ i j, f i≠R.physical (owner (dest r)) j)
    (noGap : isLink r=true → ∀ i a b,
      R.physical (owner (dest r)) a=R.site (dest i) →
      R.physical (owner (dest r)) b=R.site (dest (i+1)) → ¬(a+1=b ∨ b+1=a))
    (edgeDisjoint : isLink r=false → ∀ i j,
      s(f i,f (i+1))≠s(R.physical (owner (dest r)) j,R.physical (owner (dest r)) (j+1))) :
    FullDirection (G:=G) f (R.physical (owner (dest r))) (f r) (R.site (dest r)) := by
  classical
  let t := owner (dest r)
  have same (i : Fin 5) := alongPentagon isLink sameKind i r
  cases kind : isLink r with
  | false =>
    have isMeet (i) : isLink i=false := (same i).trans kind
    have here (i : Fin 5) : owner (dest i)=t :=
      alongPentagon (fun k => owner (dest k)) (fun k => contactNext k (isMeet k) (isMeet _)) i r
    apply FullDirection.contacts (meet r kind) _ (edgeDisjoint kind)
    intro i
    obtain ⟨j,hj⟩ := R.all t (dest i) (here i)
    exact ⟨j,(meet i (isMeet i)).trans (congrArg R.site hj).symm⟩
  | true =>
    have genuine (i) : isLink i=true := (same i).trans kind
    obtain ⟨target,all⟩ := concentrated genuine
    have here (i) : owner (dest i)=t := (all i).trans (all r).symm
    have atIndex (i : Fin 5) : ∃ j, R.option t j=dest i := R.all t _ (here i)
    choose pos hp using atIndex
    have value (i) : R.physical t (pos i)=R.site (dest i) := congrArg R.site (hp i)
    have inj : Function.Injective pos := by
      intro i j eq
      have endEq : R.site (dest i)=R.site (dest j) :=
        (value i).symm.trans ((congrArg (R.physical t) eq).trans (value j))
      have atFirst := (C.symmetric (R.site (dest i)) (f i)).trans (link i (genuine i))
      have atSecond := (C.symmetric (R.site (dest j)) (f j)).trans (link j (genuine j))
      rw [endEq] at atFirst
      exact f.injective (C.proper atFirst atSecond)
    let p : Fin 5 ↪ Fin (2*m t+5) := ⟨pos,inj⟩
    apply FullDirection.links p (apart kind)
    · intro i
      change G.Adj (f i) (R.physical t (pos i))
      rw [value]; exact C.supported (link i (genuine i))
    · intro i
      exact noGap kind i _ _ (value i) (value (i+1))

#print axioms PlanarTotal.Closure.OptionDirections.classifyFullPentagon

end PlanarTotal.Closure.OptionDirections
