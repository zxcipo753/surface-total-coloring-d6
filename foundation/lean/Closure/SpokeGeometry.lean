module

public import Closure.FiveLinks

@[expose] public section

namespace PlanarTotal.Closure.FiveLinks

open Finset SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {n : Nat} [NeZero n]

private theorem valNext (n : Nat) [NeZero n] (two : 2≤n) (i : Fin n) :
    (i+1).val = (i.val+1)%n := by
  rw [Fin.val_add, Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<n)]

private theorem boolStep (two : 2≤n) (i j : Fin n) :
    adjacentOn n i.val j.val=true ↔ (i+1=j ∨ j+1=i) := by
  simp [adjacentOn,Fin.ext_iff,valNext n two]

private def place (f : Fin 5 ↪ V) (g : Fin n ↪ V) (a : Nat) : V :=
  if lo : a<5 then f ⟨a,lo⟩ else g (Fin.ofNat n (a-5))

@[simp] private theorem atFirst (f : Fin 5 ↪ V) (g : Fin n ↪ V) (i : Fin 5) :
    place f g i.val=f i := by simp [place]

@[simp] private theorem atSecond (f : Fin 5 ↪ V) (g : Fin n ↪ V) (j : Fin n) :
    place f g (5+j.val)=g j := by
  have h : ¬5+j.val<5 := by omega
  simp [place,h]

omit [NeZero n] in
private theorem splitIndex (a : Nat) (ha : a<5+n) :
    (∃ i : Fin 5, a=i.val) ∨ ∃ j : Fin n, a=5+j.val := by
  by_cases low : a<5
  · exact Or.inl ⟨⟨a,low⟩,rfl⟩
  · exact Or.inr ⟨⟨a-5,by omega⟩,by simp; omega⟩

private theorem realise (two : 2≤n) (f : Fin 5 ↪ V) (g : Fin n ↪ V) (p : Fin 5 → Fin n)
    (apart : ∀ i j, f i≠g j) (one : ∀ i, G.Adj (f i) (f (i+1)))
    (twoRim : ∀ j, G.Adj (g j) (g (j+1))) (link : ∀ i, G.Adj (f i) (g (p i))) :
    Nonempty (Realization G n (List.ofFn (fun i => (p i).val))) := by
  refine ⟨⟨place f g,?_,?_⟩⟩
  · intro a ha b hb eq
    rcases splitIndex a ha with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;>
      rcases splitIndex b hb with ⟨j,rfl⟩ | ⟨j,rfl⟩ <;> simp only [atFirst,atSecond] at eq
    · exact congrArg Fin.val (f.injective eq)
    · exact False.elim (apart i j eq)
    · exact False.elim (apart j i eq.symm)
    · rw [g.injective eq]
  · intro a b ha hb ed
    rcases splitIndex a ha with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;>
      rcases splitIndex b hb with ⟨j,rfl⟩ | ⟨j,rfl⟩ <;> simp only [atFirst,atSecond]
    · have adj : adjacentOn 5 i.val j.val=true := by simpa [step] using ed
      rcases (boolStep (by decide) i j).mp adj with eq | eq
      · rw [←eq]; exact one _
      · rw [←eq]; exact (one _).symm
    · have matchEnd : (p i).val=j.val := by fin_cases i <;> simpa [step,show ¬5+j.val<5 by omega] using ed
      rw [←Fin.ext matchEnd]; exact link i
    · have matchEnd : (p j).val=i.val := by fin_cases j <;> simpa [step,show ¬5+i.val<5 by omega] using ed
      rw [←Fin.ext matchEnd]; exact (link j).symm
    · have adj : adjacentOn n i.val j.val=true := by
        simpa [step,show ¬5+i.val<5 by omega,show ¬5+j.val<5 by omega] using ed
      rcases (boolStep two i j).mp adj with eq | eq
      · rw [←eq]; exact twoRim _
      · rw [←eq]; exact (twoRim _).symm

/-- For arbitrary physical numbering, five distinct spokes to a short odd cycle
in a graph with no K₃,₃ subdivision have two consecutive ends on both rims. -/
theorem actualFiveSpokes (short : n=5 ∨ n=7 ∨ n=9) (f : Fin 5 ↪ V) (g : Fin n ↪ V)
    (p : Fin 5 ↪ Fin n) (apart : ∀ i j, f i≠g j) (one : ∀ i, G.Adj (f i) (f (i+1)))
    (twoRim : ∀ j, G.Adj (g j) (g (j+1))) (link : ∀ i, G.Adj (f i) (g (p i)))
    (no33 : ¬Nonempty (K33Subdivision G)) :
    ∃ i : Fin 5, p i+1=p (i+1) ∨ p (i+1)+1=p i := by
  have two : 2≤n := by omega
  let r := p 0
  let q (i : Fin 5) := p i-r
  let g' : Fin n ↪ V := ⟨fun j => g (j+r),fun _ _ h => add_right_cancel (g.injective h)⟩
  let word := List.ofFn (fun i => (q i).val)
  have separated : ∀ i j, f i≠g' j := fun i j => apart i (j+r)
  have steps (j : Fin n) : G.Adj (g' j) (g' (j+1)) := by
    change G.Adj (g (j+r)) (g (j+1+r))
    rw [show j+1+r=j+r+1 by abel]; exact twoRim _
  have ends (i : Fin 5) : G.Adj (f i) (g' (q i)) := by
    change G.Adj (f i) (g (p i-r+r)); simpa using link i
  obtain ⟨R⟩ := realise two f g' q separated one steps ends
  have wordEq : word=[0,(q 1).val,(q 2).val,(q 3).val,(q 4).val] := by
    change [(q 0).val,(q 1).val,(q 2).val,(q 3).val,(q 4).val]=_; simp [q,r]
  have nodup : word.Nodup := by
    apply List.nodup_ofFn.mpr
    intro i j eq
    have sub : p i-r=p j-r := Fin.ext eq
    exact p.injective (by simpa using congrArg (fun z : Fin n => z+r) sub)
  obtain ⟨i,hi,adj⟩ := fiveSpokes_forceGap short (q 1) (q 2) (q 3) (q 4) (wordEq ▸ nodup)
    (wordEq ▸ (show Realization G n word from R)) no33
  rw [←wordEq] at adj
  let j : Fin 5 := ⟨i,hi⟩
  have look (k : Fin 5) : (word[k.val]?.getD n)=(q k).val := by fin_cases k <;> rfl
  have suc : (j+1).val=(i+1)%5 := valNext 5 (by decide) j
  rw [show i=j.val from rfl,←suc,look,look] at adj
  have shift (x y : Fin 5) (h : q x+1=q y) : p x+1=p y := by
    have e := congrArg (fun u => u+r) h
    calc
      p x+1 = (q x+1)+r := by dsimp [q]; abel
      _ = q y+r := e
      _ = p y := by simp [q]
  exact ⟨j,((boolStep two _ _).mp adj).imp (shift _ _) (shift _ _)⟩

/-- A full five-link direction from a pentagon with no common gap can only
land on an odd rim of length at least eleven. -/
theorem fullLinkTargetLength (atLeast : 5≤n) (odd : Odd n) (f : Fin 5 ↪ V) (g : Fin n ↪ V)
    (p : Fin 5 ↪ Fin n) (apart : ∀ i j, f i≠g j) (one : ∀ i, G.Adj (f i) (f (i+1)))
    (twoRim : ∀ j, G.Adj (g j) (g (j+1))) (link : ∀ i, G.Adj (f i) (g (p i)))
    (no33 : ¬Nonempty (K33Subdivision G))
    (noGap : ∀ i, ¬(p i+1=p (i+1) ∨ p (i+1)+1=p i)) : 11≤n := by
  by_contra small
  obtain ⟨k,hk⟩ := odd
  have short : n=5 ∨ n=7 ∨ n=9 := by omega
  obtain ⟨i,adj⟩ := actualFiveSpokes short f g p apart one twoRim link no33
  exact noGap i adj

#print axioms PlanarTotal.Closure.FiveLinks.actualFiveSpokes
#print axioms PlanarTotal.Closure.FiveLinks.fullLinkTargetLength

end PlanarTotal.Closure.FiveLinks
