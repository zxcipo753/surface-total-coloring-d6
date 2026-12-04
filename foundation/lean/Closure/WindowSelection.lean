module

public import Closure.FamilyWindows
public import DenseWindow

@[expose] public section

namespace PlanarTotal.Closure.WindowSelection

open DenseWindow

private theorem connectedRun {A : Type*} (seen : Nat → Prop) (owner : Nat → A)
    (near : ∀ x y, seen x → seen y → x≤y → y≤x+2 → owner x=owner y) {a b : Nat}
    (le : a≤b) (left : seen a) (right : seen b)
    (noGap : ∀ k, a<k → k+1<b → seen k ∨ seen (k+1)) : owner a=owner b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases short : b≤a+2
    · exact near _ _ left right le short
    obtain ⟨c,rfl⟩ : ∃ c, b=c+2 := ⟨b-2,by omega⟩
    rcases noGap c (by omega) (by omega) with yes | yes
    · exact (ih c (by omega) (by omega) yes (fun k lo hi => noGap k lo (by omega))).trans
        (near _ _ yes right (by omega) (by omega))
    · exact (ih (c+1) (by omega) (by omega) yes (fun k lo hi => noGap k lo (by omega))).trans
        (near _ _ yes right (by omega) (by omega))

/-- The finite checker's group test only joins contacts connected inside the
window by same-hue steps of at most two sites. Thus a physical owner that
is unchanged on such short steps is constant on each checked group. -/
theorem groupOwner {A : Type*} (w : Nat) (owner : Nat → A)
    (step : ∀ a b, a<12 → b<12 → contact w a=true → contact w b=true →
      a%2=b%2 → a/2≤b/2 → b/2≤a/2+2 → owner a=owner b)
    {a b : Nat} (sa : a<12) (sb : b<12) (seenA : contact w a=true) (seenB : contact w b=true)
    (group : sameGroup w a b=true) : owner a=owner b := by
  simp only [sameGroup,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at group
  obtain ⟨parity,bridges⟩ := group
  let c := a%2
  have same {u v : Nat} (lo : u/2=min (a/2) (b/2)) (hi : v/2=max (a/2) (b/2))
      (low : u%2=c) (high : v%2=c) (hu : contact w u=true) (hv : contact w v=true) :
      owner u=owner v := by
    have cc : c<2 := Nat.mod_lt _ (by decide)
    have valU : 2*(u/2)+c=u := by omega
    have valV : 2*(v/2)+c=v := by omega
    have bound : v/2<6 := by omega
    let seen (j : Nat) := j≤v/2 ∧ contact w (2*j+c)=true
    have localStep (x y : Nat) (fx : seen x) (fy : seen y) (xy : x≤y) (dist : y≤x+2) :
        owner (2*x+c)=owner (2*y+c) := by
      obtain ⟨bx,px⟩ := fx; obtain ⟨by',py⟩ := fy
      exact step _ _ (by omega) (by omega) px py (by omega) (by omega) (by omega)
    have left : seen (u/2) := ⟨by omega,by rwa [valU]⟩
    have right : seen (v/2) := ⟨le_rfl,by rwa [valV]⟩
    have connected := connectedRun seen (fun z => owner (2*z+c)) localStep (a:=u/2) (b:=v/2)
      (by omega) left right (by
        intro k lk rk
        have mem : k-1∈List.range 4 := List.mem_range.mpr (by omega)
        have checked := bridges (k-1) mem
        have atK : k-1+1=k := by omega
        have below : min (a/2) (b/2)<k := by omega
        have above : k+1<max (a/2) (b/2) := by omega
        simp only [atK,below,above,decide_true,Bool.true_and,Bool.not_true,Bool.false_or,Bool.or_eq_true] at checked
        exact checked.elim (fun h => .inl ⟨by omega,h⟩) (fun h => .inr ⟨by omega,h⟩))
    simpa only [valU,valV] using connected
  by_cases order : a/2≤b/2
  · exact same (min_eq_left order).symm (max_eq_right order).symm rfl parity.symm seenA seenB
  · have rev : b/2≤a/2 := by omega
    exact (same (min_eq_right rev).symm (max_eq_left rev).symm parity.symm rfl seenB seenA).symm

open SingleFamily OptionDirections
variable {X O : Type*} (F : RotateBlank.Family X (Fin 6) O) {selected : O → Prop}
variable (long : ∀ i : Singles F selected, 5≤2*F.half i.val+1)

/-- One exclusion as witnessed on its issuing double. Its two distinct real
options may come from the same single circle when local groups merge. -/
structure PairOn (d : Doubles F selected) where
  first : Sites F (selected:=selected)
  second : Sites F (selected:=selected)
  firstTouch : Touch F long first d
  secondTouch : Touch F long second d
  distinct : first≠second

variable (issued : ∀ d : Doubles F selected, Fin 2 → Option (PairOn F long d))

def names {d} (p : PairOn F long d) := s(p.first,p.second)

open scoped Classical

noncomputable def pairs (d : Doubles F selected) : Finset (Sym2 (Sites F (selected:=selected))) :=
  (Finset.univ : Finset (Fin 2)).biUnion (fun k => match issued d k with
    | none => ∅
    | some p => if p.first.1≠p.second.1 then {names F long p} else ∅)

theorem pair_iff (d : Doubles F selected) (z : Sym2 (Sites F (selected:=selected))) :
    z∈pairs F long issued d ↔ ∃ k p, issued d k=some p ∧ p.first.1≠p.second.1 ∧ z=names F long p := by
  constructor
  · intro mem
    obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp mem
    cases e : issued d k with
    | none => simp [e] at hk
    | some p =>
      by_cases ne : p.first.1≠p.second.1
      · exact ⟨k,p,e,ne,by simpa [e,ne] using hk⟩
      · simp [e,ne] at hk
  · rintro ⟨k,p,eq,ne,rfl⟩
    apply Finset.mem_biUnion.mpr
    exact ⟨k,Finset.mem_univ _,by simp [eq,ne]⟩

/-- Real unordered pairs issued in the two certificate slots supply every
exclusion used by the density theorem. Repeated pairs and within-part pairs
can only decrease their number. -/
noncomputable def exclusions : Exclusions (Sigma.fst : Sites F (selected:=selected) → _) (Doubles F selected) :=
  SingleFamily.exclusions F long (pairs F long issued) (by
    intro d
    unfold pairs
    apply (Finset.card_biUnion_le).trans
    calc
      _ ≤ ∑ _k : Fin 2, 1 := Finset.sum_le_sum (fun k _ => by
        cases e : issued d k with
        | none => simp
        | some p => by_cases same : p.first.1=p.second.1 <;> simp [same])
      _ = 2 := by simp) (by
    intro d u v member
    obtain ⟨_,p,_,ne,eq⟩ := (pair_iff F long issued d _).mp member
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ne
    · exact ne.symm) (by
    intro d u v member
    obtain ⟨_,p,_,_,eq⟩ := (pair_iff F long issued d _).mp member
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact p.firstTouch
    · exact p.secondTouch)

/-- Avoiding the transferred exclusions forbids simultaneous occupancy of
both options in every raw certificate slot, including merged local groups. -/
theorem avoidsIssued (rep : Singles F selected → Sites F (selected:=selected))
    (atPart : ∀ i, (rep i).1=i) (clear : ∀ i j, i≠j → ¬∃ d, s(rep i,rep j)∈pairs F long issued d)
    {d k p} (row : issued d k=some p) :
    ¬((∃ i, rep i=p.first) ∧ (∃ j, rep j=p.second)) := by
  rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  by_cases eq : i=j
  · exact p.distinct (hi.symm.trans ((congrArg rep eq).trans hj))
  · apply clear i j eq
    refine ⟨d,(pair_iff F long issued d _).mpr ⟨k,p,row,?_,?_⟩⟩
    · rwa [←hi,←hj,atPart,atPart]
    · rw [hi,hj]; rfl

#print axioms PlanarTotal.Closure.WindowSelection.groupOwner
#print axioms PlanarTotal.Closure.WindowSelection.exclusions
#print axioms PlanarTotal.Closure.WindowSelection.avoidsIssued

end PlanarTotal.Closure.WindowSelection
