module

public import Closure.FirstTarget
public import Mathlib.Tactic

@[expose] public section

namespace PlanarTotal.OddRimGap

open SimpleGraph PlanarTotal.Closure Fin.NatCast
variable {V : Type*} {G : SimpleGraph V}

private def left (i : Fin 3) : ℕ := if i=0 then 0 else if i=1 then 4 else 1
private def right (k : ℕ) (j : Fin 3) : ℕ := if j=0 then 2 else if j=1 then 2*k else 3
private def interior (k : ℕ) (i j : Fin 3) (a : ℕ) := 5≤a ∧ a<2*k ∧
  ((i=0 ∧ j=2 ∧ a%2=1) ∨ (i=1 ∧ j=1 ∧ a%2=0))
private def allowed (k : ℕ) (i j : Fin 3) (a : ℕ) :=
  a=left i ∨ a=right k j ∨ interior k i j a

private theorem lBounds {k : ℕ} (hk : 3≤k) (i : Fin 3) : left i≤4 ∧ left i<2*k+1 := by
  fin_cases i <;> simp [left] <;> omega
private theorem rBounds {k : ℕ} (hk : 3≤k) (i : Fin 3) :
    (right k i≤4 ∨ right k i=2*k) ∧ right k i<2*k+1 := by
  fin_cases i <;> simp [right] <;> omega

private theorem branchInj {k : ℕ} (hk : 3≤k) : Function.Injective (Sum.elim left (right k)) := by
  intro v w eq
  cases v with
  | inl i => cases w with
             | inl j => fin_cases i <;> fin_cases j <;> simp_all [left]
             | inr j => fin_cases i <;> fin_cases j <;> simp_all [left,right] <;> omega
  | inr i => cases w with
             | inl j => fin_cases i <;> fin_cases j <;> simp_all [left,right]
                        omega
             | inr j => fin_cases i <;> fin_cases j <;> simp_all [right] <;> omega

private theorem allowedMeet {k : ℕ} (hk : 3≤k) {i j s t : Fin 3} {n : ℕ}
    (diff : (i,j)≠(s,t)) (first : allowed k i j n) (second : allowed k s t n) :
    (i=s ∧ n=left i) ∨ (j=t ∧ n=right k j) := by
  have sep {u v : Fin 3 ⊕ Fin 3} (eq : Sum.elim left (right k) u=Sum.elim left (right k) v) := branchInj hk eq
  rcases first with a|b|⟨lo,hi,c⟩ <;> rcases second with d|e|⟨lo',hi',f⟩
  · exact .inl ⟨Sum.inl.inj (sep (u:=.inl i) (v:=.inl s) (a.symm.trans d)),a⟩
  · exact False.elim (Sum.inl_ne_inr (sep (u:=.inl i) (v:=.inr t) (a.symm.trans e)))
  · have := (lBounds hk i).1; omega
  · exact False.elim (Sum.inl_ne_inr (sep (u:=.inl s) (v:=.inr j) (d.symm.trans b)))
  · exact .inr ⟨Sum.inr.inj (sep (u:=.inr j) (v:=.inr t) (b.symm.trans e)),b⟩
  · have := (rBounds hk j).1; omega
  · have := (lBounds hk s).1; omega
  · have := (rBounds hk t).1; omega
  · rcases c with ⟨rfl,rfl,c⟩|⟨rfl,rfl,c⟩ <;> rcases f with ⟨rfl,rfl,f⟩|⟨rfl,rfl,f⟩ <;> first | exact False.elim (diff rfl) | omega

private theorem chain (v : ℕ → V) (step : ∀ a, G.Adj (v a) (v (a+2))) (a m : ℕ) :
    ∃ w : G.Walk (v a) (v (a+2*m)), ∀ z∈w.support, ∃ d≤m, z=v (a+2*d) := by
  induction m with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact ⟨.nil,fun z hz => ⟨0,le_rfl,by simpa using hz⟩⟩
  | succ m ih =>
    obtain ⟨w,within⟩ := ih
    have add : a+2*(m+1)=a+2*m+2 := by omega
    rw [add]
    refine ⟨w.concat (step _),?_⟩
    intro z hz
    rw [SimpleGraph.Walk.support_concat] at hz
    rcases List.mem_append.mp hz with old|last
    · obtain ⟨d,small,rfl⟩ := within z old
      exact ⟨d,by omega,rfl⟩
    · exact ⟨m+1,le_rfl,by simpa [add] using last⟩

private def Rte (v : ℕ→V) (G : SimpleGraph V) (k : ℕ) (i j : Fin 3) :=
  ∃ w : G.Walk (v (left i)) (v (right k j)), ∀ z∈w.support, ∃ t<2*k+1, z=v t ∧ allowed k i j t

private theorem single (v : ℕ→V) {k : ℕ} (hk : 3≤k) (i j : Fin 3)
    (edge : G.Adj (v (left i)) (v (right k j))) : Rte v G k i j := by
  refine ⟨edge.toWalk,?_⟩
  intro z hz
  rcases (show z=v (left i) ∨ z=v (right k j) by simpa using hz) with rfl|rfl
  · exact ⟨left i,(lBounds hk i).2,rfl,.inl rfl⟩
  · exact ⟨right k j,(rBounds hk j).2,rfl,.inr (.inl rfl)⟩

/-- A square of an odd rim of length at least seven has an explicit utility
subdivision. The two long paths run on disjoint even and odd site indices.
The other seven edges join the six named branch vertices directly. -/
theorem subdivision {k : ℕ} (hk : 3≤k) (site : Fin (2*k+1) ↪ V)
    (rim : ∀ i, G.Adj (site i) (site (i+1))) (chords : ∀ i, G.Adj (site i) (site (i+2))) :
    Nonempty (K33Subdivision G) := by
  classical
  let v (n : ℕ) := site (n : Fin (2*k+1))
  have next (a : ℕ) : G.Adj (v a) (v (a+1)) := by simpa [v] using rim (a : Fin (2*k+1))
  have two (a : ℕ) : G.Adj (v a) (v (a+2)) := by simpa [v] using chords (a : Fin (2*k+1))
  have wrap (a : ℕ) : v (2*k+1+a)=v a := by simp [v]
  have vinj {a b : ℕ} (smallA : a<2*k+1) (smallB : b<2*k+1) (eq : v a=v b) : a=b := by
    have vals := congrArg Fin.val (site.injective eq)
    simpa only [Fin.val_natCast,Nat.mod_eq_of_lt smallA,Nat.mod_eq_of_lt smallB] using vals
  have bounded (u : Fin 3 ⊕ Fin 3) : Sum.elim left (right k) u < 2*k+1 := by
    cases u with
    | inl i => exact (lBounds hk i).2
    | inr j => exact (rBounds hk j).2
  let br : (Fin 3 ⊕ Fin 3) ↪ V := ⟨fun x => v (Sum.elim left (right k) x),
    fun {s t} h => branchInj hk (vinj (bounded s) (bounded t) h)⟩
  have oddPath : Rte v G k 0 2 := by
    obtain ⟨w,within⟩ := chain v two 3 (k-1)
    have last : 3+2*(k-1)=2*k+1+0 := by omega
    have iden : v (3+2*(k-1))=v (left 0) := (congrArg v last).trans (wrap 0)
    have type : v 3=v (right k 2) := by rfl
    refine ⟨(w.reverse.copy iden type),?_⟩
    intro z hz
    have mem : z∈w.support := by simpa using hz
    obtain ⟨d,small,eq⟩ := within z mem
    by_cases endAt : d=k-1
    · subst d; exact ⟨0,by omega,eq.trans iden,.inl rfl⟩
    by_cases beginAt : d=0
    · subst d; exact ⟨3,by omega,by simpa using eq,.inr (.inl rfl)⟩
    exact ⟨3+2*d,by omega,eq,.inr (.inr ⟨by omega,by omega,.inl ⟨rfl,rfl,by omega⟩⟩)⟩
  have evenPath : Rte v G k 1 1 := by
    obtain ⟨w,within⟩ := chain v two 4 (k-2)
    have last : 4+2*(k-2)=2*k := by omega
    have iden : v (4+2*(k-2))=v (right k 1) := congrArg v last
    refine ⟨w.copy (show v 4=v (left 1) from rfl) iden,?_⟩
    intro z hz
    have mem : z∈w.support := by simpa using hz
    obtain ⟨d,small,eq⟩ := within z mem
    by_cases endAt : d=k-2
    · subst d; exact ⟨2*k,by omega,eq.trans iden,.inr (.inl rfl)⟩
    by_cases beginAt : d=0
    · subst d; exact ⟨4,by omega,by simpa using eq,.inl rfl⟩
    exact ⟨4+2*d,by omega,eq,.inr (.inr ⟨by omega,by omega,.inr ⟨rfl,rfl,by omega⟩⟩)⟩
  have route (i j : Fin 3) : Rte v G k i j := by
    fin_cases i <;> fin_cases j
    · exact single v hk 0 0 (two 0)
    · apply single v hk 0 1
      change G.Adj (v 0) (v (2*k)); rw [←wrap 0]; exact (next (2*k)).symm
    · exact oddPath
    · exact single v hk 1 0 (two 2).symm
    · exact evenPath
    · exact single v hk 1 2 (next 3).symm
    · exact single v hk 2 0 (next 1)
    · apply single v hk 2 1
      change G.Adj (v 1) (v (2*k)); rw [←wrap 1]; exact (two (2*k)).symm
    · exact single v hk 2 2 (two 1)
  choose walk within using route
  refine ⟨{branch:=br,path:=fun i j => (walk i j).toPath,intersection:=?_}⟩
  intro i j s t diff z zi zs
  obtain ⟨a,ha,az,okA⟩ := within i j z ((walk i j).support_toPath_subset_support zi)
  obtain ⟨b,hb,bz,okB⟩ := within s t z ((walk s t).support_toPath_subset_support zs)
  have eq := vinj ha hb (az.symm.trans bz)
  subst b
  rcases allowedMeet hk diff okA okB with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨rfl,az⟩
  · exact .inr ⟨rfl,az⟩

/-- Every long odd rim of a graph with these two planar obstructions excluded
has three consecutive sites whose first and last are nonadjacent. -/
theorem safeSite {k : ℕ} (long : 2≤k) (site : Fin (2*k+1) ↪ V)
    (rim : ∀ i, G.Adj (site i) (site (i+1))) (noFive : G.CliqueFree 5) (noUtility : ¬Nonempty (K33Subdivision G)) :
    ∃ i, ¬G.Adj (site i) (site (i+2)) := by
  classical
  by_contra! all
  by_cases five : k=2
  · subst k
    apply noFive (Finset.univ.map site)
    refine ⟨?_,by simp⟩
    intro x hx y hy ne
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hy
    have diff : i≠j := fun eq => ne (congrArg site eq)
    have possibilities := (show ∀ i j : Fin 5, i≠j → i+1=j ∨ j+1=i ∨ i+2=j ∨ j+2=i by decide) i j diff
    rcases possibilities with e|e|e|e
    · exact e ▸ rim i
    · exact e ▸ (rim j).symm
    · exact e ▸ all i
    · exact e ▸ (all j).symm
  · exact noUtility (subdivision (by omega) site rim all)

#print axioms PlanarTotal.OddRimGap.subdivision
#print axioms PlanarTotal.OddRimGap.safeSite

end PlanarTotal.OddRimGap
