module

public import KempeTransport

@[expose] public section

namespace PlanarTotal.BalancedEscape

open PlanarTotal.MaximalKempe PlanarTotal.TriangleRefill PlanarTotal.ExteriorKempe
open PlanarTotal.KempeTransport PlanarTotal.RankedFrames PlanarTotal.GenuineLinks
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private theorem weighted (C : Partial G (Fin 6)) (w : Fin 6 → ℕ) :
    (weight C w : ℤ)=∑ c : Fin 6, (w c : ℤ)*classMass C c := by
  classical
  simp_rw [classMass_eq_weight]
  norm_cast
  simp only [weight,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  cases he : C.colour e.1 e.2 <;> simp [mul_ite]

private theorem weightChange (C D : Partial G (Fin 6)) (w : Fin 6 → ℕ) :
    (weight D w : ℤ) - weight C w =
    ∑ c : Fin 6, (w c : ℤ)*(classMass D c-classMass C c) := by
  rw [weighted D w,weighted C w,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c _; ring

omit [Fintype V] in
private theorem endContribution (C : Partial G (Fin 6)) {x : V} {p h : Fin 6}
    (ph : p≠h) (free : Missing C x p) (usedH : ¬Missing C x h) (c : Fin 6) :
    incidence C x (Equiv.swap p h c)-incidence C x c =
    (if c=p then 1 else 0) - (if c=h then 1 else 0) := by
  by_cases cp : c=p
  · subst c; simp [incidence,free,usedH,ph]
  by_cases ch : c=h
  · subst c; simp [incidence,free,usedH,ph.symm]
  · simp [Equiv.swap_apply_of_ne_of_ne cp ch,cp,ch]

/-- Any two-hue component with a missing earlier hue at the specified end
is balanced in a ranked maximum when the later hue is present. The result
preserves every weighted class count, with the entire component switched. -/
theorem atMissingEnd (S : Scheme G) (valid : Valid S)
    (rank : ∀ T, Valid T → ¬Better (ranks G) T S) {p h : Fin 6} (early : p<h)
    {x : V} (free : Missing S.colouring x p) (hasH : ∃ z, S.colouring.colour x z=some h) :
    let side := (bicolour S.colouring p h).Reachable x
    ∃ closed : Closed S p h side, ∀ w : Fin 6 → ℕ,
      weight (transport S p h side closed).colouring w=weight S.colouring w := by
  classical
  let C := S.colouring
  let B := bicolour C p h
  let side := B.Reachable x
  have closed : Closed S p h side := fun e => ⟨fun r => r.trans e.reachable,fun r => r.trans e.symm.reachable⟩
  let T := transport S p h side closed
  have ph := ne_of_lt early
  have notFreeH : ¬Missing C x h := fun miss => hasH.elim (fun z e => miss z e)
  have dx : B.degree x=1 := by
    have pos : 0<B.degree x := (B.degree_pos_iff_exists_adj x).mpr (hasH.imp fun _ e => Or.inr e)
    have bd := (bidegrees C p h x).2 (Or.inl free)
    change (bicolour C p h).degree x=1
    change 0<(bicolour C p h).degree x at pos
    omega
  obtain ⟨v,hv,y,hy,dy,reach,_,_⟩ := oddEscape B (fun z => (bidegrees C p h z).1) {x}
    (by exact ⟨0,by simp⟩) (by intro u hu; exact (Finset.mem_singleton.mp hu).symm ▸ dx)
  have veq : v=x := Finset.mem_singleton.mp hv
  subst v
  have xy : x≠y := fun e => hy (Finset.mem_singleton.mpr e.symm)
  obtain ⟨D,_,col,_,effect⟩ := switchCounts C p h xy reach (le_of_eq dx) (le_of_eq dy)
  have equal : T.colouring=D := by
    obtain ⟨d,sy,su,pr⟩ := D
    have eq : T.colouring.colour=d := funext fun i => funext fun j => (col i j).symm
    cases tc : T.colouring; cases (tc ▸ eq); rfl
  have hasOne (u v : V) (first : B.Adj y u) (second : B.Adj y v) : u=v := by
    have small : (B.neighborFinset y).card≤1 := le_of_eq dy
    exact Finset.card_le_one_iff.mp small ((B.mem_neighborFinset ..).mpr first) ((B.mem_neighborFinset ..).mpr second)
  obtain ⟨z,yz⟩ := (B.degree_pos_iff_exists_adj y).mp (show 0<B.degree y by omega)
  have source := endContribution C ph free notFreeH
  refine ⟨closed,?_⟩
  rcases yz with py|hy'
  · have freeH : Missing C y h := by
      intro u hit
      have eq := hasOne z u (Or.inl py) (Or.inr hit)
      exact ph (Option.some.inj (py.symm.trans (eq ▸ hit)))
    have usedP : ¬Missing C y p := fun m => m _ py
    have dest := endContribution C ph.symm freeH usedP
    have zero (c : Fin 6) : classMass D c-classMass C c=0 := by
      have add := effect c
      have back := dest c
      rw [Equiv.swap_comm h p] at back
      rw [source,back] at add
      omega
    intro w
    have same := weightChange C D w
    simp only [zero,mul_zero,Finset.sum_const_zero,sub_eq_zero] at same
    change weight T.colouring w=weight C w
    rw [equal]
    exact_mod_cast same
  · have freeP : Missing C y p := by
      intro u hit
      have eq := hasOne z u (Or.inr hy') (Or.inl hit)
      exact ph (Option.some.inj ((eq ▸ hit).symm.trans hy'))
    have usedH : ¬Missing C y h := fun m => m _ hy'
    have dest := endContribution C ph freeP usedH
    have delta (c : Fin 6) : classMass D c-classMass C c =
        (if c=p then 2 else 0) - (if c=h then 2 else 0) := by
      rw [effect,source,dest]
      split_ifs <;> omega
    have gain : Better (ranks G) T S := by
      apply gainsEarlier S T early
      intro w
      have same := weightChange C D w
      simp only [delta,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at same
      change weight T.colouring w+2*w h=weight C w+2*w p
      rw [equal]
      omega
    exact False.elim (rank T (validTransport S valid p h side closed) gain)

/-- The same weight assertion includes an isolated source, where the local
permutation only changes reservations. -/
theorem balance (S : Scheme G) (valid : Valid S)
    (rank : ∀ T, Valid T → ¬Better (ranks G) T S) {p h : Fin 6} (early : p<h)
    {x : V} (free : Missing S.colouring x p) :
    let side := (bicolour S.colouring p h).Reachable x
    ∃ closed : Closed S p h side, ∀ w : Fin 6 → ℕ,
      weight (transport S p h side closed).colouring w=weight S.colouring w := by
  classical
  by_cases existsH : ∃ z, S.colouring.colour x z=some h
  · exact atMissingEnd S valid rank early free existsH
  let B := bicolour S.colouring p h
  let side := B.Reachable x
  have closed : Closed S p h side := fun e => ⟨fun r => r.trans e.reachable,fun r => r.trans e.symm.reachable⟩
  have only {y} (r : side y) : x=y := by
    by_contra diff
    obtain ⟨z,edge⟩ := (B.degree_pos_iff_exists_adj x).mp (r.degree_pos_left diff)
    exact edge.elim (free z) (fun col => existsH ⟨z,col⟩)
  have unchanged (i j : V) : (transport S p h side closed).colouring.colour i j=S.colouring.colour i j := by
    by_cases inSide : side i
    · have iden := only inSide
      subst i
      cases col : S.colouring.colour x j with
      | none => simp [transport,switch,col]
      | some c =>
        have np : c≠p := fun e => free j (e ▸ col)
        have nh : c≠h := fun e => existsH ⟨j,e ▸ col⟩
        simp [transport,switch,switchAt,inSide,col,Equiv.swap_apply_of_ne_of_ne np nh]
    · simp [transport,switch,switchAt,inSide]
  refine ⟨closed,fun w => ?_⟩
  change weight (transport S p h side closed).colouring w=weight S.colouring w
  simp only [weight,unchanged]

#print axioms PlanarTotal.BalancedEscape.balance

#print axioms PlanarTotal.BalancedEscape.atMissingEnd

end PlanarTotal.BalancedEscape
