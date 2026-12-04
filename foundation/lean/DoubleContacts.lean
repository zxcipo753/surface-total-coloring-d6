module

public import MinimalFamily
public import Closure.RimContacts

@[expose] public section

namespace PlanarTotal.DoubleContacts

open PlanarTotal.MaximalKempe PlanarTotal.RimRotation PlanarTotal.RotateBlank
open PlanarTotal.GenuineLinks PlanarTotal.LinkConcentration PlanarTotal.RankedFrames
open PlanarTotal.ContactSpacing PlanarTotal.Closure.RimContacts
open Fin.NatCast
variable {V I : Type*} {G : SimpleGraph V}

def Touches (F : Family V (Fin 6) I) (i j : I) (s : Fin (2*F.half i+1)) := ∃ m, F.site j m=F.site i s

def Protected (F : Family V (Fin 6) I) (j : I) := ∃ h : Fin 6, h.val<4 ∧ Carries F j h

theorem complement {F : Family V (Fin 6) I} {i j : I} (ij : i≠j)
    (di : Double F i) (dj : Double F j) {x : Fin (2*F.half i+1)} (meet : Touches F i j x)
    {h : Fin 6} (small : h.val<4) (away : ¬Carries F i h) : Carries F j h := by
  obtain ⟨u,first⟩ := meet
  have disjoint (c : Fin 6) (ci : Carries F i c) (cj : Carries F j c) : False := F.colourDisjoint ij first.symm ci cj
  have ac : F.first i≠F.first j := fun e => disjoint _ (.inl rfl) (.inl e)
  have ad : F.first i≠F.second j := fun e => disjoint _ (.inl rfl) (.inr e)
  have bc : F.second i≠F.first j := fun e => disjoint _ (.inr rfl) (.inl e)
  have bd : F.second i≠F.second j := fun e => disjoint _ (.inr rfl) (.inr e)
  have ab := F.distinct i
  have cd := F.distinct j
  obtain ⟨a,b⟩ := di; obtain ⟨c,d⟩ := dj
  unfold Carries at *
  simp only [Fin.ext_iff] at *
  omega

private theorem nearbyOwner [Fintype V] [DecidableEq V] [Fintype I]
    (C : Partial G (Fin 6)) (mc : Maximum C) (F : Family V (Fin 6) I)
    (fr : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
    {i j : I} (ij : i≠j) (di : Double F i) (dj : Double F j) {s t : Fin (2*F.half i+1)}
    (contact : Touches F i j s) {l : I} (il : i≠l) (active : Protected F l) (seen : Touches F i l t)
    (close : t=s ∨ t=s+1 ∨ t=s+1+1 ∨ s=t+1) : j=l := by
  obtain ⟨h,small,hl⟩ := active
  obtain ⟨u,eu⟩ := contact; obtain ⟨v,ev⟩ := seen
  have away : ¬Carries F i h := fun hi => F.colourDisjoint il ev.symm hi hl
  have hj := complement ij di dj ⟨u,eu⟩ small away
  rcases close with rfl|one|two|prev
  · by_contra jl
    exact F.colourDisjoint jl (eu.trans ev.symm) hj hl
  · exact nearbyCircle C mc F fr ij il hj hl s t u v eu ev (.inr (.inr one))
  · by_contra jl
    apply separatedContacts C mc F fr ij il jl hj hl u v (s+1)
    · change F.site j u=F.site i (s+1+finish _)
      rw [add_assoc,add_comm 1 (finish _),endStep]; simpa [start] using eu
    · right; change F.site l v=F.site i (s+1+1+0); simpa only [add_zero,two] using ev
  · exact (nearbyCircle C mc F fr il ij hl hj t s v u ev eu (.inr (.inr prev))).symm

private theorem linkFree [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype I]
    (bound : ∀ x, G.degree x≤6) (S : Scheme G) (mc : Maximum S.colouring) (rank : ∀ T, Valid T → ¬Better (ranks G) T S)
    (F : Family V (Fin 6) I) (fr : ∀ i, Frame S.colouring (F.site i) (F.first i) (F.second i))
    {i j : I} (ij : i≠j) (di : Double F i) (dj : Double F j)
    {s t : Fin (2*F.half i+1)} (touch : Touches F i j s) (close : s=t ∨ OnRim (F.site i) (F.site i s) (F.site i t)) :
    ∀ h l, ¬LinksTo S.colouring F i h t l := by
  intro h l ⟨il,v,edge,a,ai,al⟩
  obtain ⟨c,early,real,avoids⟩ := rankedLink bound S mc rank F fr il ai al t v (S.colouring.supported edge)
  have eq := Option.some.inj (real.symm.trans edge)
  subst c
  have smallA : a.val<4 := ai.elim (fun e => e.symm ▸ di.1) (fun e => e.symm ▸ di.2)
  have own := complement ij di dj touch (lt_trans early smallA) (avoids i t (.inl rfl))
  obtain ⟨u,eu⟩ := touch
  rcases close with rfl|on
  · exact avoids j u (.inl eu) own
  · exact contactBlocksLink S.colouring mc F fr il ai al own u t v (eu.symm ▸ on) edge

private theorem consecutiveGap {k : ℕ} (contact : Fin (2*k+1) → Prop) (seen : ∃ s, contact s) :
    (∃ s, contact s ∧ ¬contact (s+1) ∧ ¬contact (s+1+1)) ∨ ∀ s, contact s ∨ contact (s+1) := by
  classical
  by_cases yes : ∃ s, contact s ∧ ¬contact (s+1) ∧ ¬contact (s+1+1)
  · exact .inl yes
  right
  let missing (s : Fin (2*k+1)) := ¬contact s ∧ ¬contact (s+1)
  have previous {s} (empty : missing s) : missing (s-1) := by
    have succ : s-1+1=s := sub_add_cancel .. 
    exact ⟨fun touch => yes ⟨s-1,touch,succ.symm ▸ empty.1,by simpa only [succ] using empty.2⟩,succ.symm ▸ empty.1⟩
  intro s
  by_contra! empty
  have backwards (m : ℕ) : missing (s-(m : Fin (2*k+1))) := by
    induction m with
    | zero => simpa [missing] using empty
    | succ m ih => simpa only [Nat.cast_succ,sub_add_eq_sub_sub] using previous ih
  obtain ⟨z,present⟩ := seen
  have back := backwards (s-z).val
  have close : s-(s-z)=z := by abel
  rw [Fin.cast_val_eq_self,close] at back
  exact back.1 present

/-- Two meeting double rims satisfy a dichotomy on the given family. Either
there is a consecutive pair of sites private to the source among all
protected rims, with the first site sending no genuine link, or every
protected circle meeting the source is this one partner and no source
site sends any genuine link. Link-freeness quantifies over ALL targets. -/
theorem dichotomy [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype I]
    (bound : ∀ x, G.degree x≤6) (S : Scheme G) (mc : Maximum S.colouring) (rank : ∀ T, Valid T → ¬Better (ranks G) T S)
    (F : Family V (Fin 6) I) (fr : ∀ i, Frame S.colouring (F.site i) (F.first i) (F.second i))
    {i j : I} (ij : i≠j) (di : Double F i) (dj : Double F j) (meet : ∃ s, Touches F i j s) :
    (∃ n, (∀ l, i≠l → Protected F l → ¬Touches F i l n ∧ ¬Touches F i l (n+1)) ∧
      ∀ h l, ¬LinksTo S.colouring F i h n l) ∨
    ((∀ n l, i≠l → Protected F l → Touches F i l n → l=j) ∧ ∀ n h l, ¬LinksTo S.colouring F i h n l) := by
  rcases consecutiveGap (Touches F i j) meet with ⟨s,contact,first,second⟩|dominating
  · left
    refine ⟨s+1,?_,linkFree bound S mc rank F fr ij di dj contact (.inr ⟨s,.inl ⟨rfl,rfl⟩⟩)⟩
    intro l il protected'
    constructor
    · intro seen
      have eq := nearbyOwner S.colouring mc F fr ij di dj contact il protected' seen (.inr (.inl rfl))
      exact first (eq ▸ seen)
    · intro seen
      have eq := nearbyOwner S.colouring mc F fr ij di dj contact il protected' seen (.inr (.inr (.inl rfl)))
      exact second (eq ▸ seen)
  · right
    constructor
    · intro n l il protected' seen
      rcases dominating n with touch|next
      · exact (nearbyOwner S.colouring mc F fr ij di dj touch il protected' seen (.inl rfl)).symm
      · exact (nearbyOwner S.colouring mc F fr ij di dj next il protected' seen (.inr (.inr (.inr rfl)))).symm
    · intro n
      rcases dominating n with touch|next
      · exact linkFree bound S mc rank F fr ij di dj touch (.inl rfl)
      · exact linkFree bound S mc rank F fr ij di dj next (.inr ⟨n,.inr ⟨rfl,rfl⟩⟩)

#print axioms PlanarTotal.DoubleContacts.dichotomy

end PlanarTotal.DoubleContacts
