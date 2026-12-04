module

public import Closure.WindowSelection
public import Pentagon

@[expose] public section

namespace PlanarTotal.Closure.PentagonSelection

open SimpleGraph MaximalKempe RimRotation RotateBlank GenuineLinks SingleFamily WindowSelection
variable {X O : Type*} {G : SimpleGraph X} (F : Family X (Fin 6) O) {selected : O → Prop}
variable (long : ∀ i : Singles F selected, 5≤2*F.half i.val+1) (d : Doubles F selected)
variable (five : 2*F.half d.val+1=5) (hues : Fin 2 ↪ Fin 4)

def AtSite (h : Fin 2) (k : Fin 5) (u : Sites F (selected:=selected)) : Prop :=
  physicalSite F long u = F.site d.val (Fin.cast five.symm k) ∧ protectedHue F u.1=hues h

theorem fiveBits : ∀ f : Fin 5 → Bool, ∃ n : Fin 32, ∀ k : Fin 5, n.val.testBit k.val=f k := by
  decide +kernel

noncomputable def mask (h : Fin 2) : Fin 32 := by
  classical
  exact (fiveBits (fun k => decide (∃ u, AtSite F long d five hues h k u))).choose

theorem maskSpec (h : Fin 2) (k : Fin 5) :
    (mask F long d five hues h).val.testBit k.val=true ↔ ∃ u, AtSite F long d five hues h k u := by
  classical
  unfold mask; rw [(fiveBits _).choose_spec]; exact decide_eq_true_iff

private theorem uniqueSite {h k u v} (one : AtSite F long d five hues h k u)
    (two : AtSite F long d five hues h k v) : u=v := by
  have samePoint := one.1.trans two.1.symm
  have sameHue := one.2.trans two.2.symm
  have owns : u.1=v.1 := by
    by_contra ne
    exact F.colourDisjoint (fun eq => ne (Subtype.ext eq)) samePoint
      (carriesProtected F u.1) (sameHue ▸ carriesProtected F v.1)
  obtain ⟨i,a⟩ := u; obtain ⟨j,b⟩ := v
  change i=j at owns; subst j
  exact congrArg (Sigma.mk i) ((index F long i).injective ((F.site i.val).injective samePoint))

variable (rep : Singles F selected → Sites F (selected:=selected))

def Occupied (h : Fin 2) (k : Fin 5) : Prop := ∃ i, AtSite F long d five hues h k (rep i)

theorem oneInHue [Fintype X] [DecidableEq X] (C : Partial G (Fin 6)) (mc : Maximum C)
    (fr : ∀ i, Frame C (F.site i) (F.first i) (F.second i)) (part : ∀ i, (rep i).1=i) {h k l}
    (a : Occupied F long d five hues rep h k) (b : Occupied F long d five hues rep h l) : k=l := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  have ai : Carries F (rep i).1.val (Residual.protect (hues h)) := hi.2 ▸ carriesProtected F (rep i).1
  have aj : Carries F (rep j).1.val (Residual.protect (hues h)) := hj.2 ▸ carriesProtected F (rep j).1
  have eq := RimContacts.sameCircle C mc F fr five (distinctTypes F (rep i).1 d).symm
    (distinctTypes F (rep j).1 d).symm ai aj _ _ _ _ hi.1 hj.1
  have who : i=j := by
    have z : (rep i).1=(rep j).1 := Subtype.ext eq
    rwa [part,part] at z
  subst j
  exact (finCongr five.symm).injective ((F.site d.val).injective (hi.1.symm.trans hj.1))

private theorem noOverlap (distinct : ∀ i j, i≠j → physicalSite F long (rep i)≠physicalSite F long (rep j))
    (k : Fin 5) (left : Occupied F long d five hues rep 0 k) (right : Occupied F long d five hues rep 1 k) : False := by
  obtain ⟨i,a⟩ := left; obtain ⟨j,b⟩ := right
  by_cases eq : i=j
  · subst j
    exact (by decide : (0 : Fin 2)≠1) (hues.injective (a.2.symm.trans b.2))
  · exact distinct i j eq (a.1.trans b.1.symm)

noncomputable def occupant (h : Fin 2) : Fin 6 := by
  classical
  exact if yes : ∃ k, Occupied F long d five hues rep h k then yes.choose.succ else 0

private theorem occSpec [Fintype X] [DecidableEq X] (C : Partial G (Fin 6)) (mc : Maximum C)
    (fr : ∀ i, Frame C (F.site i) (F.first i) (F.second i)) (part : ∀ i, (rep i).1=i) (h) (k : Fin 5) :
    (occupant F long d five hues rep h).val=k.val+1 ↔ Occupied F long d five hues rep h k := by
  classical
  by_cases yes : ∃ z, Occupied F long d five hues rep h z
  · simp [occupant,yes,Fin.ext_iff.symm]
    exact ⟨fun eq => eq ▸ yes.choose_spec,fun hit => oneInHue F long d five hues rep C mc fr part yes.choose_spec hit⟩
  · have no : ¬Occupied F long d five hues rep h k := fun hk => yes ⟨k,hk⟩
    simp [occupant,yes,no]

def leftAt (n : Nat) : Fin 5 := ⟨Pentagon.left n,Nat.mod_lt _ (by decide)⟩
def rightAt (n : Nat) : Fin 5 := ⟨Pentagon.right n,Nat.mod_lt _ (by decide)⟩
def ban (c : Nat) (i : Fin 2) := Pentagon.digit c (if i=0 then 4 else 5)

def Names (n : Nat) (p : PairOn F long d) :=
  AtSite F long d five hues 0 (leftAt n) p.first ∧ AtSite F long d five hues 1 (rightAt n) p.second

noncomputable def slots (c : Nat) (i : Fin 2) : Option (PairOn F long d) := by
  classical
  exact if yes : ban c i≠0 ∧ ∃ p, Names F long d five hues (ban c i) p then some yes.2.choose else none

private theorem readBan {c : Nat}
    (legal : Pentagon.legal (mask F long d five hues 0).val (mask F long d five hues 1).val c=true)
    (i : Fin 2) (nonzero : ban c i≠0) :
    ∃ p, slots F long d five hues c i=some p ∧ Names F long d five hues (ban c i) p := by
  classical
  simp only [Pentagon.legal,Bool.and_eq_true] at legal
  let n := ban c i
  have ok : (n==0 || (decide (n≤25) && (Pentagon.left n != Pentagon.right n) &&
      (mask F long d five hues 0).val.testBit (Pentagon.left n) &&
      (mask F long d five hues 1).val.testBit (Pentagon.right n)))=true := by
    by_cases eq : i=0
    · simpa [n,ban,eq] using legal.1.2
    · simpa [n,ban,eq] using legal.2
  have nz : n≠0 := nonzero
  simp only [Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,bne_iff_ne] at ok
  have good := ok.resolve_left nz
  obtain ⟨u,hu⟩ := (maskSpec F long d five hues 0 (leftAt n)).mp good.1.2
  obtain ⟨v,hv⟩ := (maskSpec F long d five hues 1 (rightAt n)).mp good.2
  have ne : u≠v := by
    rintro rfl
    exact (by decide : (0 : Fin 2)≠1) (hues.injective (hu.2.symm.trans hv.2))
  let p : PairOn F long d := ⟨u,v,⟨_,hu.1.symm⟩,⟨_,hv.1.symm⟩,ne⟩
  have yes : ban c i≠0 ∧ ∃ t, Names F long d five hues (ban c i) t := ⟨nonzero,p,hu,hv⟩
  exact ⟨yes.2.choose,by simp [slots,yes],yes.2.choose_spec⟩

private theorem hasBit [Fintype X] [DecidableEq X] (C : Partial G (Fin 6)) (mc : Maximum C)
    (fr : ∀ i, Frame C (F.site i) (F.first i) (F.second i)) (part : ∀ i, (rep i).1=i) (h) :
    let a := occupant F long d five hues rep h
    a.val=0 ∨ (mask F long d five hues h).val.testBit (a.val-1)=true := by
  dsimp only
  let a := occupant F long d five hues rep h
  by_cases zero : a.val=0
  · exact Or.inl zero
  let k : Fin 5 := ⟨a.val-1,by have := a.isLt; omega⟩
  have hit := (occSpec F long d five hues rep C mc fr part h k).mp (show a.val=k.val+1 by dsimp [k]; omega)
  obtain ⟨i,hi⟩ := hit
  exact Or.inr ((maskSpec F long d five hues h k).mpr ⟨_,hi⟩)

private theorem admissible [Fintype X] [DecidableEq X] (C : Partial G (Fin 6)) (mc : Maximum C)
    (fr : ∀ i, Frame C (F.site i) (F.first i) (F.second i)) (part : ∀ i, (rep i).1=i)
    (distinct : ∀ i j, i≠j → physicalSite F long (rep i)≠physicalSite F long (rep j)) {c : Nat}
    (legal : Pentagon.legal (mask F long d five hues 0).val (mask F long d five hues 1).val c=true)
    (clear : ∀ k p, slots F long d five hues c k=some p → ¬((∃ i, rep i=p.first) ∧ ∃ i, rep i=p.second)) :
    Pentagon.admissible (mask F long d five hues 0).val (mask F long d five hues 1).val c
      (occupant F long d five hues rep 0).val (occupant F long d five hues rep 1).val=true := by
  let a := occupant F long d five hues rep 0
  let b := occupant F long d five hues rep 1
  have sep : a.val=0 ∨ a.val≠b.val := by
    by_cases zero : a.val=0
    · exact Or.inl zero
    refine Or.inr fun eq => ?_
    let k : Fin 5 := ⟨a.val-1,by have := a.isLt; omega⟩
    have ea : a.val=k.val+1 := by dsimp [k]; omega
    exact noOverlap F long d five hues rep distinct k
      ((occSpec F long d five hues rep C mc fr part 0 k).mp ea)
      ((occSpec F long d five hues rep C mc fr part 1 k).mp (eq.symm.trans ea))
  have avoid (i : Fin 2) : Pentagon.forbidden (ban c i) a.val b.val=false := by
    cases bad : Pentagon.forbidden (ban c i) a.val b.val
    · rfl
    exfalso
    simp only [Pentagon.forbidden,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at bad
    obtain ⟨⟨nz,ea⟩,eb⟩ := bad
    obtain ⟨p,row,l,r⟩ := readBan F long d five hues legal i nz
    obtain ⟨u,hu⟩ := (occSpec F long d five hues rep C mc fr part 0 (leftAt (ban c i))).mp ea
    obtain ⟨v,hv⟩ := (occSpec F long d five hues rep C mc fr part 1 (rightAt (ban c i))).mp eb
    exact clear _ _ row ⟨⟨u,uniqueSite F long d five hues hu l⟩,⟨v,uniqueSite F long d five hues hv r⟩⟩
  have z : Pentagon.forbidden (Pentagon.digit c 4) a.val b.val=false := avoid 0
  have o : Pentagon.forbidden (Pentagon.digit c 5) a.val b.val=false := avoid 1
  change Pentagon.admissible _ _ c a.val b.val=true
  simp only [Pentagon.admissible,z,o,Bool.not_false,Bool.and_true,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,bne_iff_ne]
  exact ⟨⟨hasBit F long d five hues rep C mc fr part 0,hasBit F long d five hues rep C mc fr part 1⟩,sep⟩

/-- Compute the two exclusions before the representatives are chosen. Every
actual selection avoiding them and every five-site labelling obeying the
two virtual matchings have an unoccupied rim edge with unlike labels. -/
theorem unlikeUnoccupied [Fintype X] [DecidableEq X] (C : Partial G (Fin 6)) (mc : Maximum C)
    (fr : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
    (contact : ∃ h k u, AtSite F long d five hues h k u) :
    ∃ c, Pentagon.legal (mask F long d five hues 0).val (mask F long d five hues 1).val c=true ∧
      ∀ (rep : Singles F selected → Sites F) (label : Fin 5 → Bool),
        (∀ i, (rep i).1=i) →
        (∀ i j, i≠j → physicalSite F long (rep i)≠physicalSite F long (rep j)) →
        (∀ k p, slots F long d five hues c k=some p → ¬((∃ i, rep i=p.first) ∧ ∃ i, rep i=p.second)) →
        (∀ n<4, let e := Pentagon.digit c n; e≠0 → label (leftAt e)≠label (rightAt e)) →
        ∃ k : Fin 5, label k≠label (k+1) ∧ ∀ h,
          ¬Occupied F long d five hues rep h k ∧ ¬Occupied F long d five hues rep h (k+1) := by
  obtain ⟨h,k,u,hit⟩ := contact
  have bit := (maskSpec F long d five hues h k).mpr ⟨u,hit⟩
  have notzero : (mask F long d five hues h).val≠0 := by intro eq; simp [eq] at bit
  have nonempty : (mask F long d five hues 0).val≠0 ∨ (mask F long d five hues 1).val≠0 := by
    fin_cases h
    · exact Or.inl notzero
    · exact Or.inr notzero
  obtain ⟨c,legal,grant⟩ := Pentagon.markPentagon _ _ nonempty
  refine ⟨c,legal,?_⟩
  intro rep label part distinct clear respects
  obtain ⟨j,bits⟩ := fiveBits label
  have obey (n : Nat) (bound : n<4) : Pentagon.respects j (Pentagon.digit c n) := by
    by_cases zero : Pentagon.digit c n=0
    · exact Or.inl zero
    exact Or.inr (fun eq => respects n bound zero (((bits (leftAt _)).symm.trans eq).trans (bits (rightAt _))))
  obtain ⟨t,lt,free,unlike⟩ := grant j _ _ (admissible F long d five hues rep C mc fr part distinct legal clear) obey
  let v : Fin 5 := ⟨t,lt⟩
  simp only [Pentagon.freeEdge,Bool.and_eq_true,bne_iff_ne] at free
  refine ⟨v,fun eq => unlike (((bits v).trans eq).trans (bits (v+1)).symm),?_⟩
  intro hue
  fin_cases hue
  · exact ⟨fun hit => free.1.1.1 ((occSpec F long d five hues rep C mc fr part 0 v).mpr hit),
      fun hit => free.1.2 ((occSpec F long d five hues rep C mc fr part 0 (v+1)).mpr hit)⟩
  · exact ⟨fun hit => free.1.1.2 ((occSpec F long d five hues rep C mc fr part 1 v).mpr hit),
      fun hit => free.2 ((occSpec F long d five hues rep C mc fr part 1 (v+1)).mpr hit)⟩

#print axioms PlanarTotal.Closure.PentagonSelection.oneInHue
#print axioms PlanarTotal.Closure.PentagonSelection.unlikeUnoccupied

end PlanarTotal.Closure.PentagonSelection
