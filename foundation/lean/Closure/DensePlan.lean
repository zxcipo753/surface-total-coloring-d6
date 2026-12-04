module

public import Closure.DoublePlan

@[expose] public section

namespace PlanarTotal.Closure.DensePlan

open SimpleGraph MaximalKempe RimRotation RotateBlank SingleFamily AuxiliaryPrograms DoublePlan
open WindowSelection DenseWindow

theorem twoBits : ∀ f : Fin 2 → Bool, ∃ n : Fin 4, ∀ i, n.val.testBit i.val=f i := by
  decide +kernel

variable {X O : Type*} {G : SimpleGraph X} (F : Family X (Fin 6) O) {selected : O → Prop}
variable (long : ∀ i : Singles F selected, 5≤2*F.half i.val+1) (d : Doubles F selected)

def Dense := ∀ x : Coord F d, (∃ h, Contact F long d x h) ∨ (∃ h, Contact F long d (x+1) h)

noncomputable def word (n : Nat) : Fin 4 := by
  classical
  exact (twoBits (fun a => decide (Contact F long d (Fin.ofNat _ n) (finTwoEquiv a)))).choose

private theorem wordBit (n : Nat) (a : Fin 2) : (word F long d n).val.testBit a.val=true ↔
    Contact F long d (Fin.ofNat _ n) (finTwoEquiv a) := by
  classical
  unfold word; rw [(twoBits _).choose_spec]; exact decide_eq_true_iff

private theorem packBit (s : Nat → Fin 4) (o t : Nat) (small : t<12) :
    (pack s o).testBit t=(s (o+t/2)).val.testBit (t%2) := by
  have := (s o).isLt; have := (s (o+1)).isLt; have := (s (o+2)).isLt
  have := (s (o+3)).isLt; have := (s (o+4)).isLt; have := (s (o+5)).isLt
  interval_cases t <;> norm_num [pack,Nat.testBit_eq_decide_div_mod_eq] <;> omega

private theorem realMask (o : Nat) : Mask F long d o (hues F d) (pack (word F long d) o) := by
  intro s small
  rw [contact,packBit _ _ _ small]
  change (word F long d (o+s/2)).val.testBit (Fin.ofNat 2 s).val=true ↔ _
  rw [wordBit]
  constructor
  · rintro ⟨u,atU,hue⟩; exact ⟨u,small,atU,hue⟩
  · rintro ⟨u,_,atU,hue⟩; exact ⟨u,atU,hue⟩

theorem certifiedWindow (dense : Dense F long d) :
    ∃ o w c, o<4 ∧ Mask F long d o (hues F d) w ∧ certifies w c=true := by
  have nonempty (n : Nat) (touch : ∃ h, Contact F long d (Fin.ofNat _ n) h) : (word F long d n).val≠0 := by
    obtain ⟨h,hh⟩ := touch
    have bit := (wordBit F long d n (finTwoEquiv.symm h)).mpr (by simpa using hh)
    intro eq; simp [eq] at bit
  have along (n : Nat) : (word F long d n).val≠0 ∨ (word F long d (n+1)).val≠0 := by
    rcases dense (Fin.ofNat _ n) with a|b
    · exact Or.inl (nonempty _ a)
    · have next : (Fin.ofNat _ (n+1) : Coord F d)=Fin.ofNat _ n+1 := by
        simpa only [position,Nat.zero_add] using following F d 0 n
      exact Or.inr (nonempty _ (next.symm ▸ b))
  obtain ⟨o,lt,ok⟩ := windowAlongWord _ along 0
  exact ⟨o,_,_,lt,realMask F long d o,by simpa using ok⟩

theorem separatedTails : ∀ (m : Fin 32), (m.val &&& (m.val >>> 1))=0 →
    ∀ (s t : Fin 5), m.val.testBit s.val=true → m.val.testBit t.val=true →
    ∀ (b a : Bool), s.val+b.toNat=t.val+a.toNat → s=t ∧ b=a := by decide +kernel

theorem colourOfEdge (dense : Dense F long d) (o : Nat) (t : Fin 5) :
    ∃ h, Contact F long d (position F d o t.val) h ∨ Contact F long d (position F d o (t.val+1)) h := by
  rcases dense (position F d o t.val) with ⟨h,hit⟩|⟨h,hit⟩
  · exact ⟨h,Or.inl hit⟩
  · exact ⟨h,Or.inr (by rwa [following])⟩

theorem selectedTail {w c : Nat} (cert : certifies w c=true) :
    ((c%32) &&& ((c%32) >>> 1))=0 := by
  simp only [certifies,Bool.and_eq_true,beq_iff_eq] at cert
  exact cert.1.1.1.1.2

theorem availableAt (o t : Nat) (lt : t<5) (rep : Singles F selected → Sites F (selected:=selected))
    (unused : ∀ j<4, ¬Occupied F long d o (hues F d) rep (2*t+j)) (a : Fin 2) :
    Available F long d rep (position F d o (t+a.val)) := by
  intro i eq
  obtain ⟨h,hue⟩ := hueOfMeeting F long d eq
  let b := finTwoEquiv.symm h
  let j := 2*a.val+b.val
  have aj := a.isLt
  have bj := b.isLt
  apply unused j (by dsimp [j]; omega)
  have p : (2*t+j)/2=t+a.val := by dsimp [j]; omega
  have q : Fin.ofNat 2 (2*t+j)=b := Fin.ext (show (2*t+j)%2=b.val by dsimp [j]; omega)
  refine ⟨i,show 2*t+j<12 by dsimp [j]; omega,?_,?_⟩
  · rwa [p]
  · change protectedHue F (rep i).1=hues F d (Fin.ofNat 2 (2*t+j))
    rw [q]
    change protectedHue F (rep i).1=(complementary F d).val (finTwoEquiv (finTwoEquiv.symm h))
    rwa [Equiv.apply_symm_apply]

variable (C : Partial G (Fin 6))

/-- Construct the fixed local matchings and exclusions for every dense
long double from its real cyclic contact word, including wraparound. -/
noncomputable def plan [Fintype X] [DecidableEq X] [Fintype O] (mc : Maximum C)
    (fr : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
    (large : 6≤2*F.half d.val+1) (dense : Dense F long d) : Plan F long d C := by
  classical
  let o := (certifiedWindow F long d dense).choose
  let w := (certifiedWindow F long d dense).choose_spec.choose
  let c := (certifiedWindow F long d dense).choose_spec.choose_spec.choose
  have data := (certifiedWindow F long d dense).choose_spec.choose_spec.choose_spec
  have mask : Mask F long d o (hues F d) w := data.2.1
  have cert : certifies w c=true := data.2.2
  let hue (t : Fin 5) := (colourOfEdge F long d dense o t).choose
  let E (h : Bool) := {t : Fin 5 // t.val∈tails (c%32) ∧ hue t=h}
  let ends (h : Bool) : E h × Bool ↪ Coord F d := ⟨fun p => position F d o (p.1.val.val+p.2.toNat),by
    rintro ⟨⟨s,ss,sh⟩,b⟩ ⟨⟨t,tt,th⟩,a⟩ eq
    have sb : b.toNat≤1 := by cases b <;> decide
    have ab : a.toNat≤1 := by cases a <;> decide
    have eqn := indexUnique F d o large (a:=s.val+b.toNat) (b:=t.val+a.toNat)
      (by have := s.isLt; omega) (by have := t.isLt; omega) eq
    obtain ⟨rfl,rfl⟩ := separatedTails ⟨_,Nat.mod_lt c (by decide)⟩ (selectedTail cert) s t
      (List.mem_filter.mp ss).2 (List.mem_filter.mp tt).2 b a eqn
    rfl⟩
  refine ⟨fun h => .inequalities (Paired (ends h)) (pairing _),denseSlots F long d o (hues F d) c,?_,?_⟩
  · rintro h x ⟨y,⟨t,_,th⟩,b,rfl,_⟩
    have contact := (colourOfEdge F long d dense o t).choose_spec
    change Contact F long d _ (hue t) ∨ Contact F long d _ (hue t) at contact
    rw [th] at contact
    rcases contact with before|after
    · apply freeNear F long d C mc fr before
      cases b
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (following F d o _))
    · apply freeNear F long d C mc fr after
      cases b
      · left; apply eq_sub_iff_add_eq.mpr; exact (following F d o _).symm
      · exact Or.inr (Or.inl rfl)
  · intro rep label part _ clear obey
    obtain ⟨t,mem,free⟩ := unoccupiedEdgeOfAvoids F long d o (hues F d) C mc fr large cert mask rep part clear
    have lt := List.mem_range.mp (List.mem_filter.mp mem).1
    let tail : Fin 5 := ⟨t,lt⟩
    let e : E (hue tail) := ⟨tail,mem,rfl⟩
    have ne := obey (hue tail) _ _ ⟨e,false,rfl,rfl⟩
    have next := following F d o t
    exact ⟨position F d o t,next ▸ ne,availableAt F long d o t lt rep free 0,
      next ▸ availableAt F long d o t lt rep free 1⟩

#print axioms PlanarTotal.Closure.DensePlan.certifiedWindow
#print axioms PlanarTotal.Closure.DensePlan.plan

end PlanarTotal.Closure.DensePlan
