module

public import Closure.WindowSelection

@[expose] public section

namespace PlanarTotal.Closure.WindowSelection

open SimpleGraph MaximalKempe RimRotation RotateBlank GenuineLinks DenseWindow SingleFamily

variable {X O : Type*} {G : SimpleGraph X} (F : Family X (Fin 6) O) {selected : O → Prop}
variable (long : ∀ i : Singles F selected, 5≤2*F.half i.val+1)
variable (d : Doubles F selected) (offset : Nat) (hues : Fin 2 ↪ Fin 4)

def position (n : Nat) : Fin (2*F.half d.val+1) := Fin.ofNat _ (offset+n)

theorem following (n : Nat) : position F d offset (n+1)=position F d offset n+1 := by
  apply Fin.ext
  simp [position,Fin.ofNat,Fin.add_def,←Nat.add_assoc]

/-- A named contact slot records one of two hues at one of six consecutive
physical sites of the double. -/
def Here (s : Nat) (u : Sites F (selected:=selected)) : Prop :=
  s<12 ∧ physicalSite F long u=F.site d.val (position F d offset (s/2)) ∧
    protectedHue F u.1=hues (Fin.ofNat 2 s)

abbrev Mask (w : Nat) : Prop :=
  ∀ s, s<12 → (contact w s=true ↔ ∃ u, Here F long d offset hues s u)

theorem indexUnique (large : 6≤2*F.half d.val+1) {a b : Nat} (ha : a<6) (hb : b<6)
    (same : position F d offset a=position F d offset b) : a=b := by
  have modEq := congrArg Fin.val same
  have eq : (⟨a,ha⟩ : Fin 6)=⟨b,hb⟩ := circularSlotsInjective large offset modEq
  exact congrArg Fin.val eq

private theorem ownerAt {a b : Nat} {u v : Sites F (selected:=selected)}
    (hu : Here F long d offset hues a u) (hv : Here F long d offset hues b v)
    (point : u.1.val≠v.1.val) (equal : physicalSite F long u=physicalSite F long v)
    (parity : a%2=b%2) : False := by
  have same : protectedHue F u.1=protectedHue F v.1 :=
    hu.2.2.trans ((congrArg hues (Fin.ext parity)).trans hv.2.2.symm)
  exact F.colourDisjoint point equal (carriesProtected F u.1) (same ▸ carriesProtected F v.1)

private theorem sameOwner [Fintype X] [DecidableEq X] (C : Partial G (Fin 6)) (mc : Maximum C)
    (fr : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
    {u v : Sites F (selected:=selected)} {a b : Nat} (atU : Here F long d offset hues a u)
    (atV : Here F long d offset hues b v) (parity : a%2=b%2) (order : a/2≤b/2)
    (near : b/2≤a/2+2) : u.1=v.1 := by
  by_contra diff
  have ne : u.1.val≠v.1.val := fun e => diff (Subtype.ext e)
  let j := a/2
  by_cases same : a/2=b/2
  · exact ownerAt F long d offset hues atU atV ne (atU.2.1.trans ((congrArg (F.site d.val)
        (congrArg (position F d offset) same)).trans atV.2.1.symm)) parity
  have hue : protectedHue F u.1=protectedHue F v.1 :=
    atU.2.2.trans ((congrArg hues (Fin.ext parity)).trans atV.2.2.symm)
  apply ContactSpacing.separatedContacts C mc F fr (distinctTypes F u.1 d).symm
    (distinctTypes F v.1 d).symm ne (carriesProtected F u.1) (hue ▸ carriesProtected F v.1)
    (index F long u.1 u.2) (index F long v.1 v.2) (position F d offset j+1)
  · change physicalSite F long u=F.site d.val ((position F d offset j+1)+finish _)
    rw [add_assoc,add_comm (1 : Fin (2*F.half d.val+1)) (finish _),endStep]
    simpa [start,j] using atU.2.1
  · have close : b/2=j+1 ∨ b/2=(j+1)+1 := by dsimp [j]; omega
    rcases close with eq|eq
    · left; change physicalSite F long v=F.site d.val ((position F d offset j+1)+0)
      simpa only [eq,following,add_zero] using atV.2.1
    · right; change physicalSite F long v=F.site d.val ((position F d offset j+1+1)+0)
      simpa only [eq,following,add_zero] using atV.2.1

noncomputable def lookup (s : Nat) : Option (Singles F selected) := by
  classical exact if yes : ∃ u, Here F long d offset hues s u then some yes.choose.1 else none

private theorem lookup_eq {s : Nat} {u : Sites F (selected:=selected)} (atU : Here F long d offset hues s u) :
    lookup F long d offset hues s=some u.1 := by
  classical
  have yes : ∃ z, Here F long d offset hues s z := ⟨_,atU⟩
  have same : yes.choose.1=u.1 := by
    by_contra diff
    exact ownerAt F long d offset hues yes.choose_spec atU
      (fun eq => diff (Subtype.ext eq)) (yes.choose_spec.2.1.trans atU.2.1.symm) rfl
  simp [lookup,yes,same]

def Occupied (rep : Singles F selected → Sites F (selected:=selected)) (s : Nat) : Prop :=
  ∃ i, Here F long d offset hues s (rep i)

/-- Real occupancies satisfy the group condition used by the six-site
certificate even when different groups belong to one global single. -/
theorem uniqueOccupation [Fintype X] [DecidableEq X] (C : Partial G (Fin 6)) (mc : Maximum C)
    (fr : ∀ i, Frame C (F.site i) (F.first i) (F.second i)) (large : 6≤2*F.half d.val+1)
    {w : Nat} (mask : Mask F long d offset hues w) (rep : Singles F selected → Sites F (selected:=selected))
    (atPart : ∀ i, (rep i).1=i) {a b : Nat} (oa : Occupied F long d offset hues rep a)
    (ob : Occupied F long d offset hues rep b) (group : sameGroup w a b=true) : a=b := by
  obtain ⟨i,hi⟩ := oa
  obtain ⟨j,hj⟩ := ob
  have step (s t : Nat) (hs : s<12) (ht : t<12) (ps : contact w s=true) (pt : contact w t=true)
      (parity : s%2=t%2) (order : s/2≤t/2) (close : t/2≤s/2+2) :
      lookup F long d offset hues s=lookup F long d offset hues t := by
    obtain ⟨x,hx⟩ := (mask _ hs).mp ps
    obtain ⟨y,hy⟩ := (mask _ ht).mp pt
    rw [lookup_eq F long d offset hues hx,lookup_eq F long d offset hues hy]
    exact congrArg some (sameOwner F long d offset hues C mc fr hx hy parity order close)
  have eq := groupOwner w (lookup F long d offset hues) step hi.1 hj.1
    ((mask _ hi.1).mpr ⟨_,hi⟩) ((mask _ hj.1).mpr ⟨_,hj⟩) group
  rw [lookup_eq F long d offset hues hi,lookup_eq F long d offset hues hj,atPart,atPart] at eq
  have same := Option.some.inj eq
  subst j
  have pos := (F.site d.val).injective (hi.2.1.symm.trans hj.2.1)
  have ai := hi.1; have bi := hj.1
  have sameSite := indexUnique F d offset large (a:=a/2) (b:=b/2) (by omega) (by omega) pos
  have parity : a%2=b%2 := by
    simp only [sameGroup,Bool.and_eq_true,beq_iff_eq] at group
    exact group.1
  omega

private theorem hereUnique {s : Nat} {u v : Sites F (selected:=selected)}
    (one : Here F long d offset hues s u) (two : Here F long d offset hues s v) : u=v := by
  obtain ⟨i,x⟩ := u
  obtain ⟨j,y⟩ := v
  have owners : i=j := Option.some.inj ((lookup_eq F long d offset hues one).symm.trans
    (lookup_eq F long d offset hues two))
  subst j
  exact congrArg (Sigma.mk i) ((index F long i).injective ((F.site i.val).injective (one.2.1.trans two.2.1.symm)))

def banCode (c : Nat) (i : Fin 2) := if i=0 then (c/32)%256 else c/32/256

private theorem legalCode {w c : Nat} (cert : certifies w c=true) (i : Fin 2) : pairLegal w (banCode c i)=true := by
  simp only [certifies,Bool.and_eq_true] at cert
  by_cases same : i=0
  · simpa [banCode,same] using cert.1.1.2
  · simpa [banCode,same] using cert.1.2

def Named (code : Nat) (p : PairOn F long d) : Prop :=
  Here F long d offset hues (pairA code) p.first ∧ Here F long d offset hues (pairB code) p.second

noncomputable def denseSlots (c : Nat) (i : Fin 2) : Option (PairOn F long d) := by
  classical
  let code := banCode c i
  exact if usable : code≠0 ∧ ∃ p, Named F long d offset hues code p then some usable.2.choose else none

private theorem readCode {w c : Nat} (cert : certifies w c=true) (mask : Mask F long d offset hues w)
    (large : 6≤2*F.half d.val+1) (i : Fin 2) (ne : banCode c i≠0) :
    ∃ p, denseSlots F long d offset hues c i=some p ∧ Named F long d offset hues (banCode c i) p := by
  classical
  let q := banCode c i
  have yes := legalCode cert i
  change pairLegal w q=true at yes
  have pos : q≠0 := ne
  simp only [pairLegal,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at yes
  have data := yes.resolve_left pos
  let a := pairA q
  let b := pairB q
  have bound : q≤144 := data.1.1.1.1
  have ha : a<12 := by dsimp [a,pairA]; omega
  have hb : b<12 := by dsimp [b,pairB]; omega
  obtain ⟨u,hu⟩ := (mask a ha).mp data.1.1.1.2
  obtain ⟨v,hv⟩ := (mask b hb).mp data.1.1.2
  have diff : u≠v := by
    rintro rfl
    have eq := (F.site d.val).injective (hu.2.1.symm.trans hv.2.1)
    exact data.2 (indexUnique F d offset large (a:=a/2) (b:=b/2) (by omega) (by omega) eq)
  let p : PairOn F long d := ⟨u,v,⟨_,hu.2.1.symm⟩,⟨_,hv.2.1.symm⟩,diff⟩
  have existsPair : ∃ t, Named F long d offset hues q t := ⟨p,hu,hv⟩
  have use : q≠0 ∧ ∃ t, Named F long d offset hues q t := ⟨pos,existsPair⟩
  exact ⟨use.2.choose,by simp [denseSlots,show banCode c i≠0 ∧ ∃ t, Named F long d offset hues (banCode c i) t from use],
    use.2.choose_spec⟩

/-- Transfer the dense six-site certificate to actual representatives of
the entire single-circle family. The two raw bans are enforced through the
same unordered exclusions used by the global density argument. -/
theorem unoccupiedEdgeOfAvoids [Fintype X] [DecidableEq X] (C : Partial G (Fin 6)) (mc : Maximum C)
    (fr : ∀ i, Frame C (F.site i) (F.first i) (F.second i)) (large : 6≤2*F.half d.val+1)
    {w c : Nat} (cert : certifies w c=true) (mask : Mask F long d offset hues w)
    (rep : Singles F selected → Sites F (selected:=selected)) (atPart : ∀ i, (rep i).1=i)
    (clear : ∀ k p, denseSlots F long d offset hues c k=some p →
      ¬((∃ i, rep i=p.first) ∧ ∃ i, rep i=p.second)) :
    ∃ t∈tails (c%32), ∀ j<4, ¬Occupied F long d offset hues rep (2*t+j) := by
  apply uncoveredRimEdge cert
  · rintro s ⟨i,hi⟩
    exact (mask _ hi.1).mpr ⟨_,hi⟩
  · exact fun _ _ => uniqueOccupation F long d offset hues C mc fr large mask rep atPart
  · intro q member ne both
    have inSlots : ∃ k, banCode c k=q := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with e|e
      · exact ⟨0,by simpa [banCode] using e.symm⟩
      · exact ⟨1,by simpa [banCode] using e.symm⟩
    obtain ⟨k,rfl⟩ := inSlots
    obtain ⟨p,eq,left,right⟩ := readCode F long d offset hues cert mask large k ne
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := both
    exact clear _ _ eq
      ⟨⟨i,hereUnique F long d offset hues hi left⟩,⟨j,hereUnique F long d offset hues hj right⟩⟩

theorem unoccupiedEdge [Fintype X] [DecidableEq X] (C : Partial G (Fin 6)) (mc : Maximum C)
    (fr : ∀ i, Frame C (F.site i) (F.first i) (F.second i)) (large : 6≤2*F.half d.val+1)
    {w c : Nat} (cert : certifies w c=true) (mask : Mask F long d offset hues w)
    (issued : ∀ e : Doubles F selected, Fin 2 → Option (PairOn F long e))
    (atD : ∀ k, issued d k=denseSlots F long d offset hues c k)
    (rep : Singles F selected → Sites F (selected:=selected)) (atPart : ∀ i, (rep i).1=i)
    (clear : ∀ i j, i≠j → ¬∃ e, s(rep i,rep j)∈pairs F long issued e) :
    ∃ t∈tails (c%32), ∀ j<4, ¬Occupied F long d offset hues rep (2*t+j) :=
  unoccupiedEdgeOfAvoids F long d offset hues C mc fr large cert mask rep atPart
    (fun k _ row => avoidsIssued F long issued rep atPart clear ((atD k).trans row))

#print axioms PlanarTotal.Closure.WindowSelection.uniqueOccupation
#print axioms PlanarTotal.Closure.WindowSelection.unoccupiedEdge

end PlanarTotal.Closure.WindowSelection
