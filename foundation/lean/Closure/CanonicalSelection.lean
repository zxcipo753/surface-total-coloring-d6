module

public import Closure.ActualIncidence
public import Closure.WindowSelection

@[expose] public section

namespace PlanarTotal.Closure.SingleFamily

open SimpleGraph MaximalKempe GenuineLinks RimRotation RotateBlank PortSelection
open OptionDirections SelectionNetwork

variable {X O T : Type*} {G : SimpleGraph X} (F : Family X (Fin 6) O) {selected : O → Prop}
variable (long : ∀ i : Singles F selected, 5≤2*F.half i.val+1)
variable (C : Partial G (Fin 6)) (frames : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
variable (requestTag : T → Nat)

noncomputable def pinTag (p : Pin (Variables F (selected:=selected) T)) : Nat :=
  match p.var with
  | .inl (.inl (u,h)) =>
    let main := CirclePorts.pairTag (singleDir F u.1 h).val (protectedHue F u.1)
    if p.pos=p.val then main+1 else main
  | .inl (.inr u) => CirclePorts.pairTag ((complementary F u.1).val p.pos) (protectedPair F u.1 p.val)
  | .inr r => if p.pos=p.val then requestTag r+1 else requestTag r

private theorem readTag {p : Pin (Variables F (selected:=selected) T)} {row}
    (read : reads F long p=some row) : pinTag F requestTag p=CirclePorts.pairTag row.hue row.label := by
  rcases rowCases F long p row read with ⟨u,h,rfl,rfl⟩|⟨u,h,b,rfl,rfl⟩ <;> rfl

/-- The choice partition is conserved on every genuine edge and turn, and
distinguishes the two positions of a fixed Boolean value. Only preservation
along added auxiliary constraints is needed. -/
theorem compatibleTags {aux : Pin (Variables F (selected:=selected) T) → _ → Prop}
    (preserve : ∀ {p q}, aux p q → pinTag F requestTag p=pinTag F requestTag q) :
    Tags (pinTag F requestTag) (combined (incidence F long C frames T) aux) := by
  have flip (b : Bool) : b≠!b := by cases b <;> decide
  constructor
  · rintro p q (⟨i,j,ri,rj,_,_,_,h,a,_⟩|virtual)
    · rw [readTag F long requestTag ri,readTag F long requestTag rj,h,a]
    · exact preserve virtual
  · rintro ⟨⟨⟨⟨u,h⟩⟩|⟨d⟩⟩|⟨r⟩,p,b⟩
    · cases p <;> cases b <;> rfl
    · exact CirclePorts.tagRules.1 _ _ _ _
        (fun e => flip p ((complementary F d.1).val.injective e))
        (fun e => flip b ((protectedPair F d.1).injective e))
        ((complementary F d.1).property _ _) ((complementary F d.1).property _ _)
        ((complementary F d.1).property _ _) ((complementary F d.1).property _ _)
    · cases p <;> cases b <;> rfl
  · rintro ⟨⟨⟨⟨u,h⟩⟩|⟨d⟩⟩|⟨r⟩,p,b⟩ eq
    · cases p <;> cases b <;> simp [pinTag,Pin.otherPos] at eq
    · exact flip p ((complementary F d.1).val.injective (CirclePorts.tagRules.2 _ _ _ eq))
    · cases p <;> cases b <;> simp [pinTag,Pin.otherPos] at eq

/-- A free position on a double has no true link in that physical hue to
a selected circle sharing a protected colour. The other possible neighbours
of the original graph impose no condition. Auxiliary requests have no genuine
rows and single terminals are reserved for true links. -/
def FreePosition (p : Pin (Variables F (selected:=selected) T)) : Prop :=
  match p.var with
  | .inl (.inl _) => False
  | .inl (.inr u) => ∀ (j : O) (n : Fin (2*F.half j+1)) (a : Fin 4), selected j →
      u.1.val≠j → Carries F u.1.val (Residual.protect a) → Carries F j (Residual.protect a) →
      C.colour (F.site u.1.val u.2) (F.site j n)≠some (Residual.protect ((complementary F u.1).val p.pos))
  | .inr _ => True

private theorem freeOther {p : Pin (Variables F (selected:=selected) T)} :
    FreePosition F C p.otherVal ↔ FreePosition F C p := by
  rcases p with ⟨⟨⟨u⟩|⟨d⟩⟩|⟨r⟩,pos,b⟩ <;> rfl

private theorem freeNoWire {p q : Pin (Variables F (selected:=selected) T)} (free : FreePosition F C p) :
    ¬CirclePorts.Wire (incidence F long C frames T) (fun _ => True) p q := by
  rintro ⟨i,j,ri,rj,_,_,ne,_,label,link⟩
  obtain ⟨inJ,⟨n,atJ⟩,owns⟩ := rowFacts F long _ _ rj
  rcases rowCases F long p i ri with ⟨u,h,rfl,rfl⟩|⟨u,h,b,rfl,rfl⟩
  · exact free
  · apply free j.owner n (protectedPair F u.1 b) inJ ne (carriesPair F u.1 _)
    · change protectedPair F u.1 b=j.label at label
      rw [label]; exact owns
    · rw [atJ]; exact link.1

open scoped Classical

set_option maxHeartbeats 1200000 in
/-- Joint selection on actual rim coordinates. Each double supplies its two
physical exclusions. The only network input is the auxiliary matching on
free positions (with its tag and remote-position conditions). The genuine
incidence table, compatibility of its tags and the live network are derived. -/
theorem selectActual [Fintype X] [DecidableEq X] [Fintype O] [Fintype T]
    (mc : Maximum C) (noFive : G.CliqueFree 5) (no33 : ¬Nonempty (K33Subdivision G))
    (issued : ∀ d : Doubles F selected, Fin 2 → Option (WindowSelection.PairOn F long d))
    (aux : Pin (Variables F (selected:=selected) T) → _ → Prop)
    (matching : Matching aux) (one : OneWire aux)
    (free : ∀ {p q}, aux p q → FreePosition F C p)
    (preserve : ∀ {p q}, aux p q → pinTag F requestTag p=pinTag F requestTag q) :
    ∃ (rep : Singles F selected → Sites F) (value : Variables F (selected:=selected) T → Bool),
      (∀ i, (rep i).1=i ∧ selectedAt (F:=F) (long:=long) rep (physicalSite F long (rep i))=some i.val) ∧
      (∀ i j, i≠j → physicalSite F long (rep i)≠physicalSite F long (rep j)) ∧
      (∀ d k p, issued d k=some p → ¬((∃ i, rep i=p.first) ∧ ∃ j, rep j=p.second)) ∧
      (∀ u h, (∃ i, rep i=u) → value (terminalVar F (u,h))=true) ∧
      ∀ p q, live (F:=F) (long:=long) (incidence F long C frames T) aux rep p q →
        ¬(value p.var=p.val ∧ value q.var=q.val) := by
  let tab := actualTable F long C frames T
  let ex := WindowSelection.exclusions F long issued
  have blank {k} {p q : Pin (Variables F (selected:=selected) T)}
      (eq : p.var=terminalVar F k) : ¬aux p q := by
    intro edge
    have no := free edge
    change FreePosition F C p at no
    unfold FreePosition at no; rw [eq] at no; exact no
  obtain ⟨rep,value,belongs,places,on,valid⟩ := tab.selectAndActivate matching
    (fun genuine edge => freeNoWire F long C frames (free edge) genuine)
    (fun _ {_ _} eq => blank eq) frames mc ex (fun _ => rfl) noFive no33 one
    (fun genuine edge => freeNoWire F long C frames ((freeOther F C).mp (free edge)) genuine)
    (pinTag F requestTag) (compatibleTags F long C frames requestTag preserve) (fun _ _ => rfl)
  exact ⟨rep,value,belongs,fun i j ne => (places i j ne).1,
    fun _ _ _ row => WindowSelection.avoidsIssued F long issued rep (fun i => (belongs i).1)
      (fun i j ne => (places i j ne).2) row,on,valid⟩

#print axioms PlanarTotal.Closure.SingleFamily.compatibleTags
#print axioms PlanarTotal.Closure.SingleFamily.selectActual

end PlanarTotal.Closure.SingleFamily
