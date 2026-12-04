module

public import Closure.CanonicalSelection

@[expose] public section

namespace PlanarTotal.Closure.AuxiliaryPrograms

open SimpleGraph MaximalKempe RimRotation RotateBlank PortSelection SingleFamily

inductive Rule (S : Type*) where
  | inequalities (edge : S → S → Prop) (matching : Matching edge)
  | request (pick : Bool ↪ S) (want : Bool)

inductive End (S : Type*) where
  | site (x : S) (b : Bool)
  | request (alternative : Bool)
  deriving DecidableEq

variable {S : Type*}

def Wire : Rule S → End S → End S → Prop
  | .inequalities edge _, .site x b, .site y c => edge x y ∧ b=c
  | .request pick want, .site x b, .request a => x=pick a ∧ b=(!want)
  | .request pick want, .request a, .site x b => x=pick a ∧ b=(!want)
  | _, _, _ => False

def Uses : Rule S → S → Prop
  | .inequalities edge _, x => ∃ y, edge x y
  | .request pick _, x => ∃ a, x=pick a

private theorem used {r : Rule S} {x b t} (edge : Wire r (.site x b) t) : Uses r x := by
  cases r <;> cases t <;> first | exact False.elim edge | exact ⟨_,edge.1⟩

theorem ruleMatching (r : Rule S) : Matching (Wire r) := by
  constructor
  · intro p q e
    cases r with
    | inequalities edge m =>
      cases p <;> cases q <;> simp_all [Wire]
      exact m.sym e.1
    | request pick want => cases p <;> cases q <;> simp_all [Wire]
  · intro p q t e f
    cases r with
    | inequalities edge m =>
      cases p <;> cases q <;> cases t <;> first | exact False.elim e | exact False.elim f |
        exact congrArg₂ End.site (m.unique e.1 f.1) (e.2.symm.trans f.2)
    | request pick want =>
      cases p <;> cases q <;> cases t <;> simp_all [Wire]
  · intro p e
    cases r with
    | inequalities edge m =>
      cases p <;> simp_all [Wire]
      exact m.noLoop _ e
    | request pick want => cases p <;> exact e

private theorem parallelEnds {r : Rule S} {x b y z} (e : Wire r (.site x b) y)
    (f : Wire r (.site x (!b)) z) : ∃ t, y=End.site t b ∧ z=End.site t (!b) := by
  cases r with
  | inequalities edge m =>
    cases y <;> cases z <;> first | exact False.elim e | exact False.elim f |
      exact ⟨_,congrArg₂ End.site rfl e.2.symm,congrArg₂ End.site (m.unique f.1 e.1) f.2.symm⟩
  | request pick want =>
    cases y <;> cases z <;> simp_all [Wire]

variable {X O : Type*} (F : Family X (Fin 6) O) {selected : O → Prop}
abbrev Channel := Doubles F selected × Bool
abbrev Position (k : Channel F (selected:=selected)) := Fin (2*F.half k.1.val+1)
abbrev Address := (k : Channel F (selected:=selected)) × End (Position F k)
abbrev Var := Variables F (selected:=selected) (Channel F (selected:=selected))

def encode : Address F (selected:=selected) → Pin (Var F (selected:=selected))
  | ⟨(d,h),.site x b⟩ => ⟨.inl (.inr ⟨d,x⟩),h,b⟩
  | ⟨k,.request a⟩ => ⟨.inr k,!a,a⟩

def decode (p : Pin (Var F (selected:=selected))) : Option (Address F (selected:=selected)) :=
  match p.var with
  | .inl (.inl _) => none
  | .inl (.inr ⟨d,x⟩) => some ⟨(d,p.pos),.site x p.val⟩
  | .inr k => if p.pos=(!p.val) then some ⟨k,.request p.val⟩ else none

private theorem decode_encode (a : Address F (selected:=selected)) : decode F (encode F a)=some a := by
  rcases a with ⟨⟨d,h⟩,⟨x,b⟩|⟨b⟩⟩ <;> simp [decode,encode]

private theorem injective : Function.Injective (encode F (selected:=selected)) :=
  fun a b eq => Option.some.inj ((decode_encode F a).symm.trans ((congrArg (decode F) eq).trans (decode_encode F b)))

variable (rule : (k : Channel F (selected:=selected)) → Rule (Position F k))

def Auxiliary (p q : Pin (Var F (selected:=selected))) := ∃ k, ∃ u v : End (Position F k),
  encode F ⟨k,u⟩=p ∧ encode F ⟨k,v⟩=q ∧ Wire (rule k) u v

private theorem atSource {k : Channel F (selected:=selected)} {u : End (Position F k)} {q}
    (e : Auxiliary F rule (encode F ⟨k,u⟩) q) :
    ∃ v, encode F ⟨k,v⟩=q ∧ Wire (rule k) u v := by
  obtain ⟨l,u',v,eq,far,link⟩ := e
  cases injective F eq
  exact ⟨v,far,link⟩

theorem matching : Matching (Auxiliary F rule) := by
  constructor
  · rintro p q ⟨k,u,v,a,b,e⟩
    exact ⟨k,v,u,b,a,(ruleMatching _).sym e⟩
  · rintro p q t ⟨k,u,v,rfl,rfl,e⟩ f
    obtain ⟨w,rfl,g⟩ := atSource F rule f
    rw [(ruleMatching _).unique e g]
  · rintro p ⟨k,u,v,rfl,eq,e⟩
    cases injective F eq
    exact (ruleMatching _).noLoop _ e

theorem oneWire : OneWire (Auxiliary F rule) := by
  rintro p q t ⟨⟨d,h⟩,u,v,rfl,rfl,e⟩ f
  cases u with
  | site x b =>
    obtain ⟨w,rfl,g⟩ := atSource F rule (k:=(d,h)) (u:=.site x (!b)) f
    obtain ⟨y,rfl,rfl⟩ := parallelEnds e g
    exact ⟨rfl,rfl⟩
  | request a =>
    obtain ⟨k,u,v,eq,_,_⟩ := f
    have bad := (decode_encode F ⟨k,u⟩).symm.trans (congrArg (decode F) eq)
    cases a <;> simp [encode,decode,Pin.otherVal] at bad

noncomputable def requestTag (k : Channel F (selected:=selected)) : Nat :=
  match rule k with
  | .inequalities _ _ => 0
  | .request _ want => CirclePorts.pairTag ((complementary F k.1).val k.2) (protectedPair F k.1 (!want))

theorem preserve {p q} (e : Auxiliary F rule p q) :
    pinTag F (requestTag F rule) p=pinTag F (requestTag F rule) q := by
  obtain ⟨⟨d,h⟩,u,v,rfl,rfl,edge⟩ := e
  cases t : rule (d,h) with
  | inequalities rel m =>
    rw [t] at edge
    cases u <;> cases v <;> simp_all [Wire,encode,pinTag]
  | request pick want =>
    rw [t] at edge
    cases u <;> cases v <;> simp_all [Wire,encode,pinTag,requestTag]

variable {G : SimpleGraph X} (C : Partial G (Fin 6))

def Free (k : Channel F (selected:=selected)) (x : Position F k) : Prop :=
  ∀ (j : O) (n : Fin (2*F.half j+1)) (a : Fin 4), selected j →
    k.1.val≠j → GenuineLinks.Carries F k.1.val (Residual.protect a) → GenuineLinks.Carries F j (Residual.protect a) →
    C.colour (F.site k.1.val x) (F.site j n)≠some (Residual.protect ((complementary F k.1).val k.2))

theorem freePosition (sites : ∀ k x, Uses (rule k) x → Free F C k x) {p q}
    (e : Auxiliary F rule p q) : FreePosition F C p := by
  obtain ⟨⟨d,h⟩,u,v,rfl,_,edge⟩ := e
  cases u with
  | site x b => exact sites (d,h) x (used edge)
  | request a => trivial

def Obeys : Rule S → (S → Bool) → Prop
  | .inequalities edge _, label => ∀ x y, edge x y → label x≠label y
  | .request pick want, label => ∃ a, label (pick a)=want

def labelOf (value : Var F (selected:=selected) → Bool) (d : Doubles F selected)
    (x : Fin (2*F.half d.val+1)) := value (.inl (.inr ⟨d,x⟩))

/-- The Boolean assignment to the shared network enforces both kinds of
physical instructions. A request uses its own truth value to choose a site. -/
theorem obeys (value : Var F (selected:=selected) → Bool)
    (valid : ∀ p q, Auxiliary F rule p q → ¬(value p.var=p.val ∧ value q.var=q.val))
    (k : Channel F (selected:=selected)) : Obeys (rule k) (labelOf F value k.1) := by
  obtain ⟨d,h⟩ := k
  let k := (d,h)
  have edge (u v : End (Position F k)) (yes : Wire (rule k) u v) :=
    valid (encode F ⟨k,u⟩) (encode F ⟨k,v⟩) ⟨k,u,v,rfl,rfl,yes⟩
  cases eq : rule (d,h) with
  | inequalities rel m =>
    intro x y exy same
    let b := labelOf F value d x
    apply edge (.site x b) (.site y b)
    · simpa only [k,eq,Wire,and_true] using (show rel x y ∧ b=b from ⟨exy,rfl⟩)
    · exact ⟨rfl,same.symm⟩
  | request pick want =>
    let a := value (.inr k)
    refine ⟨a,by_contra fun ne => ?_⟩
    have other : labelOf F value d (pick a)=(!want) := by cases want <;> simp_all
    apply edge (.request a) (.site (pick a) (!want))
    · simp [k,eq,Wire]
    · exact ⟨rfl,other⟩

variable (long : ∀ i : Singles F selected, 5≤2*F.half i.val+1)
variable (frames : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
variable (issued : ∀ d : Doubles F selected, Fin 2 → Option (WindowSelection.PairOn F long d))

/-- All geometric double programmes and true links satisfied by the same
choice of physical representatives and labels. -/
structure Solution where
  rep : Singles F selected → Sites F (selected:=selected)
  value : Var F (selected:=selected) → Bool
  belongs : ∀ i, (rep i).1=i ∧ selectedAt (F:=F) (long:=long) rep (physicalSite F long (rep i))=some i.val
  separate : ∀ i j, i≠j → physicalSite F long (rep i)≠physicalSite F long (rep j)
  avoids : ∀ d k p, issued d k=some p → ¬((∃ i, rep i=p.first) ∧ ∃ j, rep j=p.second)
  terminals : ∀ u h, (∃ i, rep i=u) → value (terminalVar F (u,h))=true
  genuine : ∀ p q, CirclePorts.Wire (incidence F long C frames (Channel F (selected:=selected)))
      (CirclePorts.Present (incidence F long C frames (Channel F (selected:=selected)))
        (selectedAt (F:=F) (long:=long) rep)) p q →
    ¬(value p.var=p.val ∧ value q.var=q.val)
  programmes : ∀ k, Obeys (rule k) (labelOf F value k.1)

open scoped Classical

/-- To select the single sites and solve all label constraints it suffices
to specify local matchings or two-site requests in physically free positions,
and the at-most-two exclusions of each double. -/
theorem selectPrograms [Fintype X] [DecidableEq X] [Fintype O] (mc : Maximum C)
    (noFive : G.CliqueFree 5) (no33 : ¬Nonempty (K33Subdivision G))
    (sites : ∀ k x, Uses (rule k) x → Free F C k x) :
    Nonempty (Solution F rule C long frames issued) := by
  obtain ⟨rep,value,belongs,apart,clear,tips,all⟩ := selectActual F long C frames (requestTag F rule)
    mc noFive no33 issued (Auxiliary F rule) (matching F rule) (oneWire F rule)
    (freePosition F rule C sites) (preserve F rule)
  exact ⟨⟨rep,value,belongs,apart,clear,tips,fun p q edge => all p q (.inl edge),
    obeys F rule value (fun p q edge => all p q (.inr edge))⟩⟩

#print axioms PlanarTotal.Closure.AuxiliaryPrograms.matching
#print axioms PlanarTotal.Closure.AuxiliaryPrograms.oneWire
#print axioms PlanarTotal.Closure.AuxiliaryPrograms.preserve
#print axioms PlanarTotal.Closure.AuxiliaryPrograms.freePosition
#print axioms PlanarTotal.Closure.AuxiliaryPrograms.selectPrograms

end PlanarTotal.Closure.AuxiliaryPrograms
