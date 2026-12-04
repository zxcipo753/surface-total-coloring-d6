module

public import Closure.IncidenceTable
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace PlanarTotal.Closure.SingleFamily

open SimpleGraph MaximalKempe GenuineLinks RimRotation RotateBlank PortSelection

variable {X O : Type*} {G : SimpleGraph X} (F : Family X (Fin 6) O) {selected : O → Prop}
variable (long : ∀ i : Singles F selected, 5≤2*F.half i.val+1)

abbrev DoubleSites := (d : Doubles F selected) × Fin (2*F.half d.val+1)
abbrev Variables (T : Type*) := ((Sites F (selected:=selected) × Fin 3) ⊕ DoubleSites F (selected:=selected)) ⊕ T

def singleDir (i : Singles F selected) := finSuccAboveEquiv (protectedHue F i)

def protectedPair (d : Doubles F selected) : Bool ↪ Fin 4 :=
  ⟨fun p => pair F d (if p then 1 else 0),by
    intro p q eq
    have e := (pair F d).injective eq
    cases p <;> cases q <;> simp_all⟩

theorem remainingHues (a b : Fin 4) (ab : a≠b) :
    ∃ h k : Fin 4, h≠k ∧ h≠a ∧ h≠b ∧ k≠a ∧ k≠b := by
  exact (by decide +kernel : ∀ a b : Fin 4, a≠b → ∃ h k : Fin 4, h≠k ∧ h≠a ∧ h≠b ∧ k≠a ∧ k≠b) a b ab

noncomputable def complementary (d : Doubles F selected) :
    {e : Bool ↪ Fin 4 // ∀ b c, e b≠protectedPair F d c} := by
  have diff : protectedPair F d false≠protectedPair F d true := fun eq =>
    Bool.false_ne_true ((protectedPair F d).injective eq)
  have existsE : ∃ e : Bool ↪ Fin 4, ∀ b c, e b≠protectedPair F d c := by
    obtain ⟨h,k,hk,ha,hb,ka,kb⟩ := remainingHues _ _ diff
    let e : Bool ↪ Fin 4 := ⟨fun u => if u then k else h,by
      intro u v eq; cases u <;> cases v <;> simp_all⟩
    exact ⟨e,fun b c => by cases b <;> cases c <;> simp_all [e]⟩
  exact ⟨existsE.choose,existsE.choose_spec⟩

def singleEntry (u : Sites F (selected:=selected)) (h : Fin 3) : CirclePorts.Entry X O :=
  ⟨physicalSite F long u,u.1.val,(singleDir F u.1 h).val,protectedHue F u.1⟩

noncomputable def doubleEntry (u : DoubleSites F (selected:=selected)) (h b : Bool) : CirclePorts.Entry X O :=
  ⟨F.site u.1.val u.2,u.1.val,(complementary F u.1).val h,protectedPair F u.1 b⟩

variable {T : Type*}
def terminalVar : (Sites F (selected:=selected) × Fin 3) ↪ Variables F (selected:=selected) T :=
  ⟨fun u => .inl (.inl u),fun _ _ e => Sum.inl.inj (Sum.inl.inj e)⟩

noncomputable def reads (p : Pin (Variables F (selected:=selected) T)) : Option (CirclePorts.Entry X O) :=
  match p.var with
  | .inl (.inl (u,h)) => if p.pos=false ∧ p.val=true then some (singleEntry F long u h) else none
  | .inl (.inr u) => some (doubleEntry F u p.pos p.val)
  | .inr _ => none

theorem rowCases (p : Pin (Variables F (selected:=selected) T)) (k) (read : reads F long p=some k) :
    (∃ u h, p=tip (terminalVar F (u,h)) ∧ k=singleEntry F long u h) ∨
    ∃ u : DoubleSites F, ∃ h b, p=⟨.inl (.inr u),h,b⟩ ∧ k=doubleEntry F u h b := by
  rcases p with ⟨⟨⟨⟨u,h⟩⟩|⟨w⟩⟩|⟨r⟩,p,b⟩
  · change (if p=false ∧ b=true then some _ else none)=some k at read
    split at read
    · rename_i yes
      obtain ⟨rfl,rfl⟩ := yes
      exact Or.inl ⟨u,h,rfl,(Option.some.inj read).symm⟩
    · simp at read
  · exact Or.inr ⟨w,p,b,rfl,(Option.some.inj read).symm⟩
  · simp [reads] at read

theorem rowFacts (p : Pin (Variables F (selected:=selected) T)) (t) (read : reads F long p=some t) :
    selected t.owner ∧ (∃ k, F.site t.owner k=t.site) ∧ Carries F t.owner (Residual.protect t.label) := by
  rcases rowCases F long p t read with ⟨u,h,_,rfl⟩|⟨u,h,b,_,rfl⟩
  · exact ⟨u.1.property.1,⟨_,rfl⟩,carriesProtected F u.1⟩
  · exact ⟨u.1.property.1,⟨_,rfl⟩,carriesPair F u.1 _⟩

private theorem singleKey {u w : Sites F (selected:=selected)} (same : u.1.val=w.1.val)
    (point : physicalSite F long u=physicalSite F long w) : u=w := by
  obtain ⟨i,x⟩ := u; obtain ⟨j,y⟩ := w
  have eq : i=j := Subtype.ext same
  subst j
  exact congrArg (Sigma.mk i) ((index F long i).injective ((F.site i.val).injective point))

private theorem doubleKey {u w : DoubleSites F (selected:=selected)} (same : u.1.val=w.1.val)
    (point : F.site u.1.val u.2=F.site w.1.val w.2) : u=w := by
  obtain ⟨i,x⟩ := u; obtain ⟨j,y⟩ := w
  have eq : i=j := Subtype.ext same
  subst j
  exact congrArg (Sigma.mk i) ((F.site i.val).injective point)

theorem positionKey {p q : Pin (Variables F (selected:=selected) T)} {i j}
    (ri : reads F long p=some i) (rj : reads F long q=some j) (point : i.site=j.site)
    (owner : i.owner=j.owner) (hue : i.hue=j.hue) : p.var=q.var ∧ p.pos=q.pos ∧ (i.label=j.label → p.val=q.val) := by
  rcases rowCases F long p i ri with ⟨u,h,rfl,rfl⟩|⟨u,h,b,rfl,rfl⟩ <;>
    rcases rowCases F long q j rj with ⟨w,k,rfl,rfl⟩|⟨w,k,c,rfl,rfl⟩
  · obtain rfl := singleKey F long owner point
    have eq : h=k := (singleDir F u.1).injective (Subtype.ext hue)
    subst k; exact ⟨rfl,rfl,fun _ => rfl⟩
  · exact False.elim (distinctTypes F u.1 w.1 owner)
  · exact False.elim (distinctTypes F w.1 u.1 owner.symm)
  · obtain rfl := doubleKey F owner point
    exact ⟨rfl,(complementary F u.1).val.injective hue,fun eq => (protectedPair F u.1).injective eq⟩

variable (C : Partial G (Fin 6))
variable (frames : ∀ i, Frame C (F.site i) (F.first i) (F.second i))

def OffLink (h : Fin 4) (x y : X) := C.colour x y=some (Residual.protect h) ∧ ∀ i, ¬OnRim (F.site i) x y

/-- The genuine incidence table of the actual family. Its variables consist
of three terminals for each single site, one Boolean variable per double
site, and an arbitrary type reserved for the auxiliary requests. -/
noncomputable def incidence (T : Type*) : CirclePorts.Incidence (Variables F (selected:=selected) T) X O where
  read := reads F long
  carries x i := ∃ n, F.site i n=x
  palette i a := Carries F i (Residual.protect a)
  occurs e := (rowFacts F long _ _ e).2.1
  labelOccurs e := (rowFacts F long _ _ e).2.2
  disjoint := by
    rintro x i j a ⟨n,hn⟩ ⟨m,hm⟩ ai aj
    by_contra ne; exact F.colourDisjoint ne (hn.trans hm.symm) ai aj
  keyUnique := by
    intro p q i j eth end' site hue label
    obtain ⟨_,⟨n,hn⟩,ai⟩ := rowFacts F long _ _ eth
    obtain ⟨_,⟨m,hm⟩,aj⟩ := rowFacts F long _ _ end'
    have same : i.owner=j.owner := by
      by_contra ne; exact F.colourDisjoint ne (hn.trans (site.trans hm.symm)) ai (label ▸ aj)
    obtain ⟨v,pos,value⟩ := positionKey F long eth end' site same hue
    cases p; cases q; congr
    exact value label
  localPos := by
    intro p i j left right
    rcases rowCases F long p i left with ⟨u,h,rfl,rfl⟩|⟨u,h,b,rfl,rfl⟩
    · simp [tip,terminalVar,Pin.otherVal,reads] at right
    · change some (doubleEntry F u h (!b))=some j at right
      obtain rfl := Option.some.inj right
      exact ⟨rfl,rfl⟩
  ownerPos := by
    intro p q i j a b s o h
    have key := positionKey F long a b s o h
    exact ⟨key.1,key.2.1⟩
  link := OffLink F C
  matching h := ⟨fun {x y} e => ⟨(C.symmetric y x).trans e.1,fun i on => e.2 i (onSymm on)⟩,
    fun e f => C.proper e.1 f.1,fun x e => (C.supported e.1).ne rfl⟩
  freeHue := by
    rintro h x y i ⟨edge,off⟩ ⟨k,rfl⟩ own
    exact off i ((frames i).covers k y (own.elim (fun e => .inl (e ▸ edge)) (fun e => .inr (e ▸ edge))))

/-- Read the single terminal data from the constructed physical incidence
table, including single-terminal identity and physical interpretation of all
nonempty rows. -/
noncomputable def actualTable (T : Type*) : Table F long C (incidence F long C frames T) where
  variableAt := terminalVar F
  label := singleDir F
  reads _ _ := rfl
  tipOnly := by
    intro k p t var read
    rcases rowCases F long p t read with ⟨u,h,rfl,_⟩|⟨u,h,b,rfl,_⟩
    · exact congrArg tip var
    · cases var
  real _ _ := rowFacts F long _ _
  links _ _ _ := Iff.rfl

#print axioms PlanarTotal.Closure.SingleFamily.incidence
#print axioms PlanarTotal.Closure.SingleFamily.actualTable

end PlanarTotal.Closure.SingleFamily
