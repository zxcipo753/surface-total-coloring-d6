module

public import PortSelection

@[expose] public section

/- Physical links in the four protected colours. Several circles can pass
through a graph vertex, so surviving labels at its different pins cannot
initially be treated as a single binary variable. -/
namespace PlanarTotal.CirclePorts

open PlanarTotal.PortSelection

abbrev Hue := Fin 4

def pairTag (h a : Hue) : Nat := h.val ^^^ a.val

theorem tagRules :
    (∀ h k a b : Hue, h ≠ k → a ≠ b → h ≠ a → h ≠ b → k ≠ a → k ≠ b →
      pairTag h a = pairTag k b) ∧
    (∀ h k a : Hue, pairTag h a = pairTag k a → h = k) := by
  constructor
  · intro h k a b
    fin_cases h <;> fin_cases k <;> fin_cases a <;> fin_cases b <;> decide +kernel
  · decide +kernel

private theorem twoPairs :
    ∀ h a b c d : Hue, a ≠ b → c ≠ d → h ≠ a → h ≠ b → h ≠ c → h ≠ d →
      a=c ∨ a=d ∨ b=c ∨ b=d := by decide +kernel

structure Entry (X O : Type*) where
  site : X
  owner : O
  hue : Hue
  label : Hue

variable {V X O : Type*}

structure Incidence (V X O : Type*) where
  read : Pin V → Option (Entry X O)
  carries : X → O → Prop
  palette : O → Hue → Prop
  occurs : ∀ {p k}, read p = some k → carries k.site k.owner
  labelOccurs : ∀ {p k}, read p = some k → palette k.owner k.label
  disjoint : ∀ {x a b h}, carries x a → carries x b → palette a h → palette b h → a = b
  keyUnique : ∀ {p q i j}, read p = some i → read q = some j →
    i.site=j.site → i.hue=j.hue → i.label=j.label → p=q
  localPos : ∀ {p i j}, read p = some i → read p.otherVal = some j → i.site=j.site ∧ i.hue=j.hue
  ownerPos : ∀ {p q i j}, read p = some i → read q = some j →
    i.site=j.site → i.owner=j.owner → i.hue=j.hue → p.var=q.var ∧ p.pos=q.pos
  link : Hue → X → X → Prop
  matching : ∀ h, Matching (link h)
  freeHue : ∀ {h x y o}, link h x y → carries x o → ¬palette o h

def Double (I : Incidence V X O) (o : O) := ∃ a b, a ≠ b ∧ I.palette o a ∧ I.palette o b

/-- At an end of an actual link, at most one double circle can occur. -/
theorem uniqueDouble (I : Incidence V X O) {h x y o u} (e : I.link h x y)
    (co : I.carries x o) (cu : I.carries x u) (do' : Double I o) (du : Double I u) : o=u := by
  obtain ⟨a,b,ab,ha,hb⟩ := do'
  obtain ⟨c,d,cd,hc,hd⟩ := du
  have fo := I.freeHue e co
  have fu := I.freeHue e cu
  rcases twoPairs h a b c d ab cd (fun eq => fo (eq ▸ ha)) (fun eq => fo (eq ▸ hb))
    (fun eq => fu (eq ▸ hc)) (fun eq => fu (eq ▸ hd)) with ac|ad|bc|bd
  · exact I.disjoint co cu ha (ac ▸ hc)
  · exact I.disjoint co cu ha (ad ▸ hd)
  · exact I.disjoint co cu hb (bc ▸ hc)
  · exact I.disjoint co cu hb (bd ▸ hd)

def Present (I : Incidence V X O) (choice : X → Option O) (k : Entry X O) :=
  choice k.site = some k.owner ∨ (choice k.site = none ∧ Double I k.owner)

def Wire (I : Incidence V X O) (keep : Entry X O → Prop) (p q : Pin V) :=
  ∃ i j, I.read p = some i ∧ I.read q = some j ∧
    keep i ∧ keep j ∧ i.owner ≠ j.owner ∧ i.hue = j.hue ∧ i.label = j.label ∧ I.link i.hue i.site j.site

theorem genuineMatching (I : Incidence V X O) (keep : Entry X O → Prop) :
    Matching (Wire I keep) where
  sym := by
    rintro p q ⟨i,j,ri,rj,ki,kj,ne,h,l,e⟩
    exact ⟨j,i,rj,ri,kj,ki,ne.symm,h.symm,l.symm,h ▸ (I.matching _).sym e⟩
  unique := by
    rintro p q r ⟨i,j,ri,rj,_,_,_,h,l,e⟩ ⟨i',k,ri',rk,_,_,_,h',l',f⟩
    have eq := Option.some.inj (ri.symm.trans ri')
    subst i'
    exact I.keyUnique rj rk ((I.matching _).unique e f) (h.symm.trans h') (l.symm.trans l')
  noLoop := by
    rintro p ⟨i,j,ri,rj,_,_,ne,_⟩
    have eq := Option.some.inj (ri.symm.trans rj)
    exact ne (congrArg Entry.owner eq)

/-- Selecting at most one single at a physical site leaves one actual remote
position per direction. Different labels can have different static owners. -/
theorem selectedOneWire (I : Incidence V X O) (choice : X → Option O) :
    OneWire (Wire I (Present I choice)) := by
  rintro p q r ⟨i,j,ri,rj,_,kj,_,h,_,e⟩ ⟨i',k,ri',rk,_,kk,_,h',_,f⟩
  obtain ⟨site,hue⟩ := I.localPos ri ri'
  rw [←site,←hue] at f
  have ends := (I.matching _).unique e f
  have hueEnds := h.symm.trans (hue.trans h')
  apply I.ownerPos rj rk ends _ hueEnds
  have left := I.occurs rj
  have right := I.occurs rk
  rw [←ends] at right
  have back := (I.matching _).sym e
  rcases kj with sj | ⟨nj,dj⟩ <;> rcases kk with sk | ⟨nk,dk⟩
  · rw [←ends] at sk
    exact Option.some.inj (sj.symm.trans sk)
  · rw [←ends,sj] at nk
    contradiction
  · rw [←ends,nj] at sk
    contradiction
  · exact uniqueDouble I back left right dj dk

/-- Virtual inequalities and binary-choice requests may use a hue position
only where its genuine direction is free at both possible values. -/
theorem addFreeWires {A B : Pin V → Pin V → Prop} (a : OneWire A) (b : OneWire B)
    (free : ∀ {p q r}, A p q → ¬B p.otherVal r) :
    OneWire (fun p q => A p q ∨ B p q) := by
  rintro p q r (l|l) (h|h)
  · exact a l h
  · exact False.elim (free l h)
  · apply False.elim
    apply free h
    simpa [Pin.otherVal] using l
  · exact b l h

#print axioms PlanarTotal.CirclePorts.tagRules
#print axioms PlanarTotal.CirclePorts.uniqueDouble
#print axioms PlanarTotal.CirclePorts.genuineMatching
#print axioms PlanarTotal.CirclePorts.selectedOneWire
#print axioms PlanarTotal.CirclePorts.addFreeWires

end PlanarTotal.CirclePorts
