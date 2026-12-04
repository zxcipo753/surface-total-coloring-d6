module

public import Mathlib.Tactic
public import Mathlib.Logic.Relation

@[expose] public section

/- Two possible values and two positions for constraints at each variable. An
external edge forbids choosing both incident values. The static network may
include alternatives at a shared physical site. Only the live constraints
need a unique remote position at each local position. -/
namespace PlanarTotal.PortSelection

open Relation

structure Literal (V : Type*) where
  var : V
  val : Bool
  deriving DecidableEq

structure Pin (V : Type*) where
  var : V
  pos : Bool
  val : Bool
  deriving DecidableEq

variable {V : Type*}

def Literal.flip (x : Literal V) : Literal V := ⟨x.var, !x.val⟩
def Pin.lit (p : Pin V) : Literal V := ⟨p.var,p.val⟩
def Pin.otherVal (p : Pin V) : Pin V := ⟨p.var,p.pos,!p.val⟩
def Pin.otherPos (p : Pin V) : Pin V := ⟨p.var,!p.pos,p.val⟩
def Pin.turn (p : Pin V) : Pin V := ⟨p.var,!p.pos,!p.val⟩

@[simp] theorem flip_flip (x : Literal V) : x.flip.flip = x := by cases x; simp [Literal.flip]
@[simp] theorem turn_turn (p : Pin V) : p.turn.turn = p := by cases p; simp [Pin.turn]
@[simp] theorem lit_otherVal (p : Pin V) : p.otherVal.lit = p.lit.flip := rfl
@[simp] theorem lit_turn (p : Pin V) : p.turn.lit = p.lit.flip := rfl

structure Matching {P : Type*} (E : P → P → Prop) : Prop where
  sym : ∀ {p q}, E p q → E q p
  unique : ∀ {p q r}, E p q → E p r → q = r
  noLoop : ∀ p, ¬ E p p

/-- A trace starts and ends with an external link. At an intermediate
variable it changes both the constraint position and the value. -/
inductive Trace (E : Pin V → Pin V → Prop) : Pin V → Pin V → Prop
  | edge {p q} : E p q → Trace E p q
  | snoc {p q r} : Trace E p q → E q.turn r → Trace E p r

private theorem subtrace {E F : Pin V → Pin V → Prop} (le : ∀ {p q}, E p q → F p q)
    {p q} (t : Trace E p q) : Trace F p q := by
  induction t with
  | edge a => exact .edge (le a)
  | snoc _ a ih => exact .snoc ih (le a)

private theorem prepend {E : Pin V → Pin V → Prop} {x y p q} (link : E x y)
    (t : Trace E p q) (meet : p = y.turn) : Trace E x q := by
  induction t with
  | edge e => exact .snoc (.edge link) (meet ▸ e)
  | snoc _ e ih => exact .snoc ih e

theorem reverseTrace {E : Pin V → Pin V → Prop} (m : Matching E) {p q}
    (t : Trace E p q) : Trace E q p := by
  induction t with
  | edge e => exact .edge (m.sym e)
  | snoc _ e ih => exact prepend (m.sym e) ih (by simp)

/-- An odd alternating walk written from both ends towards its centre. -/
private def oddWalk {P : Type*} (R S : P → P → Prop) : Nat → P → P → Prop
  | 0, x, y => R x y
  | n+1, x, y => ∃ u v, R x u ∧ oddWalk S R n u v ∧ R v y

private theorem appendOdd {P : Type*} (n : Nat) {R S : P → P → Prop} {x y z w}
    (t : oddWalk R S n x y) (a : S y z) (b : R z w) : oddWalk R S (n+1) x w := by
  induction n generalizing R S x y z w with
  | zero => exact ⟨y,z,t,a,b⟩
  | succ n ih =>
    obtain ⟨u,v,l,mid,r⟩ := t
    exact ⟨u,z,l,ih mid r a,b⟩

private theorem oddOpen {P : Type*} (n : Nat) {R S : P → P → Prop} (mr : Matching R)
    (ms : Matching S) (x : P) : ¬oddWalk R S n x x := by
  induction n generalizing R S x with
  | zero => exact mr.noLoop x
  | succ n ih =>
    rintro ⟨u,v,hu,mid,hv⟩
    have h := mr.unique hu (mr.sym hv)
    subst v
    exact ih ms mr u mid

private def internal (p q : Pin V) := p.turn = q
private theorem internalMatching : Matching (internal (V:=V)) where
  sym := by intro p q h; change q.turn = p; change p.turn = q at h; rw [←h, turn_turn]
  unique := by intro p q r h k; exact h.symm.trans k
  noLoop := by
    rintro ⟨v,i,b⟩ h
    have t := congrArg Pin.pos h
    cases i <;> contradiction

/-- No pin traces back to itself, including in unbounded networks. -/
theorem traceIrreflexive {E : Pin V → Pin V → Prop} (m : Matching E) (p : Pin V) : ¬Trace E p p := by
  have convert {x y} (t : Trace E x y) : ∃ n, oddWalk E internal n x y := by
    induction t with
    | edge e => exact ⟨0,e⟩
    | @snoc q r tail e ih =>
      obtain ⟨n,h⟩ := ih
      exact ⟨n+1,appendOdd n h (show internal q q.turn from rfl) e⟩
  intro t
  obtain ⟨n,h⟩ := convert t
  exact oddOpen n m internalMatching p h

/-- A terminal has no outgoing external link after an internal turn. -/
def Terminal (E : Pin V → Pin V → Prop) (p : Pin V) := ∀ q, ¬E p.turn q

private theorem endLink {E : Pin V → Pin V → Prop} (m : Matching E) {p q} (t : Trace E p q) : ∃ a, E q a := by
  cases t with
  | edge e => exact ⟨_,m.sym e⟩
  | snoc _ e => exact ⟨_,m.sym e⟩

private theorem uniqueStart {E : Pin V → Pin V → Prop} (m : Matching E) {p q r}
    (left : Trace E p q) (right : Trace E r q) (hp : Terminal E p) (hr : Terminal E r) : p = r := by
  induction left generalizing r with
  | @edge q e =>
    cases right with
    | edge f => exact m.unique (m.sym e) (m.sym f)
    | @snoc z _ prior f =>
      have eq := m.unique (m.sym e) (m.sym f)
      obtain ⟨s,link⟩ := endLink m prior
      have h : p.turn = z := by rw [eq, turn_turn]
      exact False.elim (hp s (h ▸ link))
  | @snoc z q prior e ih =>
    cases right with
    | edge f =>
      have eq := m.unique (m.sym f) (m.sym e)
      obtain ⟨s,link⟩ := endLink m prior
      have h : r.turn = z := by rw [eq, turn_turn]
      exact False.elim (hr s (h ▸ link))
    | @snoc y _ t f =>
      have same := m.unique (m.sym e) (m.sym f)
      have eq := congrArg Pin.turn same
      simp only [turn_turn] at eq
      subst y
      exact ih t hr

/-- A single terminal per direction can receive at most one terminal conflict. -/
theorem terminalPartnerUnique {E : Pin V → Pin V → Prop} (m : Matching E) {p q r}
    (hq : Terminal E q) (hr : Terminal E r) (a : Trace E p q) (b : Trace E p r) : q = r :=
  uniqueStart m (reverseTrace m a) (reverseTrace m b) hq hr

def Arc (D : Pin V → Pin V → Prop) (a b : Literal V) : Prop :=
  ∃ p q, p.lit = a ∧ q.lit = b.flip ∧ D p q

/-- Live edges from both values of a position have the same remote position. -/
def OneWire (D : Pin V → Pin V → Prop) :=
  ∀ {p q r}, D p q → D p.otherVal r → q.var = r.var ∧ q.pos = r.pos

private theorem mirror {E D : Pin V → Pin V → Prop} (m : Matching E)
    (le : ∀ {p q}, D p q → E p q) (regular : OneWire D) {p q r}
    (a : D p q) (b : D p.otherVal r) : r = q.otherVal := by
  obtain ⟨hv,hi⟩ := regular a b
  have diff : q.val ≠ r.val := by
    intro eq
    have qr : q = r := by cases q; cases r; simp_all
    subst r
    have bad := m.unique (m.sym (le a)) (m.sym (le b))
    have badVal := congrArg Pin.val bad
    cases p with | mk v i t => cases t <;> contradiction
  cases q with | mk v i x => cases r with | mk w j y => cases x <;> cases y <;> simp_all [Pin.otherVal]

private theorem exitCases {p q : Pin V} (h : q.lit = p.lit.flip) : q = p.turn ∨ q = p.otherVal := by
  cases p with | mk v i x => cases q with | mk w j y =>
    cases i <;> cases j <;> cases x <;> cases y <;> simp_all [Pin.lit, Literal.flip, Pin.turn, Pin.otherVal]

/-- A directed implication walk either cancels completely or is represented
by an alternating trace in the original network. A return along the same
wire removes the last implication and the new implication together. -/
theorem normalize {E D : Pin V → Pin V → Prop} (m : Matching E)
    (le : ∀ {p q}, D p q → E p q) (dsym : ∀ {p q}, D p q → D q p) (regular : OneWire D)
    {a b : Literal V} (walk : ReflTransGen (Arc D) a b) :
    a = b ∨ ∃ p q, p.lit = a ∧ q.lit = b.flip ∧ Trace E p q := by
  have strong {s t : Literal V} (path : ReflTransGen (Arc D) s t) :
      s = t ∨ ∃ p q, p.lit = s ∧ q.lit = t.flip ∧ Trace D p q := by
    induction path with
    | refl => exact Or.inl rfl
    | @tail mid last _ step ih =>
      obtain ⟨i,j,si,sj,edge⟩ := step
      rcases ih with same | ⟨p,q,sp,sq,tr⟩
      · exact Or.inr ⟨i,j,si.trans same.symm,sj,.edge edge⟩
      have hinge : i.lit = q.lit.flip := by rw [sq, flip_flip, si]
      rcases exitCases hinge with turn | retrace
      · exact Or.inr ⟨p,j,sp,sj,.snoc tr (turn ▸ edge)⟩
      · subst i
        cases tr with
        | edge prev =>
          have eq := mirror m le regular (dsym prev) edge
          have back := congrArg (fun u : Pin V => u.lit.flip) eq
          simp only [sj, flip_flip, lit_otherVal] at back
          exact Or.inl (sp.symm.trans back.symm)
        | @snoc z _ prior prev =>
          have eq := mirror m le regular (dsym prev) edge
          have atZ := congrArg Pin.lit eq
          simp only [sj, lit_otherVal, lit_turn, flip_flip] at atZ
          exact Or.inr ⟨_,z,sp,atZ.symm,prior⟩
  rcases strong walk with e | ⟨p,q,x,y,t⟩
  · exact Or.inl e
  · exact Or.inr ⟨p,q,x,y,subtrace le t⟩

structure Tags {T : Type*} (tag : Pin V → T) (E : Pin V → Pin V → Prop) : Prop where
  edge : ∀ {p q}, E p q → tag p = tag q
  turn : ∀ p, tag p = tag p.turn
  separate : ∀ p, tag p ≠ tag p.otherPos

private theorem traceTag {T : Type*} {tag : Pin V → T} {E : Pin V → Pin V → Prop}
    (tags : Tags tag E) {p q} (path : Trace E p q) : tag p = tag q := by
  induction path with
  | edge e => exact tags.edge e
  | snoc _ e ih => exact ih.trans ((tags.turn _).trans (tags.edge e))

private theorem pin_of_tag {T : Type*} {tag : Pin V → T} {E : Pin V → Pin V → Prop}
    (tags : Tags tag E) {p q : Pin V} (h : p.lit = q.lit) (eq : tag p = tag q) : p = q := by
  have sameV := congrArg Literal.var h
  have sameB := congrArg Literal.val h
  cases p with | mk v i x =>
    cases q with | mk w j y =>
      change v = w at sameV
      change x = y at sameB
      subst w; subst y
      cases i <;> cases j <;> first | rfl | exact False.elim (tags.separate _ eq)

private theorem reverseReach {D : Pin V → Pin V → Prop} (dsym : ∀ {p q}, D p q → D q p)
    {a b} (path : ReflTransGen (Arc D) a b) : ReflTransGen (Arc D) b.flip a.flip := by
  induction path with
  | refl => exact .refl
  | tail _ edge ih =>
    obtain ⟨p,q,hp,hq,e⟩ := edge
    exact ih.head ⟨q,p,hq,(flip_flip _).symm ▸ hp,dsym e⟩

private theorem literalNe (a : Literal V) : a ≠ a.flip := by
  cases a with | mk v t => cases t <;> simp [Literal.flip]

/-- No literal forces its opposite. This derives the baseline consistency
from the geometry of the two positions. -/
theorem noSelf {T : Type*} {tag : Pin V → T} {E D : Pin V → Pin V → Prop}
    (m : Matching E) (tags : Tags tag E) (le : ∀ {p q}, D p q → E p q)
    (dsym : ∀ {p q}, D p q → D q p) (regular : OneWire D) (a : Literal V) :
    ¬ReflTransGen (Arc D) a a.flip := by
  intro path
  rcases normalize m le dsym regular path with same | ⟨p,q,hp,hq,tr⟩
  · exact literalNe _ same
  · rw [flip_flip] at hq
    have eq := pin_of_tag tags (hp.trans hq.symm) (traceTag tags tr)
    subst q
    exact traceIrreflexive m p tr

private def Compatible (D : Pin V → Pin V → Prop) (A : Literal V → Prop) :=
  ∀ a b, A a → A b → ¬ReflTransGen (Arc D) a b.flip

private theorem canAdd {D : Pin V → Pin V → Prop} (dsym : ∀ {p q}, D p q → D q p)
    (noSelfPath : ∀ a, ¬ReflTransGen (Arc D) a a.flip) {A : Literal V → Prop}
    (ok : Compatible D A) {l : Literal V} (safe : ∀ a, A a → ¬ReflTransGen (Arc D) a l.flip) :
    Compatible D (fun a => A a ∨ a = l) := by
  rintro a b (ha | rfl) (hb | rfl)
  · exact ok a b ha hb
  · exact safe a ha
  · intro h
    apply safe b hb
    simpa only [flip_flip] using reverseReach dsym h
  · exact noSelfPath _

/-- A consistent set of requests extends without assuming a model in advance. -/
private theorem completeRequests [Fintype V] {D : Pin V → Pin V → Prop}
    (dsym : ∀ {p q}, D p q → D q p) (noSelfPath : ∀ a, ¬ReflTransGen (Arc D) a a.flip)
    (asks : Literal V → Prop) (ok : Compatible D asks) :
    ∃ f : V → Bool, (∀ a, asks a → f a.var = a.val) ∧
      ∀ p q, D p q → ¬(f p.var = p.val ∧ f q.var = q.val) := by
  classical
  have extend (S : Finset V) : ∃ A : Literal V → Prop, (∀ l, asks l → A l) ∧
      Compatible D A ∧ ∀ v ∈ S, ∃ t, A ⟨v,t⟩ := by
    induction S using Finset.induction_on with
    | empty => exact ⟨asks,fun _ h => h,ok,by simp⟩
    | insert v s _ ih =>
      obtain ⟨A,sub,co,covers⟩ := ih
      have chooseV : ∃ b, ∀ a, A a → ¬ReflTransGen (Arc D) a (Literal.mk v b).flip := by
        by_cases force : ∃ a, A a ∧ ReflTransGen (Arc D) a ⟨v,true⟩
        · obtain ⟨a,ha,walk⟩ := force
          refine ⟨true,?_⟩
          intro b hb back
          have rev := reverseReach dsym back
          rw [flip_flip] at rev
          exact co a b ha hb (walk.trans rev)
        · exact ⟨false, fun a ha walk => force ⟨a,ha,walk⟩⟩
      obtain ⟨b,safe⟩ := chooseV
      refine ⟨fun l => A l ∨ l = ⟨v,b⟩,fun l h => Or.inl (sub l h),canAdd dsym noSelfPath co safe,?_⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hs
      · exact ⟨b,Or.inr rfl⟩
      · obtain ⟨u,h⟩ := covers w hs
        exact ⟨u,Or.inl h⟩
  obtain ⟨A,sub,co,all⟩ := extend Finset.univ
  choose f hf using fun v => all v (Finset.mem_univ _)
  have agree (a : Literal V) (ha : A a) : f a.var = a.val := by
    cases a with | mk v b =>
      change f v = b
      have h := hf v
      by_contra ne
      have eq : (⟨v,f v⟩ : Literal V) = (⟨v,b⟩ : Literal V).flip := by
        cases e : f v <;> cases b <;> simp_all [Literal.flip]
      exact co _ _ h ha (eq ▸ ReflTransGen.refl)
  refine ⟨f,fun a h => agree a (sub a h),?_⟩
  rintro p q e ⟨eqp,eqq⟩
  have ap : A p.lit := by change A ⟨p.var,p.val⟩; rw [←eqp]; exact hf _
  have aq : A q.lit := by change A ⟨q.var,q.val⟩; rw [←eqq]; exact hf _
  exact co _ _ ap aq (.single ⟨p,q,rfl,(flip_flip _).symm,e⟩)

/-- The active pin of a single-option direction. All external edges of that
direction's variable meet this same pin. -/
def tip (v : V) : Pin V := ⟨v,false,true⟩

/-- Two options conflict when terminals on them are joined by a static trace. -/
def Conflict {O I : Type*} (E : Pin V → Pin V → Prop) (owner : I → O) (vtx : I → V)
    (o u : O) := o ≠ u ∧ ∃ i j, owner i = o ∧ owner j = u ∧ Trace E (tip (vtx i)) (tip (vtx j))

/-- On any finite active network every independent selection of single
options extends simultaneously to all double-site and binary-request
variables. The theorem constructs one satisfying assignment for the live
constraints, even if the static network has incompatible alternatives. -/
theorem solveNetwork [Fintype V] {T O I : Type*} {tag : Pin V → T} {E D : Pin V → Pin V → Prop}
    (m : Matching E) (tags : Tags tag E) (le : ∀ {p q}, D p q → E p q)
    (dsym : ∀ {p q}, D p q → D q p) (regular : OneWire D)
    (owner : I → O) (vtx : I → V)
    (single : ∀ i {p q}, p.var = vtx i → E p q → p = tip (vtx i))
    (direction : ∀ i j, owner i = owner j → tag (tip (vtx i)) = tag (tip (vtx j)) → i=j)
    (selected : O → Prop)
    (indep : ∀ o u, selected o → selected u → ¬Conflict E owner vtx o u) :
    ∃ f : V → Bool, (∀ i, selected (owner i) → f (vtx i) = true) ∧
      ∀ p q, D p q → ¬(f p.var = p.val ∧ f q.var = q.val) := by
  let ask (a : Literal V) := ∃ i, selected (owner i) ∧ a = (tip (vtx i)).lit
  have ok : Compatible D ask := by
    rintro a b ⟨i,si,rfl⟩ ⟨j,sj,rfl⟩ path
    rcases normalize m le dsym regular path with same | ⟨p,q,hp,hq,trace⟩
    · have bad := congrArg Literal.val same
      contradiction
    · rw [flip_flip] at hq
      obtain ⟨s,first⟩ := endLink m (reverseTrace m trace)
      obtain ⟨u,last⟩ := endLink m trace
      have h₁ := single i (congrArg Literal.var hp) first
      have h₂ := single j (congrArg Literal.var hq) last
      subst p; subst q
      by_cases eq : owner i = owner j
      · have ij := direction i j eq (traceTag tags trace)
        subst j
        exact traceIrreflexive m _ trace
      · exact indep _ _ si sj ⟨eq,i,j,rfl,rfl,trace⟩
  obtain ⟨f,requests,safe⟩ := completeRequests dsym (noSelf m tags le dsym regular) ask ok
  exact ⟨f,fun i h => requests _ ⟨i,h,rfl⟩,safe⟩

#print axioms PlanarTotal.PortSelection.reverseTrace
#print axioms PlanarTotal.PortSelection.traceIrreflexive
#print axioms PlanarTotal.PortSelection.terminalPartnerUnique
#print axioms PlanarTotal.PortSelection.normalize
#print axioms PlanarTotal.PortSelection.noSelf
#print axioms PlanarTotal.PortSelection.solveNetwork

end PlanarTotal.PortSelection
