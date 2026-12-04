module

public import TriangleRefill

@[expose] public section

namespace PlanarTotal.RimRotation

open PlanarTotal.MaximalKempe PlanarTotal.TriangleRefill
variable {V K : Type*} {G : SimpleGraph V} {k : ℕ}

/-- A cyclic ordering anchored immediately after its prospective blank.
Offsets zero and one are the two matchings of the complementary even path. -/
def index (k : ℕ) (offset : Bool) (i : Fin k) (endpoint : Bool) : Fin (2*k+1) :=
  ⟨2*i.val+offset.toNat+endpoint.toNat, by have := i.isLt; cases offset <;> cases endpoint <;> (simp only [Bool.toNat_false,Bool.toNat_true]; omega)⟩

private theorem uniquePort (off : Bool) {i j : Fin k} {a b : Bool}
    (h : index k off i a = index k off j b) : i=j ∧ a=b := by
  have eq := congrArg Fin.val h
  change 2*i.val + off.toNat + a.toNat = 2*j.val + off.toNat + b.toNat at eq
  cases a <;> cases b <;> simp_all <;> first | apply Fin.ext; omega | omega

def arc (site : Fin (2*k+1) ↪ V) (off : Bool) (p : Fin k × Bool) : V×V :=
  (site (index k off p.1 p.2), site (index k off p.1 (!p.2)))

theorem arcInj (site : Fin (2*k+1) ↪ V) (off : Bool) : Function.Injective (arc site off) := by
  intro p q eq
  obtain ⟨i,b⟩ := uniquePort off (site.injective (congrArg Prod.fst eq))
  exact Prod.ext i b

def layer (site : Fin (2*k+1) ↪ V) (off : Bool) : Finset (V×V) :=
  Finset.univ.map ⟨arc site off,arcInj site off⟩

theorem leg {site : Fin (2*k+1) ↪ V} {off : Bool} {x y : V} :
    (x,y) ∈ layer site off ↔ ∃ i e, site (index k off i e)=x ∧ site (index k off i (!e))=y := by
  simp only [layer,Finset.mem_map,Finset.mem_univ,true_and,Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨i,e⟩,eq⟩
    exact ⟨i,e,congrArg Prod.fst eq,congrArg Prod.snd eq⟩
  · rintro ⟨i,e,h,l⟩
    exact ⟨(i,e),Prod.ext h l⟩

theorem reflect {site : Fin (2*k+1) ↪ V} {off : Bool} {x y : V}
    (e : (x,y) ∈ layer site off) : (y,x) ∈ layer site off := by
  obtain ⟨i,p,h₁,h₂⟩ := leg.mp e
  exact leg.mpr ⟨i,!p,h₂,by simpa using h₁⟩

private theorem uniqueEnd {site : Fin (2*k+1) ↪ V} {off : Bool} {x y z : V}
    (e : (x,y) ∈ layer site off) (f : (x,z) ∈ layer site off) : y=z := by
  obtain ⟨i,p,h,l⟩ := leg.mp e
  obtain ⟨j,q,h',l'⟩ := leg.mp f
  obtain ⟨rfl,rfl⟩ := uniquePort off (site.injective (h.trans h'.symm))
  exact l.symm.trans l'

theorem disjointLegs {site : Fin (2*k+1) ↪ V} {x y : V}
    (e : (x,y) ∈ layer site false) (f : (x,y) ∈ layer site true) : False := by
  obtain ⟨i,p,h,l⟩ := leg.mp e
  obtain ⟨j,q,h',l'⟩ := leg.mp f
  have a := congrArg Fin.val (site.injective (h.trans h'.symm))
  have b := congrArg Fin.val (site.injective (l.trans l'.symm))
  cases p <;> cases q <;> simp [index] at a b <;> omega

private theorem legCount (site : Fin (2*k+1) ↪ V) (off : Bool) : (layer site off).card=2*k := by
  simp [layer,Fintype.card_prod,Nat.mul_comm]

def start (k : ℕ) : Fin (2*k+1) := 0
def finish (k : ℕ) : Fin (2*k+1) := ⟨2*k,by omega⟩

private theorem omitStart (site : Fin (2*k+1) ↪ V) (y : V) : (site (start k),y) ∉ layer site true := by
  rintro e
  obtain ⟨i,p,h,_⟩ := leg.mp e
  have eq := congrArg Fin.val (site.injective h)
  cases p <;> simp [index,start] at eq

private theorem omitFinish (site : Fin (2*k+1) ↪ V) (y : V) : (site (finish k),y) ∉ layer site false := by
  rintro e
  obtain ⟨i,p,h,_⟩ := leg.mp e
  have eq := congrArg Fin.val (site.injective h)
  have := i.isLt
  cases p <;> simp [index,finish] at eq <;> omega

private noncomputable def addLayer (C : Partial G K) (site : Fin (2*k+1) ↪ V) (off : Bool) (a : K)
    (edges : ∀ {x y}, (x,y) ∈ layer site off → G.Adj x y) (free : ∀ i, Missing C (site i) a) : Partial G K := by
  classical
  refine { colour := fun x y => if (x,y) ∈ layer site off then some a else C.colour x y
           symmetric := ?_, supported := ?_, proper := ?_ }
  · intro x y
    by_cases on : (x,y) ∈ layer site off
    · simp [on,reflect on]
    · have back : (y,x) ∉ layer site off := fun e => on (reflect e)
      simp [on,back,C.symmetric x y]
  · intro x y c eq
    split at eq
    · exact edges (by assumption)
    · exact C.supported eq
  · intro x y z c e f
    split at e <;> split at f <;> rename_i hy hz
    · exact uniqueEnd hy hz
    · obtain ⟨i,p,h,_⟩ := leg.mp hy
      exact False.elim (free (index k off i p) z (by simpa only [h,Option.some.inj e] using f))
    · obtain ⟨i,p,h,_⟩ := leg.mp hz
      exact False.elim (free (index k off i p) y (by simpa only [h,Option.some.inj f] using e))
    · exact C.proper e f

private theorem layerWeight [Fintype V] (C : Partial G K) (site : Fin (2*k+1) ↪ V) (off : Bool)
    (a : K) (edges) (free) (blank : ∀ {x y}, (x,y) ∈ layer site off → C.colour x y = none) (w : K → ℕ) :
    weight (addLayer C site off a edges free) w = weight C w + 2*k*w a := by
  classical
  have pt (e : V×V) : ((addLayer C site off a edges free).colour e.1 e.2).elim 0 w =
      (C.colour e.1 e.2).elim 0 w + (if e∈layer site off then w a else 0) := by
    rcases e with ⟨x,y⟩
    by_cases on : (x,y)∈layer site off
    · simp [addLayer,on,blank on]
    · simp [addLayer,on]
  simp only [weight,pt,Finset.sum_add_distrib]
  simp [legCount]

structure Cleared (C : Partial G K) (site : Fin (2*k+1) ↪ V) (a b : K) : Prop where
  edges : ∀ f {x y}, (x,y) ∈ layer site f → G.Adj x y
  closure : G.Adj (site (finish k)) (site (start k))
  blank : ∀ f {x y}, (x,y) ∈ layer site f → C.colour x y = none
  atClosure : C.colour (site (finish k)) (site (start k)) = none
  missing : ∀ i, Missing C (site i) a ∧ Missing C (site i) b

/-- For any ordering around an odd rim, fill its two alternating matchings
and expose the prescribed pair at the closing blank. All other edges have
their old colours. Every weight, hence every ranked colour count, has the
same increment for either orientation and anchor. -/
theorem realizeRotation [Fintype V] [DecidableEq V] (C : Partial G K) (site : Fin (2*k+1) ↪ V)
    (a b : K) (ab : a≠b) (cut : Cleared C site a b) :
    ∃ D : Partial G K,
      Assigned D (site (finish k)) (site (start k)) a b ∧
      (∀ x y, D.colour x y =
        if (x,y) ∈ layer site true then some b else
        if (x,y) ∈ layer site false then some a else C.colour x y) ∧
      ∀ w, weight D w = weight C w + 2*k*(w a + w b) := by
  classical
  let A := addLayer C site false a (cut.edges false) (fun i => (cut.missing i).1)
  have mb (i : Fin (2*k+1)) : Missing A (site i) b := by
    intro y hit
    by_cases on : (site i,y) ∈ layer site false
    · simp [A,addLayer,on,ab] at hit
    · exact (cut.missing i).2 y (by simpa [A,addLayer,on] using hit)
  let D := addLayer A site true b (cut.edges true) mb
  have eval (x y) : D.colour x y =
      if (x,y) ∈ layer site true then some b else
      if (x,y) ∈ layer site false then some a else C.colour x y := by
    by_cases u : (x,y) ∈ layer site true <;> by_cases v : (x,y) ∈ layer site false <;> simp [D,A,addLayer,u,v]
  have ms : (site (finish k), site (start k)) ∉ layer site true :=
    fun on => omitStart site _ (reflect on)
  have blank := cut.atClosure
  refine ⟨D,⟨cut.closure,?_,?_,?_⟩,eval,?_⟩
  · rw [eval]
    simp [ms,omitFinish,blank]
  · intro y hit
    rw [eval] at hit
    by_cases on : (site (finish k),y) ∈ layer site true
    · simp [on,ab.symm] at hit
    · exact (cut.missing _).1 y (by simpa [on,omitFinish] using hit)
  · intro y hit
    rw [eval] at hit
    by_cases on : (site (start k),y) ∈ layer site false
    · simp [on,omitStart,ab] at hit
    · exact (cut.missing _).2 y (by simpa [on,omitStart] using hit)
  · intro w
    have rest {x y} (on : (x,y) ∈ layer site true) : A.colour x y=none := by
      have other : (x,y) ∉ layer site false := fun e => disjointLegs e on
      simp [A,addLayer,other,cut.blank _ on]
    rw [show weight D w = _ from layerWeight A site true b _ _ rest w,
      show weight A w = _ from layerWeight C site false a _ _ (cut.blank false) w,Nat.mul_add]
    omega

#print axioms PlanarTotal.RimRotation.realizeRotation

end PlanarTotal.RimRotation
