module

public import Closure.FullDirections
public import Closure.DoubleExclusions
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

@[expose] public section

namespace PlanarTotal.Closure.OptionDirections

open SimpleGraph Finset PartDensity
variable {W I X D : Type*}

/-- A single option is one actual position on an odd circle of length at least
five. Different circles carrying the same unprotected hue are disjoint. -/
structure SingleRims (G : SimpleGraph X) (owner : W → I) (m : I → Nat) where
  option : ∀ i, Fin (2*m i+5) ↪ W
  belongs : ∀ i k, owner (option i k)=i
  all : ∀ i w, owner w=i → ∃ k, option i k=w
  site : W → X
  simple : ∀ i, Function.Injective (fun k => site (option i k))
  edge : ∀ i k, G.Adj (site (option i k)) (site (option i (k+1)))
  outerHue : I → Bool
  apart : ∀ i j, i≠j → outerHue i=outerHue j → ∀ k l, site (option i k)≠site (option j l)

variable {G : SimpleGraph X} {owner : W → I} {m : I → Nat} (R : SingleRims G owner m)

def SingleRims.physical (i : I) : Fin (2*m i+5) ↪ X := ⟨_,R.simple i⟩

def SingleRims.pentagon (i : I) (five : 2*m i+5=5) : Fin 5 ↪ X :=
  (finCongr five.symm).toEmbedding.trans (R.physical i)

theorem castNext {a b : Nat} [NeZero a] [NeZero b] (eq : a=b) (j : Fin a) :
    Fin.cast eq (j+1)=Fin.cast eq j+1 := by subst b; rfl

theorem SingleRims.pentEdge (i : I) (five : 2*m i+5=5) (k : Fin 5) :
    G.Adj (R.pentagon i five k) (R.pentagon i five (k+1)) := by
  change G.Adj (R.site (R.option i (Fin.cast five.symm k))) (R.site (R.option i (Fin.cast five.symm (k+1))))
  rw [castNext]; exact R.edge _ _

theorem SingleRims.siteHueUnique {u v : W} (same : R.site u=R.site v) (hue : R.outerHue (owner u)=R.outerHue (owner v)) :
    u=v := by
  obtain ⟨k,hk⟩ := R.all (owner u) u rfl
  by_cases eq : owner u=owner v
  · obtain ⟨l,hl⟩ := R.all (owner u) v eq.symm
    have actual : R.site (R.option (owner u) k)=R.site (R.option (owner u) l) := by rw [hk,hl,same]
    exact hk.symm.trans ((congrArg (R.option (owner u)) (R.simple _ actual)).trans hl)
  · obtain ⟨l,hl⟩ := R.all (owner v) v rfl
    exact False.elim (R.apart _ _ eq hue k l (by rw [hk,hl,same]))

variable [Fintype W] [DecidableEq W] [DecidableEq I]

omit [DecidableEq W] in
theorem SingleRims.partLength (R : SingleRims G owner m) (i : I) : lengthOf owner i=2*m i+5 := by
  let e (k : Fin (2*m i+5)) : ↑(fibre univ owner i) :=
    ⟨R.option i k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,R.belongs i k⟩⟩
  have onto : Function.Surjective e := by
    intro w
    obtain ⟨k,hk⟩ := R.all _ w.val (Finset.mem_filter.mp w.property).2
    exact ⟨k,Subtype.ext hk⟩
  have inj : Function.Injective e := fun _ _ h => (R.option i).injective (congrArg Subtype.val h)
  simpa [lengthOf] using (Fintype.card_congr (Equiv.ofBijective e ⟨inj,onto⟩)).symm

omit [Fintype W] [DecidableEq W] in
private theorem active_le_one (route : W → Fin 3 → Option W) {v : W} {h : Fin 3}
    (only : ∀ k, k≠h → route v k=none) : (active route v).card≤1 := by
  apply Finset.card_le_one_iff.mpr
  have eq {k} (hk : k∈active route v) : k=h := by
    by_contra no
    simp [active,only k no] at hk
  intro a b ha hb; exact (eq ha).trans (eq hb).symm

private def neighbourhood (j : Fin (2*m i+5)) : Finset (Fin (2*m i+5)) := {j-1,j,j+1}

omit [DecidableEq I] in
private theorem threeSites (i : I) (j : Fin (2*m i+5)) : (neighbourhood j).card=3 := by
  have forward (k : Fin (2*m i+5)) : k≠k+1 := (show (cycleGraph (2*m i+5)).Adj k (k+1) by rw [cycleGraph_adj]; right; abel).ne
  have one : j-1≠j := fun eq => forward (j-1) (by rw [sub_add_cancel]; exact eq)
  have two : j-1≠j+1 := by
    intro eq
    have degree := cycleGraph_degree_three_le (v:=j)
    rw [cycleGraph_degree_two_le] at degree; simp [eq] at degree
  simp [neighbourhood,one,two,forward]

private def Touches (E : Exclusions owner D) (i : I) := ∃ v d, owner v=i ∧ E.atDouble v=some d

/-- Inputs left to the original-graph geometry. Each blocked pentagon supplies
a single cyclic window of three sites. The full-direction input is a collection
of actual links or coincidences on specified rims, without a target-length bound. -/
structure LocalRoutes (J : SimpleGraph W) (R : SingleRims G owner m) (E : Exclusions owner D) where
  route : W → Fin 3 → Option W
  cover : ∀ d : J.Dart, (∃ k, s(d.fst,d.snd)∈E.pairs k) ∨ ∃ h, route d.fst h=some d.snd
  atContact : ∀ v d, E.atDouble v=some d → ∃ h, ∀ k, k≠h → route v k=none
  oneDouble : ∀ i, 2*m i+5=5 → ∀ u v d e, owner u=i → owner v=i →
    E.atDouble u=some d → E.atDouble v=some e → d=e
  window : ∀ i, 2*m i+5=5 → (∃ v d, owner v=i ∧ E.atDouble v=some d) →
    ∃ j : Fin (2*m i+5), ∀ l, (l=j-1 ∨ l=j ∨ l=j+1) →
      ∃ h, ∀ k, k≠h → route (R.option i l) k=none
  classify : ∀ i (five : 2*m i+5=5), (¬∃ v d, owner v=i ∧ E.atDouble v=some d) → ∀ h,
    Full owner route i h → ∀ v, owner v=i → ∀ w, route v h=some w →
    FullDirection (G:=G) (R.pentagon i five) (R.physical (owner w)) (R.site v) (R.site w)

variable {J : SimpleGraph W} [DecidableRel J.Adj] {E : Exclusions owner D}

omit [DecidableRel J.Adj] in
/-- Construct the local direction and degree data on all single parts from the
actual finite rim system and its two explicit exclusions per double. -/
theorem physicalGeometry (routes : LocalRoutes J R E) (noFive : G.CliqueFree 5)
    (no33 : ¬Nonempty (K33Subdivision G)) : ∃ P : Geometry J owner X, P.site=R.site := by
  classical
  let met (i : I) := decide (Touches E i)
  have touched (i : I) (yes : met i=true) : Touches E i := of_decide_eq_true yes
  have untouched (i : I) (no : met i=false) : ¬Touches E i := of_decide_eq_false no
  refine ⟨⟨R.site,R.outerHue,(fun _ _ hs hc => R.siteHueUnique hs hc),routes.route,E.neighbours,
    ?_,?_,?_,met,?_,?_,?_,?_⟩,rfl⟩
  · intro d
    exact (routes.cover d).imp (E.neighbour_iff _ _).mpr id
  · intro v
    cases hd : E.atDouble v with
    | none =>
      have cap := Finset.card_filter_le (univ : Finset (Fin 3)) (fun k => (routes.route v k).isSome=true)
      simpa [Exclusions.neighbours,hd,active] using cap
    | some d =>
      obtain ⟨h,only⟩ := routes.atContact _ _ hd
      have one := active_le_one routes.route only
      have two := E.atMostTwo v
      omega
  · intro i
    rw [R.partLength]
    by_cases z : m i=0
    · left; omega
    · right; omega
  · intro i five yes
    obtain ⟨j,block⟩ := routes.window i ((R.partLength i).symm.trans five) (touched i yes)
    let B := (neighbourhood j).map (R.option i)
    refine ⟨B,?_,?_,?_⟩
    · intro w hw; obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,R.belongs _ _⟩
    · simp [B,threeSites]
    · intro w hw; obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hw
      obtain ⟨h,only⟩ := block k (by simpa [neighbourhood] using hk)
      exact active_le_one routes.route only
  · intro i five yes
    obtain ⟨u,d,who,hu⟩ := (touched i yes)
    exact E.twoInPart i d (fun v hv e he => routes.oneDouble i ((R.partLength i).symm.trans five) v u e d hv who he hu)
  · intro i _ no v who
    have absent : ¬Touches E i := untouched i no
    cases hd : E.atDouble v with
    | none => simp [Exclusions.neighbours,hd]
    | some d => exact False.elim (absent ⟨v,d,who,hd⟩)
  · intro i five no h full v who w edge
    have kind := routes.classify i ((R.partLength i).symm.trans five) (untouched i no) h full v who w edge
    rw [R.partLength]
    exact fullDirectionTarget (by omega) ⟨m (owner w)+2,by omega⟩ _ _ (R.pentEdge _ _) (R.edge _)
      noFive no33 kind

/-- Independent options in the ordinary conflict graph, with both forbidden
subgraphs interpreted in the graph that contains the physical circles. -/
theorem physicalTransversal [Fintype I] (routes : LocalRoutes J R E) (noFive : G.CliqueFree 5)
    (no33 : ¬Nonempty (K33Subdivision G)) :
    ∃ rep : I → W, (∀ i, owner (rep i)=i) ∧ ∀ i j, i≠j → ¬J.Adj (rep i) (rep j) := by
  obtain ⟨P,_⟩ := physicalGeometry R routes noFive no33
  exact optionTransversal P

#print axioms PlanarTotal.Closure.OptionDirections.physicalGeometry
#print axioms PlanarTotal.Closure.OptionDirections.physicalTransversal

end PlanarTotal.Closure.OptionDirections
