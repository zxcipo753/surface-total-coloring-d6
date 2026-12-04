module

public import Closure.PartDensity

@[expose] public section

namespace PlanarTotal.Closure.OptionDirections

open Finset SimpleGraph PartDensity
variable {W I X : Type*} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
variable (J : SimpleGraph W) [DecidableRel J.Adj] (owner : W → I)

def active (route : W → Fin 3 → Option W) (w : W) :=
  univ.filter (fun h => (route w h).isSome)

def Full (route : W → Fin 3 → Option W) (i : I) (h : Fin 3) : Prop :=
  ∀ v, owner v=i → ∃ z, route v h=some z

/-- The local data on single-circle options. An ordinary direction has at most one
terminal partner. Distinct raw explanations of the same conflict may name the same
neighbour. Extra exclusions use the actual neighbours they prohibit. -/
structure Geometry (X : Type*) where
  site : W → X
  outerHue : I → Bool
  uniqueSite : ∀ u v, site u=site v → outerHue (owner u)=outerHue (owner v) → u=v
  route : W → Fin 3 → Option W
  extra : W → Finset W
  cover : ∀ d : J.Dart, d.snd∈extra d.fst ∨ ∃ h, route d.fst h=some d.snd
  localSlots : ∀ v, (active route v).card+(extra v).card≤3
  lengths : ∀ i, lengthOf owner i=5 ∨ 7≤lengthOf owner i
  meetsDouble : I → Bool
  blocked : ∀ i, lengthOf owner i=5 → meetsDouble i=true →
    ∃ B⊆fibre univ owner i, 3≤B.card ∧ ∀ w∈B, (active route w).card≤1
  twoExtras : ∀ i, lengthOf owner i=5 → meetsDouble i=true →
    ∑ w∈fibre univ owner i, (extra w).card≤2
  noExtras : ∀ i, lengthOf owner i=5 → meetsDouble i=false → ∀ w, owner w=i → extra w=∅
  fullTarget : ∀ i, lengthOf owner i=5 → meetsDouble i=false → ∀ h, Full owner route i h →
    ∀ v, owner v=i → ∀ w, route v h=some w →
      8≤lengthOf owner (owner w) ∨ (site v=site w ∧ 7≤lengthOf owner (owner w))

variable {J owner} (P : Geometry J owner X)

private noncomputable def direction (d : J.Dart) : Fin 3 := by
  classical exact if yes : ∃ h, P.route d.fst h=some d.snd then yes.choose else 0

omit [Fintype I] [DecidableRel J.Adj] in
private theorem genuine {i : I} (five : lengthOf owner i=5) (plain : P.meetsDouble i=false)
    (d : J.Dart) (start : owner d.fst=i) : P.route d.fst (direction P d)=some d.snd := by
  classical
  have yes : ∃ h, P.route d.fst h=some d.snd := (P.cover d).resolve_left (by simp [P.noExtras _ five plain _ start])
  simpa [direction,yes] using yes.choose_spec

omit [Fintype I] in
private theorem degreeBound (v : W) : J.degree v ≤ (active P.route v).card+(P.extra v).card := by
  classical
  let A := (active P.route v).image (fun h => (P.route v h).getD v)
  have incl : J.neighborFinset v ⊆ A ∪ P.extra v := by
    intro w hw
    let d : J.Dart := ⟨(v,w),(J.mem_neighborFinset _ _).mp hw⟩
    rcases P.cover d with e | ⟨h,hh⟩
    · exact Finset.mem_union_right _ e
    · change P.route v h=some w at hh
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨h,by simp [active,hh],by simp [hh]⟩)
  have a : A.card ≤ (active P.route v).card := Finset.card_image_le
  have upper := (Finset.card_le_card incl).trans (Finset.card_union_le _ _)
  change (J.neighborFinset v).card≤_; omega

omit [Fintype I] in
private theorem cheap {i : I} (five : lengthOf owner i=5) (met : P.meetsDouble i=true) :
    (fibre univ (source J owner) i).card ≤ 12 := by
  classical
  let A := fibre univ owner i
  let D := fibre univ (source J owner) i
  obtain ⟨B,inc,three,fixed⟩ := P.blocked i five met
  have loose (w : W) : (active P.route w).card ≤ 3 := by
    simpa [active] using Finset.card_filter_le (univ : Finset (Fin 3)) (fun h => (P.route w h).isSome=true)
  have ins := Finset.sum_le_sum (s:=B) (fun w hw => fixed w hw)
  have outs := Finset.sum_le_sum (s:=A\B) (fun w _ => loose w)
  have split := Finset.sum_sdiff inc (f:=fun w => (active P.route w).card)
  have card := Finset.card_sdiff_add_card_eq_card inc
  have nA : A.card=5 := five
  simp only [Finset.sum_const,smul_eq_mul,Nat.mul_one] at ins outs
  change (A\B).card+B.card=A.card at card
  change (∑ w∈A\B, (active P.route w).card)+(∑ w∈B, (active P.route w).card) = ∑ w∈A, (active P.route w).card at split
  have nine : ∑ w∈A, (active P.route w).card ≤ 9 := by omega
  have small := P.twoExtras i five met
  have per := Finset.sum_le_sum (s:=A) (fun w _ => degreeBound P w)
  rw [Finset.sum_add_distrib] at per
  have total : D.card ≤ ∑ w∈A, J.degree w := by
    have eq : D.card = ∑ w∈A, (fibre D (fun d : J.Dart => d.fst) w).card :=
      Finset.card_eq_sum_card_fiberwise (fun d hd => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hd).2⟩)
    rw [eq]
    apply Finset.sum_le_sum
    intro v _
    rw [←J.dart_fst_fiber_card_eq_degree]
    apply Finset.card_le_card
    intro d hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hd).2⟩
  change ∑ w∈A, (P.extra w).card≤2 at small
  change D.card≤12; omega

private noncomputable def bucket (i : I) (h : Fin 3) := fibre (fibre univ (source J owner) i) (direction P) h

omit [Fintype I] in
private theorem bucketData {i : I} (five : lengthOf owner i=5) (plain : P.meetsDouble i=false)
    {h : Fin 3} {d : J.Dart} (hd : d∈bucket P i h) :
    owner d.fst=i ∧ P.route d.fst h=some d.snd := by
  obtain ⟨src,eq⟩ := Finset.mem_filter.mp hd
  have who : owner d.fst=i := (Finset.mem_filter.mp src).2
  exact ⟨who,eq ▸ genuine P five plain d who⟩

omit [Fintype I] in
private theorem bucketInject {i : I} (five : lengthOf owner i=5) (plain : P.meetsDouble i=false)
    (h : Fin 3) : Set.InjOn (fun (d : J.Dart) => d.fst) (↑(bucket P i h) : Set _) := by
  intro a ha b hb same
  obtain ⟨_,da⟩ := bucketData P five plain ha
  obtain ⟨_,db⟩ := bucketData P five plain hb
  change a.fst=b.fst at same
  rw [same] at da
  exact SimpleGraph.Dart.ext _ _ (Prod.ext same (Option.some.inj (da.symm.trans db)))

private noncomputable def charge (d : J.Dart) : Bool := by
  classical exact decide (lengthOf owner (owner d.fst)=5 ∧ P.meetsDouble (owner d.fst)=false ∧
    Full owner P.route (owner d.fst) (direction P d))

omit [Fintype I] [DecidableRel J.Adj] in
private theorem chargedTarget {d : J.Dart} (paid : charge P d=true) :
    8≤lengthOf owner (owner d.snd) ∨ (P.site d.fst=P.site d.snd ∧ 7≤lengthOf owner (owner d.snd)) := by
  classical
  obtain ⟨five,plain,all⟩ := (of_decide_eq_true paid :
    lengthOf owner (owner d.fst)=5 ∧ P.meetsDouble (owner d.fst)=false ∧ Full owner P.route _ _)
  exact P.fullTarget _ five plain _ all d.fst rfl d.snd (genuine P five plain d rfl)

/-- Two unprotected hues allow at most one other single option at a physical site. -/
theorem otherAtSite {A B : Type*} (site : A → B) (colour : A → Bool)
    (unique : ∀ u v, site u=site v → colour u=colour v → u=v) {x y z : A}
    (xz : site x=site z) (yz : site y=site z) (nx : x≠z) (ny : y≠z) : x=y := by
  have a : colour x≠colour z := fun eq => nx (unique _ _ xz eq)
  have b : colour y≠colour z := fun eq => ny (unique _ _ yz eq)
  apply unique _ _ (xz.trans yz.symm)
  have bool : ∀ a b c : Bool, a≠c → b≠c → a=b := by decide
  exact bool _ _ _ a b

omit [Fintype I] in
private theorem sevenCapacity {i : I} (seven : lengthOf owner i=7) :
    (fibre (univ.filter (fun d : J.Dart => charge P d=true)) (target J owner) i).card ≤ 7 := by
  let D := fibre (univ.filter (fun d : J.Dart => charge P d=true)) (target J owner) i
  have info {d : J.Dart} (hd : d∈D) : owner d.snd=i ∧ P.site d.fst=P.site d.snd := by
    obtain ⟨paid,endAt⟩ := Finset.mem_filter.mp hd
    change owner d.snd=i at endAt
    have cases := chargedTarget P (Finset.mem_filter.mp paid).2
    rw [endAt,seven] at cases; exact ⟨endAt,cases.resolve_left (by decide) |>.1⟩
  have limit : D.card≤(fibre univ owner i).card := by
    apply Finset.card_le_card_of_injOn (fun d : J.Dart => d.snd)
    · intro d hd; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(info hd).1⟩
    · intro a ha b hb eq
      obtain ⟨_,sa⟩ := info ha
      obtain ⟨_,sb⟩ := info hb
      change a.snd=b.snd at eq
      exact SimpleGraph.Dart.ext _ _ (Prod.ext (otherAtSite P.site (P.outerHue ∘ owner) P.uniqueSite (eq ▸ sa) sb (eq ▸ a.adj.ne) b.adj.ne) eq)
  exact limit.trans seven.le

omit [Fintype I] in
/-- Produce the part-density controls from physical single options, the
two unprotected hues, the blocked neighbourhood and the full-direction alternatives. -/
theorem controlsExist (P : Geometry J owner X) : Nonempty (Controls J owner) := by
  classical
  refine ⟨⟨direction P,charge P,P.lengths,?_,?_,fun i hi => (sevenCapacity P hi).trans (by decide)⟩⟩
  · intro i five
    by_cases met : P.meetsDouble i=true
    · exact Or.inl (cheap P five met)
    have plain : P.meetsDouble i=false := by simpa using met
    right; intro h
    let A := fibre univ owner i
    let D := bucket P i h
    have lands {d : J.Dart} (hd : d∈D) : d.fst∈A :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(bucketData P five plain hd).1⟩
    have inject := bucketInject P five plain h
    have size : D.card ≤ A.card := Finset.card_le_card_of_injOn (fun d : J.Dart => d.fst) (fun _ => lands) inject
    by_cases all : Full owner P.route i h
    · right
      refine ⟨size.trans five.le,?_⟩
      intro d hd
      obtain ⟨who,_⟩ := bucketData P five plain hd
      have dirEq := (Finset.mem_filter.mp hd).2
      simp [charge,who,dirEq,five,plain,all]
    · left
      unfold Full at all
      push Not at all
      obtain ⟨v,who,dead⟩ := all
      have subset {d : J.Dart} (hd : d∈D) : d.fst∈A.erase v := by
        refine Finset.mem_erase.mpr ⟨?_,lands hd⟩
        intro eq; exact dead d.snd (eq ▸ (bucketData P five plain hd).2)
      have strict := Finset.card_le_card_of_injOn (fun d : J.Dart => d.fst) (fun _ => subset) inject
      have remove := Finset.card_erase_add_one (s:=A) (a:=v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,who⟩)
      change A.card=5 at five; change D.card≤4; omega
  · intro d paid
    rcases chargedTarget P paid with length | ⟨_,length⟩ <;> exact (by dsimp [target]; omega)

omit [Fintype I] in
theorem Geometry.subcubic (P : Geometry J owner X) (v : W) : J.degree v≤3 :=
  (degreeBound P v).trans (P.localSlots v)

/-- An independent transversal for the conflict graph constructed from these
local option hypotheses. Global density and subcubicity are derived. -/
theorem optionTransversal (P : Geometry J owner X) :
    ∃ rep : I → W, (∀ i, owner (rep i)=i) ∧ ∀ i j, i≠j → ¬J.Adj (rep i) (rep j) :=
  controlsTransversal J owner (controlsExist P).some P.subcubic

#print axioms PlanarTotal.Closure.OptionDirections.controlsExist
#print axioms PlanarTotal.Closure.OptionDirections.optionTransversal

end PlanarTotal.Closure.OptionDirections
