module

public import Closure.Transversal

@[expose] public section

namespace PlanarTotal.Closure.PartDensity

open Finset SimpleGraph Transversal

def fibre {X Y : Type*} [DecidableEq Y] (t : Finset X) (f : X → Y) (y : Y) :=
  t.filter (fun x => f x=y)

private theorem fibreMono {X Y : Type*} [DecidableEq Y] {s t : Finset X} (h : s⊆t)
    (f : X → Y) (y : Y) : fibre s f y ⊆ fibre t f y := fun _ hx =>
  Finset.mem_filter.mpr ⟨h (Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩

private theorem sumFibres {X Y : Type*} [DecidableEq Y] (d : Finset X) (S : Finset Y)
    (f : X → Y) (closed : ∀ x∈d, f x∈S) : ∑ i∈S, (fibre d f i).card = d.card :=
  (Finset.card_eq_sum_card_fiberwise closed).symm

private theorem groupCapacity {X W I : Type*} [Fintype W] [DecidableEq W] [DecidableEq I]
    (D : Finset X) (vertex : X → W) (c : W → I) (i : I) (m : Nat)
    (cap : ∀ w, (fibre D vertex w).card ≤ m) :
    (fibre D (c ∘ vertex) i).card ≤ m*(fibre univ c i).card := by
  let A := fibre D (c ∘ vertex) i
  have landed : ∀ x∈A, vertex x∈fibre univ c i := by
    intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  calc
    A.card = ∑ w∈fibre univ c i, (fibre A vertex w).card := (sumFibres _ _ _ landed).symm
    _ ≤ ∑ _w∈fibre univ c i, m := by
      apply Finset.sum_le_sum
      intro w _; exact (Finset.card_le_card (fibreMono (Finset.filter_subset _ _) _ _)).trans (cap w)
    _ = _ := by simp [Nat.mul_comm]

variable {W I : Type*} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
variable (J : SimpleGraph W) [DecidableRel J.Adj] (c : W → I)

def lengthOf (i : I) : Nat := (fibre univ c i).card
def source (d : J.Dart) : I := c d.fst
def target (d : J.Dart) : I := c d.snd
def kept (S : Finset I) : Finset J.Dart :=
  univ.filter (fun d => source J c d∈S ∧ target J c d∈S)

omit [DecidableEq W] [Fintype I] in
/-- The induced graph counts each retained directed incidence once. -/
private theorem keptCard (S : Finset I) :
    (kept J c S).card = 2*(J.induce (↑(partUnion c S) : Set W)).edgeFinset.card := by
  let t := partUnion c S
  let K := J.induce (↑t : Set W)
  have e : K.Dart ≃ (↑(kept J c S) : Type _) := {
    toFun := fun d => ⟨⟨(d.fst.val,d.snd.val),d.adj⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_partUnion c S _).mp d.fst.property,
        (mem_partUnion c S _).mp d.snd.property⟩⟩
    invFun := fun d => ⟨(⟨d.val.fst,(mem_partUnion c S _).mpr (Finset.mem_filter.mp d.property).2.1⟩,
      ⟨d.val.snd,(mem_partUnion c S _).mpr (Finset.mem_filter.mp d.property).2.2⟩),d.val.adj⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have h := Fintype.card_congr e
  rw [Fintype.card_coe,K.dart_card_eq_twice_card_edges] at h
  exact h.symm

/-- Local hypotheses for charging a pentagon direction. A cheap pentagon may
use its whole degree budget directly. For any other pentagon a direction has
at most four darts, or has at most five and every such dart may be charged.
Only charges into length seven need a separate incoming estimate. -/
structure Controls where
  dir : J.Dart → Fin 3
  charge : J.Dart → Bool
  lengths : ∀ i, lengthOf c i=5 ∨ 7≤lengthOf c i
  pent : ∀ i, lengthOf c i=5 →
    (fibre univ (source J c) i).card ≤ 12 ∨
    ∀ h : Fin 3, let D := fibre (fibre univ (source J c) i) dir h
      D.card≤4 ∨ (D.card≤5 ∧ ∀ d∈D, charge d=true)
  recipient : ∀ d, charge d=true → 5<lengthOf c (target J c d)
  seven : ∀ i, lengthOf c i=7 →
    (fibre (univ.filter (fun d => charge d=true)) (target J c) i).card≤15

omit [DecidableEq W] [Fintype I] in
private theorem pentBudget (P : Controls J c) (R : Finset J.Dart) (i : I) (hi : lengthOf c i=5) :
    5*(fibre R (source J c) i).card ≤
      60+(fibre (R.filter fun d => P.charge d=true) (source J c) i).card := by
  let A := fibre R (source J c) i
  let B := fibre (R.filter fun d => P.charge d=true) (source J c) i
  let U := fibre univ (source J c) i
  have sub : A ⊆ U := fibreMono (Finset.subset_univ _) _ _
  rcases P.pent i hi with cheap | directions
  · have := Finset.card_le_card sub; change U.card ≤ 12 at cheap
    change 5*A.card ≤ 60+B.card; omega
  have single (h : Fin 3) : 5*(fibre A P.dir h).card ≤ 20+(fibre B P.dir h).card := by
    have subh := fibreMono sub P.dir h
    have bound := Finset.card_le_card subh
    rcases directions h with lo | ⟨lo,paid⟩
    · change (fibre U P.dir h).card≤4 at lo; omega
    · change (fibre U P.dir h).card≤5 at lo
      have incl : fibre A P.dir h ⊆ fibre B P.dir h := by
        intro d hd
        obtain ⟨inA,dirEq⟩ := Finset.mem_filter.mp hd
        obtain ⟨inR,srcEq⟩ := Finset.mem_filter.mp inA
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨inR,paid d (subh hd)⟩,srcEq⟩,dirEq⟩
      have := Finset.card_le_card incl; omega
  have sum := Finset.sum_le_sum (s:=univ) (fun h _ => single h)
  rw [←Finset.mul_sum,Finset.sum_add_distrib,
    sumFibres A univ P.dir (fun _ _ => Finset.mem_univ _),
    sumFibres B univ P.dir (fun _ _ => Finset.mem_univ _)] at sum
  simpa [A,B] using sum

omit [Fintype I] in
private theorem atEnd (sub : ∀ w, J.degree w ≤ 3) (R : Finset J.Dart) (i : I) :
    (fibre R (source J c) i).card ≤ 3*lengthOf c i ∧
    (fibre R (target J c) i).card ≤ 3*lengthOf c i := by
  have tails (w : W) : (fibre univ (fun d : J.Dart => d.fst) w).card ≤ 3 :=
    (J.dart_fst_fiber_card_eq_degree w).le.trans (sub w)
  constructor
  · apply groupCapacity R (fun d => d.fst) c i 3
    intro w; exact (Finset.card_le_card (fibreMono (Finset.subset_univ _) _ _)).trans (tails w)
  · apply groupCapacity R (fun d => d.snd) c i 3
    intro w
    refine le_trans ?_ (tails w)
    apply Finset.card_le_card_of_injOn (fun (d : J.Dart) => d.symm)
    · intro d hd; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2⟩
    · intro a _ b _ h; simpa using congrArg SimpleGraph.Dart.symm h

omit [Fintype I] in
/-- The local direction lemma and incoming bounds imply the density inequality
simultaneously on *all* induced unions, including unions omitting a full target. -/
theorem everyUnion (P : Controls J c) (sub : ∀ w, J.degree w ≤ 3) (S : Finset I) :
    let t := partUnion c S
    2*(J.induce (↑t : Set W)).edgeFinset.card+18*S.card ≤ 6*t.card := by
  let R := kept J c S
  let B := R.filter (fun d => P.charge d=true)
  let o := fun i => (fibre R (source J c) i).card
  let p := fun i => (fibre B (source J c) i).card
  let q := fun i => (fibre B (target J c) i).card
  have inR {d : J.Dart} (h : d∈R) : source J c d∈S ∧ target J c d∈S :=
    (Finset.mem_filter.mp h).2
  have oo : ∑ i∈S, o i = R.card := sumFibres R S _ (fun _ h => (inR h).1)
  have pp : ∑ i∈S, p i = B.card := sumFibres B S _ (fun _ h => (inR (Finset.mem_filter.mp h).1).1)
  have qq : ∑ i∈S, q i = B.card := sumFibres B S _ (fun _ h => (inR (Finset.mem_filter.mp h).1).2)
  have nn : ∑ i∈S, lengthOf c i = (partUnion c S).card :=
    Finset.sum_card_fiberwise_eq_card_filter univ S c
  have each (i : I) : 5*o i + q i + 90 ≤ 30*lengthOf c i + p i := by
    rcases P.lengths i with pent | long
    · have empty : fibre B (target J c) i = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro d hd
        obtain ⟨hb,endAt⟩ := Finset.mem_filter.mp hd
        have far := P.recipient d (Finset.mem_filter.mp hb).2
        rw [endAt,pent] at far; omega
      have z : q i = 0 := by simp [q,empty]
      have cost : 5*o i ≤60+p i := pentBudget J c P R i pent
      omega
    · have smallO : o i ≤ 3*lengthOf c i := (atEnd J c sub R i).1
      by_cases eq : lengthOf c i=7
      · have cover : B ⊆ univ.filter (fun d => P.charge d=true) := by
          intro d hd; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hd).2⟩
        have cap : q i≤15 := (Finset.card_le_card (fibreMono cover _ _)).trans (P.seven i eq)
        omega
      · have cap : q i≤3*lengthOf c i := (atEnd J c sub B i).2
        omega
  have all := Finset.sum_le_sum (s:=S) (fun i _ => each i)
  simp only [Finset.sum_add_distrib, ←Finset.mul_sum, oo, pp, qq, nn, Finset.sum_const, smul_eq_mul] at all
  have edges : R.card = 2*(J.induce (↑(partUnion c S) : Set W)).edgeFinset.card := keptCard J c S
  dsimp; omega

/-- An independent transversal from local direction bounds on the original graph. -/
theorem controlsTransversal (P : Controls J c) (sub : ∀ w, J.degree w ≤ 3) :
    ∃ rep : I → W, (∀ i, c (rep i)=i) ∧ ∀ i j, i≠j → ¬J.Adj (rep i) (rep j) :=
  densityTransversal J c sub (everyUnion J c P sub)

#print axioms PlanarTotal.Closure.PartDensity.everyUnion
#print axioms PlanarTotal.Closure.PartDensity.controlsTransversal

end PlanarTotal.Closure.PartDensity
