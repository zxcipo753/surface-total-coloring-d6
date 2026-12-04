module

public import Closure.Carriers

@[expose] public section

namespace PlanarTotal.Closure.Chains

open Finset
variable {I W : Type*} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]

/-- Strip one vertex carrying a specified part label. -/
def block (c : W → I) (i : I) (f : Chain W) := boundaryOn (univ.filter (fun w => c w=i)) f

omit [Fintype W] in
private theorem commOn (s t : Finset W) (f : Chain W) :
    boundaryOn s (boundaryOn t f) = boundaryOn t (boundaryOn s f) := by
  induction s using Finset.induction_on with
  | empty => simp [boundaryOn]
  | @insert x s hx ih => simp [hx,ih,strip_boundaryOn]

private theorem blocks (c : W → I) (f : Chain W) : boundary f = ∑ i, block c i f := by
  unfold boundary block boundaryOn
  exact (Finset.sum_fiberwise_of_maps_to (fun (x : W) _ => Finset.mem_univ (c x))
    (fun x => strip x f)).symm

omit [Fintype I] in
private theorem blockAbsent (c : W → I) (S : Finset I) (f : Chain W)
    (support : ∀ s, f s ≠ 0 → ∀ w ∈ s, c w ∈ S) {i : I} (no : i∉S) : block c i f = 0 := by
  apply Finset.sum_eq_zero
  intro x hx
  obtain ⟨_,hi⟩ := Finset.mem_filter.mp hx
  funext s; by_cases hs : x∈s
  · simp [strip,hs]
  · simp [strip,hs]; by_contra nz
    exact no (hi ▸ support _ nz x (by simp))

/-- Apply the labelled boundary operators in the order of the list. -/
def scan (c : W → I) : List I → Chain W → Chain W
  | [], f => f
  | i::l, f => scan c l (block c i f)

omit [Fintype I] in
@[simp] private theorem scan_zero (c : W → I) (l : List I) : scan c l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => simpa [scan,block] using ih

omit [Fintype I] in
private theorem scan_add (c : W → I) (l : List I) (f g : Chain W) :
    scan c l (f+g) = scan c l f + scan c l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons i l ih => simp [scan,block,ih]

omit [Fintype I] in
private theorem scan_sum (c : W → I) (l : List I) (T : Finset I) (F : I → Chain W) :
    scan c l (∑ i ∈ T, F i) = ∑ i ∈ T, scan c l (F i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih => simp [hi, ih, scan_add]

omit [Fintype I] in
private theorem killRepeat (c : W → I) {i : I} (l : List I) (hi : i∈l) (f : Chain W) :
    scan c l (block c i f) = 0 := by
  induction l generalizing f with
  | nil => simp at hi
  | cons j l ih =>
    rcases List.mem_cons.mp hi with rfl | mem
    · simp [scan,block]
    · change scan c l (block c j (block c i f)) = 0
      rw [show block c j (block c i f) = block c i (block c j f) from commOn _ _ f]
      exact ih mem _

omit [Fintype I] in
private theorem killMissing (c : W → I) {i : I} (l : List I) (hi : i∈l)
    (f : Chain W) (zero : block c i f = 0) : scan c l f = 0 := by
  induction l generalizing f with
  | nil => simp at hi
  | cons j l ih =>
    rcases List.mem_cons.mp hi with rfl | mem
    · simp [scan,zero]
    · apply ih mem
      rw [show block c i (block c j f) = block c j (block c i f) from commOn _ _ f,zero]
      exact boundaryOn_zero _

omit [Fintype I] in
/-- A nonzero labelled scan witnesses a face carrying all the specified labels. -/
private theorem scanWitness (c : W → I) (l : List I) (f : Chain W) (s : Finset W)
    (nz : scan c l f s ≠ 0) : ∃ t, f t≠0 ∧ ∀ i∈l, ∃ w∈t, c w=i := by
  induction l generalizing f with
  | nil => exact ⟨s,nz,by simp⟩
  | cons i l ih =>
    obtain ⟨t,nonzero,others⟩ := ih (block c i f) nz
    simp only [block,boundaryOn,Finset.sum_apply] at nonzero
    obtain ⟨x,hx,entry⟩ := Finset.exists_ne_zero_of_sum_ne_zero nonzero
    have label := (Finset.mem_filter.mp hx).2
    by_cases present : x∈t
    · simp [strip,present] at entry
    refine ⟨insert x t, by simpa [strip,present] using entry, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | mem
    · exact ⟨x,by simp,label⟩
    · obtain ⟨v,hv,eq⟩ := others j mem
      exact ⟨v,by simp [hv],eq⟩

/-- A face confined to the parts in S. -/
def restricted (A : Finset W → Prop) (c : W → I) (S : Finset I) (s : Finset W) : Prop :=
  A s ∧ ∀ w∈s, c w∈S

/-- The augmented colourful-simplex criterion for a finite partition, including the
empty family. Only cycle fillings on unions of entire parts enter its hypotheses. -/
theorem colourfulFace (A : Finset W → Prop) (c : W → I) (base : A ∅)
    (fill : ∀ S, Fills (restricted A c S) S.card) :
    ∃ t : Finset W, A t ∧ ∀ i : I, ∃ w∈t, c w=i := by
  classical
  obtain ⟨F,atEmpty,correct⟩ := existsCarrier (restricted A c)
    (fun incl _ h => ⟨h.1,fun w hw => incl (h.2 w hw)⟩) ⟨base,by simp⟩ fill
  have absent (S : Finset I) {j : I} (hj : j ∉ S) : block c j (F S) = 0 :=
    blockAbsent c S _ (fun s hn => ((correct S).1 s hn).2.2) hj
  have count (l : List I) (nd : l.Nodup) : scan c l (F l.toFinset) = emptyChain := by
    induction l with
    | nil => simpa [scan] using atEmpty
    | cons i l ih =>
      obtain ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
      let S := (i::l).toFinset
      have rim : i∈S := by simp [S]
      have erased : S.erase i = l.toFinset := by simp [S,fresh]
      have lhs : scan c l (boundary (F S)) = scan c l (block c i (F S)) := by
        rw [blocks c,scan_sum]
        apply Finset.sum_eq_single i
        · intro j _ ne
          by_cases mem : j∈l
          · exact killRepeat c l mem _
          · rw [absent S (by simpa [S,ne] using mem),scan_zero]
        · simp
      have rhs : scan c l (down F S) = scan c l (F (S.erase i)) := by
        rw [down,scan_sum]
        apply Finset.sum_eq_single i
        · intro j hj ne
          have mem : j∈l := by simpa [S,ne] using hj
          exact killMissing c l mem _ (absent _ (Finset.notMem_erase j S))
        · exact fun h => False.elim (h rim)
      change scan c l (block c i (F S)) = emptyChain
      rw [←lhs,(correct S).2,rhs,erased]
      exact ih nd'
  let all := (Finset.univ : Finset I).toList
  have nonzero : scan c all (F all.toFinset) ∅ ≠ 0 := by
    rw [count all (Finset.nodup_toList _),emptyChain_empty]; decide
  obtain ⟨t,ht,covered⟩ := scanWitness c all _ _ nonzero
  exact ⟨t,((correct _).1 _ ht).2.1,fun i => covered i (by simp [all])⟩

#print axioms PlanarTotal.Closure.Chains.colourfulFace

end PlanarTotal.Closure.Chains
