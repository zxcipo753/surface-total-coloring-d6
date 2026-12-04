module

public import Closure.FirstTarget
public import Mathlib.Tactic

@[expose] public section

namespace PlanarTotal.Closure.Lists

open Finset SimpleGraph
variable {V K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def Painted (L : V → Finset K) (U : Finset V) (f : V → K) : Prop :=
  (∀ v∈U, f v∈L v) ∧ ∀ u∈U, ∀ v∈U, G.Adj u v → f u≠f v

def inside (U : Finset V) (v : V) : Nat := (G.neighborFinset v ∩ U).card

/-- A cut formulation of connectivity inside a specified finite set. -/
def Linked (U : Finset V) : Prop :=
  ∀ T ⊆ U, T.Nonempty → (∃ y∈U, y∉T) → ∃ v∈T, ∃ w∈U, w∉T ∧ G.Adj v w

/-- A partial colouring obtained by repeatedly leaving one vertex for last. -/
theorem paintByPeeling [Nonempty K] (L : V → Finset K) (U : Finset V)
    (peel : ∀ T ⊆ U, T.Nonempty → ∃ v∈T, inside G T v < (L v).card) :
    ∃ f, Painted G L U f := by
  classical
  have build (T : Finset V) : T⊆U → ∃ f, Painted G L T f := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      intro incl
      by_cases empty : T=∅
      · subst T; exact ⟨fun _ => Classical.choice ‹Nonempty K›,by simp [Painted]⟩
      obtain ⟨v,hv,room⟩ := peel T incl (Finset.nonempty_iff_ne_empty.mpr empty)
      obtain ⟨f,prior,proper⟩ := ih (T.erase v) (Finset.erase_ssubset hv) ((Finset.erase_subset _ _).trans incl)
      let used := (G.neighborFinset v ∩ T).image f
      have fresh : ∃ a∈L v, a∉used := by
        by_contra! no
        have h1 := Finset.card_le_card no
        have h2 : used.card ≤ inside G T v := Finset.card_image_le
        omega
      obtain ⟨a,allowed,free⟩ := fresh
      let g (w : V) := if w=v then a else f w
      have old {w : V} (hw : w∈T) (ne : w≠v) : w∈T.erase v := Finset.mem_erase.mpr ⟨ne,hw⟩
      have avoids {w : V} (hw : w∈T) (edge : G.Adj v w) : a≠f w := by
        intro eq; apply free
        exact Finset.mem_image.mpr ⟨w,Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge,hw⟩,eq.symm⟩
      refine ⟨g,?_,?_⟩
      · intro w hw; by_cases eq : w=v
        · simpa [g,eq] using allowed
        · simpa [g,eq] using prior w (old hw eq)
      · intro x hx y hy xy
        by_cases ex : x=v
        · subst x; simpa [g,xy.ne.symm] using avoids hy xy
        by_cases ey : y=v
        · subst y; simpa [g,ex] using (avoids hx xy.symm).symm
        simpa [g,ex,ey] using proper _ (old hx ex) _ (old hy ey) xy
  exact build U (fun _ h => h)

theorem linkedUniv (connected : G.Preconnected) : Linked G univ := by
  intro T _ nonempty outside
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨y,_,hy⟩ := outside
  by_contra! no
  have stay {a b : V} (p : G.Walk a b) (ha : a∈T) : b∈T := by
    induction p with
    | nil => exact ha
    | @cons a w b aw path ih =>
      apply ih; by_contra hw; exact no a ha w (Finset.mem_univ _) hw aw
  exact hy (stay (connected x y).some hx)

theorem inside_lt {T U : Finset V} (incl : T⊆U) {v w : V} (edge : G.Adj v w)
    (wu : w∈U) (wt : w∉T) : inside G T v < inside G U v := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.inter_subset_inter_left incl,?_⟩
  intro eq
  have h : w∈G.neighborFinset v ∩ U := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge,wu⟩
  rw [←eq] at h; exact wt (Finset.mem_inter.mp h).2

theorem surplusOn [Nonempty K] (L : V → Finset K) {U : Finset V} (linked : Linked G U)
    (enough : ∀ v∈U, inside G U v ≤ (L v).card) {r : V} (hr : r∈U)
    (extra : inside G U r < (L r).card) : ∃ f, Painted G L U f := by
  apply paintByPeeling
  intro T incl nonempty
  by_cases present : r∈T
  · exact ⟨r,present,(Finset.card_le_card (Finset.inter_subset_inter_left incl)).trans_lt extra⟩
  obtain ⟨v,hv,w,hw,wt,edge⟩ := linked T incl nonempty ⟨r,hr,present⟩
  exact ⟨v,hv,(inside_lt G incl edge hw wt).trans_le (enough v (incl hv))⟩

/-- A listed colouring on a core which tolerates lists of its internal degrees
extends to the whole connected graph, even if every original list is tight. -/
theorem fromCore [Nonempty K] (L : V → Finset K) (connected : G.Preconnected)
    (enough : ∀ v, G.degree v ≤ (L v).card) {C : Finset V} (nonempty : C.Nonempty)
    (core : ∀ L' : V → Finset K, (∀ v∈C, inside G C v ≤ (L' v).card) → ∃ f, Painted G L' C f) :
    ∃ f : G.Coloring K, ∀ v, f v∈L v := by
  classical
  obtain ⟨r,hr⟩ := nonempty
  have peel (T : Finset V) (incl : T⊆Cᶜ) (nonempty : T.Nonempty) : ∃ v∈T, inside G T v<(L v).card := by
    obtain ⟨v,hv,w,hw,wt,edge⟩ := linkedUniv G connected T (Finset.subset_univ _) nonempty
      ⟨r,Finset.mem_univ _,fun h => (Finset.mem_compl.mp (incl h)) hr⟩
    have strict := inside_lt G (Finset.subset_univ T) edge hw wt
    exact ⟨v,hv,(by simpa [inside] using strict : inside G T v < G.degree v).trans_le (enough v)⟩
  obtain ⟨outside,legalO,properO⟩ := paintByPeeling G L Cᶜ peel
  let banned (v : V) := (G.neighborFinset v ∩ Cᶜ).image outside
  let fresh (v : V) := L v \ banned v
  have bound (v : V) : inside G C v ≤ (fresh v).card := by
    have removed : (banned v).card ≤ (G.neighborFinset v ∩ Cᶜ).card := Finset.card_image_le
    have split : (G.neighborFinset v ∩ Cᶜ).card+(G.neighborFinset v ∩ C).card=G.degree v := by
      rw [←Finset.sdiff_eq_inter_compl, Finset.card_sdiff_add_card_inter]; rfl
    have lost := Finset.card_le_card_sdiff_add_card (s:=L v) (t:=banned v)
    have e := enough v
    unfold inside fresh; omega
  obtain ⟨inner,legalI,properI⟩ := core fresh (fun v _ => bound v)
  let f (v : V) := if v∈C then inner v else outside v
  have apart {x y : V} (hx : x∈C) (hy : y∉C) (xy : G.Adj x y) : inner x≠outside y := by
    obtain ⟨_,free⟩ := Finset.mem_sdiff.mp (legalI x hx)
    intro same; apply free
    exact Finset.mem_image.mpr ⟨y,Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,Finset.mem_compl.mpr hy⟩,same.symm⟩
  refine ⟨Coloring.mk f (fun {x y} xy => ?_),?_⟩
  · by_cases hx : x∈C <;> by_cases hy : y∈C
    · simpa [f,hx,hy] using properI _ hx _ hy xy
    · simpa [f,hx,hy] using apart hx hy xy
    · simpa [f,hx,hy] using (apart hy hx xy.symm).symm
    · simpa [f,hx,hy] using properO _ (Finset.mem_compl.mpr hx) _ (Finset.mem_compl.mpr hy) xy
  · intro v; change f v∈L v
    by_cases hv : v∈C
    · simpa [f,hv] using (Finset.mem_sdiff.mp (legalI v hv)).1
    · simpa [f,hv] using legalO v (Finset.mem_compl.mpr hv)

#print axioms PlanarTotal.Closure.Lists.surplusOn
#print axioms PlanarTotal.Closure.Lists.fromCore

end PlanarTotal.Closure.Lists
