module

public import Closure.ListPeeling

@[expose] public section

namespace PlanarTotal.Closure.Lists

open Finset SimpleGraph
variable {V K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K] [Nonempty K]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem pin (L : V → Finset K) {C : Finset V} {x y : V} {a : K}
    (hx : x∈C) (hy : y∈C) (xy : G.Adj x y) (ax : a∈L x) (ay : a∉L y)
    (linked : Linked G (C.erase x)) (enough : ∀ v∈C, inside G C v ≤ (L v).card) :
    ∃ f, Painted G L C f := by
  classical
  let R := C.erase x
  let smaller (v : V) := if G.Adj v x then (L v).erase a else L v
  have drop {v : V} (edge : G.Adj v x) : inside G R v + 1 = inside G C v := by
    have has : x∈G.neighborFinset v ∩ C := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge,hx⟩
    simpa only [R,inside,Finset.inter_erase] using Finset.card_erase_add_one has
  have sizes (v : V) (hv : v∈R) : inside G R v ≤ (smaller v).card := by
    have original := enough v (Finset.mem_erase.mp hv).2
    by_cases adj : G.Adj v x
    · have loss := drop adj
      by_cases member : a∈L v
      · have lost := Finset.card_erase_add_one member
        simp only [smaller,adj,ite_true]; omega
      · simpa [smaller,adj,Finset.erase_eq_of_notMem member] using (by omega : inside G R v ≤ (L v).card)
    · have incl : G.neighborFinset v ∩ R ⊆ G.neighborFinset v ∩ C :=
        Finset.inter_subset_inter_left (Finset.erase_subset _ _)
      simpa [smaller,adj,inside] using (Finset.card_le_card incl).trans original
  have extra : inside G R y < (smaller y).card := by
    have d := drop xy.symm; have e := enough y hy
    simpa [smaller,xy.symm,Finset.erase_eq_of_notMem ay] using (by omega : inside G R y < (L y).card)
  obtain ⟨f,choose,good⟩ := surplusOn G smaller linked sizes
    (Finset.mem_erase.mpr ⟨xy.ne.symm,hy⟩) extra
  let g (v : V) := if v=x then a else f v
  have old {v : V} (hv : v∈C) (ne : v≠x) : v∈R := Finset.mem_erase.mpr ⟨ne,hv⟩
  have apart {v : V} (hv : v∈R) (edge : G.Adj v x) : f v≠a := by
    have mem := choose v hv
    simp only [smaller,edge,ite_true] at mem
    exact (Finset.mem_erase.mp mem).1
  refine ⟨g,?_,?_⟩
  · intro v hv
    by_cases e : v=x
    · simpa [g,e] using ax
    · have h := choose v (old hv e)
      by_cases edge : G.Adj v x
      · simpa [g,e] using (Finset.mem_erase.mp (show f v∈(L v).erase a by simpa [smaller,edge] using h)).2
      · simpa [g,e,smaller,edge] using h
  · intro u hu v hv uv
    by_cases eu : u=x
    · subst u; simpa [g,uv.ne.symm] using (apart (old hv uv.ne.symm) uv.symm).symm
    by_cases ev : v=x
    · subst v; simpa [g,eu] using apart (old hu eu) uv
    simpa [g,eu,ev] using good u (old hu eu) v (old hv ev) uv

/-- Lists of size at least internal degree on a vertex-biconnected core.
The remaining uniform-list condition is ordinary vertex colouring of the core. -/
theorem fromActualUniform (C : Finset V) (nonempty : C.Nonempty) (conn : Linked G C)
    (after : ∀ x∈C, Linked G (C.erase x))
    (L : V → Finset K)
    (uniform : ∀ T : Finset K, (∀ v∈C, L v=T) → (∀ v∈C, inside G C v ≤ T.card) →
      ∃ f, Painted G (fun _ => T) C f)
    (enough : ∀ v∈C, inside G C v ≤ (L v).card) :
    ∃ f, Painted G L C f := by
  classical
  obtain ⟨r,hr⟩ := nonempty
  by_cases same : ∀ v∈C, L v=L r
  · obtain ⟨f,allowed,good⟩ := uniform (L r) same (fun v hv => (same v hv) ▸ enough v hv)
    exact ⟨f,fun v hv => (same v hv).symm ▸ allowed v hv,good⟩
  push Not at same
  obtain ⟨z,hz,different⟩ := same
  let T := C.filter (fun v => L v=L r)
  obtain ⟨x,xT,y,hy,noY,xy⟩ := conn T (Finset.filter_subset _ _)
    ⟨r,Finset.mem_filter.mpr ⟨hr,rfl⟩⟩ ⟨z,hz,by simp [T,different]⟩
  obtain ⟨hx,eqX⟩ := Finset.mem_filter.mp xT
  have diff : L x ≠ L y := fun eq => noY (Finset.mem_filter.mpr ⟨hy,eq ▸ eqX⟩)
  by_cases incl : L x ⊆ L y
  · have nonincl : ¬ L y ⊆ L x := fun h => diff (Finset.Subset.antisymm incl h)
    obtain ⟨a,ay,ax⟩ := Finset.not_subset.mp nonincl
    exact pin G L hy hx xy.symm ay ax (after y hy) enough
  · obtain ⟨a,ax,ay⟩ := Finset.not_subset.mp incl
    exact pin G L hx hy xy ax ay (after x hx) enough

/-- A core whose ordinary uniform lists work at its maximum degree is degree-choosable. -/
theorem fromUniform (C : Finset V) (nonempty : C.Nonempty) (conn : Linked G C)
    (after : ∀ x∈C, Linked G (C.erase x))
    (uniform : ∀ T : Finset K, (∀ v∈C, inside G C v ≤ T.card) →
      ∃ f, Painted G (fun _ => T) C f)
    (L : V → Finset K) (enough : ∀ v∈C, inside G C v ≤ (L v).card) :
    ∃ f, Painted G L C f :=
  fromActualUniform G C nonempty conn after L (fun T _ => uniform T) enough

#print axioms PlanarTotal.Closure.Lists.fromUniform

end PlanarTotal.Closure.Lists
