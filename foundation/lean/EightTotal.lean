module

public import Closure.PhysicalPins

@[expose] public section

namespace PlanarTotal.EightTotal

open PlanarTotal.Closure PlanarTotal.Closure.SingleFamily PlanarTotal.Closure.AuxiliaryPrograms
open PlanarTotal.CriticalFamily PlanarTotal.CriticalPrograms

/-- A single programme solution yields compatible rotations on the very
subfamily whose minimality asserted that no such rotations existed. -/
theorem exclude {V : Type*} [Fintype V] (G : SimpleGraph V)
    (degree : ∀ v, (G.neighborSet v).ncard≤6) (four : G.Colorable 4)
    (no33 : ¬Nonempty (K33Subdivision G)) : ¬Nonempty (Configuration G) := by
  classical
  rintro ⟨K⟩
  have bound (v : V) : G.degree v≤6 := by simpa using degree v
  obtain ⟨s,startAt,chosen⟩ := CriticalSelection.select K four no33
  have available (d : Doubles K.family (Selected K)) (n : DoublePlan.Coord K.family d)
      (use : n=startAt d ∨ n=startAt d+1) : DoublePlan.Available K.family (singleLong K) d s.rep n := by
    rcases use with rfl|rfl
    · exact (chosen d).2.1
    · exact (chosen d).2.2
  have apart (d e : Doubles K.family (Selected K)) (ne : d≠e) :=
    K.disjointDoubles d.val d.property.1 e.val e.property.1 (fun eq => ne (Subtype.ext eq))
      d.property.2 e.property.2
  apply K.minimal.1
  exact PhysicalReadout.compatible K.family (singleLong K) (fun _ => types K) s.rep
    (fun i => (s.belongs i).1) (labelOf K.family s.value) startAt (fun d => (chosen d).1)
    (CriticalSelection.one K.family (singleLong K) s.rep s.separate (labelOf K.family s.value)
      startAt available apart)
    (PhysicalPins.independent K bound s startAt chosen)

/-- The finite graph theorem, with all selection and extension statements
discharged. The planarity application uses four-vertex-colourability and
the exclusion of a subdivision of the utility graph. -/
theorem firstTarget.{u} : FirstTarget.{u} :=
  firstTargetOfExclusion (fun _ _ G degree four no33 => exclude G degree four no33)

/-- Eight colours on both vertices and edges, stated with the usual three
total-colouring constraints and with no separate clique assumption. -/
theorem eightTotalOfFourColourable {V : Type*} [Finite V] (G : SimpleGraph V)
    (degree : ∀ v, (G.neighborSet v).ncard≤6) (four : G.Colorable 4)
    (no33 : ¬Nonempty (K33Subdivision G)) : Nonempty (TotalColouring G (Fin 8)) := by
  let _ := Fintype.ofFinite V
  exact firstTarget_iff.mp firstTarget V G degree four no33

#print axioms PlanarTotal.EightTotal.exclude
#print axioms PlanarTotal.EightTotal.firstTarget
#print axioms PlanarTotal.EightTotal.eightTotalOfFourColourable

end PlanarTotal.EightTotal
