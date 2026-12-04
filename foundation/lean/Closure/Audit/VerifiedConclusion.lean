module

public import Closure.Audit.ScopeExamples
public import EightTotal

@[expose] public section

namespace PlanarTotal.Closure.Audit

open SimpleGraph

/-- Apply the proven FirstTarget to the textbook statement of the audit. -/
theorem eightOnTotalGraph {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (degree : G.maxDegree ≤ 6) (four : G.Colorable 4)
    (excludes : ¬Nonempty (UtilityReplacement G)) : (totalGraph G).chromaticNumber ≤ 8 :=
  (targetIffTextbook.mp EightTotal.firstTarget) V G degree four excludes

/-- In particular the verified theorem really applies to this nonplanar example. -/
theorem subdividedFiveTotal : (totalGraph Examples.subdivFive).chromaticNumber ≤ 8 := by
  obtain ⟨two, degree, excludes⟩ := Examples.subdividedFiveScope
  exact eightOnTotalGraph _ (degree.le.trans (by decide)) (two.mono (by decide))
    (fun p => excludes ((subdivisionIff Examples.subdivFive).mpr p))

#print axioms PlanarTotal.Closure.Audit.eightOnTotalGraph
#print axioms PlanarTotal.Closure.Audit.subdividedFiveTotal

end PlanarTotal.Closure.Audit
