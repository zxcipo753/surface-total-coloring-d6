module

public import CriticalFamily
public import Closure.DoublePlan

@[expose] public section

namespace PlanarTotal.CriticalPrograms

open PlanarTotal.MaximalKempe PlanarTotal.RotateBlank PlanarTotal.GenuineLinks
open PlanarTotal.RankedFrames PlanarTotal.BlankAssignments PlanarTotal.CriticalFamily
open PlanarTotal.DoubleContacts PlanarTotal.TriangleInsertion
open PlanarTotal.Closure PlanarTotal.Closure.SingleFamily PlanarTotal.Closure.Residual
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

abbrev Selected (K : Configuration G) (i : Index K.scheme.colouring) := i∈K.active
abbrev singleLong (K : Configuration G) (i : Singles K.family (Selected K)) : 5≤2*K.family.half i.val+1 :=
  K.long i.val i.property.1

theorem types (K : Configuration G) {i} (present : Selected K i) :
    Single K.family i ∨ RimContacts.Double K.family i := by
  obtain ⟨h,small,own⟩ := K.protectedRims i present
  unfold Single RimContacts.Double
  rcases own with rfl|rfl <;> omega

/-- In the absence of contact with a selected single, the two true
link-free sites per complementary hue are the physically free positions
required by the shared auxiliary programme. -/
noncomputable def disjointPlan (K : Configuration G) (d : Doubles K.family (Selected K))
    (separate : ∀ x h, ¬DoublePlan.Contact K.family (singleLong K) d x h) :
    DoublePlan.Plan K.family (singleLong K) d K.scheme.colouring := by
  classical
  let F := K.family
  let long := singleLong K
  have alone (u : Sites F (selected:=Selected K)) (s : DoublePlan.Coord F d) :
      physicalSite F long u≠F.site d.val s := by
    intro eq
    obtain ⟨h,hue⟩ := DoublePlan.hueOfMeeting F long d eq
    exact separate s h ⟨u,eq,hue⟩
  have away (j) (present : j∈K.active) (ne : j≠d.val) (s t) : F.site d.val s≠F.site j t := by
    rcases types K present with single|double
    · let u : Singles F (Selected K) := ⟨j,present,single⟩
      let opt : Sites F (selected:=Selected K) := ⟨u,(index F long u).symm t⟩
      have point : physicalSite F long opt=F.site j t := by
        change F.site j ((index F long u) ((index F long u).symm t))=F.site j t
        rw [Equiv.apply_symm_apply]
      exact fun eq => alone opt s (point.trans eq.symm)
    · exact K.disjointDoubles d.val d.property.1 j present ne.symm d.property.2 double s t
  let labels := protectedPair F d
  have ca : protect (labels false)=F.first d.val := Fin.ext rfl
  have cb : protect (labels true)=F.second d.val := Fin.ext rfl
  have different : labels false≠labels true := fun e => Bool.false_ne_true (labels.injective e)
  apply DoublePlan.disjoint F long d K.scheme.colouring alone
  intro h
  let hue := (complementary F d).val h
  have out : ¬Carries F d.val (protect hue) := by
    rintro (a|b)
    · exact (complementary F d).property h false (protectInj (a.trans ca.symm))
    · exact (complementary F d).property h true (protectInj (b.trans cb.symm))
  obtain ⟨s,t,distinct,freeS,freeT⟩ := K.freeSites d.val d.property.1 away (labels false) (labels true)
    different (.inl ca) (.inr cb) (protect hue) hue.isLt out
  have physical (n) (free : MinimalFamily.Free K.scheme.colouring F K.active d.val (protect hue) n) :
      AuxiliaryPrograms.Free F K.scheme.colouring (d,h) n := by
    intro j m c selected ne ci cj edge
    exact free j selected ⟨ne,m,edge,protect c,ci,cj⟩
  exact ⟨s,t,distinct,physical s freeS,physical t freeT⟩

/-- It suffices to build a plan on each double which actually meets a
selected single. The choice is made on the very configuration supplying
the original-graph rank, long rims and the double-disjointness theorem. -/
noncomputable def plans (K : Configuration G)
    (contacted : ∀ d : Doubles K.family (Selected K), (∃ x h, DoublePlan.Contact K.family (singleLong K) d x h) →
      DoublePlan.Plan K.family (singleLong K) d K.scheme.colouring)
    (d : Doubles K.family (Selected K)) : DoublePlan.Plan K.family (singleLong K) d K.scheme.colouring := by
  classical
  by_cases meet : ∃ x h, DoublePlan.Contact K.family (singleLong K) d x h
  · exact contacted d meet
  · exact disjointPlan K d (fun x h yes => meet ⟨x,h,yes⟩)

#print axioms PlanarTotal.CriticalPrograms.disjointPlan
#print axioms PlanarTotal.CriticalPrograms.plans

end PlanarTotal.CriticalPrograms
