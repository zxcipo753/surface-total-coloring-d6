module

public import PhysicalReadout
public import Closure.SparsePlan

@[expose] public section

namespace PlanarTotal.CriticalSelection

open PlanarTotal.CriticalFamily PlanarTotal.CriticalPrograms
open PlanarTotal.Closure PlanarTotal.Closure.SingleFamily PlanarTotal.Closure.AuxiliaryPrograms
open scoped Classical

variable {V : Type*}
section Configuration
variable [Fintype V] {G : SimpleGraph V}

/-- Every double in this very family has a physical programme, whether or
not it touches a single. -/
noncomputable def plan (K : Configuration G) (d : Doubles K.family (Selected K)) :
    DoublePlan.Plan K.family (singleLong K) d K.scheme.colouring :=
  plans K (fun e hit => SparsePlan.touching K.family (singleLong K) e K.scheme.colouring
    K.maximal K.frames (K.long _ e.property.1) hit) d

noncomputable abbrev rules (K : Configuration G) (k : Channel K.family (selected:=Selected K)) :=
  (plan K k.1).rules k.2

noncomputable abbrev slots (K : Configuration G) (d : Doubles K.family (Selected K)) := (plan K d).slots

abbrev Assignment (K : Configuration G) :=
  Solution K.family (rules K) K.scheme.colouring (singleLong K) K.frames (slots K)

/-- One choice of representatives, one truth assignment, and one true
unoccupied edge on each double, all on the same original graph. -/
theorem select (K : Configuration G) (four : G.Colorable 4) (no33 : ¬Nonempty (K33Subdivision G)) :
    ∃ (s : Assignment K) (startAt : (d : Doubles K.family (Selected K)) → DoublePlan.Coord K.family d),
      ∀ d, labelOf K.family s.value d (startAt d)≠labelOf K.family s.value d (startAt d+1) ∧
        DoublePlan.Available K.family (singleLong K) d s.rep (startAt d) ∧
        DoublePlan.Available K.family (singleLong K) d s.rep (startAt d+1) := by
  classical
  obtain ⟨s⟩ := selectPrograms K.family (rules K) K.scheme.colouring (singleLong K) K.frames (slots K)
    K.maximal (four.cliqueFree (by decide)) no33 (fun k => (plan K k.1).free k.2)
  have edge (d : Doubles K.family (Selected K)) := (plan K d).edge s.rep (labelOf K.family s.value d)
    (fun i => (s.belongs i).1) s.separate (s.avoids d) (fun h => s.programmes (d,h))
  choose startAt chosen using edge
  exact ⟨s,startAt,chosen⟩

end Configuration

variable {I : Type*} (F : RotateBlank.Family V (Fin 6) I) {selected : I → Prop}
variable (long : ∀ i : Singles F selected, 5≤2*F.half i.val+1)

/-- The independent transversal separates the single representatives. Its
unoccupied double edges and the disjointness of distinct doubles give
uniqueness of the protected hue at each physical vertex. -/
theorem one (rep : Singles F selected → Sites F (selected:=selected))
    (separate : ∀ i j, i≠j → physicalSite F long (rep i)≠physicalSite F long (rep j))
    (label : (d : Doubles F selected) → DoublePlan.Coord F d → Bool)
    (startAt : (d : Doubles F selected) → DoublePlan.Coord F d)
    (free : ∀ d n, n=startAt d ∨ n=startAt d+1 → DoublePlan.Available F long d rep n)
    (disjoint : ∀ d e : Doubles F selected, d≠e → ∀ n m, F.site d.val n≠F.site e.val m)
    {x a b} (left : PhysicalReadout.Mark F long rep label startAt x a)
    (right : PhysicalReadout.Mark F long rep label startAt x b) : a=b := by
  rcases left with ⟨i,xi,hi⟩ | ⟨d,n,hn,xn,an⟩ <;>
    rcases right with ⟨j,xj,hj⟩ | ⟨e,m,hm,xm,bm⟩
  · have eq : i=j := by by_contra ne; exact separate i j ne (xi.symm.trans xj)
    subst j; exact hi.trans hj.symm
  · exact False.elim (free e m hm i (xi.symm.trans xm))
  · exact False.elim (free d n hn j (xj.symm.trans xn))
  · have eq : d=e := by by_contra ne; exact disjoint d e ne n m (xn.symm.trans xm)
    subst e
    have nm := (F.site d.val).injective (xn.symm.trans xm)
    subst m; exact an.trans bm.symm

/-- Two ends on one double which received the same label are the same
end of the chosen edge. -/
theorem sameEnd (d : Doubles F selected) (label : DoublePlan.Coord F d → Bool)
    (s n m : DoublePlan.Coord F d) (unlike : label s≠label (s+1))
    (ns : n=s ∨ n=s+1) (ms : m=s ∨ m=s+1)
    (eq : protectedPair F d (label n)=protectedPair F d (label m)) : n=m := by
  have same := (protectedPair F d).injective eq
  rcases ns with rfl|rfl <;> rcases ms with rfl|rfl <;> simp_all

#print axioms PlanarTotal.CriticalSelection.plan
#print axioms PlanarTotal.CriticalSelection.select
#print axioms PlanarTotal.CriticalSelection.one
#print axioms PlanarTotal.CriticalSelection.sameEnd

end PlanarTotal.CriticalSelection
