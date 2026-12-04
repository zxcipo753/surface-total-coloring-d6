module

public import TrianglePivot
public import GenuineLinks
public import ExteriorKempe

@[expose] public section

namespace PlanarTotal.KempeTransport

open PlanarTotal.MaximalKempe PlanarTotal.TriangleRefill PlanarTotal.BlankAssignments
open PlanarTotal.RankedFrames PlanarTotal.TrianglePivot
open scoped Classical
variable {V : Type*} {G : SimpleGraph V}

abbrev Closed (S : Scheme G) (p h : Fin 6) (side : V → Prop) :=
  ∀ {x y}, (bicolour S.colouring p h).Adj x y → (side x ↔ side y)

/-- Apply the very same local permutation to each incident edge and each
reservation at a vertex. All blank edges retain their original identities. -/
noncomputable def transport (S : Scheme G) (p h : Fin 6) (side : V → Prop)
    (closed : Closed S p h side) : Scheme G :=
  ⟨switch S.colouring p h side closed, fun x y => switchAt side p h x (S.tag x y)⟩

private theorem pull (S : Scheme G) (p h : Fin 6) (side : V → Prop)
    (closed : Closed S p h side) (x y : V) (c : Fin 6) :
    (transport S p h side closed).colouring.colour x y=some (switchAt side p h x c) ↔
    S.colouring.colour x y=some c := by
  change (S.colouring.colour x y).map (switchAt side p h x)=some _ ↔ _
  cases e : S.colouring.colour x y <;> simp

theorem validTransport [Fintype V] (S : Scheme G) (ok : Valid S) (p h : Fin 6) (side : V → Prop)
    (closed : Closed S p h side) : Valid (transport S p h side closed) := by
  classical
  have blank (x y : V) : y∈blankN (transport S p h side closed).colouring x ↔ y∈blankN S.colouring x := by
    simp only [memBlank,transport,switch,Option.map_eq_none_iff]
  intro x
  constructor
  · intro y hy z e
    exact (ok x).1 y ((blank x y).mp hy) z ((pull S p h side closed x z _).mp e)
  · intro y hy z hz eq
    exact (ok x).2 y ((blank x y).mp hy) z ((blank x z).mp hz) ((switchAt side p h x).injective eq)

private noncomputable def crossHue (side : V → Prop) (p h : Fin 6) (x y : V) (c : Fin 6) := by
  classical exact if side x ↔ side y then c else Equiv.swap p h c

private theorem compensate (side : V → Prop) (p h : Fin 6) (x y : V) (c : Fin 6) :
    switchAt side p h x (crossHue side p h x y c)=switchAt side p h y c := by
  classical
  by_cases hx : side x <;> by_cases hy : side y <;> simp [crossHue,switchAt,hx,hy]

/-- The complete test for a new triangle can be read from the old colouring.
Exactly when its blank crosses the cut, swap the two active names in both
opposite-colour tests. The third vertex can be anywhere in the graph. -/
theorem cutTest (S : Scheme G) (p h : Fin 6) (side : V → Prop) (closed : Closed S p h side) (x y : V) :
    Triangular (transport S p h side closed).colouring x y ((transport S p h side closed).tag x y)
      ((transport S p h side closed).tag y x) ↔
    if side x ↔ side y then Triangular S.colouring x y (S.tag x y) (S.tag y x)
    else Triangular S.colouring x y (Equiv.swap p h (S.tag x y)) (Equiv.swap p h (S.tag y x)) := by
  classical
  have left (z : V) : (transport S p h side closed).colouring.colour x z=some (switchAt side p h y (S.tag y x)) ↔
      S.colouring.colour x z=some (crossHue side p h x y (S.tag y x)) := by
    rw [←compensate side p h x y (S.tag y x)]; exact pull .. 
  have right (z : V) : (transport S p h side closed).colouring.colour y z=some (switchAt side p h x (S.tag x y)) ↔
      S.colouring.colour y z=some (crossHue side p h y x (S.tag x y)) := by
    rw [←compensate side p h y x (S.tag x y)]; exact pull ..
  change (∃ z, (transport S p h side closed).colouring.colour x z=some (switchAt side p h y (S.tag y x)) ∧
    (transport S p h side closed).colouring.colour y z=some (switchAt side p h x (S.tag x y))) ↔ _
  simp_rw [left, right]
  by_cases sx : side x <;> by_cases sy : side y <;> simp [crossHue,sx,sy,Triangular]

/-- A prepared blank on a long rim cannot become triangular under ANY closed
switch. The nonedge is between the two cyclic neighbours of its active end. -/
theorem preparedGap (S : Scheme G) (p h : Fin 6) (side : V → Prop) (closed : Closed S p h side)
    {u v w : V} (inactiveP : S.tag v u≠p) (inactiveH : S.tag v u≠h)
    (fixedExit : S.colouring.colour u w=some (S.tag v u)) (gap : ¬G.Adj v w) :
    let T := transport S p h side closed
    ¬Triangular T.colouring u v (T.tag u v) (T.tag v u) := by
  classical
  dsimp only
  rw [cutTest]
  split
  · exact fun t => gap (S.colouring.supported ((triangleTest S.colouring fixedExit).mp t))
  · rw [Equiv.swap_apply_of_ne_of_ne inactiveP inactiveH]
    exact fun t => gap (S.colouring.supported ((triangleTest S.colouring fixedExit).mp t))

/-- The target blank stops being triangular when just its p-reserved end
lies on the switched side and its two known coloured rim edges are p,q. -/
theorem sourceVanishes (S : Scheme G) (p h : Fin 6) (ph : p≠h) (side : V → Prop) (closed : Closed S p h side)
    {x y z : V} (inside : side x) (outside : ¬side y) (oldTag : S.tag x y=p)
    (qP : S.tag y x≠p) (qH : S.tag y x≠h)
    (xz : S.colouring.colour x z=some (S.tag y x)) (yz : S.colouring.colour y z=some p) :
    let T := transport S p h side closed
    ¬Triangular T.colouring x y (T.tag x y) (T.tag y x) := by
  classical
  dsimp only
  have separated : ¬(side x ↔ side y) := fun same => outside (same.mp inside)
  simp only [cutTest,separated,ite_false,oldTag,Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne qP qH,triangleTest S.colouring xz,yz]
  exact fun eq => ph (Option.some.inj eq)


def Inactive (p h c : Fin 6) := c≠p ∧ c≠h

def GapAt (S : Scheme G) (p h : Fin 6) (u v : V) :=
  Inactive p h (S.tag v u) ∧ ∃ w, S.colouring.colour u w=some (S.tag v u) ∧ ¬G.Adj v w

/-- Only rims using exactly one active hue need a protected gap. -/
def Ready (S : Scheme G) (p h : Fin 6) (u v : V) :=
  (Inactive p h (S.tag u v) ∧ Inactive p h (S.tag v u)) ∨
  ((S.tag u v=p ∧ S.tag v u=h) ∨ (S.tag u v=h ∧ S.tag v u=p)) ∨
  GapAt S p h u v ∨ GapAt S p h v u

theorem sameAlong {B : SimpleGraph V} (side : V → Prop)
    (closed : ∀ {x y}, B.Adj x y → (side x ↔ side y)) {u v} (path : B.Reachable u v) : side u ↔ side v := by
  obtain ⟨w⟩ := path
  induction w with
  | nil => rfl
  | cons edge _ ih => exact (closed edge).trans ih

theorem preservesPrepared [Fintype V] (S : Scheme G) (valid : Valid S) (mc : Maximum S.colouring)
    (p h : Fin 6) (side : V → Prop) (closed : Closed S p h side) {u v : V}
    (edge : G.Adj u v) (blank : S.colouring.colour u v=none) (ready : Ready S p h u v) :
    let T := transport S p h side closed
    Triangular T.colouring u v (T.tag u v) (T.tag v u) → Triangular S.colouring u v (S.tag u v) (S.tag v u) := by
  classical
  dsimp only
  rcases ready with ⟨left,right⟩|both|forward|backward
  · rw [cutTest]; split
    · exact id
    · simp only [Equiv.swap_apply_of_ne_of_ne left.1 left.2,Equiv.swap_apply_of_ne_of_ne right.1 right.2,imp_self]
  · have atU := (valid u).1 v ((memBlank _).mpr ⟨edge,blank⟩)
    have atV := (valid v).1 u ((memBlank _).mpr ⟨edge.symm,(S.colouring.symmetric _ _).trans blank⟩)
    have connect : (bicolour S.colouring p h).Reachable u v := by
      rcases both with ⟨a,b⟩|⟨a,b⟩
      · exact blankConnected S.colouring mc edge blank p h (a ▸ atU) (b ▸ atV)
      · exact (blankConnected S.colouring mc edge.symm ((S.colouring.symmetric _ _).trans blank)
          p h (b ▸ atV) (a ▸ atU)).symm
    have same := sameAlong side closed connect
    rw [cutTest]; simp only [same,ite_true,imp_self]
  · obtain ⟨quiet,w,col,gap⟩ := forward
    exact fun bad => False.elim (preparedGap S p h side closed quiet.1 quiet.2 col gap bad)
  · obtain ⟨quiet,w,col,gap⟩ := backward
    rintro ⟨z,uz,vz⟩
    exact False.elim (preparedGap S p h side closed quiet.1 quiet.2 col gap ⟨z,vz,uz⟩)

/-- All surviving blanks are seen in the original graph, including blanks
at shared sites. Retagging one closed component strictly lowers the full
unoriented triangle count whenever the old nontriangular blanks are ready. -/
theorem strictDescent [Fintype V] (S : Scheme G) (valid : Valid S) (mc : Maximum S.colouring)
    (p h : Fin 6) (ph : p≠h) (side : V → Prop) (closed : Closed S p h side)
    {x y z : V} (edge : G.Adj x y) (blank : S.colouring.colour x y=none)
    (inside : side x) (outside : ¬side y) (oldTag : S.tag x y=p)
    (qP : S.tag y x≠p) (qH : S.tag y x≠h)
    (xz : S.colouring.colour x z=some (S.tag y x)) (yz : S.colouring.colour y z=some p)
    (all : ∀ u v, G.Adj u v → S.colouring.colour u v=none →
      ¬Triangular S.colouring u v (S.tag u v) (S.tag v u) → Ready S p h u v) :
    let T := transport S p h side closed
    Valid T ∧ triangles T<triangles S := by
  classical
  refine ⟨validTransport S valid p h side closed,dropAtBlank S _ edge blank ⟨z,xz,oldTag.symm ▸ yz⟩
    (sourceVanishes S p h ph side closed inside outside oldTag qP qH xz yz) ?_⟩
  intro u v adj newBlank tri
  have oldBlank : S.colouring.colour u v=none := by simpa only [transport,switch,Option.map_eq_none_iff] using newBlank
  refine ⟨oldBlank,?_⟩
  by_contra notOld
  exact notOld (preservesPrepared S valid mc p h side closed adj oldBlank (all u v adj oldBlank notOld) tri)

#print axioms PlanarTotal.KempeTransport.strictDescent

#print axioms PlanarTotal.KempeTransport.validTransport
#print axioms PlanarTotal.KempeTransport.cutTest
#print axioms PlanarTotal.KempeTransport.preparedGap
#print axioms PlanarTotal.KempeTransport.sourceVanishes

end PlanarTotal.KempeTransport
