module

public import TriangleInsertion

@[expose] public section

namespace PlanarTotal.SubfamilyMarks

open PlanarTotal.MaximalKempe PlanarTotal.RimRotation PlanarTotal.RotateBlank
open PlanarTotal.GenuineLinks PlanarTotal.MarkedRotations PlanarTotal.TriangleInsertion
open PlanarTotal.Closure.Residual
variable {V I : Type*} {G : SimpleGraph V} {F : Family V (Fin 6) I}

/-- The two marking requirements on a subfamily of an actual covering
family. Choices outside the subfamily are immaterial. -/
structure CompatibleOn (P : Choice F) (G : SimpleGraph V) (A : I → Prop) : Prop where
  one : OneAt P A
  independent : ∀ {i j x y a}, A i → A j → At P i x a → At P j y a → ¬G.Adj x y

theorem allCompatible (P : Choice F) :
    CompatibleOn P G (fun _ => True) ↔ P.Compatible G := by
  constructor
  · intro ok
    exact ⟨fun ⟨i,x⟩ ⟨j,y⟩ => ok.one (j:=i) (l:=j) trivial trivial x y,
      fun adj ⟨i,x⟩ ⟨j,y⟩ => ok.independent (i:=i) (j:=j) trivial trivial x y adj⟩
  · intro ok
    exact ⟨fun {i j _ _ _} _ _ x y => ok.one ⟨i,x⟩ ⟨j,y⟩,
      fun {i j _ _ _} _ _ x y adj => ok.independent adj ⟨i,x⟩ ⟨j,y⟩⟩

private theorem setForward (P : Choice F) (i : I) (s t : Fin (2*F.half i+1)) (next : t=s+1)
    (a b : Hue) (ab : a≠b) (ai : Carries F i (protect a)) (bi : Carries F i (protect b)) :
    ∃ Q : Choice F, (∀ j, j≠i → ∀ x c, At Q j x c ↔ At P j x c) ∧
      ∀ x c, At Q i x c ↔ (x=F.site i s ∧ c=a) ∨ (x=F.site i t ∧ c=b) := by
  classical
  have sep : protect a≠protect b := protectInj.ne ab
  have order : ∃ r : Bool, (if r then F.second i else F.first i)=protect a ∧
      (if r then F.first i else F.second i)=protect b := by
    rcases ai with a'|a' <;> rcases bi with b'|b'
    · exact False.elim (sep (a'.trans b'.symm))
    · exact ⟨false,a'.symm,b'.symm⟩
    · exact ⟨true,a'.symm,b'.symm⟩
    · exact False.elim (sep (a'.trans b'.symm))
  obtain ⟨r,left,right⟩ := order
  let Q : Choice F := ⟨Function.update P.anchor i t, Function.update P.reverse i r⟩
  refine ⟨Q,?_,?_⟩
  · intro j ne x c
    simp [At,Choice.firstEnd,Choice.secondEnd,Choice.firstHue,Choice.secondHue,Q,ne]
  · have low : Q.firstEnd i=F.site i s := by
      change F.site i (Function.update P.anchor i t i+finish _)=_
      rw [Function.update_self,next,add_assoc,add_comm 1,endStep]; simp [start]
    have high : Q.secondEnd i=F.site i t := by
      change F.site i (Function.update P.anchor i t i+0)=_; simp
    have hl : Q.firstHue i=protect a := by simpa [Q,Choice.firstHue] using left
    have hr : Q.secondHue i=protect b := by simpa [Q,Choice.secondHue] using right
    intro x c
    simp only [At,low,high,hl,hr,protectInj.eq_iff]
    tauto

/-- Install prescribed labels on the ends of any consecutive pair. Other
rims retain exactly their old marks, including in the opposite rim order. -/
theorem setPair (P : Choice F) (i : I) (s t : Fin (2*F.half i+1)) (near : t=s+1 ∨ s=t+1)
    (a b : Hue) (ab : a≠b) (ai : Carries F i (protect a)) (bi : Carries F i (protect b)) :
    ∃ Q : Choice F, (∀ j, j≠i → ∀ x c, At Q j x c ↔ At P j x c) ∧
      ∀ x c, At Q i x c ↔ (x=F.site i s ∧ c=a) ∨ (x=F.site i t ∧ c=b) := by
  rcases near with next|prev
  · exact setForward P i s t next a b ab ai bi
  · obtain ⟨Q,keep,atI⟩ := setForward P i t s prev b a ab.symm bi ai
    exact ⟨Q,keep,fun x c => (atI x c).trans or_comm⟩

/-- An adjacent unoccupied pair avoiding every equal-label adjacency ban
can be inserted without changing any other active rim. The two selected
sites may be on other rims as long as these sites have no active mark. -/
theorem extendDouble (P : Choice F) (A : I → Prop) (ok : CompatibleOn P G A) (i : I) (out : ¬A i)
    (s t : Fin (2*F.half i+1)) (near : t=s+1 ∨ s=t+1) (distinct : F.site i s≠F.site i t)
    (a b : Hue) (ab : a≠b) (ai : Carries F i (protect a)) (bi : Carries F i (protect b))
    (freeS : ∀ j, A j → ∀ c, ¬At P j (F.site i s) c) (freeT : ∀ j, A j → ∀ c, ¬At P j (F.site i t) c)
    (clearS : ¬Blocked P A G i s a) (clearT : ¬Blocked P A G i t b) :
    ∃ Q : Choice F, CompatibleOn Q G (fun j => j=i ∨ A j) ∧
      ∀ j, j≠i → ∀ x c, At Q j x c ↔ At P j x c := by
  classical
  obtain ⟨Q,keep,actual⟩ := setPair P i s t near a b ab ai bi
  let X := F.site i s
  let Y := F.site i t
  let Old (u : V) (l : Hue) := ∃ j, A j ∧ At P j u l
  have kinds {j u l} (use : j=i ∨ A j) (mark : At Q j u l) :
      (u=X ∧ l=a) ∨ (u=Y ∧ l=b) ∨ Old u l := by
    rcases use with rfl|present
    · exact ((actual _ _).mp mark).elim Or.inl (fun e => .inr (.inl e))
    · exact .inr (.inr ⟨j,present,(keep j (fun e => out (e ▸ present)) _ _).mp mark⟩)
  have xFree (c) : ¬Old X c := fun ⟨j,aj,m⟩ => freeS j aj c m
  have yFree (c) : ¬Old Y c := fun ⟨j,aj,m⟩ => freeT j aj c m
  have notX {w} (old : Old w a) : ¬G.Adj X w := fun e => old.elim (fun j ⟨aj,m⟩ => clearS ⟨j,w,aj,m,e⟩)
  have notY {w} (old : Old w b) : ¬G.Adj Y w := fun e => old.elim (fun j ⟨aj,m⟩ => clearT ⟨j,w,aj,m,e⟩)
  have oldOne {u c d} (m : Old u c) (n : Old u d) : c=d := by
    obtain ⟨j,jA,m⟩ := m; obtain ⟨l,lA,n⟩ := n
    exact ok.one jA lA m n
  have oldInd {u v c} (m : Old u c) (n : Old v c) : ¬G.Adj u v := by
    obtain ⟨j,jA,m⟩ := m; obtain ⟨l,lA,n⟩ := n
    exact ok.independent jA lA m n
  have xy : X≠Y := distinct
  refine ⟨Q,⟨?_,?_⟩,keep⟩
  · intro j l z c d aj al m n
    rcases kinds aj m with ⟨e,f⟩|⟨e,f⟩|o <;> rcases kinds al n with ⟨g,h⟩|⟨g,h⟩|v
    · exact f.trans h.symm
    · exact False.elim (xy (e.symm.trans g))
    · exact False.elim (xFree d (e ▸ v))
    · exact False.elim (xy (g.symm.trans e))
    · exact f.trans h.symm
    · exact False.elim (yFree d (e ▸ v))
    · exact False.elim (xFree c (g ▸ o))
    · exact False.elim (yFree c (g ▸ o))
    · exact oldOne o v
  · intro j l z w c aj al m n edge
    rcases kinds aj m with ⟨e,f⟩|⟨e,f⟩|o <;> rcases kinds al n with ⟨g,h⟩|⟨g,h⟩|v
    · exact edge.ne (e.trans g.symm)
    · exact ab (f.symm.trans h)
    · exact notX (f ▸ v) (e ▸ edge)
    · exact ab (h.symm.trans f)
    · exact edge.ne (e.trans g.symm)
    · exact notY (f ▸ v) (e ▸ edge)
    · exact notX (h ▸ o) (g ▸ edge.symm)
    · exact notY (h ▸ o) (g ▸ edge.symm)
    · exact oldInd o v edge

#print axioms PlanarTotal.SubfamilyMarks.allCompatible
#print axioms PlanarTotal.SubfamilyMarks.setPair
#print axioms PlanarTotal.SubfamilyMarks.extendDouble

end PlanarTotal.SubfamilyMarks
