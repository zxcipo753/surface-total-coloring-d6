module

public import DoubleContacts
public import ProtectedTriangles

@[expose] public section

namespace PlanarTotal.DoubleContactReduction

open PlanarTotal.MaximalKempe PlanarTotal.RimRotation PlanarTotal.RotateBlank
open PlanarTotal.GenuineLinks PlanarTotal.LinkConcentration PlanarTotal.RankedFrames
open PlanarTotal.MarkedRotations PlanarTotal.TriangleInsertion PlanarTotal.SubfamilyMarks
open PlanarTotal.MinimalFamily PlanarTotal.DoubleContacts PlanarTotal.Closure.RimContacts
open PlanarTotal.Closure.Residual
variable {V I : Type*} {G : SimpleGraph V} {F : Family V (Fin 6) I}

private theorem avoidTwo {k : ℕ} (long : 5≤2*k+1) (site : Fin (2*k+1) ↪ V) (x y : V) :
    ∃ n, site n≠x ∧ site n≠y ∧ site (n+1)≠x ∧ site (n+1)≠y := by
  classical
  let index (u : V) : Fin (2*k+1) := if e : ∃ z, site z=u then e.choose else 0
  have locate {u t} (eq : site t=u) : index u=t := by
    have e : ∃ z, site z=u := ⟨t,eq⟩
    exact (show index u=e.choose by simp [index,e]).trans (site.injective (e.choose_spec.trans eq.symm))
  let a := index x
  let b := index y
  let bad : Finset (Fin (2*k+1)) := {a,b,a-1,b-1}
  have bound : bad.card≤4 := by
    have h1 := Finset.card_insert_le a ({b,a-1,b-1} : Finset (Fin (2*k+1)))
    have h2 := Finset.card_insert_le b ({a-1,b-1} : Finset (Fin (2*k+1)))
    have h3 := Finset.card_insert_le (a-1) ({b-1} : Finset (Fin (2*k+1)))
    simp only [Finset.card_singleton] at h3
    change (insert a ({b,a-1,b-1} : Finset (Fin (2*k+1)))).card≤4; omega
  obtain ⟨n,no⟩ : ∃ n, n∉bad := by
    by_contra! all
    have total := Finset.eq_univ_of_forall all
    rw [total,Finset.card_univ,Fintype.card_fin] at bound; omega
  have skip : n≠a ∧ n≠b ∧ n≠a-1 ∧ n≠b-1 := by simpa [bad] using no
  refine ⟨n,fun col => skip.1 (locate col).symm,fun col => skip.2.1 (locate col).symm,?_,?_⟩
  · intro col
    exact skip.2.2.1 (eq_sub_iff_add_eq.mpr (locate col).symm)
  · intro col
    exact skip.2.2.2 (eq_sub_iff_add_eq.mpr (locate col).symm)

private theorem mate {i : I} (double : Double F i) (first : Carries F i (protect 0)) :
    ∃ c : Hue, c≠0 ∧ Carries F i (protect c) := by
  rcases first with e|e
  · let c : Hue := ⟨(F.second i).val,double.2⟩
    have same : protect c=F.second i := rfl
    exact ⟨c,fun z => F.distinct i (e.symm.trans ((congrArg protect z).symm.trans same)),.inr same⟩
  · let c : Hue := ⟨(F.first i).val,double.1⟩
    have same : protect c=F.first i := rfl
    exact ⟨c,fun z => F.distinct i (same.symm.trans ((congrArg protect z).trans e)),.inl same⟩

private theorem explains {P : Choice F} {j x a} (mark : At P j x a) : Protected F j :=
  ⟨protect a,a.isLt,(locate mark).2⟩

/-- A double with the first-priority protected hue that meets another
double extends ANY set of compatible outside choices. It can put the
first hue at the less flexible end of its private edge. In the dominant
contact case, only the two actual marks of its sole partner need avoiding. -/
theorem insertFirst [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype I]
    (bound : ∀ x, G.degree x≤6) (S : Scheme G) (mc : Maximum S.colouring) (rank : ∀ T, Valid T → ¬Better (ranks G) T S)
    (F : Family V (Fin 6) I) (fr : ∀ i, Frame S.colouring (F.site i) (F.first i) (F.second i))
    (P : Choice F) (active : I → Prop) (good : CompatibleOn P G active) {i j : I} (out : ¬active i)
    (ij : i≠j) (di : Double F i) (dj : Double F j) (meet : ∃ n, Touches F i j n)
    (long : 5≤2*F.half i+1) (first : Carries F i (protect 0)) :
    ∃ Q : Choice F, CompatibleOn Q G (fun l => l=i ∨ active l) ∧
      ∀ l, l≠i → ∀ x a, At Q l x a ↔ At P l x a := by
  classical
  obtain ⟨c,nonzero,ci⟩ := mate di first
  have anyClear (s : Fin (2*F.half i+1)) (a : Hue) (ai : Carries F i (protect a))
      (noLinks : ∀ h l, ¬LinksTo S.colouring F i h s l) : ¬Blocked P active G i s a := by
    intro ban
    obtain ⟨h,_,_,l,z,al,mark,edge⟩ := witnessed bound S mc rank F fr P active i out ai ban
    obtain ⟨⟨m,rfl⟩,cl⟩ := locate mark
    exact noLinks h l ⟨fun eq => out (eq ▸ al),m,edge,protect a,ai,cl⟩
  have firstClear (s : Fin (2*F.half i+1)) : ¬Blocked P active G i s 0 := by
    intro ban
    obtain ⟨h,less,_⟩ := witnessed bound S mc rank F fr P active i out first ban
    exact Nat.not_lt_zero h.val less
  rcases dichotomy bound S mc rank F fr ij di dj meet with ⟨n,privateSites,noLinks⟩|⟨sole,noLinks⟩
  · have empty (s) (privateSite : ∀ l, i≠l → Protected F l → ¬Touches F i l s) :
        ∀ l, active l → ∀ a, ¬At P l (F.site i s) a := by
      intro l al a mark
      exact privateSite l (fun e => out (e ▸ al)) (explains mark) (locate mark).1
    exact extendDouble P active good i out n (n+1) (.inl rfl) ((fr i).along n).ne c 0 nonzero ci first
      (empty n (fun l il pl => (privateSites l il pl).1))
      (empty (n+1) (fun l il pl => (privateSites l il pl).2)) (anyClear n c ci noLinks) (firstClear _)
  · obtain ⟨n,skipX,skipY,skipX',skipY'⟩ := avoidTwo long (F.site i) (P.firstEnd j) (P.secondEnd j)
    have empty (s : Fin (2*F.half i+1)) (a : F.site i s≠P.firstEnd j) (b : F.site i s≠P.secondEnd j) :
        ∀ l, active l → ∀ d, ¬At P l (F.site i s) d := by
      intro l al d mark
      have same := sole s l (fun e => out (e ▸ al)) (explains mark) (locate mark).1
      subst l
      exact mark.elim (fun m => a m.1) (fun m => b m.1)
    exact extendDouble P active good i out n (n+1) (.inl rfl) ((fr i).along n).ne c 0 nonzero ci first
      (empty n skipX skipY) (empty (n+1) skipX' skipY') (anyClear n c ci (noLinks n)) (firstClear _)

/-- All double rims in any minimal failed subfamily are pairwise
vertex-disjoint. Complementarity at a meeting ensures one of the two
has the unbannable first hue, and that member can be reinserted. -/
theorem disjointDoubles [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype I]
    (bound : ∀ x, G.degree x≤6) (S : Scheme G) (mc : Maximum S.colouring) (rank : ∀ T, Valid T → ¬Better (ranks G) T S)
    (F : Family V (Fin 6) I) (fr : ∀ i, Frame S.colouring (F.site i) (F.first i) (F.second i))
    (A : Finset I) (failed : MinimalFailure F G A)
    (long : ∀ u∈A, Double F u → 5≤2*F.half u+1)
    {i j : I} (ii : i∈A) (jj : j∈A) (ij : i≠j) (di : Double F i) (dj : Double F j) :
    ∀ n m, F.site i n≠F.site j m := by
  classical
  have impossible {u v : I} (incl : u∈A) (uv : u≠v) (du : Double F u) (dv : Double F v)
      (meet : ∃ n, Touches F u v n) (first : Carries F u (protect 0)) : False := by
    obtain ⟨P,ok⟩ := failed.2 (A.erase u) (Finset.erase_ssubset incl)
    obtain ⟨Q,good,_⟩ := insertFirst bound S mc rank F fr P (fun j => j∈A.erase u) ok (by simp)
      uv du dv meet (long u incl du) first
    have same : (fun j => j=u ∨ j∈A.erase u)=(fun j => j∈A) := by
      funext j; apply propext; by_cases e : j=u <;> simp [e,incl]
    exact failed.1 ⟨Q,same ▸ good⟩
  intro n m eq
  by_cases first : Carries F i (protect 0)
  · exact impossible ii ij di dj ⟨n,m,eq.symm⟩ first
  · exact impossible jj ij.symm dj di ⟨m,n,eq⟩ (complement ij di dj ⟨m,eq.symm⟩ (show (protect 0).val<4 by decide) first)

#print axioms PlanarTotal.DoubleContactReduction.insertFirst
#print axioms PlanarTotal.DoubleContactReduction.disjointDoubles

end PlanarTotal.DoubleContactReduction
