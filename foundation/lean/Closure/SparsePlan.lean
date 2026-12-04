module

public import Closure.SparseGap
public import Closure.PentagonPlan

@[expose] public section

namespace PlanarTotal.Closure.SparsePlan

open SimpleGraph MaximalKempe RimRotation RotateBlank SingleFamily AuxiliaryPrograms DoublePlan
open WindowSelection SparseGap

variable {B : Type*}

def emptyRule : Rule B := .inequalities (fun _ _ => False)
  ⟨fun e => e.elim,fun e _ => e.elim,fun _ e => e⟩

def arc (s t x y : B) := (s=x ∧ t=y) ∨ (s=y ∧ t=x)

def pairRule (s t : B) (ne : s≠t) : Rule B := .inequalities (arc s t) (by
  constructor
  · intro x y e; exact e.symm
  · rintro x y z (⟨rfl,rfl⟩|⟨rfl,rfl⟩) (⟨a,b⟩|⟨a,b⟩) <;> simp_all
  · rintro x (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> exact ne rfl)

theorem usedPair {s t x : B} {ne} (u : Uses (pairRule s t ne) x) : x=s ∨ x=t := by
  obtain ⟨y,⟨a,_⟩|⟨_,b⟩⟩ := u
  · exact Or.inl a.symm
  · exact Or.inr b.symm

theorem unequal {s t : B} {ne} {label} (ok : Obeys (pairRule s t ne) label) : label s≠label t :=
  ok _ _ (Or.inl ⟨rfl,rfl⟩)

theorem remaining : ∀ a b c : Bool, a≠b → b≠c → a=c := by decide

variable {X O : Type*} {G : SimpleGraph X} (F : Family X (Fin 6) O) {selected : O → Prop}
variable (long : ∀ i : Singles F selected, 5≤2*F.half i.val+1) (d : Doubles F selected)
variable (C : Partial G (Fin 6))

theorem siteUnique {u v : Sites F (selected:=selected)} (same : physicalSite F long u=physicalSite F long v)
    (hue : protectedHue F u.1=protectedHue F v.1) : u=v := by
  have owner : u.1=v.1 := by
    by_contra ne
    exact F.colourDisjoint (fun eq => ne (Subtype.ext eq)) same (carriesProtected F u.1)
      (hue ▸ carriesProtected F v.1)
  obtain ⟨i,x⟩ := u; obtain ⟨j,y⟩ := v
  change i=j at owner; subst j
  exact congrArg (Sigma.mk i) ((index F long i).injective ((F.site i).injective same))

/-- A gap of at least two sites gives either one virtual inequality across
the whole gap, or one on each boundary edge with one pair exclusion. -/
noncomputable def plan [Fintype X] [DecidableEq X] [Fintype O] (mc : Maximum C)
    (fr : ∀ i, Frame C (F.site i) (F.first i) (F.second i)) (gap : Gap F long d) :
    Plan F long d C := by
  classical
  let p := position F d gap.offset
  let L := gap.width
  have two : 2≤L := gap.two
  have bound : L<2*F.half d.val+1 := gap.proper
  have next (k) : p (k+1)=p k+1 := following F d gap.offset k
  have apart (k) : p k≠p (k+1) := fun same => ((fr d.val).along (p k)).ne
    (congrArg (F.site d.val) (same.trans (next k)))
  have ends : p 1≠p L := by
    intro same
    have eq : Fin.ofNat _ (1 : Nat)=Fin.ofNat (2*F.half d.val+1) L :=
      add_left_cancel ((posAdd F d gap.offset 1).symm.trans (same.trans (posAdd F d gap.offset L)))
    have nat := congrArg Fin.val eq
    change 1%(2*F.half d.val+1)=L%(2*F.half d.val+1) at nat
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt bound] at nat
    omega
  have clear (rep : Singles F selected → Sites F (selected:=selected)) (j : Nat) (lo : 1≤j) (hi : j≤L) :
      Available F long d rep (p j) := by
    intro i atI
    obtain ⟨h,hue⟩ := hueOfMeeting F long d atI
    exact gap.clear j lo hi ⟨h,rep i,atI,hue⟩
  by_cases common : ∃ h, Contact F long d (p 0) h ∧ Contact F long d (p (L+1)) h
  · let h := common.choose
    have left := common.choose_spec.1
    have right := common.choose_spec.2
    let r (a : Bool) := if a=h then pairRule (p 1) (p L) ends else emptyRule
    refine ⟨r,fun _ => none,?_,?_⟩
    · intro a x used
      by_cases eq : a=h
      · subst a
        have on : Uses (pairRule (p 1) (p L) ends) x := by simpa [r] using used
        rcases usedPair on with rfl|rfl
        · exact freeNear F long d C mc fr left (.inr (.inr (next 0)))
        · exact freeNear F long d C mc fr right (.inl (eq_sub_iff_add_eq.mpr (next L).symm))
      · have never : Uses (emptyRule : Rule (Coord F d)) x := by simpa [r,eq] using used
        obtain ⟨_,no⟩ := never; exact no.elim
    · intro rep label _ _ _ obey
      have yes := unequal (show Obeys (pairRule (p 1) (p L) ends) label by simpa [r] using obey h)
      obtain ⟨k,low,up,diff⟩ := changeOnPath (f:=fun k => label (p k)) (a:=1) (b:=L) (by omega) yes
      exact ⟨p k,next k ▸ diff,clear rep k low (by omega),next k ▸ clear rep (k+1) (by omega) (by omega)⟩
  · let l := gap.before.choose
    let r := gap.after.choose
    have left : Contact F long d (p 0) l := gap.before.choose_spec
    have right : Contact F long d (p (L+1)) r := gap.after.choose_spec
    have lr : l≠r := fun eq => common ⟨r,eq ▸ left,right⟩
    have onlyL {h : Bool} (yes : Contact F long d (p 0) h) : h=l := by
      by_contra ne
      have eq := remaining h l r ne lr
      exact common ⟨r,eq ▸ yes,right⟩
    have onlyR {h : Bool} (yes : Contact F long d (p (L+1)) h) : h=r := by
      by_contra ne
      have eq := remaining h r l ne lr.symm
      exact common ⟨l,left,eq ▸ yes⟩
    let u := left.choose
    let v := right.choose
    have atU : physicalSite F long u=F.site d.val (p 0) := left.choose_spec.1
    have atV : physicalSite F long v=F.site d.val (p (L+1)) := right.choose_spec.1
    have hueU : protectedHue F u.1=(complementary F d).val l := left.choose_spec.2
    have hueV : protectedHue F v.1=(complementary F d).val r := right.choose_spec.2
    have uv : u≠v := fun eq => lr ((complementary F d).val.injective
      (hueU.symm.trans ((congrArg (fun w : Sites F => protectedHue F w.1) eq).trans hueV)))
    let ban : PairOn F long d := ⟨u,v,⟨_,atU.symm⟩,⟨_,atV.symm⟩,uv⟩
    let rules (h : Bool) := if h=l then pairRule (p 0) (p 1) (apart 0) else pairRule (p L) (p (L+1)) (apart L)
    refine ⟨rules,fun k => if k=0 then some ban else none,?_,?_⟩
    · intro h x used
      by_cases eq : h=l
      · subst h
        have on := usedPair (show Uses (pairRule (p 0) (p 1) (apart 0)) x by simpa [rules] using used)
        rcases on with rfl|rfl
        · exact freeNear F long d C mc fr left (.inr (.inl rfl))
        · exact freeNear F long d C mc fr left (.inr (.inr (next 0)))
      · have hr := remaining h l r eq lr
        subst h
        have on := usedPair (show Uses (pairRule (p L) (p (L+1)) (apart L)) x by
          simpa [rules,Ne.symm lr] using used)
        rcases on with rfl|rfl
        · exact freeNear F long d C mc fr right (.inl (eq_sub_iff_add_eq.mpr (next L).symm))
        · exact freeNear F long d C mc fr right (.inr (.inl rfl))
    · intro rep label _ _ avoid obey
      have le := unequal (show Obeys (pairRule (p 0) (p 1) (apart 0)) label by simpa [rules] using obey l)
      have re := unequal (show Obeys (pairRule (p L) (p (L+1)) (apart L)) label by
        simpa [rules,Ne.symm lr] using obey r)
      by_cases empty : Available F long d rep (p 0)
      · exact ⟨p 0,next 0 ▸ le,empty,next 0 ▸ clear rep 1 (by decide) (by omega)⟩
      · have fresh : Available F long d rep (p (L+1)) := by
          intro j atJ
          unfold Available at empty
          push Not at empty
          obtain ⟨i,atI⟩ := empty
          obtain ⟨b,bi⟩ := hueOfMeeting F long d atI
          obtain ⟨a,aj⟩ := hueOfMeeting F long d atJ
          have eb := onlyL (h:=b) ⟨rep i,atI,bi⟩
          have ea := onlyR (h:=a) ⟨rep j,atJ,aj⟩
          exact avoid 0 ban (by simp) ⟨⟨i,siteUnique F long (atI.trans atU.symm) ((eb ▸ bi).trans hueU.symm)⟩,
            ⟨j,siteUnique F long (atJ.trans atV.symm) ((ea ▸ aj).trans hueV.symm)⟩⟩
        exact ⟨p L,next L ▸ re,clear rep L (by omega) le_rfl,next L ▸ fresh⟩

/-- Every double meeting a selected single has fixed programmes and at
most two exclusions, for every odd length at least five. -/
noncomputable def touching [Fintype X] [DecidableEq X] [Fintype O] (mc : Maximum C)
    (fr : ∀ i, Frame C (F.site i) (F.first i) (F.second i)) (large : 5≤2*F.half d.val+1)
    (touch : ∃ x h, Contact F long d x h) : Plan F long d C := by
  classical
  by_cases five : 2*F.half d.val+1=5
  · exact PentagonPlan.plan F long d C five mc fr touch
  by_cases dense : DensePlan.Dense F long d
  · exact DensePlan.plan F long d C mc fr (by omega) dense
  exact plan F long d C mc fr (Classical.choice (ofSparse F long d touch dense))

#print axioms PlanarTotal.Closure.SparsePlan.plan
#print axioms PlanarTotal.Closure.SparsePlan.touching

end PlanarTotal.Closure.SparsePlan
