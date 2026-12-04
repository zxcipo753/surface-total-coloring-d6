module

public import TriangleInsertion
public import SaturatedRing

@[expose] public section

namespace PlanarTotal.DoubleReinsertion

open PlanarTotal.MaximalKempe PlanarTotal.RimRotation PlanarTotal.RotateBlank
open PlanarTotal.GenuineLinks PlanarTotal.LinkConcentration PlanarTotal.RankedFrames
open PlanarTotal.MarkedRotations PlanarTotal.TriangleInsertion PlanarTotal.Closure.Residual
open PlanarTotal.SaturatedRing
variable {V I : Type*} {G : SimpleGraph V} {F : Family V (Fin 6) I}

private theorem banningLink {C : Partial G (Fin 6)} {P : Choice F} {active : I → Prop} {i : I}
    (out : ¬active i) {s a h} (ai : Carries F i (protect a)) (bad : Ban C P active i s a h) :
    ∃ j, LinksTo C F i h s j := by
  obtain ⟨j,z,jA,mark,edge⟩ := bad
  obtain ⟨⟨m,rfl⟩,aj⟩ := locate mark
  exact ⟨j,(fun e => out (e ▸ jA)),m,edge,protect a,ai,aj⟩

private theorem onePerLabel [Fintype V] [DecidableEq V] [Fintype I] (C : Partial G (Fin 6)) (mc : Maximum C)
    (F : Family V (Fin 6) I) (fr : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
    (P : Choice F) (active : I → Prop) (i : I) (out : ¬active i) (h : Fin 6)
    (gap : Fin (2*F.half i+1)) (dense : ∀ s, s≠gap → ∃ j, LinksTo C F i h s j)
    {a : Hue} (ai : Carries F i (protect a)) {s t} (bs : Ban C P active i s a h) (bt : Ban C P active i t a h) :
    s=t := by
  obtain ⟨target,_,_,same⟩ := concentrated C mc F fr i h gap dense
  obtain ⟨j,z,jA,mark,edge⟩ := bs
  obtain ⟨l,w,lA,other,edge'⟩ := bt
  obtain ⟨⟨m,rfl⟩,aj⟩ := locate mark
  obtain ⟨⟨n,rfl⟩,al⟩ := locate other
  have jl : j=l := (same s j ⟨fun e => out (e ▸ jA),m,edge,protect a,ai,aj⟩).trans
    (same t l ⟨fun e => out (e ▸ lA),n,edge',protect a,ai,al⟩).symm
  subst l
  have zw := (marksOnOne mark other).1 rfl
  exact (F.site i).injective (C.proper ((C.symmetric _ _).trans edge) (zw ▸ (C.symmetric _ _).trans edge'))

private theorem twoClear {n : ℕ} (long : 5≤n) (bad : Fin n → Bool → Prop)
    (concentrate : ∀ gap, (∀ s, s≠gap → ∃ d, bad s d) → ∀ d s t, bad s d → bad t d → s=t) :
    ∃ s t, s≠t ∧ (∀ d, ¬bad s d) ∧ (∀ d, ¬bad t d) := by
  classical
  by_contra no
  let clear (s : Fin n) := ∀ d, ¬bad s d
  have gap : ∃ g : Fin n, ∀ s, s≠g → ∃ d, bad s d := by
    by_cases someClear : ∃ g, clear g
    · obtain ⟨g,hg⟩ := someClear
      refine ⟨g,fun s ne => ?_⟩
      by_contra! h
      exact no ⟨s,g,ne,h,hg⟩
    · refine ⟨⟨0,by omega⟩,fun s _ => ?_⟩
      by_contra! h
      exact someClear ⟨s,h⟩
  obtain ⟨g,dense⟩ := gap
  let points := Finset.univ.erase g
  have found (s : ↑points) := dense s.val (Finset.mem_erase.mp s.property).1
  choose label used using found
  have inj : Function.Injective label := by
    intro s t eq
    exact Subtype.ext (concentrate g dense _ _ _ (used s) (eq ▸ used t))
  have small := Fintype.card_le_of_injective label inj
  simp [points] at small
  omega

private theorem remainingHues : ∀ a b : Hue, a≠b → ∀ h : Fin 6, h.val<4 → h≠protect a → h≠protect b →
    ∃ k : Fin 6, ∀ c : Fin 6, c.val<4 → c≠protect a → c≠protect b → c=h ∨ c=k := by decide +kernel

private theorem cyclic {k : ℕ} {x y : Fin (2*k+1)} (long : 5≤2*k+1) (adj : RimAdj x y) :
    y=x+1 ∨ x=y+1 := by
  rcases adj with rfl|rfl
  · left; apply Fin.ext
    rw [Fin.val_add_one]
    change (if x.val+1<2*k+1 then x.val+1 else 0)=(if x=Fin.last (2*k) then 0 else x.val+1)
    have last : x=Fin.last (2*k) ↔ x.val=2*k := ⟨congrArg Fin.val,fun e => Fin.ext e⟩
    simp only [last]; split_ifs <;> have := x.isLt <;> omega
  · right; apply Fin.ext
    rw [Fin.val_add_one]
    have last : prev x=Fin.last (2*k) ↔ (prev x).val=2*k := ⟨congrArg Fin.val,fun e => Fin.ext e⟩
    simp only [last]
    change x.val=(if (if x.val=0 then 2*k+1-1 else x.val-1)=2*k then 0 else (if x.val=0 then 2*k+1-1 else x.val-1)+1)
    split_ifs <;> have := x.isLt <;> omega

/-- With the marks on all other active rims fixed, a long double with
at most one site missing a given complementary link hue has consecutive
places for its two different labels which avoid all outside adjacency bans. -/
theorem positions [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype I]
    (bound : ∀ x, G.degree x≤6) (S : Scheme G) (mc : Maximum S.colouring) (rank : ∀ T, Valid T → ¬Better (ranks G) T S)
    (F : Family V (Fin 6) I) (fr : ∀ i, Frame S.colouring (F.site i) (F.first i) (F.second i))
    (P : Choice F) (active : I → Prop) (one : OneAt P active) (i : I) (out : ¬active i) (long : 5≤2*F.half i+1)
    (a b : Hue) (ab : a≠b) (ai : Carries F i (protect a)) (bi : Carries F i (protect b))
    (h : Fin 6) (smallH : h.val<4) (outside : ¬Carries F i h) (gap : Fin (2*F.half i+1))
    (dense : ∀ s, s≠gap → ∃ j, LinksTo S.colouring F i h s j) :
    ∃ s t, (t=s+1 ∨ s=t+1) ∧ ¬Blocked P active G i s a ∧ ¬Blocked P active G i t b := by
  classical
  let label (d : Bool) := if d then b else a
  have own (d : Bool) : Carries F i (protect (label d)) := by cases d <;> first | exact ai | exact bi
  obtain ⟨k,either⟩ := remainingHues a b ab h smallH (fun eq => outside (eq ▸ ai)) (fun eq => outside (eq ▸ bi))
  let legal (c : Fin 6) (s : Fin (2*F.half i+1)) (d : Bool) := ¬Ban S.colouring P active i s (label d) c
  have each (c s) : ∃ d, legal c s d := by
    by_contra! none
    have bad (d : Bool) : Ban S.colouring P active i s (label d) c := not_not.mp (none d)
    obtain ⟨j,x,aj,mx,e⟩ := bad false
    obtain ⟨l,y,al,my,f⟩ := bad true
    have xy := S.colouring.proper e f
    exact ab (one aj al mx (xy ▸ my))
  have free := twoClear long (fun s d => Ban S.colouring P active i s (label d) k) (by
    intro g all d s t first second
    exact onePerLabel S.colouring mc F fr P active i out k g
      (fun w ne => (all w ne).elim (fun l hit => banningLink out (own l) hit)) (own d) first second)
  obtain ⟨x,y,d,adj,goodX,goodY⟩ := saturatedRing long (legal h) (legal k)
    (fun l s t first second => onePerLabel S.colouring mc F fr P active i out h gap dense
      (own l) (not_not.mp first) (not_not.mp second)) (each h) (each k) free
  have clear {u l} (good : CanMark (legal h) (legal k) u l) : ¬Blocked P active G i u (label l) := by
    intro blocked
    obtain ⟨c,lt,away,ban⟩ := witnessed bound S mc rank F fr P active i out (own l) blocked
    have small : c.val<4 := lt_trans lt (label l).isLt
    rcases either c small (fun eq => away (eq ▸ ai)) (fun eq => away (eq ▸ bi)) with rfl|rfl
    · exact good.1 ban
    · exact good.2 ban
  have near := cyclic long adj
  cases d with
  | false => exact ⟨x,y,near,clear goodX,clear goodY⟩
  | true => exact ⟨y,x,near.symm,clear goodY,clear goodX⟩

#print axioms PlanarTotal.DoubleReinsertion.positions

end PlanarTotal.DoubleReinsertion
