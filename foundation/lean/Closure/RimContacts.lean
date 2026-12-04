module

public import ContactSpacing
public import GenuineLinks

@[expose] public section

namespace PlanarTotal.Closure.RimContacts

open SimpleGraph MaximalKempe RimRotation RotateBlank GenuineLinks

variable {X I K : Type*} {G : SimpleGraph X} [Fintype X] [DecidableEq X] [DecidableEq K]

private theorem closeOnFive {k : Nat} (five : 2*k+1=5) (x y : Fin (2*k+1)) :
    x=y ∨ (y=x+1 ∨ y=x+1+1) ∨ (x=y+1 ∨ x=y+1+1) := by
  have eq : k=2 := by omega
  subst k
  revert x y
  decide +kernel

private theorem orderedContacts (C : Partial G K) (mc : Maximum C) (F : Family X K I)
    (frames : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
    {i j l : I} (ij : i≠j) (il : i≠l) {h : K} (hj : Carries F j h) (hl : Carries F l h)
    {x y : Fin (2*F.half i+1)} (u v) (first : F.site j u=F.site i x)
    (second : F.site l v=F.site i y) (near : y=x+1 ∨ y=x+1+1) : j=l := by
  by_contra jl
  apply ContactSpacing.separatedContacts C mc F frames ij il jl hj hl u v (x+1)
  · change F.site j u=F.site i (x+1+finish _)
    rw [add_assoc,add_comm (1 : Fin (2*F.half i+1)) (finish _),endStep]
    simpa [start] using first
  · rcases near with eq | eq
    · left; change F.site l v=F.site i ((x+1)+0); simpa [eq] using second
    · right; change F.site l v=F.site i ((x+1+1)+0); simpa [eq] using second

/-- On an actual pentagonal frame, all contacts with external circles that
carry one specified hue belong to one circle, even at coincident sites. -/
theorem sameCircle (C : Partial G K) (mc : Maximum C) (F : Family X K I)
    (frames : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
    {i j l : I} (five : 2*F.half i+1=5) (ij : i≠j) (il : i≠l)
    {h : K} (hj : Carries F j h) (hl : Carries F l h) (x y u v)
    (first : F.site j u=F.site i x) (second : F.site l v=F.site i y) : j=l := by
  rcases closeOnFive five x y with eq | close | close
  · by_contra ne
    exact F.colourDisjoint ne (first.trans ((congrArg (F.site i) eq).trans second.symm)) hj hl
  · exact orderedContacts C mc F frames ij il hj hl u v first second close
  · exact (orderedContacts C mc F frames il ij hl hj v u second first close).symm

/-- In the closed cyclic neighbourhood of any contact, every contact with the
same hue is on that same external circle, for any source length. -/
theorem nearbyCircle (C : Partial G K) (mc : Maximum C) (F : Family X K I)
    (frames : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
    {i j l : I} (ij : i≠j) (il : i≠l) {h : K} (hj : Carries F j h) (hl : Carries F l h)
    (x y u v) (first : F.site j u=F.site i x) (second : F.site l v=F.site i y)
    (near : y=x-1 ∨ y=x ∨ y=x+1) : j=l := by
  rcases near with prev | eq | next
  · have step : x=y+1 := by rw [prev,sub_add_cancel]
    exact (orderedContacts C mc F frames il ij hl hj v u second first (.inl step)).symm
  · by_contra ne
    exact F.colourDisjoint ne (first.trans ((congrArg (F.site i) eq.symm).trans second.symm)) hj hl
  · exact orderedContacts C mc F frames ij il hj hl u v first second (.inl next)

def Double (F : Family X (Fin 6) I) (d : I) : Prop :=
  (F.first d).val<4 ∧ (F.second d).val<4

private theorem overlap (a b c d e : Fin 6)
    (ha : a.val<4) (hb : b.val<4) (hc : c.val<4) (hd : d.val<4) (he : e.val<4)
    (bc : b≠c) (de : d≠e) (ab : a≠b) (ac : a≠c) (ad : a≠d) (ae : a≠e) :
    b=d ∨ b=e ∨ c=d ∨ c=e := by
  simp only [Fin.ext_iff] at *
  omega

omit [Fintype X] [DecidableEq X] in
private theorem commonHue (F : Family X (Fin 6) I) {i j l : I} (ij : i≠j) (il : i≠l)
    {a : Fin 6} (ha : a.val<4) (ai : Carries F i a) (dj : Double F j) (dl : Double F l)
    (x y u v) (first : F.site j u=F.site i x) (second : F.site l v=F.site i y) :
    ∃ h, Carries F j h ∧ Carries F l h := by
  have aj := F.colourDisjoint ij first.symm ai
  have al := F.colourDisjoint il second.symm ai
  rcases overlap a (F.first j) (F.second j) (F.first l) (F.second l) ha dj.1 dj.2 dl.1 dl.2
      (F.distinct _) (F.distinct _) (fun e => aj (.inl e)) (fun e => aj (.inr e))
      (fun e => al (.inl e)) (fun e => al (.inr e)) with eq|eq|eq|eq
  · exact ⟨_,.inl rfl,.inl eq⟩
  · exact ⟨_,.inl rfl,.inr eq⟩
  · exact ⟨_,.inr rfl,.inl eq⟩
  · exact ⟨_,.inr rfl,.inr eq⟩

omit [Fintype X] [DecidableEq X] in
/-- Any site on a circle carrying a protected hue lies on at most one
other double. No pentagon or maximum-colouring hypothesis is needed. -/
theorem doubleAtSite (F : Family X (Fin 6) I) {i j l : I} (ij : i≠j) (il : i≠l)
    {a : Fin 6} (ha : a.val<4) (ai : Carries F i a) (dj : Double F j) (dl : Double F l)
    (x u v) (first : F.site j u=F.site i x) (second : F.site l v=F.site i x) : j=l := by
  obtain ⟨h,hj,hl⟩ := commonHue F ij il ha ai dj dl x x u v first second
  by_contra ne
  exact F.colourDisjoint ne (first.trans second.symm) hj hl

/-- A pentagonal member with a protected hue meets at most one double.
The two protected pairs would otherwise intersect among the remaining three hues. -/
theorem oneDouble (C : Partial G (Fin 6)) (mc : Maximum C) (F : Family X (Fin 6) I)
    (frames : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
    {i j l : I} (five : 2*F.half i+1=5) (ij : i≠j) (il : i≠l)
    {a : Fin 6} (ha : a.val<4) (ai : Carries F i a) (dj : Double F j) (dl : Double F l)
    (x y u v) (first : F.site j u=F.site i x) (second : F.site l v=F.site i y) : j=l := by
  obtain ⟨h,hj,hl⟩ := commonHue F ij il ha ai dj dl x y u v first second
  exact sameCircle C mc F frames five ij il hj hl x y u v first second

omit [DecidableEq K] in
/-- A genuine link from the contact or either cyclic neighbour cannot have
any hue of the circle at the contact. The link target shares a source hue. -/
theorem windowNoLink [Fintype I] (C : Partial G K) (mc : Maximum C) (F : Family X K I)
    (frames : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
    {i j d : I} (ij : i≠j) {a h : K} (ai : Carries F i a) (aj : Carries F j a)
    (hd : Carries F d h) (u x y v) (contact : F.site d u=F.site i x)
    (near : y=x-1 ∨ y=x ∨ y=x+1) : C.colour (F.site i y) (F.site j v)≠some h := by
  rcases near with before | same | after
  · subst y; apply contactBlocksLink C mc F frames ij ai aj hd u _ v
    exact ⟨x-1,Or.inr ⟨by rwa [sub_add_cancel],rfl⟩⟩
  · subst y; intro hue
    have avoid := offEveryRim C mc F frames ij ai aj x v (C.supported hue) d
    have hit : C.colour (F.site d u) (F.site j v)=some h := contact ▸ hue
    have on := (frames d).covers u _ (hd.elim (fun e => .inl (e ▸ hit)) (fun e => .inr (e ▸ hit)))
    exact avoid (contact ▸ on)
  · subst y; apply contactBlocksLink C mc F frames ij ai aj hd u _ v
    exact ⟨x,Or.inl ⟨contact,rfl⟩⟩

#print axioms PlanarTotal.Closure.RimContacts.sameCircle
#print axioms PlanarTotal.Closure.RimContacts.nearbyCircle
#print axioms PlanarTotal.Closure.RimContacts.doubleAtSite
#print axioms PlanarTotal.Closure.RimContacts.oneDouble
#print axioms PlanarTotal.Closure.RimContacts.windowNoLink

end PlanarTotal.Closure.RimContacts
