module

public import MaximalKempe

@[expose] public section

/- The three-edge refill after the exterior Kempe path has been prepared.
Counting arbitrary weights verifies every colour count at once. -/
namespace PlanarTotal.TriangleRefill

open PlanarTotal.MaximalKempe
variable {V K : Type*} {G : SimpleGraph V}

structure Assigned (C : Partial G K) (u v : V) (a b : K) : Prop where
  adj : G.Adj u v
  blank : C.colour u v = none
  left : Missing C u a
  right : Missing C v b

/-- The two opposite-colour edges make a triangle with a blank. -/
def Triangular (C : Partial G K) (u v : V) (a b : K) :=
  ∃ w, C.colour u w = some b ∧ C.colour v w = some a

/-- One known opposite-colour neighbour suffices to test triangle creation. -/
theorem triangleTest (C : Partial G K) {u v w : V} {a b : K}
    (exitEdge : C.colour u w = some b) :
    Triangular C u v a b ↔ C.colour v w = some a := by
  constructor
  · rintro ⟨z,uz,vz⟩
    exact C.proper uz exitEdge ▸ vz
  · exact fun h => ⟨w,exitEdge,h⟩

/-- In a maximum partial colouring both opposite exits exist. Keeping just
these two edges of a surviving blank preserves its triangle indicator,
regardless of Kempe changes elsewhere in the graph. -/
theorem survivorTriangle [Fintype V] (C D : Partial G K) (mc : Maximum C) {u v : V} {a b : K}
    (blank : Assigned C u v a b)
    (keepU : ∀ w, C.colour u w = some b → D.colour u w = some b)
    (keepV : ∀ w, C.colour v w = some a → D.colour v w = some a) :
    Triangular D u v a b ↔ Triangular C u v a b := by
  classical
  have hu : ∃ x, C.colour u x = some b := by
    by_contra! h
    exact noCommonMissing C mc blank.adj blank.blank b h blank.right
  have hv : ∃ y, C.colour v y = some a := by
    by_contra! h
    exact noCommonMissing C mc blank.adj blank.blank a blank.left h
  obtain ⟨x,ux⟩ := hu
  obtain ⟨y,vy⟩ := hv
  rw [triangleTest D (keepU x ux),triangleTest C ux]
  constructor
  · intro h
    exact D.proper (keepV y vy) h ▸ vy
  · exact keepV x

private theorem painted (C : Partial G K) {u v} (e : G.Adj u v) (c : K)
    (mu : Missing C u c) (mv : Missing C v c) :
    (paintEdge C e c mu mv).colour u v = some c := by
  classical simp [paintEdge,sameEdge]

private theorem away (C : Partial G K) {u v} (e : G.Adj u v) (c : K)
    (mu : Missing C u c) (mv : Missing C v c) {x y} (skip : ¬sameEdge u v x y) :
    (paintEdge C e c mu mv).colour x y = C.colour x y := by
  classical simp [paintEdge,skip]

private theorem stillMissing (C : Partial G K) {u v} (e : G.Adj u v) (c : K)
    (mu : Missing C u c) (mv : Missing C v c) {x d} (missing : Missing C x d)
    (skip : c ≠ d ∨ (x ≠ u ∧ x ≠ v)) : Missing (paintEdge C e c mu mv) x d := by
  classical
  intro y hit
  change (if sameEdge u v x y then some c else C.colour x y) = some d at hit
  split at hit
  · rename_i onEdge
    rcases skip with ne | ⟨xu,xv⟩
    · exact ne (Option.some.inj hit)
    · rcases onEdge with ⟨h,_⟩ | ⟨h,_⟩
      · exact xu h
      · exact xv h
  · exact missing y hit

def weight [Fintype V] (C : Partial G K) (w : K → ℕ) : ℕ :=
  ∑ e : V×V, (C.colour e.1 e.2).elim 0 w

theorem weightPaint [Fintype V] (C : Partial G K) {u v} (edge : G.Adj u v)
    (c : K) (mu : Missing C u c) (mv : Missing C v c) (blank : C.colour u v = none) (w : K → ℕ) :
    weight (paintEdge C edge c mu mv) w = weight C w + 2*w c := by
  classical
  have back := (C.symmetric v u).trans blank
  have pt (s : V×V) : ((paintEdge C edge c mu mv).colour s.1 s.2).elim 0 w =
      (C.colour s.1 s.2).elim 0 w + (if s=(u,v) then w c else 0) + (if s=(v,u) then w c else 0) := by
    rcases s with ⟨i,j⟩
    by_cases a : i=u ∧ j=v
    · obtain ⟨rfl,rfl⟩ := a
      simp [painted,blank,edge.ne]
    by_cases b : i=v ∧ j=u
    · obtain ⟨rfl,rfl⟩ := b
      rw [(paintEdge C edge c mu mv).symmetric,painted]
      simp [back,edge.ne.symm]
    have skip : ¬sameEdge u v i j := not_or.mpr ⟨a,b⟩
    simp [away C edge c mu mv skip,Prod.mk.injEq,a,b]
  simp only [weight,pt,Finset.sum_add_distrib]
  simp
  omega

structure Refilled [Fintype V] (C D : Partial G K) (x y z : V) (h q p : K) : Prop where
  xy : D.colour x y = some h
  xz : D.colour x z = some q
  yz : D.colour y z = some p
  outside : ∀ i j, ¬sameEdge x y i j → ¬sameEdge x z i j → ¬sameEdge y z i j →
    D.colour i j = C.colour i j
  rank : ∀ w, weight D w = weight C w + 2*(w h + w q + w p)
  newBlank : ∀ t, t ≠ x → t ≠ y → t ≠ z → G.Adj y t → C.colour y t = none → Missing C t h →
    Assigned D y t q h ∧ ¬Triangular D y t q h

/-- Fill all three lifted triangle edges after the exterior path and the
optional h-edge at y have been removed. The new outside blank has valid
reservations and cannot be triangular. -/
theorem refillTriangle [Fintype V] (C : Partial G K) {x y z : V}
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) (h q p : K)
    (hq : h≠q) (hp : h≠p) (qp : q≠p)
    (bxy : C.colour x y = none) (bxz : C.colour x z = none) (byz : C.colour y z = none)
    (xh : Missing C x h) (yh : Missing C y h) (xq : Missing C x q) (zq : Missing C z q)
    (yq : Missing C y q) (yp : Missing C y p) (zp : Missing C z p) :
    ∃ D, Refilled C D x y z h q p := by
  classical
  have nexy := xy.ne
  have nexz := xz.ne
  have neyz := yz.ne
  let A := paintEdge C xy h xh yh
  have ax := stillMissing C xy h xh yh xq (.inl hq)
  have az := stillMissing C xy h xh yh zq (.inl hq)
  let B := paintEdge A xz q ax az
  have byp := stillMissing A xz q ax az (stillMissing C xy h xh yh yp (.inl hp)) (.inl qp)
  have bzp := stillMissing A xz q ax az (stillMissing C xy h xh yh zp (.inl hp)) (.inl qp)
  let D := paintEdge B yz p byp bzp
  have ne (a b i j : V) (h₁ : i ≠ a ∨ j ≠ b) (h₂ : i ≠ b ∨ j ≠ a) : ¬sameEdge a b i j := by
    unfold sameEdge; tauto
  have axz : A.colour x z = none := (away C xy h xh yh (ne _ _ _ _ (.inr neyz.symm) (.inl nexy))).trans bxz
  have ayz : A.colour y z = none := (away C xy h xh yh (ne _ _ _ _ (.inl nexy.symm) (.inr nexz.symm))).trans byz
  have byz' : B.colour y z = none := (away A xz q ax az (ne _ _ _ _ (.inl nexy.symm) (.inl neyz))).trans ayz
  have dh : D.colour x y = some h := (away B yz p byp bzp (ne _ _ _ _ (.inl nexy) (.inl nexz))).trans
    ((away A xz q ax az (ne _ _ _ _ (.inr neyz) (.inl nexz))).trans (painted C xy h xh yh))
  have dq : D.colour x z = some q := (away B yz p byp bzp (ne _ _ _ _ (.inl nexy) (.inl nexz))).trans
    (painted A xz q ax az)
  have off (i j : V) (a : ¬sameEdge x y i j) (b : ¬sameEdge x z i j) (d : ¬sameEdge y z i j) :
      D.colour i j = C.colour i j := (away B yz p byp bzp d).trans ((away A xz q ax az b).trans (away C xy h xh yh a))
  refine ⟨D,dh,dq,painted B yz p byp bzp,off,?_,?_⟩
  · intro w
    change weight (paintEdge B yz p byp bzp) w = _
    rw [weightPaint _ _ _ _ _ byz',show weight B w = _ from weightPaint A xz q ax az axz w,
      show weight A w = _ from weightPaint C xy h xh yh bxy w]
    omega
  · intro t tx ty tz yt blank th
    have mt := stillMissing B yz p byp bzp
      (stillMissing A xz q ax az (stillMissing C xy h xh yh th (.inr ⟨tx,ty⟩)) (.inl hq.symm)) (.inl hp.symm)
    have my := stillMissing B yz p byp bzp
      (stillMissing A xz q ax az (stillMissing C xy h xh yh yq (.inl hq)) (.inr ⟨nexy.symm,neyz⟩)) (.inl qp.symm)
    have keep := off y t (ne _ _ _ _ (.inl nexy.symm) (.inr tx)) (ne _ _ _ _ (.inl nexy.symm) (.inl neyz))
      (ne _ _ _ _ (.inr tz) (.inl neyz))
    refine ⟨⟨yt,keep.trans blank,my,mt⟩,?_⟩
    rw [triangleTest D ((D.symmetric y x).trans dh)]
    intro opposite
    exact tz (D.proper ((D.symmetric x t).trans opposite) dq)

#print axioms PlanarTotal.TriangleRefill.triangleTest
#print axioms PlanarTotal.TriangleRefill.survivorTriangle
#print axioms PlanarTotal.TriangleRefill.refillTriangle

end PlanarTotal.TriangleRefill
