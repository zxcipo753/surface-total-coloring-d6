module

public import Closure.TerminalRoutes

@[expose] public section

namespace PlanarTotal.Closure.SelectionNetwork

open SimpleGraph OptionDirections PortSelection

variable {V W I X D T : Type*} {G : SimpleGraph X} {owner : W → I} {m : I → Nat}
variable {R : SingleRims G owner m} {E : Pin V → Pin V → Prop} (P : Ports R E)

/-- Absence at the first step is enough to exclude a terminal trace of any length. -/
def Ports.Unused (u : W) (h : Fin 3) : Prop :=
  (∀ w, owner u≠owner w → R.site u=R.site w → (P.label (owner u) h).val≠P.hue (owner w)) ∧
  ∀ q, ¬E (tip (P.variableAt (u,h))) q

/-- Two protected colours at a double block two of the three directions. -/
private theorem remaining (a b : Fin 3) (ne : a≠b) :
    ∃ c : Fin 3, ∀ k, k≠c → k=a ∨ k=b := by
  exact (by decide +kernel : ∀ a b : Fin 3, a≠b → ∃ c : Fin 3, ∀ k, k≠c → k=a ∨ k=b) a b ne

variable [Fintype W] [DecidableEq W] [DecidableEq I] (ex : Exclusions owner D)

/-- The two hues carried by each contacted double must block actual terminal
wires and coincident single options in the closed window of a contact. -/
structure DoubleWindows (P : Ports R E) (ex : Exclusions owner D) where
  pair : D → Fin 2 ↪ Fin 4
  apart : ∀ u d, ex.atDouble u=some d → ∀ b, pair d b≠P.hue (owner u)
  window : ∀ i n d, ex.atDouble (R.option i n)=some d →
    ∀ k, (k=n-1 ∨ k=n ∨ k=n+1) → ∀ h b, (P.label i h).val=pair d b → P.Unused (R.option i k) h
  uniqueDouble : ∀ i, 2*m i+5=5 → ∀ u v d e, owner u=i → owner v=i →
    ex.atDouble u=some d → ex.atDouble v=some e → d=e

variable {P ex}

omit [Fintype W] [DecidableEq W] [DecidableEq I] in
theorem DoubleWindows.onlyOneDirection (B : DoubleWindows P ex) (i : I) (n) (d : D)
    (att : ex.atDouble (R.option i n)=some d) (k) (near : k=n-1 ∨ k=n ∨ k=n+1) :
    ∃ h, ∀ t, t≠h → P.route (R.option i k) t=none := by
  have other (b : Fin 2) : B.pair d b≠P.hue i := R.belongs i n ▸ B.apart _ _ att b
  let dir (b : Fin 2) := (P.label i).symm ⟨B.pair d b,other b⟩
  have label (b : Fin 2) : (P.label i (dir b)).val=B.pair d b :=
    congrArg Subtype.val ((P.label i).apply_symm_apply _)
  have distinct : dir 0 ≠ dir 1 := by
    intro eq
    have no : (0 : Fin 2) ≠ 1 := by decide
    exact no ((B.pair d).injective ((label 0).symm.trans ((congrArg (fun z => (P.label i z).val) eq).trans (label 1))))
  obtain ⟨h,otherDirs⟩ := remaining _ _ distinct
  have free (b : Fin 2) : P.route (R.option i k) (dir b)=none := by
    have raw := B.window i n d att k near (dir b) b (label b)
    exact P.noRoute _ _ raw.1 raw.2
  exact ⟨h,fun t ne => (otherDirs t ne).elim (fun eq => eq ▸ free 0) (fun eq => eq ▸ free 1)⟩

/-- From actual terminal routes and two physical blocked hues at a double
to the local data for the ordinary conflict graph. -/
noncomputable def Ports.localRoutes (P : Ports R E) (B : DoubleWindows P ex)
    (full : ∀ i (five : 2*m i+5=5), (¬∃ v d, owner v=i ∧ ex.atDouble v=some d) → ∀ h,
      Full owner P.route i h → ∀ v, owner v=i → ∀ w, P.route v h=some w →
      FullDirection (G:=G) (R.pentagon i five) (R.physical (owner w)) (R.site v) (R.site w)) :
    LocalRoutes (optionGraph owner R.site Prod.fst P.variableAt E (fun u v => ∃ d, s(u,v)∈ex.pairs d)) R ex := by
  refine ⟨P.route,P.covers ex,?_,B.uniqueDouble,?_,full⟩
  · intro v d hit
    obtain ⟨n,eq⟩ := R.all (owner v) v rfl
    have contact : ex.atDouble (R.option (owner v) n)=some d := by rw [eq]; exact hit
    have atSite := B.onlyOneDirection (owner v) n d contact n (Or.inr (Or.inl rfl))
    simpa only [eq] using atSite
  · intro i _ touch
    obtain ⟨v,d,who,hit⟩ := touch
    obtain ⟨n,eq⟩ := R.all i v who
    exact ⟨n,B.onlyOneDirection i n d (eq ▸ hit)⟩

/-- Select representatives using the graph of all terminal traces, then solve
the live constraints activated by those same representatives. -/
theorem Ports.selectPhysical [Fintype I] [Fintype V] (B : DoubleWindows P ex)
    (full : ∀ i (five : 2*m i+5=5), (¬∃ v d, owner v=i ∧ ex.atDouble v=some d) → ∀ h,
      Full owner P.route i h → ∀ v, owner v=i → ∀ w, P.route v h=some w →
      FullDirection (G:=G) (R.pentagon i five) (R.physical (owner w)) (R.site v) (R.site w))
    (noFive : G.CliqueFree 5) (no33 : ¬Nonempty (K33Subdivision G))
    (tag : Pin V → T) (tags : Tags tag E)
    (directions : ∀ a b : W × Fin 3, a.1=b.1 →
      tag (tip (P.variableAt a))=tag (tip (P.variableAt b)) → a=b)
    (live : (I → W) → Pin V → Pin V → Prop)
    (ready : ∀ f : I → W, (∀ i, owner (f i)=i) →
      (∀ i j, i≠j → ¬(optionGraph owner R.site Prod.fst P.variableAt E
        (fun u v => ∃ d, s(u,v)∈ex.pairs d)).Adj (f i) (f j)) →
      (∀ {p q}, live f p q → E p q) ∧ (∀ {p q}, live f p q → live f q p) ∧ OneWire (live f)) :
    ∃ (rep : I → W) (value : V → Bool), (∀ i, owner (rep i)=i) ∧
      (∀ i j, i≠j → R.site (rep i)≠R.site (rep j) ∧ ¬∃ d, s(rep i,rep j)∈ex.pairs d) ∧
      (∀ a : W × Fin 3, (∃ i, rep i=a.1) → value (P.variableAt a)=true) ∧
      ∀ p q, live rep p q → ¬(value p.var=p.val ∧ value q.var=q.val) := by
  classical
  obtain ⟨geometry,_⟩ := physicalGeometry R (P.localRoutes B full) noFive no33
  exact selectAndSolve owner R.site Prod.fst P.variableAt E _ geometry tag P.matching tags
    P.single directions live ready

#print axioms PlanarTotal.Closure.SelectionNetwork.Ports.localRoutes
#print axioms PlanarTotal.Closure.SelectionNetwork.Ports.selectPhysical

end PlanarTotal.Closure.SelectionNetwork
