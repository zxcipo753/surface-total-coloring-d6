module

public import Closure.OptionDirections
public import PortSelection

@[expose] public section

namespace PlanarTotal.Closure.SelectionNetwork

open SimpleGraph PlanarTotal.PortSelection OptionDirections

variable {V W I X D T : Type*}

/-- The conflict graph on single options. Edges encode a physical coincidence,
an excluded option pair or a terminal trace. Same-part pairs are discarded. -/
def optionGraph (circle : W → I) (site : W → X) (terminal : D → W) (variableAt : D → V)
    (E : Pin V → Pin V → Prop) (excluded : W → W → Prop) : SimpleGraph W :=
  SimpleGraph.fromRel (fun u v => circle u≠circle v ∧
    (site u=site v ∨ excluded u v ∨ Conflict E terminal variableAt u v))

/-- A trace starting in a given direction names at most one option at its opposite
terminal. Opposite terminal variables may be indexed non-surjectively. -/
theorem traceOptionUnique {E : Pin V → Pin V → Prop} (matching : Matching E)
    (terminal : D → W) (variableAt : D → V)
    (owners : ∀ i j, variableAt i=variableAt j → terminal i=terminal j)
    (single : ∀ i {p q}, p.var=variableAt i → E p q → p=tip (variableAt i))
    {start : Pin V} {i j : D} (left : Trace E start (tip (variableAt i)))
    (right : Trace E start (tip (variableAt j))) : terminal i=terminal j := by
  have endPt (k : D) : Terminal E (tip (variableAt k)) := by
    intro q edge
    have eq := single k (p:=(tip (variableAt k)).turn) rfl edge
    have atPos := congrArg Pin.pos eq
    simp [tip,Pin.turn] at atPos
  exact owners _ _ (congrArg Pin.var (terminalPartnerUnique matching (endPt _) (endPt _) left right))

/-- Static geometry selects the options. The live relation may then depend
on precisely that selection. The output simultaneously realises all selected
terminal requests and respects every live edge. -/
theorem selectAndSolve [Fintype V] [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    (circle : W → I) (site : W → X) (terminal : D → W) (variableAt : D → V)
    (E : Pin V → Pin V → Prop) (excluded : W → W → Prop)
    (geometry : Geometry (optionGraph circle site terminal variableAt E excluded) circle X)
    (tag : Pin V → T) (matching : Matching E) (tags : Tags tag E)
    (single : ∀ i {p q}, p.var=variableAt i → E p q → p=tip (variableAt i))
    (directions : ∀ i j, terminal i=terminal j → tag (tip (variableAt i))=tag (tip (variableAt j)) → i=j)
    (live : (I → W) → Pin V → Pin V → Prop)
    (ready : ∀ f : I → W, (∀ i, circle (f i)=i) →
      (∀ i j, i≠j → ¬(optionGraph circle site terminal variableAt E excluded).Adj (f i) (f j)) →
      (∀ {p q}, live f p q → E p q) ∧ (∀ {p q}, live f p q → live f q p) ∧ OneWire (live f)) :
    ∃ (rep : I → W) (value : V → Bool), (∀ i, circle (rep i)=i) ∧
      (∀ i j, i≠j → site (rep i)≠site (rep j) ∧ ¬excluded (rep i) (rep j)) ∧
      (∀ k, (∃ i, rep i=terminal k) → value (variableAt k)=true) ∧
      ∀ p q, live rep p q → ¬(value p.var=p.val ∧ value q.var=q.val) := by
  classical
  obtain ⟨rep,atPart,independent⟩ := optionTransversal geometry
  have clear {i j : I} (ij : i≠j) :
      ¬(site (rep i)=site (rep j) ∨ excluded (rep i) (rep j) ∨ Conflict E terminal variableAt (rep i) (rep j)) := by
    intro problem
    apply independent i j ij
    have distinct : circle (rep i)≠circle (rep j) := by simpa only [atPart] using ij
    apply (SimpleGraph.fromRel_adj _ _ _).mpr
    exact ⟨fun h => distinct (congrArg circle h),Or.inl ⟨distinct,problem⟩⟩
  obtain ⟨le,symm,one⟩ := ready rep atPart independent
  let selected (w : W) := ∃ i, rep i=w
  have compatible (u v : W) (hu : selected u) (hv : selected v) : ¬Conflict E terminal variableAt u v := by
    obtain ⟨i,rfl⟩ := hu
    obtain ⟨j,rfl⟩ := hv
    intro conflict
    by_cases same : i=j
    · exact conflict.1 (congrArg rep same)
    · exact clear same (Or.inr (Or.inr conflict))
  obtain ⟨value,on,valid⟩ := solveNetwork matching tags le symm one terminal variableAt single directions selected compatible
  exact ⟨rep,value,atPart,fun _ _ ne => ⟨fun h => clear ne (Or.inl h), fun h => clear ne (Or.inr (Or.inl h))⟩,on,valid⟩

#print axioms PlanarTotal.Closure.SelectionNetwork.traceOptionUnique
#print axioms PlanarTotal.Closure.SelectionNetwork.selectAndSolve

end PlanarTotal.Closure.SelectionNetwork
