module

public import Closure.Residual

@[expose] public section

namespace ProjectiveSix

open SimpleGraph Finset PlanarTotal.Closure PlanarTotal.Closure.Residual
variable {V : Type*}

/-- Extend a partial four-colouring over a subcubic graph, retaining the fixed values. -/
theorem extendSubcubic [Fintype V] [DecidableEq V] (Q : SimpleGraph V) [DecidableRel Q.Adj]
    (degree : ∀ v, Q.degree v ≤ 3) (unfilled : Finset V) (f : V → Hue)
    (valid : ∀ {u v}, Q.Adj u v → u ∉ unfilled → v ∉ unfilled → f u ≠ f v) :
    ∃ g : Q.Coloring Hue, ∀ v ∉ unfilled, g v = f v := by
  classical
  induction unfilled using Finset.induction_on generalizing f with
  | empty => exact ⟨Coloring.mk f (fun e => valid e (by simp) (by simp)), fun _ _ => rfl⟩
  | @insert x rest hx ih =>
    have less : ((Q.neighborFinset x).image f).card < (univ : Finset Hue).card := by
      have h := Finset.card_image_le (f := f) (s := Q.neighborFinset x)
      have d := degree x
      have c : (univ : Finset Hue).card = 4 := by decide
      rw [Q.card_neighborFinset_eq_degree] at h
      omega
    obtain ⟨c, _, fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card less
    let fixed := Function.update f x c
    have freshAt {y} (xy : Q.Adj x y) : c ≠ f y := by
      intro eq
      exact fresh (eq ▸ Finset.mem_image_of_mem f ((Q.mem_neighborFinset x y).mpr xy))
    have good : ∀ {u v}, Q.Adj u v → u ∉ rest → v ∉ rest → fixed u ≠ fixed v := by
      intro u v uv hU hV
      by_cases ux : u = x
      · subst u
        simpa [fixed, Function.update, uv.ne.symm] using freshAt uv
      by_cases vx : v = x
      · subst v
        simpa [fixed, Function.update, ux] using (freshAt uv.symm).symm
      simpa [fixed, Function.update, ux, vx] using valid uv (by simp [ux,hU]) (by simp [vx,hV])
    obtain ⟨g, agree⟩ := ih fixed good
    refine ⟨g, ?_⟩
    intro v hv
    have h : v ≠ x ∧ v ∉ rest := by simpa using hv
    simpa [fixed, Function.update, h.1] using agree v h.2

/-- Adapted from the published common-palette assembly. Only inner-coloured endpoints
need a proper base colour on the ambient graph. -/
theorem eightFromListedOnUnmarked (G Q : SimpleGraph V) (base : V → Hue) (mark : V → Option Hue)
    (vertexOK : ∀ {u v}, G.Adj u v → mark u = none → mark v = none → base u ≠ base v)
    (kept : G.edgeSet → Hue)
    (indep : ∀ {u v}, G.Adj u v → ∀ a, mark u=some a → mark v≠some a)
    (proper : ∀ {e d : G.edgeSet}, e.val∉Q.edgeSet → d.val∉Q.edgeSet →
      G.lineGraph.Adj e d → kept e≠kept d)
    (compatible : ∀ (e : G.edgeSet), e.val∉Q.edgeSet → ∀ v∈e.val, mark v≠some (kept e))
    (residual : Q.lineGraph.Coloring Hue) (listed : ∀ e, residual e∈innerList Q base mark e) :
    Nonempty (TotalColouring G (Fin 8)) := by
  classical
  let vc (v : V) : Hue ⊕ Hue := match mark v with
    | some a => Sum.inl a
    | none => Sum.inr (base v)
  let ec (e : G.edgeSet) : Hue ⊕ Hue :=
    if h : e.val∈Q.edgeSet then Sum.inr (residual ⟨e.val,h⟩) else Sum.inl (kept e)
  have vproper {u v : V} (uv : G.Adj u v) : vc u≠vc v := by
    cases hu : mark u with
    | none =>
      cases hv : mark v with
      | none => simpa [vc,hu,hv] using vertexOK uv hu hv
      | some b => simp [vc,hu,hv]
    | some a =>
      cases hv : mark v with
      | none => simp [vc,hu,hv]
      | some b =>
        have ne : a≠b := fun h => indep uv a hu (h ▸ hv)
        simpa [vc,hu,hv] using ne
  have eproper {e d : G.edgeSet} (ed : G.lineGraph.Adj e d) : ec e≠ec d := by
    by_cases he : e.val∈Q.edgeSet <;> by_cases hd : d.val∈Q.edgeSet
    · have adj : Q.lineGraph.Adj ⟨e.val,he⟩ ⟨d.val,hd⟩ := (lineGraph_adj_iff_exists.mpr
        ⟨fun h => ed.1 (Subtype.ext (congrArg (fun d : Q.edgeSet => d.val) h)),(lineGraph_adj_iff_exists.mp ed).2⟩)
      simpa [ec,he,hd] using residual.valid adj
    · simp [ec,he,hd]
    · simp [ec,he,hd]
    · simpa [ec,he,hd] using proper he hd ed
  have inc (v : V) (e : G.edgeSet) (touch : v∈e.val) : vc v≠ec e := by
    by_cases he : e.val∈Q.edgeSet
    · cases hm : mark v with
      | none =>
        have free := (mem_inner Q base mark _ _).mp (listed ⟨e.val,he⟩) v touch
        have diff : residual ⟨e.val,he⟩ ≠ base v := by simpa [forbidden,hm] using free
        simpa [vc,ec,he,hm] using diff.symm
      | some a => simp [vc,ec,he,hm]
    · cases hm : mark v with
      | none => simp [vc,ec,he,hm]
      | some a =>
        have diff : a ≠ kept e := fun eq => compatible e he v touch (eq ▸ hm)
        simpa [vc,ec,he,hm] using diff
  exact ⟨⟨Coloring.mk (fun v => finSumFinEquiv (vc v)) (fun h => finSumFinEquiv.injective.ne (vproper h)),
    Coloring.mk (fun e => finSumFinEquiv (ec e)) (fun h => finSumFinEquiv.injective.ne (eproper h)),
    fun v e hv => finSumFinEquiv.injective.ne (inc v e hv)⟩⟩

/-- A proper four-colouring just on the unmarked induced graph is sufficient. -/
theorem totalFromUnmarked [Fintype V] [DecidableEq V] (G Q : SimpleGraph V)
    [DecidableRel Q.Adj] (incl : Q ≤ G) (mark : V → Option Hue) (kept : G.edgeSet → Hue)
    (unmarkedColour : (G.induce {v | mark v = none}).Colorable 4)
    (indep : ∀ {u v}, G.Adj u v → ∀ a, mark u = some a → mark v ≠ some a)
    (proper : ∀ {e d : G.edgeSet}, e.val ∉ Q.edgeSet → d.val ∉ Q.edgeSet →
      G.lineGraph.Adj e d → kept e ≠ kept d)
    (compatible : ∀ (e : G.edgeSet), e.val ∉ Q.edgeSet → ∀ v ∈ e.val, mark v ≠ some (kept e))
    (sub : ∀ v, Q.degree v ≤ 3) (low : ∀ v, mark v = none → Q.degree v ≤ 2) :
    Nonempty (TotalColouring G (Fin 8)) := by
  classical
  let f (v : V) : Hue := if h : mark v = none then unmarkedColour.some ⟨v,h⟩ else 0
  let free := (univ : Finset V).filter (fun v => mark v ≠ none)
  have iffFree (v : V) : v ∉ free ↔ mark v = none := by simp [free]
  have good {u v} (uv : G.Adj u v) (hu : mark u = none) (hv : mark v = none) : f u ≠ f v := by
    have e : (G.induce {v | mark v = none}).Adj ⟨u,hu⟩ ⟨v,hv⟩ := uv
    simpa [f,hu,hv] using unmarkedColour.some.valid e
  obtain ⟨g, agree⟩ := extendSubcubic Q sub free f
    (fun e hu hv => good (incl e) ((iffFree _).mp hu) ((iffFree _).mp hv))
  obtain ⟨col, lists⟩ := residualListed Q g mark sub low
  apply eightFromListedOnUnmarked G Q g mark _ kept indep proper compatible col lists
  intro u v uv hu hv
  rw [agree u ((iffFree u).mpr hu), agree v ((iffFree v).mpr hv)]
  exact good uv hu hv

/-- Up to two further pentagon directions preserve the strict transversal bound. -/
theorem strictCount (s l L e pd ld arrivals ex : ℕ) (nonempty : 0 < s + l)
    (degreeSum : 2*e = pd + ld) (pent : pd ≤ 12*s + arrivals + ex)
    (long : ld ≤ 3*L) (capacity : arrivals + 18*l ≤ 3*L) (exceptions : ex ≤ 14) :
    9*(s+l-1) + e < 3*(5*s+L) := by omega

#print axioms ProjectiveSix.extendSubcubic
#print axioms ProjectiveSix.totalFromUnmarked
#print axioms ProjectiveSix.strictCount

end ProjectiveSix
