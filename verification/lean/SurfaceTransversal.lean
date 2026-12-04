module

public import Closure.Colourful
public import SurfaceFilling

@[expose] public section

namespace PlanarTotal.Closure.SurfaceTransversal

open Finset SimpleGraph Chains SurfaceFilling

variable {W I : Type*} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]

def partUnion (c : W → I) (S : Finset I) : Finset W := univ.filter (fun v => c v∈S)

omit [DecidableEq W] [Fintype I] in
@[simp] theorem mem_partUnion (c : W → I) (S : Finset I) (v : W) :
    v∈partUnion c S ↔ c v∈S := by simp [partUnion]

def Independent (J : SimpleGraph W) (s : Finset W) : Prop :=
  ∀ u∈s, ∀ v∈s, ¬J.Adj u v

omit [DecidableEq W] [Fintype I] in
private theorem faces (J : SimpleGraph W) (c : W → I) (S : Finset I) (s : Finset W) :
    IndepFace (J.induce (↑(partUnion c S) : Set W))
      (Function.Embedding.subtype fun v : W => v∈partUnion c S) s ↔ restricted (Independent J) c S s := by
  constructor
  · rintro ⟨support,good⟩
    have inside (v : W) (hv : v ∈ s) : v∈partUnion c S := by
      obtain ⟨u,eq⟩ := support v hv
      exact eq ▸ u.property
    exact ⟨fun u hu v hv => good ⟨u,inside u hu⟩ ⟨v,inside v hv⟩ hu hv,
      fun w hw => (mem_partUnion c S w).mp (inside w hw)⟩
  · rintro ⟨good,inside⟩
    exact ⟨fun w hw => ⟨⟨w,(mem_partUnion c S w).mpr (inside w hw)⟩,rfl⟩,
      fun u v hu hv => good u.val hu v.val hv⟩

/-- If every induced union of parts of a finite subcubic graph satisfies the
potential bound, the graph has an independent transversal of all the parts. -/
theorem strictDensityTransversal (J : SimpleGraph W) [DecidableRel J.Adj] (c : W → I)
    (sub : ∀ w, J.degree w ≤ 3)
    (density : ∀ S : Finset I, let t := partUnion c S
      2*(J.induce (↑t : Set W)).edgeFinset.card + 18*S.card ≤ 6*t.card + 16) :
    ∃ rep : I → W, (∀ i, c (rep i)=i) ∧ ∀ i j, i≠j → ¬J.Adj (rep i) (rep j) := by
  classical
  have fill (S : Finset I) : Fills (restricted (Independent J) c S) S.card := by
    let t := partUnion c S
    let K := J.induce (↑t : Set W)
    have d : 2*K.edgeFinset.card + 18*S.card ≤ 6*t.card + 16 := density S
    have n : Fintype.card (↑t : Set W) = t.card := Fintype.card_coe _
    have enough : 9*(S.card : ℤ) ≤ PlanarTotal.SubcubicDensity.potential K + 8 := by
      unfold PlanarTotal.SubcubicDensity.potential
      rw [n]; omega
    have source := subcubicFillsWithSlack K (Function.Embedding.subtype fun w : W => w∈t)
      (fun v => (degree_induced_le J t v).trans (sub v.val)) S.card enough
    intro j hj z hz cycle
    obtain ⟨b,hb,eq⟩ := source j hj z (hz.mono fun s h => (faces J c S s).mpr h) cycle
    exact ⟨b,hb.mono (fun s h => (faces J c S s).mp h),eq⟩
  obtain ⟨s,indep,allParts⟩ := colourfulFace (Independent J) c (by simp [Independent]) fill
  choose rep mem right using allParts
  exact ⟨rep,right,fun i j _ => indep _ (mem i) _ (mem j)⟩

#print axioms PlanarTotal.Closure.SurfaceTransversal.strictDensityTransversal

end PlanarTotal.Closure.SurfaceTransversal
