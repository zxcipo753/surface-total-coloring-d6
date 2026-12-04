module

public import Closure.CycleCore

@[expose] public section

namespace PlanarTotal.Closure.Lists

open SimpleGraph Finset
variable {X K : Type*} [Fintype X] [DecidableEq X] [DecidableEq K] [Nonempty K]
variable {G : SimpleGraph X} [DecidableRel G.Adj] {n : Nat} (R : Rim G n)

theorem Rim.internalDegree (i : Fin (n+3)) : inside G R.sites (R.site i)=2 := by
  classical
  have same : ((cycleGraph (n+3)).neighborFinset i).map R.site =
      G.neighborFinset (R.site i) ∩ R.sites := by
    ext v; constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp h
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((R.adjacent _ _).mpr
        (((cycleGraph _).mem_neighborFinset _ _).mp hj)),R.member _⟩
    · intro h
      obtain ⟨edge,hv⟩ := Finset.mem_inter.mp h
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_map.mpr ⟨j,((cycleGraph _).mem_neighborFinset _ _).mpr
        ((R.adjacent _ _).mp ((G.mem_neighborFinset _ _).mp edge)),rfl⟩
  unfold inside; rw [←same,Finset.card_map]
  exact cycleGraph_degree_three_le

omit [Fintype X] [DecidableRel G.Adj] in
/-- Three ordinary colours suffice on the rim. The image bound is retained
when the palette on the surrounding core is larger. -/
theorem Rim.threeColours (T : Finset K) (three : 3≤T.card) :
    ∃ f, Painted G (fun _ => T) R.sites f ∧ (R.sites.image f).card≤3 := by
  classical
  obtain ⟨embed⟩ : Nonempty (Fin 3 ↪ (↑T : Type _)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using three)
  let tri := cycleGraph.tricoloring (n+3) (by omega)
  let value (i : Fin (n+3)) := (embed (tri i)).val
  let f := Function.extend R.site value (fun _ => Classical.choice ‹Nonempty K›)
  have atSite (i) : f (R.site i) = value i := R.site.injective.extend_apply _ _ _
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro v hv; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    rw [atSite]; exact (embed (tri i)).property
  · intro u hu v hv edge
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    rw [atSite,atSite]; intro eq
    exact tri.valid ((R.adjacent _ _).mp edge) (embed.injective (Subtype.ext eq))
  · let U := univ.image (fun i : Fin 3 => (embed i).val)
    have incl : R.sites.image f ⊆ U := by
      intro v hv
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_image.mpr ⟨tri i,Finset.mem_univ _,(atSite i).symm⟩
    exact (Finset.card_le_card incl).trans (by simpa [U] using
      (Finset.card_image_le (s:=(univ : Finset (Fin 3))) (f:=fun i => (embed i).val)))

/-- A cycle together with one vertex representing an extra original edge. Its
rim neighbourhood has two sites for a pendant edge, or four sites for a chord. -/
theorem Rim.listCore (z : X) (off : z∉R.sites) {a b : Fin (n+3)} (ab : a≠b)
    (za : G.Adj z (R.site a)) (zb : G.Adj z (R.site b))
    (gaps : inside G R.sites z≤2 ∨ 4≤ inside G R.sites z)
    (L : X → Finset K) (enough : ∀ v∈insert z R.sites, inside G (insert z R.sites) v ≤ (L v).card) :
    ∃ f, Painted G L (insert z R.sites) f := by
  classical
  let C := insert z R.sites
  obtain ⟨conn,after⟩ := R.linkedCore z off ab za zb
  apply fromUniform G C (Finset.insert_nonempty _ _) conn after _ L enough
  intro T sizes
  have incl : R.sites⊆C := Finset.subset_insert _ _
  have strict := inside_lt G incl za.symm (Finset.mem_insert_self _ _) off
  rw [R.internalDegree] at strict
  have three : 3≤T.card := strict.trans_le (sizes (R.site a) (incl (R.member a)))
  obtain ⟨f,⟨choose,good⟩,imageSize⟩ := R.threeColours T three
  let used := (G.neighborFinset z ∩ R.sites).image f
  have room : used.card<T.card := by
    rcases gaps with low | high
    · have upper : used.card≤ inside G R.sites z := Finset.card_image_le
      omega
    · have high' : 4≤ inside G C z := high.trans (Finset.card_le_card (Finset.inter_subset_inter_left incl))
      have four := high'.trans (sizes z (Finset.mem_insert_self _ _))
      have u : used.card≤(R.sites.image f).card := Finset.card_le_card (Finset.image_subset_image Finset.inter_subset_right)
      omega
  have existsFresh : ∃ k∈T, k∉used := by
    by_contra! contra; exact (Nat.not_le_of_gt room) (Finset.card_le_card contra)
  obtain ⟨k,legal,free⟩ := existsFresh
  let g (v : X) := if v=z then k else f v
  have diff {v : X} (hv : v∈R.sites) : v≠z := fun eq => off (eq ▸ hv)
  have apart {v : X} (hv : v∈R.sites) (edge : G.Adj z v) : k≠f v := by
    intro eq; apply free
    exact Finset.mem_image.mpr ⟨v,Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge,hv⟩,eq.symm⟩
  refine ⟨g,?_,?_⟩
  · intro v hv
    rcases Finset.mem_insert.mp hv with rfl | old
    · simpa [g] using legal
    · simpa [g,diff old] using choose v old
  · intro u hu v hv edge
    rcases Finset.mem_insert.mp hu with rfl | ou
    · rcases Finset.mem_insert.mp hv with rfl | ov
      · exact False.elim (G.loopless.irrefl _ edge)
      · simpa [g,diff ov] using apart ov edge
    · rcases Finset.mem_insert.mp hv with rfl | ov
      · simpa [g,diff ou] using (apart ou edge.symm).symm
      · simpa [g,diff ou,diff ov] using good _ ou _ ov edge

#print axioms PlanarTotal.Closure.Lists.Rim.listCore

end PlanarTotal.Closure.Lists
