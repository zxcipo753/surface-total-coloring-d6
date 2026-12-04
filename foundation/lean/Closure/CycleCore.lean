module

public import Closure.ListCore
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

@[expose] public section

namespace PlanarTotal.Closure.Lists

open SimpleGraph Finset
variable {X Y : Type*} [Fintype X] [DecidableEq X] (G : SimpleGraph X)

omit [Fintype X] in
theorem linkedImage [Fintype Y] [DecidableEq Y] (P : SimpleGraph Y) (conn : P.Preconnected)
    (f : Y → X) (edge : ∀ {a b}, P.Adj a b → G.Adj (f a) (f b)) :
    Linked G (univ.image f) := by
  classical
  intro T incl nonempty outside
  let U := univ.filter fun y => f y∈T
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp (incl hx)
  obtain ⟨w,hw,no⟩ := outside
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨a,ha,b,_,hb,ab⟩ := linkedUniv P conn U (Finset.subset_univ _)
    ⟨v,by simp [U,hx]⟩ ⟨y,Finset.mem_univ _,by simp [U,no]⟩
  exact ⟨f a,(Finset.mem_filter.mp ha).2,f b,Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩,
    fun h => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),edge ab⟩

omit [Fintype X] in
theorem linkedInsert {U : Finset X} (conn : Linked G U) {x y : X} (hy : y∈U)
    (xy : G.Adj x y) : Linked G (insert x U) := by
  intro T incl nonempty outside
  by_cases base : (T ∩ U).Nonempty
  · by_cases cut : ∃ b∈U, b∉T
    · obtain ⟨b,hb,no⟩ := cut
      obtain ⟨v,hv,w,hw,miss,edge⟩ := conn (T∩U) Finset.inter_subset_right base
        ⟨b,hb,fun h => no (Finset.mem_inter.mp h).1⟩
      exact ⟨v,(Finset.mem_inter.mp hv).1,w,Finset.mem_insert_of_mem hw,
        fun h => miss (Finset.mem_inter.mpr ⟨h,hw⟩),edge⟩
    · push Not at cut
      obtain ⟨w,hw,no⟩ := outside
      have eq : w=x := (Finset.mem_insert.mp hw).resolve_right (fun h => no (cut w h))
      subst w
      exact ⟨y,cut y hy,x,Finset.mem_insert_self _ _,no,xy.symm⟩
  · obtain ⟨v,hv⟩ := nonempty
    have none {w : X} (h : w∈U) : w∉T := fun mem => base ⟨w,Finset.mem_inter.mpr ⟨mem,h⟩⟩
    have eq : v=x := (Finset.mem_insert.mp (incl hv)).resolve_right (fun h => none h hv)
    subst v; exact ⟨x,hv,y,Finset.mem_insert_of_mem hy,none hy,xy⟩

/-- An induced cycle in the graph being list-coloured. When that graph is a
line graph, other edges between original sites do not affect this condition. -/
structure Rim (n : Nat) where
  site : Fin (n+3) ↪ X
  adjacent : ∀ i j, G.Adj (site i) (site j) ↔ (cycleGraph (n+3)).Adj i j

variable {G} {n : Nat} (R : Rim G n)

def Rim.sites := univ.image R.site

omit [Fintype X] in
@[simp] theorem Rim.member (i : Fin (n+3)) : R.site i∈R.sites := by
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

omit [Fintype X] in
theorem Rim.linked : Linked G R.sites :=
  linkedImage G _ preconnected_cycleGraph R.site (fun e => (R.adjacent _ _).mpr e)

private theorem nextEdge (i : Fin (n+3)) : (cycleGraph (n+3)).Adj i (i+1) := by
  rw [cycleGraph_adj]; right; abel

omit [Fintype X] in
theorem Rim.linkedErase (k : Fin (n+3)) : Linked G (R.sites.erase (R.site k)) := by
  let step (i : Fin (n+2)) := k+i.succ
  have imageEq : (univ.image (fun i => R.site (step i))) = R.sites.erase (R.site k) := by
    ext x; constructor
    · rintro h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_erase.mpr ⟨R.site.injective.ne (by simp [step]),R.member _⟩
    · intro h
      obtain ⟨neq,mem⟩ := Finset.mem_erase.mp h
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp mem
      have ne : j-k≠0 := fun eq => neq (congrArg R.site (sub_eq_zero.mp eq))
      obtain ⟨i,hi⟩ := Fin.exists_succ_eq_of_ne_zero ne
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg R.site (by simp [step,hi])⟩
  rw [←imageEq]
  apply linkedImage G (pathGraph (n+2)) (preconnected_pathGraph _)
  intro a b ab
  apply (R.adjacent _ _).mpr
  have next {i j : Fin (n+2)} (h : i.val+1=j.val) : step j = step i + 1 := by
    have eq : j.succ = i.succ+1 := by
      apply Fin.ext
      have small : i.succ.val+(1 : Fin (n+3)).val<n+3 := by simp; omega
      rw [Fin.val_add_eq_of_add_lt small]; simp; omega
    simp [step,eq,add_assoc]
  rcases pathGraph_adj.mp ab with h | h
  · rw [next h]; exact nextEdge _
  · rw [next h]; exact (nextEdge _).symm

omit [Fintype X] in
/-- The induced rim remains linked after any one deletion. Adding an outside
vertex with two distinct rim neighbours preserves this property. -/
theorem Rim.linkedCore (z : X) (off : z∉R.sites) {a b : Fin (n+3)} (ab : a≠b)
    (za : G.Adj z (R.site a)) (zb : G.Adj z (R.site b)) :
    Linked G (insert z R.sites) ∧ ∀ v∈insert z R.sites, Linked G ((insert z R.sites).erase v) := by
  refine ⟨linkedInsert G R.linked (R.member a) za,?_⟩
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | mem
  · simpa [off] using R.linked
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mem
  have ne : R.site i ≠ z := fun eq => off (eq ▸ R.member i)
  rw [Finset.erase_insert_of_ne ne.symm]
  by_cases same : i=a
  · subst i
    exact linkedInsert G (R.linkedErase a) (Finset.mem_erase.mpr ⟨R.site.injective.ne ab.symm,R.member b⟩) zb
  · exact linkedInsert G (R.linkedErase i) (Finset.mem_erase.mpr ⟨R.site.injective.ne (Ne.symm same),R.member a⟩) za

#print axioms PlanarTotal.Closure.Lists.Rim.linkedCore

end PlanarTotal.Closure.Lists
