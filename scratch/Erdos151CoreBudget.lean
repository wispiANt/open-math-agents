import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R1

open Finset SimpleGraph
open scoped Classical

namespace Erdos151CoreBudget

private abbrev Lone {n} (G : SimpleGraph (Fin n)) (u v : Fin n) :=
  G.Adj u v ∧ ¬ ∃ z, G.Adj u z ∧ G.Adj v z

/-- Edges of a subgraph supported on triangles of G consume degree in G
independently of the lone edges. -/
theorem degree_budget {n} (G C : SimpleGraph (Fin n)) (sub : C ≤ G)
    (tri : ∀ u v, C.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z) (u : Fin n) :
    (univ.filter (C.Adj u)).card + (univ.filter (Lone G u)).card ≤
      (univ.filter (G.Adj u)).card := by
  classical
  have dis : Disjoint (univ.filter (C.Adj u)) (univ.filter (Lone G u)) := by
    apply Finset.disjoint_left.mpr
    intro v hc hl
    exact (mem_filter.mp hl).2.2 (tri u v (mem_filter.mp hc).2)
  rw [← card_union_of_disjoint dis]
  apply card_le_card
  intro v hv
  rcases mem_union.mp hv with hc | hl
  · exact mem_filter.mpr ⟨mem_univ _, sub (mem_filter.mp hc).2⟩
  · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hl).2.1⟩

theorem weighted {n D} (G C : SimpleGraph (Fin n)) (sub : C ≤ G)
    (tri : ∀ u v, C.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z)
    (h4 : G.CliqueFree 4) (bad : n ≤ cliqueTransversalNumber G + D)
    (deg : ∀ u, (univ.filter (G.Adj u)).card ≤ D)
    (h1 : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R1.H1)
    (I : Finset (Fin n)) (ind : G.IsIndepSet (I : Set (Fin n))) :
    2*n + I.card + (∑ u ∈ I, (univ.filter (C.Adj u)).card) + (D - G.indepNum) +
      (∑ v : Fin n, ((I.filter (Lone G v)).card - 2)) ≤ (D+4)*D := by
  classical
  have count := h1 n G h4 D bad I ind
  change 2*n + (D+1)*I.card + (D-G.indepNum) +
    (∑ v : Fin n, ((I.filter (Lone G v)).card - 2)) ≤
    (D+4)*D + ∑ u ∈ I, (univ.filter (Lone G u)).card at count
  have sums (S : Finset (Fin n)) :
      (∑ u ∈ S, (univ.filter (C.Adj u)).card) +
      (∑ u ∈ S, (univ.filter (Lone G u)).card) ≤ D * S.card := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert u S hu ih =>
      rw [sum_insert hu, sum_insert hu, card_insert_of_notMem hu, Nat.mul_succ]
      have atU := (degree_budget G C sub tri u).trans (deg u)
      omega
  have sum := sums I
  rw [Nat.add_mul, Nat.one_mul] at count
  omega

/-- A book's pages in the ambient graph are pairwise nonadjacent. -/
theorem independent_pages {n} {G : SimpleGraph (Fin n)} (h4 : G.CliqueFree 4)
    {x y : Fin n} (xy : G.Adj x y) (I : Finset (Fin n))
    (pages : ∀ u ∈ I, G.Adj x u ∧ G.Adj y u) : G.IsIndepSet (I : Set (Fin n)) := by
  intro u hu v hv _ uv
  obtain ⟨xu,yu⟩ := pages u hu
  obtain ⟨xv,yv⟩ := pages v hv
  have t : G.IsNClique 3 {x,y,u} := is3Clique_triple_iff.mpr ⟨xy,xu,yu⟩
  apply h4 _ (t.insert (a := v) ?_)
  intro w hw
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact xv.symm
  · exact yv.symm
  · exact uv.symm

theorem eight_degree_bound {n D} (G C : SimpleGraph (Fin n)) (sub : C ≤ G)
    (tri : ∀ u v, C.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z)
    (h4 : G.CliqueFree 4) (bad : n ≤ cliqueTransversalNumber G + D)
    (deg : ∀ u, (univ.filter (G.Adj u)).card ≤ D)
    (h1 : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R1.H1)
    (I : Finset (Fin n)) (ind : G.IsIndepSet (I : Set (Fin n)))
    (eight : ∀ u ∈ I, 8 ≤ (univ.filter (C.Adj u)).card) :
    2*n + 9*I.card + (D - G.indepNum) ≤ (D+4)*D := by
  have w := weighted G C sub tri h4 bad deg h1 I ind
  have sumLower (S : Finset (Fin n)) (hs : S ⊆ I) :
      8*S.card ≤ ∑ u ∈ S, (univ.filter (C.Adj u)).card := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert u S hu ih =>
      rw [sum_insert hu, card_insert_of_notMem hu, Nat.mul_succ]
      have atU := eight u (hs (mem_insert_self u S))
      have rest := ih ((Finset.subset_insert u S).trans hs)
      omega
  have lower := sumLower I Subset.rfl
  omega

/-- At order 61, any book has at most seven pages of degree at least eight
in a triangle-supported subgraph if a free 13-set does not exist. -/
theorem book_at_61 (G C : SimpleGraph (Fin 61)) (sub : C ≤ G)
    (tri : ∀ u v, C.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z)
    (h4 : G.CliqueFree 4) (bad : 61 ≤ cliqueTransversalNumber G + 12)
    (deg : ∀ u, (univ.filter (G.Adj u)).card ≤ 12)
    (h1 : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R1.H1)
    {x y : Fin 61} (xy : G.Adj x y) (I : Finset (Fin 61))
    (pages : ∀ u ∈ I, G.Adj x u ∧ G.Adj y u)
    (eight : ∀ u ∈ I, 8 ≤ (univ.filter (C.Adj u)).card) : I.card ≤ 7 := by
  have bound := eight_degree_bound G C sub tri h4 bad deg h1 I
    (independent_pages h4 xy I pages) eight
  omega

end Erdos151CoreBudget
