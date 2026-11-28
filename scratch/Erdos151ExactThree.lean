import Erdos151SharedWitnesses
import Mathlib.Combinatorics.SimpleGraph.Dart

open Finset SimpleGraph
open scoped Classical

namespace Erdos151ExactThree

-- Degree-sum argument from Mathlib.Combinatorics.SimpleGraph.DegreeSum
-- Copyright (c) 2020 Kyle Miller. All rights reserved. Apache-2.0.
-- Adapted to the narrower imports above.
namespace Handshake
universe u
variable {V : Type u} (G : SimpleGraph V)

section DegreeSum

variable [Fintype V] [DecidableRel G.Adj]

theorem dart_fst_fiber [DecidableEq V] (v : V) :
    ({d : G.Dart | d.fst = v} : Finset _) = univ.image (G.dartOfNeighborSet v) := by
  ext d
  simp only [mem_image, true_and, mem_filter, SetCoe.exists, mem_univ]
  constructor
  · rintro rfl
    exact ⟨_, d.adj, by ext <;> rfl⟩
  · rintro ⟨e, he, rfl⟩
    rfl

theorem dart_fst_fiber_card_eq_degree [DecidableEq V] (v : V) :
    #{d : G.Dart | d.fst = v} = G.degree v := by
  simpa only [dart_fst_fiber, Finset.card_univ, card_neighborSet_eq_degree] using
    card_image_of_injective univ (G.dartOfNeighborSet_injective v)

theorem dart_card_eq_sum_degrees : Fintype.card G.Dart = ∑ v, G.degree v := by
  have := Classical.decEq V
  simp only [← card_univ, ← dart_fst_fiber_card_eq_degree]
  exact card_eq_sum_card_fiberwise (by simp)

variable {G} in
theorem Dart.edge_fiber [DecidableEq V] (d : G.Dart) :
    ({d' : G.Dart | d'.edge = d.edge} : Finset _) = {d, d.symm} :=
  Finset.ext fun d' => by simpa using dart_edge_eq_iff d' d

theorem dart_edge_fiber_card [DecidableEq V] (e : Sym2 V) (h : e ∈ G.edgeSet) :
    #{d : G.Dart | d.edge = e} = 2 := by
  obtain ⟨v, w⟩ := e
  let d : G.Dart := ⟨(v, w), h⟩
  convert! congr_arg card (Dart.edge_fiber d)
  rw [card_insert_of_notMem, card_singleton]
  rw [mem_singleton]
  exact d.symm_ne.symm

theorem dart_card_eq_twice_card_edges : Fintype.card G.Dart = 2 * #G.edgeFinset := by
  classical
  rw [← card_univ]
  rw [@card_eq_sum_card_fiberwise _ _ _ Dart.edge _ G.edgeFinset fun d _h =>
      by rw [mem_coe, mem_edgeFinset]; apply Dart.edge_mem]
  rw [← mul_comm, sum_const_nat]
  intro e h
  apply dart_edge_fiber_card G e
  rwa [← mem_edgeFinset]

/-- The degree-sum formula.  This is also known as the handshaking lemma, which might
more specifically refer to `SimpleGraph.even_card_odd_degree_vertices`. -/
theorem sum_degrees_eq_twice_card_edges : ∑ v, G.degree v = 2 * #G.edgeFinset :=
  (dart_card_eq_sum_degrees G).symm.trans (dart_card_eq_twice_card_edges G)

end DegreeSum
end Handshake

private theorem scale_sum {α : Type*} (s : Finset α) (k : ℕ) (f : α → ℕ) :
    k*(∑ x ∈ s, f x) = ∑ x ∈ s, k*f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [sum_insert hx, sum_insert hx, Nat.mul_add, ih]

-- Ordered-triangle count adapted from @tameraktasTU, open-math-agents PR #15032.
private lemma sum_link_eq_six_tri {n : ℕ} (C : SimpleGraph (Fin n)) :
    (∑ v : Fin n, ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) =
      6 * (C.cliqueFinset 3).card := by
  classical
  have hstep : ∀ v : Fin n,
      (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) =
        2 * ((C.cliqueFinset 3).filter (fun t => v ∈ t)).card := by
    intro v
    let P := (C.neighborFinset v ×ˢ C.neighborFinset v).filter (fun p => C.Adj p.1 p.2)
    have hP : P.card = ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.card_filter]
    rw [← hP]
    let f : Fin n × Fin n → Finset (Fin n) := fun p => {v, p.1, p.2}
    have hmaps : ∀ p ∈ P, f p ∈ (C.cliqueFinset 3).filter (fun t => v ∈ t) := by
      intro ⟨a, b⟩ hp
      simp only [P, mem_filter, mem_product, C.mem_neighborFinset] at hp
      refine mem_filter.mpr ⟨C.mem_cliqueFinset_iff.mpr ?_, by simp [f]⟩
      exact is3Clique_triple_iff.mpr ⟨hp.1.1, hp.1.2, hp.2⟩
    have hfib : ∀ t ∈ (C.cliqueFinset 3).filter (fun t => v ∈ t),
        (P.filter (fun p => f p = t)).card = 2 := by
      intro t ht
      obtain ⟨ht3, hvt⟩ := mem_filter.mp ht
      have hcl := C.mem_cliqueFinset_iff.mp ht3
      have hcard : (t.erase v).card = 2 := by rw [card_erase_of_mem hvt, hcl.2]
      obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp hcard
      have ht_eq : t = {v, a, b} := by rw [← insert_erase hvt, heq]
      have hva : C.Adj v a := hcl.1 hvt (by rw [ht_eq]; simp) (by
        intro h; have : a ∈ t.erase v := by rw [heq]; simp
        exact (mem_erase.mp this).1 h.symm)
      have hvb : C.Adj v b := hcl.1 hvt (by rw [ht_eq]; simp) (by
        intro h; have : b ∈ t.erase v := by rw [heq]; simp
        exact (mem_erase.mp this).1 h.symm)
      have hab' : C.Adj a b := hcl.1 (by rw [ht_eq]; simp) (by rw [ht_eq]; simp) hab
      have hset : P.filter (fun p => f p = t) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [P, f, mem_filter, mem_product, C.mem_neighborFinset, mem_insert, mem_singleton,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨hvx, hvy⟩, hxy⟩, hfeq⟩
          have hx : x ∈ ({a, b} : Finset (Fin n)) := by
            have hx1 : x ∈ t := by rw [← hfeq]; simp
            have hx2 : x ∈ t.erase v := mem_erase.mpr ⟨hvx.ne.symm, hx1⟩
            rwa [heq] at hx2
          have hy : y ∈ ({a, b} : Finset (Fin n)) := by
            have hy1 : y ∈ t := by rw [← hfeq]; simp
            have hy2 : y ∈ t.erase v := mem_erase.mpr ⟨hvy.ne.symm, hy1⟩
            rwa [heq] at hy2
          simp only [mem_insert, mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact (C.irrefl hxy).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact (C.irrefl hxy).elim
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨⟨hva, hvb⟩, hab'⟩, ht_eq.symm⟩
          · refine ⟨⟨⟨hvb, hva⟩, hab'.symm⟩, ?_⟩
            rw [ht_eq]; ext z; simp [or_comm]
      rw [hset, card_pair]
      intro h
      exact hab (Prod.mk.inj h).1
    have hcnt := Finset.card_eq_sum_card_fiberwise hmaps
    rw [hcnt, Finset.sum_congr rfl hfib]
    simp [mul_comm]
  simp_rw [hstep, ← scale_sum]
  have hsum3 : (∑ v : Fin n, ((C.cliqueFinset 3).filter (fun t => v ∈ t)).card) =
      3 * (C.cliqueFinset 3).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have h3 : ∀ t ∈ C.cliqueFinset 3, (∑ v : Fin n, if v ∈ t then 1 else 0) = 3 := by
      intro t ht
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact (C.mem_cliqueFinset_iff.mp ht).2
    rw [Finset.sum_congr rfl h3]
    simp [mul_comm]
  rw [hsum3]
  omega

private theorem sum_bound {α : Type*} (S : Finset α) (f g : α → ℕ)
    (h : ∀ x ∈ S, f x ≤ g x) : (∑ x ∈ S, f x) ≤ ∑ x ∈ S, g x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [sum_insert hx, sum_insert hx]
    exact Nat.add_le_add (h x (mem_insert_self x S)) (ih fun y hy => h y (mem_insert_of_mem hy))

private theorem attained {α : Type*} (S : Finset α) (f g : α → ℕ)
    (h : ∀ x ∈ S, f x ≤ g x) (rev : (∑ x ∈ S, g x) ≤ ∑ x ∈ S, f x)
    (x) (hx : x ∈ S) : f x = g x := by
  classical
  have rest := sum_bound (S.erase x) f g (fun y hy => h y (mem_erase.mp hy).2)
  have e := S.add_sum_erase f hx
  have e' := S.add_sum_erase g hx
  have pt := h x hx
  omega

theorem exact_three {n} (C : SimpleGraph (Fin n))
    (dense : C.edgeFinset.card ≤ (C.cliqueFinset 3).card)
    (cap : ∀ v u, C.Adj v u → ((C.neighborFinset v).filter (C.Adj u)).card ≤ 3)
    {v u} (vu : C.Adj v u) : ((C.neighborFinset v).filter (C.Adj u)).card = 3 := by
  classical
  let row := fun v => ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card
  let limit := fun v => ∑ _u ∈ C.neighborFinset v, 3
  have le (v) : row v ≤ limit v := sum_bound _ _ _ (fun u hu => cap v u ((C.mem_neighborFinset v u).mp hu))
  have total : (∑ v, limit v) = 6*C.edgeFinset.card := by
    simp only [limit, sum_const, smul_eq_mul, C.card_neighborFinset_eq_degree]
    simp_rw [Nat.mul_comm (C.degree _) 3]
    rw [← scale_sum, Handshake.sum_degrees_eq_twice_card_edges]
    omega
  have rev : (∑ v, limit v) ≤ ∑ v, row v := by
    rw [total, show (∑ v, row v) = _ from sum_link_eq_six_tri C]
    omega
  have eqrow := attained univ row limit (fun v _ => le v) rev v (mem_univ _)
  exact attained _ _ (fun _ => 3) (fun w hw => cap v w ((C.mem_neighborFinset v w).mp hw))
    eqrow.ge u ((C.mem_neighborFinset v u).mpr vu)

theorem degree_even {n} (C : SimpleGraph (Fin n))
    (exactly : ∀ v u, C.Adj v u → ((C.neighborFinset v).filter (C.Adj u)).card = 3)
    (v : Fin n) : Even (C.degree v) := by
  classical
  let S := C.neighborFinset v
  let H := C.induce (S : Set (Fin n))
  have regular (u : S) : H.degree u = 3 := by
    rw [← H.card_neighborFinset_eq_degree]
    rw [← exactly v u ((C.mem_neighborFinset v u).mp u.property)]
    symm
    apply Finset.card_bij (fun x hx => (⟨x,(mem_filter.mp hx).1⟩ : S))
    · intro x hx
      exact (H.mem_neighborFinset u _).mpr (mem_filter.mp hx).2
    · intro x _ y _ eq
      exact congrArg Subtype.val eq
    · intro w hw
      exact ⟨w.val,mem_filter.mpr ⟨w.property,(H.mem_neighborFinset u w).mp hw⟩,rfl⟩
  have count := Handshake.sum_degrees_eq_twice_card_edges H
  simp only [regular, sum_const, smul_eq_mul, card_univ, S, C.coe_neighborFinset,
    C.card_neighborSet_eq_degree] at count
  exact ⟨C.degree v / 2, by omega⟩

theorem degree_options {n} (C : SimpleGraph (Fin n))
    (exactly : ∀ v u, C.Adj v u → ((C.neighborFinset v).filter (C.Adj u)).card = 3)
    (v : Fin n) (lo : 8 ≤ C.degree v) (hi : C.degree v ≤ 12) :
    C.degree v = 8 ∨ C.degree v = 10 ∨ C.degree v = 12 := by
  obtain ⟨k,hk⟩ := degree_even C exactly v
  omega


private theorem degree_filter {n} (C : SimpleGraph (Fin n)) (v : Fin n) :
    (univ.filter (C.Adj v)).card = C.degree v := by
  rw [← C.neighborFinset_eq_filter, C.card_neighborFinset_eq_degree]

/-- A large core leaves at most eight isolated vertices, so a core edge
cannot require nine witnesses of core degree below eight. -/
theorem page_weight {G C : SimpleGraph (Fin 61)} (sub : C ≤ G)
    (tri : ∀ u v, C.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z)
    (h4 : G.CliqueFree 4) (bad : 61 ≤ cliqueTransversalNumber G + 12)
    (deg : ∀ u, (univ.filter (G.Adj u)).card ≤ 12)
    (h1 : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R1.H1)
    (large : 53 ≤ (univ.filter (fun w => 0 < C.degree w)).card)
    (minimum : ∀ w, 0 < C.degree w → 8 ≤ C.degree w)
    (exactly : ∀ v u, C.Adj v u → ((C.neighborFinset v).filter (C.Adj u)).card = 3)
    {v u} (vu : C.Adj v u) :
    (∑ w ∈ (C.neighborFinset v).filter (C.Adj u), C.degree w) ≤ 30 := by
  classical
  let T := (C.neighborFinset v).filter (C.Adj u)
  have evens : Even (∑ w ∈ T, C.degree w) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert w S hw ih =>
      rw [sum_insert hw]
      exact (degree_even C exactly w).add ih
  by_contra! high
  obtain ⟨k,hk⟩ := evens
  change 30 < ∑ w ∈ T, C.degree w at high
  have heavy : 64 ≤ (∑ w ∈ T, (univ.filter (C.Adj w)).card) + 4*8 + (12-G.indepNum) := by
    simp_rw [degree_filter]
    omega
  have nine := Erdos151SharedWitnesses.nine_witnesses G C sub tri h4 bad deg h1 (sub vu)
    T (exactly v u vu) (fun w hw => ⟨sub ((C.mem_neighborFinset v w).mp (mem_filter.mp hw).1),
      sub (mem_filter.mp hw).2⟩) 8 heavy
  have small := (card_le_card (filter_subset _ _)).trans' nine
  simp_rw [degree_filter] at small
  have incl : univ.filter (fun w => C.degree w < 8) ⊆ univ.filter (fun w => ¬ 0 < C.degree w) := by
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _, fun pos => (Nat.not_lt_of_ge (minimum w pos)) (mem_filter.mp hw).2⟩
  have iso := small.trans (card_le_card incl)
  have total := card_filter_add_card_filter_not (s := univ) (fun w => 0 < C.degree w)
  rw [card_univ,Fintype.card_fin] at total
  omega

private theorem reroot {n} (C : SimpleGraph (Fin n)) (S : Finset (Fin n)) (f : Fin n → ℕ) :
    (∑ u ∈ S, ∑ z ∈ S.filter (C.Adj u), f z) =
      ∑ z ∈ S, (S.filter (C.Adj z)).card * f z := by
  classical
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  calc
    _ = ∑ u ∈ S, if C.Adj z u then f z else 0 := by
      apply sum_congr rfl
      intro u _
      by_cases a : C.Adj z u
      · simp [a,a.symm]
      · simp [a,show ¬ C.Adj u z from fun h => a h.symm]
    _ = _ := by rw [← sum_filter, sum_const_nat (m := f z) (fun _ _ => rfl)]

theorem local_mean {n} (C : SimpleGraph (Fin n))
    (exactly : ∀ v u, C.Adj v u → ((C.neighborFinset v).filter (C.Adj u)).card = 3)
    (page : ∀ v u, C.Adj v u → (∑ w ∈ (C.neighborFinset v).filter (C.Adj u), C.degree w) ≤ 30)
    (v : Fin n) : (∑ w ∈ C.neighborFinset v, C.degree w) ≤ 10*C.degree v := by
  classical
  have h := sum_bound (C.neighborFinset v) _ (fun _ => 30)
    (fun u hu => page v u ((C.mem_neighborFinset v u).mp hu))
  rw [reroot] at h
  have eqn := Finset.sum_congr (s₁ := C.neighborFinset v) rfl (fun u hu =>
    congrArg (fun k => k*C.degree u) (exactly v u ((C.mem_neighborFinset v u).mp hu)))
  rw [eqn, ← scale_sum] at h
  simp only [sum_const, smul_eq_mul, C.card_neighborFinset_eq_degree] at h
  omega


/-- Counting the local mean at each vertex bounds the number of degree-12
vertices relative to the number of degree-8 vertices. Isolates are allowed. -/
theorem global_degree_counts {n} (C : SimpleGraph (Fin n))
    (options : ∀ v, C.degree v = 0 ∨ C.degree v = 8 ∨ C.degree v = 10 ∨ C.degree v = 12)
    (mean : ∀ v, (∑ w ∈ C.neighborFinset v, C.degree w) ≤ 10*C.degree v) :
    3*(univ.filter (fun v => C.degree v = 12)).card ≤
      2*(univ.filter (fun v => C.degree v = 8)).card := by
  classical
  have budget := sum_bound univ _ _ (fun v _ => mean v)
  simp_rw [C.neighborFinset_eq_filter] at budget
  rw [reroot] at budget
  simp_rw [degree_filter] at budget
  have point (v : Fin n) :
      C.degree v * C.degree v + 16*(if C.degree v = 8 then 1 else 0) =
      10*C.degree v + 24*(if C.degree v = 12 then 1 else 0) := by
    rcases options v with e|e|e|e <;> simp [e]
  have balance := Finset.sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun v _ => point v)
  rw [sum_add_distrib, sum_add_distrib, ← scale_sum univ 16, ← scale_sum univ 24,
    ← card_filter, ← card_filter] at balance
  omega


theorem large_core_at_61 {G C : SimpleGraph (Fin 61)} (sub : C ≤ G)
    (h4 : G.CliqueFree 4) (bad : 61 ≤ cliqueTransversalNumber G + 12)
    (deg : ∀ u, (univ.filter (G.Adj u)).card ≤ 12)
    (h1 : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R1.H1)
    (large : 53 ≤ (univ.filter (fun w => 0 < C.degree w)).card)
    (minimum : ∀ w, 0 < C.degree w → 8 ≤ C.degree w)
    (dense : Nat.card C.edgeSet ≤ Nat.card (C.cliqueSet 3))
    (cap : ∀ v u, C.Adj v u → ((C.neighborFinset v).filter (C.Adj u)).card ≤ 3) :
    3*(univ.filter (fun v => C.degree v = 12)).card ≤
      2*(univ.filter (fun v => C.degree v = 8)).card := by
  classical
  have hd : C.edgeFinset.card ≤ (C.cliqueFinset 3).card := by
    simpa [edgeFinset,cliqueFinset] using dense
  have ex3 := fun v u (vu : C.Adj v u) => exact_three C hd cap vu
  have tri (u v) (uv : C.Adj u v) : ∃ z, G.Adj u z ∧ G.Adj v z := by
    have ct := ex3 u v uv
    obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < _ from ct ▸ (by decide : 0 < 3))
    exact ⟨w,sub ((C.mem_neighborFinset u w).mp (mem_filter.mp hw).1),sub (mem_filter.mp hw).2⟩
  apply global_degree_counts C
  · intro v
    by_cases z : C.degree v = 0
    · exact Or.inl z
    · have le : (univ.filter (C.Adj v)).card ≤ (univ.filter (G.Adj v)).card :=
        card_le_card (fun w hw => mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp hw).2⟩)
      rw [degree_filter] at le
      exact Or.inr (degree_options C ex3 v (minimum v (Nat.pos_of_ne_zero z)) (le.trans (deg v)))
  · exact local_mean C ex3 (fun _ _ vu => page_weight sub tri h4 bad deg h1 large minimum ex3 vu)

end Erdos151ExactThree
