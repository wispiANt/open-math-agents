import Erdos151EndpointOverlap

-- Uses: #73107 (core links, @tameraktasTU), #90353 (H1, @wispiANt).
open Finset SimpleGraph Erdos151EndpointOverlap
open scoped Classical

namespace Erdos151DegreeMixing

private theorem sum_bound {α : Type*} (S : Finset α) (f g : α → ℕ)
    (h : ∀ x ∈ S, f x ≤ g x) : (∑ x ∈ S, f x) ≤ ∑ x ∈ S, g x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [sum_insert hx, sum_insert hx]
    exact Nat.add_le_add (h x (mem_insert_self x S)) (ih fun y hy => h y (mem_insert_of_mem hy))

private theorem scale_sum {α : Type*} (s : Finset α) (k : ℕ) (f : α → ℕ) :
    k*(∑ x ∈ s, f x) = ∑ x ∈ s, k*f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [sum_insert hx, sum_insert hx, Nat.mul_add, ih]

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

/-- A high-degree page uses four more units than the minimum page degree. -/
theorem high_page_cap {n} (C : SimpleGraph (Fin n)) (x y : Fin n)
    (three : (pages C x y).card = 3)
    (minimum : ∀ w, 0 < C.degree w → 8 ≤ C.degree w)
    (weight : (∑ w ∈ pages C x y, C.degree w) ≤ 30) :
    ((pages C x y).filter (fun w => C.degree w = 12)).card ≤ 1 := by
  classical
  let T := pages C x y
  have lower := sum_bound T (fun w => 8 + 4*(if C.degree w = 12 then 1 else 0)) (fun w => C.degree w) (by
    intro w hw
    have xw : C.Adj x w := (C.mem_neighborFinset x w).mp (mem_filter.mp hw).1
    have lo := minimum w ((C.degree_pos_iff_exists_adj w).mpr ⟨x,xw.symm⟩)
    by_cases h : C.degree w = 12 <;> simp [h,lo])
  rw [sum_add_distrib, ← scale_sum, ← card_filter] at lower
  change T.card = 3 at three
  change (∑ w ∈ T, C.degree w) ≤ 30 at weight
  change (T.filter (fun w => C.degree w = 12)).card ≤ 1
  simp only [sum_const, smul_eq_mul, three] at lower
  omega

private theorem row_count {n} (C : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    (∑ u ∈ S, ((S.filter (C.Adj u)).filter (fun z => C.degree z = 12)).card) =
    ∑ z ∈ S, (S.filter (C.Adj z)).card * (if C.degree z = 12 then 1 else 0) := by
  classical
  simp_rw [card_filter (fun z => C.degree z = 12)]
  exact reroot C S _

/-- If every edge at v qualifies, the three link neighbors contributed
by each degree-12 neighbor of v are disjoint from the others. -/
theorem neighbor_cap {n} (C : SimpleGraph (Fin n)) (v : Fin n)
    (exactly : ∀ u, C.Adj v u → (pages C v u).card = 3)
    (page : ∀ u, C.Adj v u → ((pages C v u).filter (fun z => C.degree z = 12)).card ≤ 1) :
    3*((C.neighborFinset v).filter (fun z => C.degree z = 12)).card ≤ C.degree v := by
  classical
  let S := C.neighborFinset v
  have ct := sum_bound S _ (fun _ => 1) (fun u hu => page u ((C.mem_neighborFinset v u).mp hu))
  change (∑ u ∈ S, ((S.filter (C.Adj u)).filter (fun z => C.degree z = 12)).card) ≤
    ∑ _u ∈ S, 1 at ct
  rw [row_count] at ct
  have eqn := Finset.sum_congr (s₁ := S) rfl (fun u hu => congrArg
    (fun k => k * (if C.degree u = 12 then 1 else 0)) (exactly u ((C.mem_neighborFinset v u).mp hu)))
  change (∑ u ∈ S, (S.filter (C.Adj u)).card * _) = _ at eqn
  rw [eqn, ← scale_sum, ← card_filter] at ct
  simpa [S] using ct

section Order61
variable (G C : SimpleGraph (Fin 61)) (sub : C ≤ G)
  (h4 : G.CliqueFree 4) (bad : 61 ≤ cliqueTransversalNumber G + 12)
  (deg : ∀ u, (univ.filter (G.Adj u)).card ≤ 12)
  (h1 : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R1.H1)
  (exactly : ∀ x y, C.Adj x y → (pages C x y).card = 3)
  (minimum : ∀ w, 0 < C.degree w → 8 ≤ C.degree w)
include sub h4 bad deg h1 exactly minimum

theorem eight_twelve_edges
    (large : 51 ≤ (univ.filter (fun w => 0 < C.degree w)).card) :
    (∑ v ∈ univ.filter (fun w => C.degree w = 8),
      ((C.neighborFinset v).filter (fun w => C.degree w = 12)).card) ≤
    2*(univ.filter (fun w => C.degree w = 8)).card := by
  classical
  have pt (v) (eight : C.degree v = 8) :
      ((C.neighborFinset v).filter (fun w => C.degree w = 12)).card ≤ 2 := by
    have cap := neighbor_cap C v (exactly v) (fun u vu => high_page_cap C v u
      (exactly v u vu) minimum (edge_page_cap G C sub h4 bad deg h1 exactly minimum vu (by
        simp only [bonus,eight,if_true]
        omega)))
    omega
  have s := sum_bound (univ.filter (fun w => C.degree w = 8)) _ (fun _ => 2)
    (fun v hv => pt v (mem_filter.mp hv).2)
  simpa [Nat.mul_comm] using s

theorem large_degree_mix
    (large : 53 ≤ (univ.filter (fun w => 0 < C.degree w)).card) :
    8*(univ.filter (fun w => C.degree w = 12)).card ≤
    2*(univ.filter (fun w => C.degree w = 8)).card +
    3*(univ.filter (fun w => C.degree w = 10)).card := by
  classical
  let flag := fun (k : ℕ) (w : Fin 61) => if C.degree w = k then 1 else 0
  have df (w) : (univ.filter (C.Adj w)).card = C.degree w := by
    rw [← C.neighborFinset_eq_filter,C.card_neighborFinset_eq_degree]
  have pt (v) : ((C.neighborFinset v).filter (fun w => C.degree w = 12)).card ≤
      2*flag 8 v + 3*flag 10 v + 4*flag 12 v := by
    have cap := neighbor_cap C v (exactly v) (fun u vu => high_page_cap C v u
      (exactly v u vu) minimum (edge_page_cap G C sub h4 bad deg h1 exactly minimum vu (by omega)))
    have le := (card_le_card (show univ.filter (C.Adj v) ⊆ univ.filter (G.Adj v) from
      fun w hw => mem_filter.mpr ⟨mem_univ w,sub (mem_filter.mp hw).2⟩)).trans (deg v)
    rw [df] at le
    have opt : C.degree v = 0 ∨ C.degree v = 8 ∨ C.degree v = 10 ∨ C.degree v = 12 := by
      by_cases z : C.degree v = 0
      · exact Or.inl z
      · exact Or.inr (Erdos151ExactThree.degree_options C exactly v
          (minimum v (Nat.pos_of_ne_zero z)) le)
    calc
      _ ≤ C.degree v / 3 := by omega
      _ ≤ _ := by rcases opt with e|e|e|e <;> simp [flag,e]
  have total := sum_bound univ _ _ (fun v _ => pt v)
  have counted : (∑ v : Fin 61, ((C.neighborFinset v).filter (fun w => C.degree w = 12)).card) =
      12*(univ.filter (fun w => C.degree w = 12)).card := by
    simp_rw [C.neighborFinset_eq_filter]
    rw [row_count]
    simp_rw [df]
    have replace (v : Fin 61) :
        C.degree v * (if C.degree v = 12 then 1 else 0) =
        12 * flag 12 v := by by_cases e : C.degree v = 12 <;> simp [flag,e]
    simp_rw [replace]
    rw [← scale_sum,card_filter]
  rw [counted,sum_add_distrib,sum_add_distrib,← scale_sum,← scale_sum,← scale_sum] at total
  simp only [flag, ← card_filter] at total
  omega

end Order61
end Erdos151DegreeMixing
