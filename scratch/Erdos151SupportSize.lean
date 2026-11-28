import H1Proof
import Erdos151DegreeMixing
import Erdos151CoreBudget

open Finset SimpleGraph Erdos151Counting
open scoped Classical
namespace Erdos151SupportSize

-- H1Proof is the staged H1 proof (fork commit 3510f3b4), compiled as module H1Proof.
-- Uses #90353 for the lone-edge count and the root desk's private-neighbor argument.
private theorem list_independent {n : ℕ} (G : SimpleGraph (Fin n)) (S : List (Fin n))
    (ind : S.Pairwise (fun x y => ¬ G.Adj x y)) : G.IsIndepSet (S.toFinset : Set (Fin n)) := by
  intro x hx y hy _
  exact independent_pairwise_members G.Adj (fun _ _ => Adj.symm) (fun _ => G.irrefl)
    S ind x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy)

private theorem independent_members {n} (G : SimpleGraph (Fin n)) {T : Finset (Fin n)}
    (ind : G.IsIndepSet (T : Set (Fin n))) : ∀ x ∈ T.toList, ∀ y ∈ T.toList, ¬ G.Adj x y := by
  intro x hx y hy e
  exact ind (Finset.mem_toList.mp hx) (Finset.mem_toList.mp hy) e.ne e

private theorem maximum_residual_list {n} (G : SimpleGraph (Fin n)) (R : Fin n → Prop) :
    ∃ B, MaximumIndependent G.Adj R B := by
  classical
  let candidates := (univ : Finset (Finset (Fin n))).filter
    (fun (T : Finset (Fin n)) => (∀ x ∈ T, R x) ∧ G.IsIndepSet (T : Set (Fin n)))
  have mem (S : Finset (Fin n)) :
      S ∈ candidates ↔ (∀ x ∈ S, R x) ∧ G.IsIndepSet (S : Set (Fin n)) := by simp [candidates]
  have he : ∅ ∈ candidates := (mem _).mpr ⟨by simp, by simp⟩
  obtain ⟨T, ht, top⟩ := candidates.exists_max_image Finset.card ⟨_,he⟩
  obtain ⟨inR,ind⟩ := (mem T).mp ht
  refine ⟨T.toList, T.nodup_toList, fun x hx => inR x (Finset.mem_toList.mp hx),
    List.pairwise_of_forall_mem_list (independent_members G ind), ?_⟩
  intro S hs sr si
  have hc := top S.toFinset ((mem _).mpr
    ⟨fun x hx => sr x (List.mem_toFinset.mp hx), list_independent G S si⟩)
  simpa [List.toFinset_card_of_nodup hs] using hc

private theorem neighbors_on_list {V : Type} [DecidableEq V] (T : Finset V)
    (p : V → Prop) [DecidablePred p] :
    (T.toList.filter (fun x => decide (p x))).length = (T.filter p).card := by
  simpa [List.countP_eq_length_filter] using (T.nodup_toList.card_eq_countP (P := p)).symm

private theorem incidences_append {V : Type} (E : V → V → Prop) [DecidableRel E]
    (A X Y : List V) :
    incidences E A (X ++ Y) = incidences E A X + incidences E A Y := by
  induction A with
  | nil => simp [incidences]
  | cons a as ih =>
    simp only [incidences, List.map_cons, List.sum_cons, List.filter_append, List.length_append] at *
    omega

private theorem incidences_swap {V : Type} (E : V → V → Prop) [DecidableRel E]
    (symm : ∀ x y, E x y → E y x) (X Y : List V) : incidences E X Y = incidences E Y X := by
  have single (x : V) (ys : List V) :
      incidences E [x] ys = incidences E ys [x] := by
    induction ys with
    | nil => simp [incidences]
    | cons y ys ih =>
      have eq : E y x ↔ E x y := ⟨symm y x, symm x y⟩
      by_cases h : E x y
      · have rev := eq.mpr h
        simpa [incidences, h, rev, Nat.add_comm] using ih
      · have rev : ¬ E y x := fun e => h (eq.mp e)
        simpa [incidences, h, rev] using ih
  induction X with
  | nil =>
    clear single symm
    induction Y with
    | nil => rfl
    | cons y ys ih =>
      change 0 = 0 + incidences E ys []
      exact (Nat.zero_add _).symm ▸ ih
  | cons x xs ih =>
    change incidences E ([x] ++ xs) Y = incidences E Y ([x] ++ xs)
    rw [incidences_append, ← single, ← ih]
    simp [incidences]

/-- Disjoint vertex classes around B fit within the degree bound. This applies
directly to the concatenated list after its lack of repetitions is established. -/
private theorem incidence_capacity {V : Type} (E : V → V → Prop) [DecidableRel E]
    (B targets : List V) (D : Nat)
    (degree : ∀ b ∈ B, (targets.filter (fun y => decide (E b y))).length ≤ D) :
    incidences E B targets ≤ B.length * D := by
  induction B with
  | nil => simp [incidences]
  | cons b bs ih =>
    have first := degree b (by simp)
    have tail := ih (fun v hv => degree v (by simp [hv]))
    change (targets.filter (fun y => decide (E b y))).length + incidences E bs targets ≤ (bs.length + 1) * D
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Every chosen vertex set in this degree-bounded graph has an independent
subset containing at least one eighth of its vertices. -/
theorem private_bound {n} (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4)
    (deg : ∀ u, (univ.filter (G.Adj u)).card ≤ 12) (S : Finset (Fin n)) :
    ∃ I ⊆ S, G.IsIndepSet (I : Set (Fin n)) ∧ S.card ≤ 8*I.card := by
  classical
  obtain ⟨B,hB⟩ := maximum_residual_list G (fun x => x ∈ S)
  let I := B.toFinset
  let R := S \ I
  have inside : I ⊆ S := fun _ h => hB.2.1 _ (List.mem_toFinset.mp h)
  have four : ∀ x y z w, G.Adj x y → G.Adj x z → G.Adj y z →
      G.Adj x w → G.Adj y w → ¬ G.Adj z w := by
    intro x y z w xy xz yz xw yw zw
    have t : G.IsNClique 3 {x,y,z} := is3Clique_triple_iff.mpr ⟨xy,xz,yz⟩
    apply h4 _ (t.insert (a := w) ?_)
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact xw.symm
    · exact yw.symm
    · exact zw.symm
  have lower := residual_incidence_lower_bound G.Adj _ B R.toList hB four R.nodup_toList
    (fun x hx => by
      have p := mem_sdiff.mp (Finset.mem_toList.mp hx)
      exact ⟨p.1,fun hb => p.2 (List.mem_toFinset.mpr hb)⟩)
  change 2*R.toList.length ≤ incidences G.Adj R.toList B + 2*B.length at lower
  rw [incidences_swap G.Adj (fun _ _ h => h.symm)] at lower
  have cap := incidence_capacity G.Adj B R.toList 12 (fun b _ => by
    rw [neighbors_on_list]
    exact (card_le_card (show R.filter (G.Adj b) ⊆ univ.filter (G.Adj b) from
      fun u hu => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩)).trans (deg b))
  have r : R.card = S.card - I.card := card_sdiff_of_subset inside
  have i : I.card = B.length := List.toFinset_card_of_nodup hB.1
  rw [Finset.length_toList] at lower
  exact ⟨I,inside,list_independent G B hB.2.2.1,by omega⟩

/-- Counts the vertices at or above a specified core degree. -/
theorem layer_bound (G C : SimpleGraph (Fin 61)) (sub : C ≤ G)
    (tri : ∀ u v, C.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z)
    (h4 : G.CliqueFree 4) (bad : 61 ≤ cliqueTransversalNumber G + 12)
    (deg : ∀ u, (univ.filter (G.Adj u)).card ≤ 12) (d : ℕ) :
    ∃ b : ℕ, (univ.filter (fun v => d ≤ C.degree v)).card ≤ 8*b ∧
      (d+1)*b + (12-G.indepNum) ≤ 70 := by
  classical
  obtain ⟨I,inside,ind,size⟩ := private_bound G h4 deg (univ.filter (fun v => d ≤ C.degree v))
  have weighted := Erdos151CoreBudget.weighted G C sub tri h4 bad deg OMA.solution I ind
  have lower (S : Finset (Fin 61)) (hs : S ⊆ I) :
      S.card*d ≤ ∑ u ∈ S, (univ.filter (C.Adj u)).card := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert u S hu ih =>
      have atU := (mem_filter.mp (inside (hs (mem_insert_self u S)))).2
      rw [card_insert_of_notMem hu,Nat.succ_mul,sum_insert hu,← C.neighborFinset_eq_filter,C.card_neighborFinset_eq_degree]
      have rest := ih ((Finset.subset_insert u S).trans hs)
      omega
  have w := lower I Subset.rfl
  refine ⟨I.card,size,?_⟩
  rw [Nat.add_mul, Nat.one_mul,Nat.mul_comm d I.card]
  omega

theorem core_size (G C : SimpleGraph (Fin 61)) (sub : C ≤ G)
    (tri : ∀ u v, C.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z)
    (h4 : G.CliqueFree 4) (bad : 61 ≤ cliqueTransversalNumber G + 12)
    (deg : ∀ u, (univ.filter (G.Adj u)).card ≤ 12)
    (minimum : ∀ v, 0 < C.degree v → 8 ≤ C.degree v) :
    (univ.filter (fun v => 0 < C.degree v)).card ≤ 56 ∧
    (univ.filter (fun v => 10 ≤ C.degree v)).card ≤ 48 ∧
    (univ.filter (fun v => 12 ≤ C.degree v)).card ≤ 40 := by
  obtain ⟨b,hb,wb⟩ := layer_bound G C sub tri h4 bad deg 8
  obtain ⟨c,hc,wc⟩ := layer_bound G C sub tri h4 bad deg 10
  obtain ⟨e,he,we⟩ := layer_bound G C sub tri h4 bad deg 12
  have support := card_le_card (show univ.filter (fun v => 0 < C.degree v) ⊆
      univ.filter (fun v => 8 ≤ C.degree v) from fun v hv =>
        mem_filter.mpr ⟨mem_univ _,minimum v (mem_filter.mp hv).2⟩)
  exact ⟨by omega,by omega,by omega⟩

theorem large_core_twelves (G C : SimpleGraph (Fin 61)) (sub : C ≤ G)
    (h4 : G.CliqueFree 4) (bad : 61 ≤ cliqueTransversalNumber G + 12)
    (deg : ∀ u, (univ.filter (G.Adj u)).card ≤ 12)
    (minimum : ∀ v, 0 < C.degree v → 8 ≤ C.degree v)
    (large : 53 ≤ (univ.filter (fun w => 0 < C.degree w)).card)
    (dense : Nat.card C.edgeSet ≤ Nat.card (C.cliqueSet 3))
    (cap : ∀ v u, C.Adj v u → ((C.neighborFinset v).filter (C.Adj u)).card ≤ 3) :
    let m := (univ.filter (fun w => 0 < C.degree w)).card
    let c := (univ.filter (fun w => C.degree w = 12)).card
    m ≤ 56 ∧ 25*c ≤ 6*m ∧ c ≤ 13 := by
  classical
  let layer := fun (k : ℕ) => univ.filter (fun w => C.degree w = k)
  let S := univ.filter (fun w => 0 < C.degree w)
  have hd : C.edgeFinset.card ≤ (C.cliqueFinset 3).card := by
    simpa [edgeFinset,cliqueFinset] using dense
  have ex3 := fun v u (vu : C.Adj v u) => Erdos151ExactThree.exact_three C hd cap vu
  have tri (u v) (uv : C.Adj u v) : ∃ z, G.Adj u z ∧ G.Adj v z := by
    have ct := ex3 u v uv
    obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < _ from ct ▸ (by decide : 0 < 3))
    exact ⟨w, sub ((C.mem_neighborFinset u w).mp (mem_filter.mp hw).1),sub (mem_filter.mp hw).2⟩
  have total := (core_size G C sub tri h4 bad deg minimum).1
  have first := Erdos151ExactThree.large_core_at_61 sub h4 bad deg OMA.solution large minimum dense cap
  have second := Erdos151DegreeMixing.large_degree_mix G C sub h4 bad deg OMA.solution ex3 minimum large
  have dis {i j : ℕ} (ij : i ≠ j) : Disjoint (layer i) (layer j) :=
    Finset.disjoint_left.mpr fun {_} hi hj => ij ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have inc {k : ℕ} (hk : 0 < k) : layer k ⊆ S := fun v hv =>
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2 ▸ hk⟩
  have count := card_le_card (show (layer 8 ∪ layer 10) ∪ layer 12 ⊆ S from
    union_subset (union_subset (inc (by decide)) (inc (by decide))) (inc (by decide)))
  rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨dis (by decide),dis (by decide)⟩),
    card_union_of_disjoint (dis (by decide))] at count
  change S.card ≤ 56 at total
  change 3*(layer 12).card ≤ 2*(layer 8).card at first
  change 8*(layer 12).card ≤ 2*(layer 8).card + 3*(layer 10).card at second
  change S.card ≤ 56 ∧ 25*(layer 12).card ≤ 6*S.card ∧ (layer 12).card ≤ 13
  exact ⟨total,by omega,by omega⟩

end Erdos151SupportSize
