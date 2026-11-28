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


private theorem seven_through (G : SimpleGraph (Fin 61)) (h4 : G.CliqueFree 4)
    (deg : ∀ w, (univ.filter (G.Adj w)).card ≤ 12)
    (S : Finset (Fin 61)) (size : 54 ≤ S.card)
    (cap : ∀ I ⊆ S, G.IsIndepSet (I : Set (Fin 61)) → I.card ≤ 7)
    {v} (hv : v ∈ S) :
    ∃ I ⊆ S, v ∈ I ∧ G.IsIndepSet (I : Set (Fin 61)) ∧ I.card = 7 := by
  classical
  let closed := insert v (univ.filter (G.Adj v))
  let A := S \ closed
  have cn : v ∉ univ.filter (G.Adj v) := fun h => G.irrefl (mem_filter.mp h).2
  have csize : closed.card ≤ 13 := by
    dsimp only [closed]
    rw [card_insert_of_notMem cn]
    have := deg v
    omega
  have removed := card_le_card (inter_subset_right (s₁ := S) (s₂ := closed))
  have part := card_sdiff_add_card_inter S closed
  obtain ⟨J,jsub,ji,jc⟩ := private_bound G h4 deg A
  have noJ : v ∉ J := fun h => (mem_sdiff.mp (jsub h)).2 (mem_insert_self _ _)
  have ne {w} (hw : w ∈ J) : ¬G.Adj v w := fun e =>
    (mem_sdiff.mp (jsub hw)).2 (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,e⟩))
  have bigInd : G.IsIndepSet ((insert v J : Finset _) : Set (Fin 61)) := by
    intro x hx y hy nd e
    change x ∈ insert v J at hx
    change y ∈ insert v J at hy
    rcases mem_insert.mp hx with ex | jx
    · subst x
      rcases mem_insert.mp hy with ey | jy
      · exact nd ey.symm
      · exact ne jy e
    · rcases mem_insert.mp hy with ey | jy
      · subst y
        exact ne jx e.symm
      · exact ji jx jy nd e
  have sub : insert v J ⊆ S := insert_subset_iff.mpr ⟨hv,jsub.trans sdiff_subset⟩
  refine ⟨_,sub,mem_insert_self _ _,bigInd,?_⟩
  have ub := cap _ sub bigInd
  rw [card_insert_of_notMem noJ] at ub ⊢
  change (S \ closed).card ≤ 8*J.card at jc
  omega

private theorem incidence_floor (G : SimpleGraph (Fin 61)) (h4 : G.CliqueFree 4)
    (S I : Finset (Fin 61)) (ind : G.IsIndepSet (I : Set (Fin 61))) (isub : I ⊆ S)
    (ic : I.card = 7) (cap : ∀ J ⊆ S, G.IsIndepSet (J : Set (Fin 61)) → J.card ≤ 7) :
    2*(S \ I).card ≤ (∑ w ∈ I, ((S \ I).filter (G.Adj w)).card) + 2*7 := by
  classical
  let R := S \ I
  have maximum : MaximumIndependent G.Adj (fun u => u ∈ S) I.toList := by
    refine ⟨I.nodup_toList,fun u hu => isub (mem_toList.mp hu),
      List.pairwise_of_forall_mem_list (independent_members G ind),?_⟩
    intro B hd ib bi
    have bound := cap B.toFinset (fun u hu => ib u (List.mem_toFinset.mp hu))
      (list_independent G B bi)
    simpa only [length_toList,ic,List.toFinset_card_of_nodup hd] using bound
  have four : ∀ x y z w, G.Adj x y → G.Adj x z → G.Adj y z →
      G.Adj x w → G.Adj y w → ¬ G.Adj z w := by
    intro x y z w xy xz yz xw yw zw
    have t : G.IsNClique 3 {x,y,z} := is3Clique_triple_iff.mpr ⟨xy,xz,yz⟩
    apply h4 _ (t.insert (a := w) ?_)
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact xw.symm
    · exact yw.symm
    · exact zw.symm
  have low := residual_incidence_lower_bound G.Adj _ I.toList R.toList maximum four R.nodup_toList
    (fun u hu => by
      have p := mem_sdiff.mp (mem_toList.mp hu)
      exact ⟨p.1,fun hi => p.2 (mem_toList.mp hi)⟩)
  change 2*R.toList.length ≤ incidences G.Adj R.toList I.toList + 2*I.toList.length at low
  rw [incidences_swap G.Adj (fun _ _ e => e.symm),length_toList,length_toList,ic] at low
  let row := fun w => (R.filter (G.Adj w)).card
  have eqn : incidences G.Adj I.toList R.toList = ∑ w ∈ I, row w := by
    simp only [incidences,neighbors_on_list]
    rw [← List.sum_toFinset _ I.nodup_toList,I.toList_toFinset]
  rw [eqn] at low
  exact low

private theorem saturated_vertex (G : SimpleGraph (Fin 61)) (h4 : G.CliqueFree 4)
    (deg : ∀ w, (univ.filter (G.Adj w)).card ≤ 12)
    (S : Finset (Fin 61)) (size : S.card = 56)
    (cap : ∀ I ⊆ S, G.IsIndepSet (I : Set (Fin 61)) → I.card ≤ 7)
    {v} (hv : v ∈ S) : (univ.filter (G.Adj v)).card = 12 ∧ univ.filter (G.Adj v) ⊆ S := by
  classical
  obtain ⟨I,isub,vi,ind,ic⟩ := seven_through G h4 deg S (by omega) cap hv
  let R := S \ I
  let row := fun w => (R.filter (G.Adj w)).card
  have low := incidence_floor G h4 S I ind isub ic cap
  change 2*R.card ≤ (∑ w ∈ I, row w) + 2*7 at low
  have rc : R.card = 49 := by change (S \ I).card = 49; rw [card_sdiff_of_subset isub,size,ic]
  have inc (w) : R.filter (G.Adj w) ⊆ univ.filter (G.Adj w) :=
    fun a ha => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
  have upper (A : Finset (Fin 61)) : (∑ w ∈ A, row w) ≤ 12*A.card := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert w A hw ih =>
      have atW : row w ≤ 12 := (card_le_card (inc w)).trans (deg w)
      rw [sum_insert hw,card_insert_of_notMem hw,Nat.mul_succ]
      omega
  have others := upper (I.erase v)
  rw [card_erase_of_mem vi,ic] at others
  have split := I.add_sum_erase row vi
  have incl := inc v
  have count := card_le_card incl
  have d := deg v
  change row v ≤ _ at count
  have full : row v = (univ.filter (G.Adj v)).card := by omega
  have eqSet := Finset.eq_of_subset_of_card_le incl full.ge
  exact ⟨by omega, eqSet ▸ (filter_subset _ R).trans (sdiff_subset (s := S) (t := I))⟩

private theorem detached_neighborhood (G : SimpleGraph (Fin 61))
    (bad : 61 ≤ cliqueTransversalNumber G + 12) {x z : Fin 61}
    (N : Finset (Fin 61)) (neighbors : ∀ y ∈ N, G.Adj x y) (nc : N.card = 12)
    (zN : z ∉ N) (detached : ∀ {y}, y ∈ N → G.Adj y z → False) : False := by
  classical
  let F := insert z N
  have cover : G.IsCliqueTransversal Fᶜ := by
    intro K hK
    by_contra! miss
    have inside {u} (hu : u ∈ K) : u ∈ F := by simpa using miss u hu
    have notZ : z ∉ K := by
      intro zk
      obtain ⟨a,b,ak,bk,ab⟩ := one_lt_card_iff.mp hK.2
      have other : ∃ y ∈ K, y ≠ z := by
        by_cases az : a = z
        · exact ⟨b,bk,az ▸ ab.symm⟩
        · exact ⟨a,ak,az⟩
      obtain ⟨y,yk,yz⟩ := other
      exact detached ((mem_insert.mp (inside yk)).resolve_left yz) (hK.1.1 yk zk yz)
    have inN {u} (hu : u ∈ K) : u ∈ N :=
      (mem_insert.mp (inside hu)).resolve_left (fun uz => notZ (uz ▸ hu))
    have bigger : G.IsClique (↑(insert x K) : Set (Fin 61)) :=
      by simpa only [Finset.coe_insert] using hK.1.1.insert (fun u hu _ => neighbors u (inN hu))
    have xk := hK.1.2 bigger (subset_insert x K) (mem_insert_self x K)
    exact G.irrefl (neighbors x (inN xk))
  have bound : cliqueTransversalNumber G ≤ Fᶜ.card := csInf_le' ⟨_,cover,rfl⟩
  have fc : F.card = 13 := by change (insert z N).card = 13; rw [card_insert_of_notMem zN,nc]
  rw [card_compl,Fintype.card_fin,fc] at bound
  omega

/-- Equality in the private-neighbor bound at 56 produces a closed
12-regular part of the ambient graph. A vertex outside it extends any
one of its open neighborhoods to a free 13-set. -/
theorem strict_core_size (G C : SimpleGraph (Fin 61)) (sub : C ≤ G)
    (tri : ∀ u v, C.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z)
    (h4 : G.CliqueFree 4) (bad : 61 ≤ cliqueTransversalNumber G + 12)
    (deg : ∀ u, (univ.filter (G.Adj u)).card ≤ 12)
    (minimum : ∀ v, 0 < C.degree v → 8 ≤ C.degree v) :
    (univ.filter (fun v => 0 < C.degree v)).card ≤ 55 := by
  classical
  let S := univ.filter (fun v => 0 < C.degree v)
  have upper : S.card ≤ 56 := (core_size G C sub tri h4 bad deg minimum).1
  by_contra! tooBig
  change 55 < S.card at tooBig
  have size : S.card = 56 := by omega
  have cap (I : Finset (Fin 61)) (isub : I ⊆ S) (ind : G.IsIndepSet (I : Set (Fin 61))) :
      I.card ≤ 7 := by
    have w := Erdos151CoreBudget.eight_degree_bound G C sub tri h4 bad deg OMA.solution I ind
      (fun v hv => by
        rw [← C.neighborFinset_eq_filter,C.card_neighborFinset_eq_degree]
        exact minimum v (mem_filter.mp (isub hv)).2)
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  have sc : Sᶜ.card = 5 := by rw [card_compl,Fintype.card_fin,size]
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < Sᶜ.card by omega)
  have zout := mem_compl.mp hz
  let N := univ.filter (G.Adj x)
  obtain ⟨nc,ns⟩ := saturated_vertex G h4 deg S size cap hx
  have zN : z ∉ N := fun h => zout (ns h)
  have detached {y} (hy : y ∈ N) (e : G.Adj y z) : False :=
    zout ((saturated_vertex G h4 deg S size cap (ns hy)).2 (mem_filter.mpr ⟨mem_univ _,e⟩))
  exact detached_neighborhood G bad N (fun _ hy => (mem_filter.mp hy).2) nc zN detached


private theorem sum_mono {α : Type*} (A : Finset α) (f g : α → ℕ) (h : ∀ x ∈ A, f x ≤ g x) :
    (∑ x ∈ A, f x) ≤ ∑ x ∈ A, g x := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih =>
    rw [sum_insert hx,sum_insert hx]
    exact Nat.add_le_add (h _ (mem_insert_self _ _)) (ih fun _ hy => h _ (mem_insert_of_mem hy))

private theorem deficit_budget (G : SimpleGraph (Fin 61)) (h4 : G.CliqueFree 4)
    (deg : ∀ w, (univ.filter (G.Adj w)).card ≤ 12)
    (S I : Finset (Fin 61)) (isub : I ⊆ S)
    (ind : G.IsIndepSet (I : Set (Fin 61))) (ic : I.card = 7)
    (cap : ∀ J ⊆ S, G.IsIndepSet (J : Set (Fin 61)) → J.card ≤ 7) :
    (∑ w ∈ I, (12 - (S.filter (G.Adj w)).card)) + 2*S.card ≤ 112 := by
  classical
  let f := fun w => (S.filter (G.Adj w)).card
  have lo := incidence_floor G h4 S I ind isub ic cap
  rw [card_sdiff_of_subset isub,ic] at lo
  have more := sum_mono I _ f (fun w _ => card_le_card (show
    (S \ I).filter (G.Adj w) ⊆ S.filter (G.Adj w) from fun a ha =>
      mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩))
  have eqn (w) : 12 - f w + f w = 12 := Nat.sub_add_cancel ((card_le_card
    (show S.filter (G.Adj w) ⊆ univ.filter (G.Adj w) from fun a ha =>
      mem_filter.mpr ⟨mem_univ a,(mem_filter.mp ha).2⟩)).trans (deg w))
  have total := Finset.sum_congr (s₁ := I) rfl (fun w _ => eqn w)
  rw [sum_add_distrib] at total
  simp only [sum_const,smul_eq_mul,ic] at total
  change (∑ w ∈ I, (12-f w)) + 2*S.card ≤ 112
  have enough := card_le_card isub
  omega

/-- In a support of size 54 or 55, an independent triple has the same
deficit budget as a maximum independent seven-set. A triple exceeding
the budget has small enough closed neighborhoods to extend to seven. -/
theorem triple_deficit_budget (G : SimpleGraph (Fin 61)) (h4 : G.CliqueFree 4)
    (deg : ∀ w, (univ.filter (G.Adj w)).card ≤ 12)
    (S T : Finset (Fin 61)) (size : 54 ≤ S.card) (ts : T ⊆ S)
    (cap : ∀ J ⊆ S, G.IsIndepSet (J : Set (Fin 61)) → J.card ≤ 7)
    (ti : G.IsIndepSet (T : Set (Fin 61))) (tc : T.card = 3)
    (upper : S.card ≤ 55) :
    (∑ w ∈ T, (12 - (S.filter (G.Adj w)).card)) + 2*S.card ≤ 112 := by
  classical
  by_contra! excess
  let closed := fun w => insert w (S.filter (G.Adj w))
  let A := S \ T.biUnion closed
  have eqn (w) : (closed w).card + (12 - (S.filter (G.Adj w)).card) = 13 := by
    have d := (card_le_card (show S.filter (G.Adj w) ⊆ univ.filter (G.Adj w) from
      fun a ha => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩)).trans (deg w)
    have ne : w ∉ S.filter (G.Adj w) := fun h => G.irrefl (mem_filter.mp h).2
    dsimp only [closed]
    rw [card_insert_of_notMem ne]
    omega
  have total := Finset.sum_congr (s₁ := T) rfl (fun w _ => eqn w)
  rw [sum_add_distrib] at total
  simp only [sum_const,smul_eq_mul,tc] at total
  have bound := card_biUnion_le (s := T) (t := closed)
  have rem := card_sdiff_add_card_inter S (T.biUnion closed)
  have cut := card_le_card (inter_subset_right (s₁ := S) (s₂ := T.biUnion closed))
  obtain ⟨J, js, ji, jc⟩ := Erdos151TripleExtension.indep_four_of_K4_free G h4 A (by dsimp [A]; omega)
  have out {w u} (hw : w ∈ J) (hu : u ∈ T) : w ∉ closed u :=
    fun h => (mem_sdiff.mp (js hw)).2 (mem_biUnion.mpr ⟨u,hu,h⟩)
  have cross {w u} (hw : w ∈ J) (hu : u ∈ T) : ¬ G.Adj u w :=
    fun e => out hw hu (mem_insert_of_mem (mem_filter.mpr ⟨(mem_sdiff.mp (js hw)).1,e⟩))
  have dis : Disjoint T J := Finset.disjoint_left.mpr fun {_} ht hj => out hj ht (mem_insert_self _ _)
  have ui : G.IsIndepSet ((T ∪ J : Finset _) : Set (Fin 61)) := by
    intro x hx y hy ne e
    rcases mem_union.mp hx with xt | xj <;> rcases mem_union.mp hy with yt | yj
    · exact ti xt yt ne e
    · exact cross yj xt e
    · exact cross xj yt e.symm
    · exact ji xj yj ne e
  have budget := deficit_budget G h4 deg S (T ∪ J)
    (union_subset ts (js.trans sdiff_subset)) ui
    (by rw [card_union_of_disjoint dis,tc,jc]) cap
  rw [sum_union dis] at budget
  omega

/-- At size 54 at most eight vertices can have internal degree at most ten. -/
theorem few_degree_at_most_ten (G : SimpleGraph (Fin 61)) (h4 : G.CliqueFree 4)
    (deg : ∀ w, (univ.filter (G.Adj w)).card ≤ 12)
    (S : Finset (Fin 61)) (size : S.card = 54)
    (cap : ∀ J ⊆ S, G.IsIndepSet (J : Set (Fin 61)) → J.card ≤ 7) :
    (S.filter (fun w => (S.filter (G.Adj w)).card ≤ 10)).card ≤ 8 := by
  classical
  by_contra! many
  obtain ⟨T, low, ti, tc⟩ := Erdos151TripleExtension.indep_three_of_K4_free G h4 _ many
  have budget := triple_deficit_budget G h4 deg S T (by omega) (low.trans (filter_subset _ _))
    cap ti tc (by omega)
  have lower := sum_mono T (fun _ => 2) (fun w => 12-(S.filter (G.Adj w)).card) (fun w hw => by
    have lt := (mem_filter.mp (low hw)).2
    omega)
  simp only [sum_const,smul_eq_mul,tc] at lower
  omega


private theorem few_deficient (G : SimpleGraph (Fin 61)) (h4 : G.CliqueFree 4)
    (deg : ∀ w, (univ.filter (G.Adj w)).card ≤ 12)
    (S : Finset (Fin 61)) (size : S.card = 55)
    (cap : ∀ J ⊆ S, G.IsIndepSet (J : Set (Fin 61)) → J.card ≤ 7) :
    (S.filter (fun w => (S.filter (G.Adj w)).card < 12)).card ≤ 8 := by
  classical
  by_contra! many
  obtain ⟨T, low, ti, tc⟩ := Erdos151TripleExtension.indep_three_of_K4_free G h4 _ many
  have budget := triple_deficit_budget G h4 deg S T (by omega) (low.trans (filter_subset _ _))
    cap ti tc (by omega)
  have lower := sum_mono T (fun _ => 1) (fun w => 12-(S.filter (G.Adj w)).card) (fun w hw => by
    have lt := (mem_filter.mp (low hw)).2
    omega)
  simp only [sum_const,smul_eq_mul,tc] at lower
  omega


private theorem cross_count (G : SimpleGraph (Fin 61)) (A B : Finset (Fin 61)) :
    (∑ u ∈ A, (B.filter (G.Adj u)).card) = ∑ v ∈ B, (A.filter (G.Adj v)).card := by
  classical
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro u _
  by_cases e : G.Adj u v
  · simp [e,e.symm]
  · simp [e,show ¬ G.Adj v u from fun h => e h.symm]

/-- At size 55 the two missing incidences allow at most eight deficient
vertices. The six outsiders cannot all meet every full neighborhood. -/
theorem core_size_at_most_54 (G C : SimpleGraph (Fin 61)) (sub : C ≤ G)
    (tri : ∀ u v, C.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z)
    (h4 : G.CliqueFree 4) (bad : 61 ≤ cliqueTransversalNumber G + 12)
    (deg : ∀ u, (univ.filter (G.Adj u)).card ≤ 12)
    (minimum : ∀ v, 0 < C.degree v → 8 ≤ C.degree v) :
    (univ.filter (fun v => 0 < C.degree v)).card ≤ 54 := by
  classical
  let S := univ.filter (fun v => 0 < C.degree v)
  let A := S.filter (fun w => (S.filter (G.Adj w)).card < 12)
  let O := Sᶜ
  have upper : S.card ≤ 55 := strict_core_size G C sub tri h4 bad deg minimum
  by_contra! high
  change 54 < S.card at high
  have size : S.card = 55 := by omega
  have oc : O.card = 6 := by change Sᶜ.card = 6; rw [card_compl,Fintype.card_fin,size]
  have cap (I : Finset (Fin 61)) (isub : I ⊆ S) (ind : G.IsIndepSet (I : Set (Fin 61))) :
      I.card ≤ 7 := by
    have w := Erdos151CoreBudget.eight_degree_bound G C sub tri h4 bad deg OMA.solution I ind
      (fun v hv => by
        rw [← C.neighborFinset_eq_filter,C.card_neighborFinset_eq_degree]
        exact minimum v (mem_filter.mp (isub hv)).2)
    omega
  have ac : A.card ≤ 8 := few_deficient G h4 deg S size cap
  have partition (u) : (S.filter (G.Adj u)).card + (O.filter (G.Adj u)).card =
      (univ.filter (G.Adj u)).card := by
    have dis : Disjoint (S.filter (G.Adj u)) (O.filter (G.Adj u)) :=
      Finset.disjoint_left.mpr fun {_} hs ho => (mem_compl.mp (mem_filter.mp ho).1) (mem_filter.mp hs).1
    rw [← card_union_of_disjoint dis]
    congr 1
    ext w
    by_cases h : w ∈ S <;> simp [O,h]
  have two (u) (hu : u ∈ S) : (O.filter (G.Adj u)).card ≤ 2 := by
    obtain ⟨I,isub,ui,ind,ic⟩ := seven_through G h4 deg S (by omega) cap hu
    have budget := deficit_budget G h4 deg S I isub ind ic cap
    have split := I.add_sum_erase (fun w => 12-(S.filter (G.Adj w)).card) ui
    have p := partition u
    have d := deg u
    omega
  have crossBound := sum_mono A _ (fun _ => 2) (fun u hu => two u (mem_filter.mp hu).1)
  rw [cross_count] at crossBound
  simp only [sum_const,smul_eq_mul] at crossBound
  have someZ : ∃ z ∈ O, (A.filter (G.Adj z)).card ≤ 2 := by
    by_contra! all
    have big := sum_mono O (fun _ => 3) _ (fun u hu => all u hu)
    simp only [sum_const,smul_eq_mul,oc] at big
    omega
  obtain ⟨z,zo,zc⟩ := someZ
  have touches {u} (us : u ∈ S) (uz : G.Adj u z) : u ∈ A := by
    have pos := Finset.card_pos.mpr ⟨z,mem_filter.mpr ⟨zo,uz⟩⟩
    have p := partition u
    have d := deg u
    exact mem_filter.mpr ⟨us,by omega⟩
  let contacts := A.filter (G.Adj z)
  let seen := contacts.biUnion (fun y => S.filter (G.Adj y))
  have reach := (card_biUnion_le (s := contacts) (t := fun y => S.filter (G.Adj y))).trans
    (sum_mono contacts _ (fun _ => 11) (fun y hy => by
      have lt := (mem_filter.mp (mem_filter.mp hy).1).2
      omega))
  change seen.card ≤ _ at reach
  change contacts.card ≤ 2 at zc
  simp only [sum_const,smul_eq_mul] at reach
  have untouched : ∃ x ∈ S, x ∉ A ∪ seen := by
    by_contra! covered
    have cnt := card_le_card (show S ⊆ A ∪ seen from fun x hx => covered x hx)
    have un := card_union_le A seen
    omega
  obtain ⟨x,xs,xout⟩ := untouched
  have full : (S.filter (G.Adj x)).card = 12 := by
    have ge : ¬ (S.filter (G.Adj x)).card < 12 := fun h => xout (mem_union_left _ (mem_filter.mpr ⟨xs,h⟩))
    have p := partition x
    have d := deg x
    omega
  apply detached_neighborhood G bad (S.filter (G.Adj x)) (fun _ hy => (mem_filter.mp hy).2)
    full (fun hz => (mem_compl.mp zo) (mem_filter.mp hz).1)
  intro y hy yz
  obtain ⟨ys,xy⟩ := mem_filter.mp hy
  have yc : y ∈ contacts := mem_filter.mpr ⟨touches ys yz,yz.symm⟩
  exact xout (mem_union_right _ (mem_biUnion.mpr ⟨y,yc,mem_filter.mpr ⟨xs,xy.symm⟩⟩))

/-- Seven outsiders must each reach every full internal neighborhood.
Counting the two-edge paths by their middle vertex forces both a
lower bound on deficient vertices and a lower bound on degree eleven. -/
theorem support_boundary_saturation (G : SimpleGraph (Fin 61)) (h4 : G.CliqueFree 4)
    (deg : ∀ w, (univ.filter (G.Adj w)).card ≤ 12)
    (bad : 61 ≤ cliqueTransversalNumber G + 12)
    (S : Finset (Fin 61)) (size : S.card = 54)
    (cap : ∀ I ⊆ S, G.IsIndepSet (I : Set (Fin 61)) → I.card ≤ 7) :
    let count := fun k => (S.filter (fun w => (S.filter (G.Adj w)).card = k)).card
    (∀ w ∈ S, 10 ≤ (S.filter (G.Adj w)).card) ∧
    20 ≤ (S.filter (fun w => (S.filter (G.Adj w)).card < 12)).card ∧
    10 ≤ count 11 ∧ Even (count 11) ∧ count 12 ≤ 34 ∧
    (count 12 = 34 → count 10 = 8 ∧ count 11 = 12 ∧
      (∀ z ∈ Sᶜ, (S.filter (G.Adj z)).card = 4 ∧ (univ.filter (G.Adj z)).card ≤ 10) ∧
      (∀ y ∈ S, (univ.filter (G.Adj y)).card = 12 ∧
        (Sᶜ.filter (G.Adj y)).card = 12 - (S.filter (G.Adj y)).card)) := by
  classical
  let d := fun w => (S.filter (G.Adj w)).card
  let O := Sᶜ
  let F := S.filter (fun w => d w = 12)
  let E := S.filter (fun w => d w = 11)
  let L := S.filter (fun w => d w ≤ 10)
  have oc : O.card = 7 := by dsimp [O]; rw [card_compl,Fintype.card_fin,size]
  have partition (u) : (S.filter (G.Adj u)).card + (O.filter (G.Adj u)).card =
      (univ.filter (G.Adj u)).card := by
    have dis : Disjoint (S.filter (G.Adj u)) (O.filter (G.Adj u)) :=
      Finset.disjoint_left.mpr fun {_} hs ho => (mem_compl.mp (mem_filter.mp ho).1) (mem_filter.mp hs).1
    rw [← card_union_of_disjoint dis]
    congr 1
    ext w
    by_cases h : w ∈ S <;> simp [O,h]
  have ub (u) : d u ≤ 12 := by
    have p := partition u
    have g := deg u
    dsimp [d]
    omega
  have lb (u) (hu : u ∈ S) : 8 ≤ d u := by
    obtain ⟨I,isub,ui,ind,ic⟩ := seven_through G h4 deg S (by omega) cap hu
    have b := deficit_budget G h4 deg S I isub ind ic cap
    have split := I.add_sum_erase (fun w => 12-(S.filter (G.Adj w)).card) ui
    dsimp [d]
    omega
  have hits (z) (hz : z ∈ O) : F ⊆ (S.filter (G.Adj z)).biUnion (fun y => S.filter (G.Adj y)) := by
    intro x hx
    obtain ⟨xs,full⟩ := mem_filter.mp hx
    by_contra miss
    apply detached_neighborhood G bad (S.filter (G.Adj x)) (fun _ hy => (mem_filter.mp hy).2)
      full (fun h => (mem_compl.mp hz) (mem_filter.mp h).1)
    intro y hy yz
    exact miss (mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨(mem_filter.mp hy).1,yz.symm⟩,
      mem_filter.mpr ⟨xs,(mem_filter.mp hy).2.symm⟩⟩)
  have reach := sum_mono O (fun _ => F.card) _ (fun z hz =>
    (card_le_card (hits z hz)).trans (card_biUnion_le (s := S.filter (G.Adj z))
      (t := fun y => S.filter (G.Adj y))))
  change (∑ _ ∈ O, F.card) ≤ ∑ z ∈ O, ∑ y ∈ S.filter (G.Adj z), d y at reach
  simp only [sum_const,smul_eq_mul,oc,sum_filter] at reach
  rw [sum_comm] at reach
  have paths (y) : (∑ z ∈ O, if G.Adj z y then d y else 0) =
      (O.filter (G.Adj y)).card * d y := by
    simp_rw [G.adj_comm (v := y)]
    rw [← sum_filter]
    simp
  simp_rw [paths] at reach
  have capacity (k : ℕ) (bound : ∀ y ∈ S, d y ≤ 10 → (12-d y)*d y ≤ k) :
      7*F.card ≤ k*L.card + 11*E.card := by
    let weight := fun y => if d y ≤ 10 then k else if d y = 11 then 11 else 0
    have lim (y) (hy : y ∈ S) : (O.filter (G.Adj y)).card * d y ≤ weight y := by
      have p := partition y
      have g := deg y
      have lo := lb y hy
      have hi := ub y
      change d y + _ = _ at p
      have out : (O.filter (G.Adj y)).card ≤ 12 - d y := by omega
      apply (Nat.mul_le_mul_right _ out).trans
      by_cases low : d y ≤ 10
      · simpa [weight,low] using bound y hy low
      · have values : d y = 11 ∨ d y = 12 := by omega
        rcases values with h | h <;> simp [weight,h]
    have tot := reach.trans (sum_mono S _ weight lim)
    have weights : (∑ y ∈ S, weight y) = k*L.card + 11*E.card := by
      have eqn (y) : weight y = (if d y ≤ 10 then k else 0) + (if d y = 11 then 11 else 0) := by
        dsimp [weight]
        split_ifs <;> omega
      simp_rw [eqn]
      rw [sum_add_distrib,← sum_filter,← sum_filter]
      simp [L,E,Nat.mul_comm]
    rw [weights] at tot
    exact tot
  let D := S.filter (fun w => d w < 12)
  have parts : D = L ∪ E := by
    ext w
    by_cases hw : w ∈ S <;> simp [D,L,E,hw]
    omega
  have dis : Disjoint L E := disjoint_left.mpr fun {_} h k => by
    have a := (mem_filter.mp h).2
    have b := (mem_filter.mp k).2
    omega
  have dc : D.card = L.card + E.card := by rw [parts,card_union_of_disjoint dis]
  have sf : S = D ∪ F := by
    ext w
    have h := ub w
    by_cases hw : w ∈ S <;> simp [D,F,hw]
    omega
  have df : Disjoint D F := disjoint_left.mpr fun {_} h k => by
    have a := (mem_filter.mp h).2
    have b := (mem_filter.mp k).2
    omega
  have sc := congrArg Finset.card sf
  rw [card_union_of_disjoint df,size] at sc
  have small : L.card ≤ 8 := few_degree_at_most_ten G h4 deg S size cap
  have stage (k : ℕ) (m : ℕ) (floor : ∀ u ∈ S, m ≤ d u)
      (arith : ∀ n : ℕ, m ≤ n → n ≤ 10 → (12-n)*n ≤ k) :=
    capacity k (fun u hu low => arith _ (floor u hu) low)
  have initial := stage 32 8 lb (by
    intro n lo hi
    have h : n = 8 ∨ n = 9 ∨ n = 10 := by omega
    rcases h with h | h | h <;> rw [h] <;> decide)
  have triple {x y z : Fin 61} (xs : x ∈ S) (ys : y ∈ S) (zs : z ∈ S)
      (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
      (a : ¬G.Adj x y) (b : ¬G.Adj x z) (c : ¬G.Adj y z) :
      (12-d x) + (12-d y) + (12-d z) ≤ 4 := by
    let T : Finset (Fin 61) := {x,y,z}
    have ti : G.IsIndepSet (T : Set (Fin 61)) := by
      intro u hu v hv ne e
      change u ∈ ({x,y,z} : Finset _) at hu
      change v ∈ ({x,y,z} : Finset _) at hv
      simp only [mem_insert,mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> first
        | exact ne rfl | exact a e | exact b e | exact c e
        | exact a e.symm | exact b e.symm | exact c e.symm
    have h := triple_deficit_budget G h4 deg S T (by omega) (by simp [T,insert_subset_iff,xs,ys,zs])
      cap ti (by simp [T,xy,xz,yz]) (by omega)
    change (∑ u ∈ T, (12-d u)) + 2*S.card ≤ 112 at h
    simp [T,xy,xz,yz,size] at h
    omega
  let N := fun x => S.filter (G.Adj x)
  let closed := fun x => insert x (N x)
  have cc (x) : (closed x).card ≤ d x + 1 := card_insert_le _ _
  have pair {x y} (xs : x ∈ S) (ys : y ∈ S) (xy : x ≠ y) (a : ¬G.Adj x y) :
      (12-d x) + (12-d y) ≤ 4 := by
    have left := cc x
    have right := cc y
    have un := card_union_le (closed x) (closed y)
    obtain ⟨z,zs,zo⟩ : ∃ z ∈ S, z ∉ closed x ∪ closed y := by
      by_contra! cover
      have bound := card_le_card (show S ⊆ closed x ∪ closed y from fun v hv => cover v hv)
      have dx := ub x
      have dy := ub y
      omega
    have off (w) (h : z ∉ closed w) : w ≠ z ∧ ¬ G.Adj w z := by
      simpa [closed,N,zs,ne_comm] using h
    obtain ⟨xz,b⟩ := off x (fun h => zo (mem_union_left _ h))
    obtain ⟨yz,c⟩ := off y (fun h => zo (mem_union_right _ h))
    have h := triple xs ys zs xy xz yz a b c
    omega
  have nine (x) (xs : x ∈ S) : 9 ≤ d x := by
    by_contra! low
    have cover : D ⊆ closed x := by
      intro y hy
      obtain ⟨ys,dy⟩ := mem_filter.mp hy
      by_contra miss
      have off : y ≠ x ∧ ¬ G.Adj x y := by simpa [closed,N,ys] using miss
      have h := pair xs ys off.1.symm off.2
      omega
    have bound := card_le_card cover
    have left := cc x
    omega
  have mid := stage 27 9 nine (by
    intro n lo hi
    have h : n = 9 ∨ n = 10 := by omega
    rcases h with h | h <;> rw [h]
    decide)
  have ten (x) (xs : x ∈ S) : 10 ≤ d x := by
    by_contra! low
    let B := D \ closed x
    have clique : G.IsClique (B : Set (Fin 61)) := by
      intro y hy z hz yz
      obtain ⟨yd,yo⟩ := mem_sdiff.mp hy
      obtain ⟨zd,zo⟩ := mem_sdiff.mp hz
      obtain ⟨ys,dy⟩ := mem_filter.mp yd
      obtain ⟨zs,dz⟩ := mem_filter.mp zd
      have oy : y ≠ x ∧ ¬G.Adj x y := by simpa [closed,N,ys] using yo
      have oz : z ≠ x ∧ ¬G.Adj x z := by simpa [closed,N,zs] using zo
      by_contra missing
      have h := triple xs ys zs oy.1.symm oz.1.symm yz oy.2 oz.2 missing
      omega
    have bc : B.card ≤ 3 := by
      by_contra! big
      obtain ⟨A,as,ac⟩ := exists_subset_card_eq (s := B) (show 4 ≤ B.card by omega)
      exact h4 A ⟨clique.subset (by exact_mod_cast as),ac⟩
    have cut := card_sdiff_add_card_inter D (closed x)
    have inter := card_le_card (inter_subset_right (s₁ := D) (s₂ := closed x))
    have left := cc x
    change (D \ closed x).card ≤ 3 at bc
    omega
  have finalBound := stage 20 10 ten (by
    intro n lo hi
    have h : n = 10 := by omega
    rw [h])
  have internalSum : (∑ u ∈ S, d u) = 10*L.card + 11*E.card + 12*F.card := by
    have expand (u) (hu : u ∈ S) : d u = (if d u ≤ 10 then 10 else 0) +
        (if d u = 11 then 11 else 0) + (if d u = 12 then 12 else 0) := by
      have lo := ten u hu
      have hi := ub u
      split_ifs <;> omega
    rw [Finset.sum_congr rfl expand,sum_add_distrib,sum_add_distrib]
    simp only [← sum_filter,sum_const,smul_eq_mul]
    simp [L,E,F,Nat.mul_comm]
  obtain ⟨r,hr⟩ := Erdos151TripleExtension.even_incidence G S
  change (∑ u ∈ S, d u) = r+r at hr
  have parity : Even E.card := by
    refine ⟨E.card / 2, ?_⟩
    omega
  have tens : S.filter (fun w => d w = 10) = L := by
    ext w
    by_cases hw : w ∈ S
    · have lo := ten w hw
      simp [L,hw]
      omega
    · simp [L,hw]
  have crossUpper : (∑ y ∈ S, (O.filter (G.Adj y)).card) ≤ 2*L.card + E.card := by
    let weight := fun y => (if d y ≤ 10 then 2 else 0) + (if d y = 11 then 1 else 0)
    have bound := sum_mono S (fun y => (O.filter (G.Adj y)).card) weight (by
      intro y hy
      have row := partition y
      change d y + _ = _ at row
      have g := deg y
      have lo := ten y hy
      dsimp [weight]
      split_ifs <;> omega)
    apply bound.trans
    dsimp only [weight]
    rw [sum_add_distrib,← sum_filter,← sum_filter]
    simp [L,E,Nat.mul_comm]
  have four (many : 34 ≤ F.card) (z) (hz : z ∈ O) : 4 ≤ (S.filter (G.Adj z)).card := by
    let A := S.filter (G.Adj z)
    have low (y) (hy : y ∈ A) : d y ≤ 11 := by
      have edge := (mem_filter.mp hy).2
      have pos := card_pos.mpr (show (O.filter (G.Adj y)).Nonempty from
        ⟨z,mem_filter.mpr ⟨hz,edge.symm⟩⟩)
      have row := partition y
      change d y + _ = _ at row
      have g := deg y
      omega
    have upper := sum_mono A d (fun _ => 11) low
    have cover := (card_le_card (hits z hz)).trans (card_biUnion_le (s := A)
      (t := fun y => S.filter (G.Adj y)))
    change F.card ≤ ∑ y ∈ A, d y at cover
    simp only [sum_const,smul_eq_mul] at upper
    change 4 ≤ A.card
    omega
  have crossing (many : 34 ≤ F.card) : 28 ≤ 2*L.card + E.card := by
    have lower := sum_mono O (fun _ => 4) _ (four many)
    simp only [sum_const,smul_eq_mul,oc] at lower
    rw [cross_count] at lower
    exact lower.trans crossUpper
  have fullBound : F.card ≤ 34 := by
    by_contra! big
    have h := crossing (by omega)
    omega
  change (∀ w ∈ S, 10 ≤ d w) ∧ 20 ≤ D.card ∧ 10 ≤ E.card ∧ Even E.card ∧
    F.card ≤ 34 ∧ (F.card = 34 → _)
  refine ⟨ten,by omega,by omega,parity,fullBound,?_⟩
  intro full
  change (S.filter (fun w => d w = 10)).card = 8 ∧ E.card = 12 ∧ _
  rw [tens]
  have h := crossing (by omega)
  have lc : L.card = 8 := by omega
  have ec : E.card = 12 := by omega
  have lower := sum_mono O (fun _ => 4) _ (four full.ge)
  simp only [sum_const,smul_eq_mul,oc] at lower
  have same := cross_count G O S
  have exactOut : (∑ z ∈ O, (S.filter (G.Adj z)).card) = 28 := by omega
  have exactIn : (∑ y ∈ S, (O.filter (G.Adj y)).card) = 28 := by omega
  have ambient := Finset.sum_congr (s₁ := S) rfl (fun y _ => partition y)
  rw [sum_add_distrib] at ambient
  change (∑ y ∈ S, d y) + _ = _ at ambient
  refine ⟨lc,ec,?_,?_⟩
  · intro z hz
    change z ∈ O at hz
    have one := four full.ge z hz
    have split := O.add_sum_erase (fun u => (S.filter (G.Adj u)).card) hz
    have rest := sum_mono (O.erase z) (fun _ => 4) _ (fun u hu =>
      four full.ge u (mem_of_mem_erase hu))
    simp only [sum_const,smul_eq_mul,card_erase_of_mem hz,oc] at rest
    have eqn : (S.filter (G.Adj z)).card = 4 := by omega
    have ns : O.filter (G.Adj z) ⊆ O.erase z := by
      intro u hu
      obtain ⟨uo,e⟩ := mem_filter.mp hu
      exact mem_erase.mpr ⟨e.ne.symm,uo⟩
    have cnt := card_le_card ns
    rw [card_erase_of_mem hz,oc] at cnt
    have row := partition z
    exact ⟨eqn,by omega⟩
  · intro y hy
    have split := S.add_sum_erase (fun u => (univ.filter (G.Adj u)).card) hy
    have rest := sum_mono (S.erase y) _ (fun _ => 12) (fun u _ => deg u)
    simp only [sum_const,smul_eq_mul,card_erase_of_mem hy,size] at rest
    have top := deg y
    have row := partition y
    change d y + _ = _ at row
    change (univ.filter (G.Adj y)).card = 12 ∧ (O.filter (G.Adj y)).card = 12 - d y
    constructor <;> omega

/-- In the boundary case, the four contacts of an outsider do not suffice
to dominate the support. Its outside neighbors must supply the rest. -/
theorem outside_neighbor_bounds (G : SimpleGraph (Fin 61)) (h4 : G.CliqueFree 4)
    (deg : ∀ w, (univ.filter (G.Adj w)).card ≤ 12)
    (bad : 61 ≤ cliqueTransversalNumber G + 12)
    (S : Finset (Fin 61)) (size : S.card = 54)
    (cap : ∀ I ⊆ S, G.IsIndepSet (I : Set (Fin 61)) → I.card ≤ 7)
    (full : (S.filter (fun w => (S.filter (G.Adj w)).card = 12)).card = 34) :
    let L := S.filter (fun w => (S.filter (G.Adj w)).card = 10)
    (∀ z ∈ Sᶜ, 6 + (L.filter (G.Adj z)).card ≤ 4*(Sᶜ.filter (G.Adj z)).card ∧
      2 ≤ (Sᶜ.filter (G.Adj z)).card) ∧
    ∃ z ∈ Sᶜ, 3 ≤ (Sᶜ.filter (G.Adj z)).card := by
  classical
  let O := Sᶜ
  let d := fun w => (S.filter (G.Adj w)).card
  let L := S.filter (fun w => d w = 10)
  obtain ⟨floor,_,_,_,_,boundary⟩ := support_boundary_saturation G h4 deg bad S size cap
  obtain ⟨lc,_,outside,inside⟩ := boundary full
  change L.card = 8 at lc
  have oc : O.card = 7 := by dsimp [O]; rw [card_compl,Fintype.card_fin,size]
  have bound (z) (zo : z ∈ O) : 6 + (L.filter (G.Adj z)).card ≤ 4*(O.filter (G.Adj z)).card := by
    let A := S.filter (G.Adj z)
    let B := O.filter (G.Adj z)
    let row := fun y => S.filter (G.Adj y)
    have ac : A.card = 4 := (outside z zo).1
    have cover : S ⊆ A ∪ A.biUnion row ∪ B.biUnion row := by
      intro x xs
      by_contra miss
      have xa : x ∉ A := fun h => miss (mem_union_left _ (mem_union_left _ h))
      have zx : ¬ G.Adj z x := fun e => xa (mem_filter.mpr ⟨xs,e⟩)
      apply detached_neighborhood G bad (univ.filter (G.Adj x))
        (fun _ h => (mem_filter.mp h).2) (inside x xs).1 (fun h => zx (mem_filter.mp h).2.symm)
      intro y hy yz
      have reach : x ∈ row y := mem_filter.mpr ⟨xs,(mem_filter.mp hy).2.symm⟩
      by_cases ys : y ∈ S
      · exact miss (mem_union_left _ (mem_union_right _
          (mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨ys,yz.symm⟩,reach⟩)))
      · exact miss (mem_union_right _
          (mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨mem_compl.mpr ys,yz.symm⟩,reach⟩))
    have one (y) (hy : y ∈ A) : d y + (if d y = 10 then 1 else 0) ≤ 11 := by
      obtain ⟨ys,zy⟩ := mem_filter.mp hy
      have pos := card_pos.mpr (show (O.filter (G.Adj y)).Nonempty from
        ⟨z,mem_filter.mpr ⟨zo,zy.symm⟩⟩)
      have out := (inside y ys).2
      change (O.filter (G.Adj y)).card = 12 - d y at out
      split_ifs <;> omega
    have capA := sum_mono A _ _ one
    rw [sum_add_distrib,← sum_filter] at capA
    simp only [sum_const,smul_eq_mul,Nat.mul_one,ac] at capA
    have same : A.filter (fun y => d y = 10) = L.filter (G.Adj z) := by
      ext u
      simp [A,L,and_assoc,and_left_comm,and_comm]
    rw [same] at capA
    have reachA := card_biUnion_le (s := A) (t := row)
    change (A.biUnion row).card ≤ ∑ y ∈ A, d y at reachA
    have reachB := (card_biUnion_le (s := B) (t := row)).trans (sum_mono B _
      (fun _ => 4) (fun y hy => (outside y (mem_filter.mp hy).1).1.le))
    simp only [sum_const,smul_eq_mul] at reachB
    have all := card_le_card cover
    have first := card_union_le A (A.biUnion row)
    have both := card_union_le (A ∪ A.biUnion row) (B.biUnion row)
    change 6 + _ ≤ 4*B.card
    omega
  refine ⟨fun z hz => ⟨bound z hz,by change 2 ≤ (O.filter (G.Adj z)).card; have h := bound z hz; omega⟩,?_⟩
  have exactTwo (y) (hy : y ∈ L) : (O.filter (G.Adj y)).card = 2 := by
    obtain ⟨ys,dy⟩ := mem_filter.mp hy
    have h := (inside y ys).2
    change (O.filter (G.Adj y)).card = 12 - d y at h
    omega
  have total := Finset.sum_congr (s₁ := L) rfl exactTwo
  rw [cross_count] at total
  simp only [sum_const,smul_eq_mul,lc] at total
  by_contra! small
  have low (z) (hz : z ∈ O) : (L.filter (G.Adj z)).card ≤ 2 := by
    have h := bound z hz
    have k := small z hz
    change (O.filter (G.Adj z)).card < 3 at k
    omega
  have limit := sum_mono O _ _ low
  simp only [sum_const,smul_eq_mul,oc] at limit
  omega

theorem support_outsider_contacts (G : SimpleGraph (Fin 61)) (h4 : G.CliqueFree 4)
    (deg : ∀ w, (univ.filter (G.Adj w)).card ≤ 12)
    (bad : 61 ≤ cliqueTransversalNumber G + 12)
    (S : Finset (Fin 61)) (size : S.card = 54)
    (cap : ∀ I ⊆ S, G.IsIndepSet (I : Set (Fin 61)) → I.card ≤ 7) :
    let count := fun k => (S.filter (fun w => (S.filter (G.Adj w)).card = k)).card
    (∀ w ∈ S, 10 ≤ (S.filter (G.Adj w)).card) ∧
    20 ≤ (S.filter (fun w => (S.filter (G.Adj w)).card < 12)).card ∧
    10 ≤ count 11 ∧ Even (count 11) ∧ count 12 ≤ 34 ∧
    (count 12 = 34 → count 10 = 8 ∧ count 11 = 12) := by
  obtain ⟨lo,hd,he,ev,hf,boundary⟩ := support_boundary_saturation G h4 deg bad S size cap
  refine ⟨lo,hd,he,ev,hf,?_⟩
  intro full
  obtain ⟨a,b,_⟩ := boundary full
  exact ⟨a,b⟩

theorem support_degree_parity (G : SimpleGraph (Fin 61)) (h4 : G.CliqueFree 4)
    (deg : ∀ w, (univ.filter (G.Adj w)).card ≤ 12)
    (bad : 61 ≤ cliqueTransversalNumber G + 12)
    (S : Finset (Fin 61)) (size : S.card = 54)
    (cap : ∀ I ⊆ S, G.IsIndepSet (I : Set (Fin 61)) → I.card ≤ 7) :
    let count := fun k => (S.filter (fun w => (S.filter (G.Adj w)).card = k)).card
    (∀ w ∈ S, 10 ≤ (S.filter (G.Adj w)).card) ∧
    18 ≤ (S.filter (fun w => (S.filter (G.Adj w)).card < 12)).card ∧
    10 ≤ count 11 ∧ Even (count 11) ∧
    (count 12 = 36 → (count 10 = 6 ∧ count 11 = 12) ∨ (count 10 = 8 ∧ count 11 = 10)) := by
  obtain ⟨lo,hd,he,ev,full,_⟩ := support_outsider_contacts G h4 deg bad S size cap
  dsimp only at he ev full ⊢
  exact ⟨lo,by omega,he,ev,fun h => by omega⟩

theorem support_degree_distribution (G : SimpleGraph (Fin 61)) (h4 : G.CliqueFree 4)
    (deg : ∀ w, (univ.filter (G.Adj w)).card ≤ 12)
    (bad : 61 ≤ cliqueTransversalNumber G + 12)
    (S : Finset (Fin 61)) (size : S.card = 54)
    (cap : ∀ I ⊆ S, G.IsIndepSet (I : Set (Fin 61)) → I.card ≤ 7) :
    (∀ w ∈ S, 10 ≤ (S.filter (G.Adj w)).card) ∧
    17 ≤ (S.filter (fun w => (S.filter (G.Adj w)).card < 12)).card ∧
    9 ≤ (S.filter (fun w => (S.filter (G.Adj w)).card = 11)).card := by
  obtain ⟨lo,hd,he,_⟩ := support_degree_parity G h4 deg bad S size cap
  dsimp only at he
  exact ⟨lo,by omega,by omega⟩

theorem outsider_degree_counts (G : SimpleGraph (Fin 61)) (h4 : G.CliqueFree 4)
    (deg : ∀ w, (univ.filter (G.Adj w)).card ≤ 12)
    (bad : 61 ≤ cliqueTransversalNumber G + 12)
    (S : Finset (Fin 61)) (size : S.card = 54)
    (cap : ∀ I ⊆ S, G.IsIndepSet (I : Set (Fin 61)) → I.card ≤ 7) :
    12 ≤ (S.filter (fun w => (S.filter (G.Adj w)).card < 12)).card ∧
    4 ≤ (S.filter (fun w => (S.filter (G.Adj w)).card = 11)).card := by
  obtain ⟨_,hd,he⟩ := support_degree_distribution G h4 deg bad S size cap
  exact ⟨by omega,by omega⟩

end Erdos151SupportSize
