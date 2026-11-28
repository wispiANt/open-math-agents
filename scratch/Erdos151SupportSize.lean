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
    (S : Finset (Fin 61)) (size : S.card = 56)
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

private theorem saturated_vertex (G : SimpleGraph (Fin 61)) (h4 : G.CliqueFree 4)
    (deg : ∀ w, (univ.filter (G.Adj w)).card ≤ 12)
    (S : Finset (Fin 61)) (size : S.card = 56)
    (cap : ∀ I ⊆ S, G.IsIndepSet (I : Set (Fin 61)) → I.card ≤ 7)
    {v} (hv : v ∈ S) : (univ.filter (G.Adj v)).card = 12 ∧ univ.filter (G.Adj v) ⊆ S := by
  classical
  obtain ⟨I,isub,vi,ind,ic⟩ := seven_through G h4 deg S size cap hv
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
      by simpa only [Finset.coe_insert] using hK.1.1.insert (fun u hu _ => (mem_filter.mp (inN hu)).2)
    have xk := hK.1.2 bigger (subset_insert x K) (mem_insert_self x K)
    exact G.irrefl (mem_filter.mp (inN xk)).2
  have bound : cliqueTransversalNumber G ≤ Fᶜ.card := csInf_le' ⟨_,cover,rfl⟩
  have fc : F.card = 13 := by change (insert z N).card = 13; rw [card_insert_of_notMem zN,nc]
  rw [card_compl,Fintype.card_fin,fc] at bound
  omega

end Erdos151SupportSize
