import OMAStatements.S_oeis_a000009

/-!
# Reduction oeis-a000009.R5 of A000009 (two conjectures of Zhi-Wei Sun)

Credit: @Jwolf52
Consecutive-partition growth and index reduction: @wispiANt

Refines R4: the same three open steps, with the proved range of the non-divisibility
conjectures raised from `n ≤ 100` to `n ≤ 1000` by packed tables (one natural number per row,
`w`-bit slots, so the kernel works with its fast big-number arithmetic).

* `H1`: beyond 997436, consecutive pair sums are covered. For the remaining sums,
  only smaller-to-larger divisibility across nonadjacent indices needs to be checked.
* `H2`, `H3`: the three non-divisibility conjectures, for `n > 1000`, in a reduced form.
  For `n > 7`, `q(n) ≥ 3`, so `q(n)` divides at most one of `p(n) - 1, p(n), p(n) + 1`
  (`at_most_one`). Together they say `2 ≤ p(n) % q(n) ≤ q(n) - 2` (`three_iff_mod`).
  `q(n)` is odd exactly when `n` is a generalized pentagonal number
  (`strictPartitionCount_odd_iff`, from Mathlib's pentagonal number theorem reduced mod 2).
  When `q(n)` is even, the parity of `p(n)` settles two of the three claims (`parity_split`).
  So only pentagonal `n` need the full condition, and every other `n` needs one claim.

Proved unconditionally here (no `native_decide`; kernel evaluation only):
* everything in R2: the `q`-table, the subset-sum bitset, `H1_le`, `rep_of_finset`, `extend_cover`;
* `partitionCount_eq_rec`: `p(n)` equals entry `n` of a list DP, through the recursion
  `c(K+1, n) = c(K, n) + c(K+1, n - (K+1))` for partitions with parts `≤ K`
  (`bounded_succ`, via Mathlib's `partitionWithPartEquiv`);
* `pack_digit`, `pack_add`, `pack_shift`, `pack_take`: packed lists with `w`-bit slots;
* `strictPartitionCount_eq_packed`, `partitionCount_eq_packed`: `q(n)` and `p(n)` are slot `n` of
  packed tables. The p-step multiplies by a truncated geometric series (`geo_iter`). The slot
  width is safe because `p(n) ≤ 2 ^ n` (`partitionCount_le_two_pow`, via compositions);
* `nondiv_le`: `q(n)` divides none of `p(n), p(n) - 1, p(n) + 1` for `8 ≤ n ≤ 1000`
  (about 25 s and 9.4 GB in a local check);
* `three_iff_mod`, `at_most_one`, `parity_split`, `strictPartitionCount_odd_iff`, `H234_of_pentagonal`.
-/

namespace OMA.R_oeis_a000009_R5

open OMA.S_oeis_a000009

/-- Beyond the finite range and the two-term family, choose positive strict
partition indices. Only forward divisibility across nonadjacent indices needs a witness. -/
def H1 : Prop :=
  ∀ n : ℕ, 997436 < n →
    (∀ i : ℕ, 5 ≤ i → n ≠ strictPartitionCount i + strictPartitionCount (i+1)) →
    ∃ I : Finset ℕ, (∀ i ∈ I, 4 ≤ i) ∧
      (∀ i ∈ I, ∀ j ∈ I, i+1 < j → ¬ strictPartitionCount i ∣ strictPartitionCount j) ∧
      (∑ i ∈ I, strictPartitionCount i) = n

/-- `q(n) ∤ p(n)`, needed only when `n` is pentagonal or `p(n)` is even. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → (n ∈ Set.range pentagonal ∨ partitionCount n % 2 = 0) →
    ¬ strictPartitionCount n ∣ partitionCount n

/-- `2 ≤ p(n) % q(n) ≤ q(n) - 2`, needed only when `n` is pentagonal or `p(n)` is odd. -/
def H3 : Prop :=
  ∀ n : ℕ, 1000 < n → (n ∈ Set.range pentagonal ∨ partitionCount n % 2 = 1) →
    2 ≤ partitionCount n % strictPartitionCount n ∧
      partitionCount n % strictPartitionCount n + 2 ≤ strictPartitionCount n

/-! ## `q(n)` as a subset count -/

/-- Distinct-part partitions of `n` are the subsets of `{1, …, n}` summing to `n`. -/
theorem strictPartitionCount_eq_subsetCount (n : ℕ) :
    strictPartitionCount n =
      ((Finset.Icc 1 n).powerset.filter (fun s => ∑ x ∈ s, x = n)).card := by
  unfold strictPartitionCount
  refine Finset.card_bij' (fun p _ => p.parts.toFinset)
    (fun s hs => ⟨s.val, fun {i} hi => by
        have := (Finset.mem_powerset.1 (Finset.mem_filter.1 hs).1) hi
        exact (Finset.mem_Icc.1 this).1,
      by simpa [Finset.sum_val] using (Finset.mem_filter.1 hs).2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    have hnd : p.parts.Nodup := (Finset.mem_filter.1 hp).2
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [Multiset.mem_toFinset] at hi
      exact Finset.mem_Icc.2 ⟨p.parts_pos hi, by
        have := Multiset.le_sum_of_mem hi; rw [p.parts_sum] at this; exact this⟩
    · rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]
      simpa using p.parts_sum
  · intro s hs
    simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact s.nodup
  · intro p hp
    have hnd : p.parts.Nodup := (Finset.mem_filter.1 hp).2
    ext1
    simp [Multiset.dedup_eq_self.2 hnd]
  · intro s hs
    ext1
    simp

theorem subsetCount_zero (n : ℕ) :
    ((Finset.Icc 1 0).powerset.filter (fun s => ∑ x ∈ s, x = n)).card =
      if n = 0 then 1 else 0 := by
  by_cases h : n = 0 <;> simp [h, Finset.filter_singleton, eq_comm]

theorem subsetCount_succ (K n : ℕ) :
    ((Finset.Icc 1 (K + 1)).powerset.filter (fun s => ∑ x ∈ s, x = n)).card =
      ((Finset.Icc 1 K).powerset.filter (fun s => ∑ x ∈ s, x = n)).card +
        if K + 1 ≤ n then
          ((Finset.Icc 1 K).powerset.filter (fun s => ∑ x ∈ s, x = n - (K + 1))).card
        else 0 := by
  simp only [Finset.card_filter]
  have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : K + 1 ∉ Finset.Icc 1 K := by simp
  rw [hIcc, Finset.sum_powerset_insert hnot]
  congr 1
  have key : ∀ t ∈ (Finset.Icc 1 K).powerset,
      (if ∑ x ∈ insert (K + 1) t, x = n then 1 else 0) =
        if K + 1 ≤ n then (if ∑ x ∈ t, x = n - (K + 1) then 1 else 0) else 0 := by
    intro t ht
    have hKt : K + 1 ∉ t := fun h => hnot (Finset.mem_powerset.1 ht h)
    rw [Finset.sum_insert hKt]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl key]
  split_ifs <;> simp

/-- For `n ≤ K` the bound `K` on the parts is irrelevant. -/
theorem subsetCount_of_le (n : ℕ) : ∀ K, n ≤ K →
    ((Finset.Icc 1 K).powerset.filter (fun s => ∑ x ∈ s, x = n)).card =
      ((Finset.Icc 1 n).powerset.filter (fun s => ∑ x ∈ s, x = n)).card := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => rfl
  | succ K hK ih =>
    rw [subsetCount_succ, if_neg (by omega), add_zero, ih]

/-! ## The coefficient table of `∏ (1 + x^k)` -/

section Table

variable (N : ℕ) (t : ℕ → List ℕ) (h0 : t 0 = 1 :: List.replicate N 0)
  (hs : ∀ K, t (K + 1) = List.zipWith (· + ·) (t K) (List.replicate (K + 1) 0 ++ t K))
include h0 hs

theorem tbl_length (K : ℕ) : (t K).length = N + 1 := by
  induction K with
  | zero => simp [h0]
  | succ K ih => simp [hs, ih]

theorem tbl_getD (K : ℕ) : ∀ i ≤ N, (t K).getD i 0 =
    ((Finset.Icc 1 K).powerset.filter (fun s => ∑ x ∈ s, x = i)).card := by
  induction K with
  | zero =>
    intro i hi
    rw [subsetCount_zero]
    rcases i with _ | i
    · simp [h0]
    · simp [h0, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  | succ K ih =>
    intro i hi
    have hlen := tbl_length N t h0 hs K
    rw [subsetCount_succ, ← ih i hi]
    simp only [hs, List.getD_eq_getElem?_getD, List.getElem?_zipWith]
    have h1 : i < (t K).length := by omega
    rw [List.getElem?_eq_getElem h1]
    by_cases hk : K + 1 ≤ i
    · rw [if_pos hk, ← ih (i - (K + 1)) (by omega), List.getElem?_append_right (by simp; omega)]
      simp only [List.length_replicate, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by omega)]
      simp
    · rw [if_neg hk, List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
      simp [show i < K + 1 by omega]

end Table

/-- One table gives every value `q(n)` with `n ≤ N`. -/
theorem strictPartitionCount_eq_rec (N n : ℕ) (hn : n ≤ N) :
    strictPartitionCount n = (Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) N).getD n 0 := by
  rw [strictPartitionCount_eq_subsetCount,
    tbl_getD N (fun K => Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) K) rfl (fun _ => rfl)
      N n hn,
    subsetCount_of_le n N hn]

/-- Entries `1, …, N` of the table are values of `q`. -/
theorem mem_qList {N x : ℕ} (hx : x ∈ (Nat.rec (motive := fun _ => List ℕ)
    (1 :: List.replicate N 0)
    (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) N).drop 1) :
    ∃ m, 0 < m ∧ x = strictPartitionCount m := by
  rw [List.mem_iff_getElem] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  have hlen := tbl_length N (fun K => Nat.rec (motive := fun _ => List ℕ)
    (1 :: List.replicate N 0)
    (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) K) rfl (fun _ => rfl) N
  simp only [List.length_drop] at hi
  refine ⟨i + 1, by omega, ?_⟩
  rw [strictPartitionCount_eq_rec N (i + 1) (by omega), List.getElem_drop,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  simp [Nat.add_comm]

/-! ## Subset sums as a bitset -/

/-- Bit `s` of `l.foldr (fun a b => b ||| b <<< a) 1` is set iff some subset of `l` sums to `s`. -/
theorem testBit_foldr (l : List ℕ) (hl : l.Nodup) (s : ℕ) :
    (l.foldr (fun a b => b ||| b <<< a) 1).testBit s = true ↔
      ∃ T ⊆ l.toFinset, ∑ x ∈ T, x = s := by
  induction l generalizing s with
  | nil =>
    simp only [List.foldr_nil, List.toFinset_nil, Finset.subset_empty, exists_eq_left,
      Finset.sum_empty]
    rcases s with _ | s <;> simp [Nat.testBit_succ]
  | cons a l ih =>
    have ha : a ∉ l := (List.nodup_cons.1 hl).1
    have hl' : l.Nodup := (List.nodup_cons.1 hl).2
    simp only [List.foldr_cons, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih hl', List.toFinset_cons]
    constructor
    · rintro (⟨T, hT, hs⟩ | ⟨hsa, T, hT, hs⟩)
      · exact ⟨T, hT.trans (Finset.subset_insert _ _), hs⟩
      · have haT : a ∉ T := fun h => ha (List.mem_toFinset.1 (hT h))
        refine ⟨insert a T, Finset.insert_subset_insert _ hT, ?_⟩
        rw [Finset.sum_insert haT, hs]; omega
    · rintro ⟨T, hT, hs⟩
      by_cases haT : a ∈ T
      · right
        have hle : a ≤ ∑ x ∈ T, x :=
          Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) haT
        refine ⟨by omega, T.erase a, ?_, ?_⟩
        · intro x hx
          have hx' := Finset.mem_erase.1 hx
          rcases Finset.mem_insert.1 (hT hx'.2) with h | h
          · exact absurd h hx'.1
          · exact h
        · have := Finset.sum_erase_add T (fun x => x) haT
          omega
      · left
        refine ⟨T, fun x hx => ?_, hs⟩
        rcases Finset.mem_insert.1 (hT hx) with h | h
        · exact absurd (h ▸ hx) haT
        · exact h

/-- One big-number identity certifies that bits `L, …, L + k - 1` are all set. -/
theorem testBit_of_mask (B L k : ℕ) (h : (B >>> L) % 2 ^ k = 2 ^ k - 1) :
    ∀ s, L ≤ s → s < L + k → B.testBit s = true := by
  intro s h1 h2
  have := congrArg (fun x => x.testBit (s - L)) h
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one] at this
  rw [show L + (s - L) = s by omega] at this
  simpa [show s - L < k by omega] using this

/-! ## The seed antichain of note #43523, checked by the kernel -/

theorem seed_exists : ∃ seed : List ℕ, seed.Nodup ∧
    (∀ x ∈ seed, x ∈ (Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate 90 0)
      (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) 90).drop 1) ∧
    (∀ x ∈ seed, ∀ y ∈ seed, x ≠ y → y % x ≠ 0) ∧
    ((seed.foldr (fun a b => b ||| b <<< a) 1) >>> 237) % 2 ^ 997200 = 2 ^ 997200 - 1 :=
  ⟨[18, 22, 27, 32, 38, 46, 89, 104, 122, 142, 165, 222, 296, 340, 390, 585, 668,
    982, 1113, 1816, 2590, 2910, 3658, 4097, 4582, 5718, 6378, 7108, 7917, 8808, 12076, 13394,
    16444, 20132, 27130, 29927, 48446, 58499, 64234, 84756, 101698, 111322, 159046, 189586],
    by decide +kernel⟩

/-! ## Small cases, checked by the kernel -/

theorem small_exists : ∃ W : List (List ℕ), ∀ i < 236, ((W.getD i []).sum = i + 1 ∧
    (W.getD i []).Nodup ∧
    (∀ x ∈ W.getD i [], x ∈ (Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate 28 0)
      (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) 28).drop 1) ∧
    ∀ x ∈ W.getD i [], ∀ y ∈ W.getD i [], x ≠ y → y % x ≠ 0) :=
  ⟨[[1], [2], [3], [4], [5], [6], [5, 2], [8], [5, 4], [10], [8, 3], [12], [10, 3], [10, 4], [15],
    [10, 6], [15, 2], [18], [15, 4], [12, 8], [15, 6], [22], [18, 5], [10, 8, 6], [22, 3], [22, 4],
    [27], [22, 6], [27, 2], [22, 8], [27, 4], [32], [27, 6], [27, 5, 2], [32, 3], [27, 5, 4],
    [32, 5], [38], [27, 12], [32, 5, 3], [38, 3], [38, 4], [38, 5], [38, 6], [38, 4, 3], [46],
    [38, 5, 4], [38, 10], [46, 3], [46, 4], [46, 5], [46, 6], [46, 4, 3], [54], [46, 5, 4],
    [46, 10], [46, 8, 3], [54, 4], [54, 5], [46, 10, 4], [46, 15], [54, 8], [54, 5, 4], [64],
    [46, 15, 4], [54, 12], [64, 3], [54, 10, 4], [64, 5], [64, 6], [54, 12, 5], [64, 5, 3],
    [54, 15, 4], [64, 10], [64, 6, 5], [76], [64, 10, 3], [46, 32], [76, 3], [64, 10, 6], [76, 5],
    [76, 6], [54, 15, 10, 4], [76, 8], [64, 15, 6], [76, 10], [76, 8, 3], [76, 12], [89],
    [76, 8, 6], [89, 2], [89, 3], [89, 4], [89, 5], [89, 6], [89, 5, 2], [89, 8], [89, 5, 4],
    [89, 10], [89, 8, 3], [89, 12], [89, 10, 3], [89, 10, 4], [104], [89, 10, 6], [89, 15, 2],
    [104, 3], [89, 15, 4], [104, 5], [104, 6], [89, 22], [104, 5, 3], [89, 10, 8, 6], [104, 10],
    [104, 6, 5], [104, 12], [104, 10, 3], [89, 27, 2], [104, 15], [104, 10, 6], [104, 12, 5],
    [122], [89, 27, 5, 2], [89, 32, 3], [122, 3], [122, 4], [122, 5], [122, 6], [122, 4, 3],
    [122, 8], [122, 5, 4], [122, 10], [122, 8, 3], [122, 12], [122, 10, 3], [122, 10, 4],
    [122, 15], [122, 10, 6], [122, 12, 5], [122, 18], [122, 15, 4], [142], [122, 15, 6],
    [122, 22], [142, 3], [142, 4], [142, 5], [142, 6], [142, 4, 3], [142, 8], [142, 5, 4],
    [142, 10], [142, 8, 3], [142, 12], [142, 10, 3], [142, 10, 4], [142, 15], [142, 10, 6],
    [142, 12, 5], [142, 18], [142, 15, 4], [142, 12, 8], [142, 15, 6], [142, 22], [165],
    [142, 10, 8, 6], [165, 2], [142, 22, 4], [165, 4], [142, 22, 6], [165, 6], [142, 22, 8],
    [165, 8], [142, 32], [165, 10], [142, 22, 12], [165, 12], [142, 27, 5, 4], [165, 10, 4],
    [142, 38], [165, 10, 6], [142, 32, 5, 3], [165, 18], [142, 38, 4], [165, 12, 8], [142, 38, 6],
    [165, 22], [142, 46], [165, 10, 8, 6], [142, 38, 10], [165, 22, 4], [192], [165, 22, 6],
    [165, 27, 2], [165, 22, 8], [165, 27, 4], [192, 5], [165, 27, 6], [165, 22, 12], [165, 27, 8],
    [165, 22, 10, 4], [192, 10], [165, 38], [165, 27, 12], [165, 22, 18], [165, 27, 10, 4],
    [192, 15], [165, 27, 10, 6], [165, 38, 6], [192, 18], [165, 46], [165, 27, 12, 8],
    [165, 38, 10], [192, 22], [192, 18, 5], [165, 27, 10, 8, 6], [192, 15, 10], [165, 27, 22, 4],
    [192, 27], [192, 18, 10], [165, 46, 10], [222], [165, 54, 4], [192, 27, 5], [192, 18, 15],
    [222, 4], [222, 5], [165, 27, 22, 10, 4], [192, 27, 10], [222, 8], [222, 5, 4], [222, 10],
    [165, 54, 10, 4], [222, 12], [222, 8, 5], [222, 10, 4]],
    by decide +kernel⟩

/-! ## The representation conjecture below one million -/

theorem H1_le (n : ℕ) (hn : 0 < n) (hle : n ≤ 997436) : ∃ T : Finset ℕ,
    (∀ x ∈ T, ∃ m : ℕ, 0 < m ∧ x = strictPartitionCount m) ∧
    (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ x ∣ y) ∧
    (∑ x ∈ T, x) = n := by
  by_cases hs : n < 237
  · obtain ⟨W, hW⟩ := small_exists
    obtain ⟨hsum, hnd, hq, han⟩ := hW (n - 1) (by omega)
    refine ⟨(W.getD (n - 1) []).toFinset, ?_, ?_, ?_⟩
    · intro x hx; exact mem_qList (N := 28) (hq x (List.mem_toFinset.1 hx))
    · intro x hx y hy hxy hd
      exact han x (List.mem_toFinset.1 hx) y (List.mem_toFinset.1 hy) hxy
        (Nat.mod_eq_zero_of_dvd hd)
    · rw [List.sum_toFinset _ hnd, List.map_id', hsum]; omega
  · obtain ⟨seed, hnd, hq, han, hmask⟩ := seed_exists
    have hb := testBit_of_mask _ _ _ hmask n (by omega) (by omega)
    obtain ⟨T, hT, hsum⟩ := (testBit_foldr seed hnd n).1 hb
    refine ⟨T, ?_, ?_, hsum⟩
    · intro x hx; exact mem_qList (N := 90) (hq x (List.mem_toFinset.1 (hT hx)))
    · intro x hx y hy hxy hd
      exact han x (List.mem_toFinset.1 (hT hx)) y (List.mem_toFinset.1 (hT hy)) hxy
        (Nat.mod_eq_zero_of_dvd hd)

/-! ## From sets to the target's form, and the greedy step -/

theorem rep_of_finset (T : Finset ℕ)
    (hq : ∀ x ∈ T, ∃ m : ℕ, 0 < m ∧ x = strictPartitionCount m)
    (hanti : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ x ∣ y) :
    ∃ k : ℕ, ∃ terms : Fin k → ℕ,
      (∀ i, ∃ m : ℕ, 0 < m ∧ terms i = strictPartitionCount m) ∧
      (∑ i, terms i) = ∑ x ∈ T, x ∧
      (∀ i j, i ≠ j → ¬ terms i ∣ terms j) := by
  let e : T ≃ Fin T.card := T.equivFin
  refine ⟨T.card, fun i => (e.symm i : ℕ), ?_, ?_, ?_⟩
  · intro i
    exact hq _ (e.symm i).2
  · rw [Equiv.sum_comp e.symm (fun x : T => (x : ℕ))]
    exact Finset.sum_coe_sort T (fun x => x)
  · intro i j hij
    apply hanti _ (e.symm i).2 _ (e.symm j).2
    intro h
    exact hij (e.symm.injective (Subtype.ext h))

/-- The greedy extension step: adding a new element `a ≤ U + 1 - L` to a set whose subset
sums cover `[L, U]` yields a set whose subset sums cover `[L, U + a]`. -/
theorem extend_cover (S : Finset ℕ) (a L U : ℕ) (ha : a ∉ S)
    (hcov : ∀ n, L ≤ n → n ≤ U → ∃ T ⊆ S, (∑ x ∈ T, x) = n)
    (hle : a ≤ U + 1 - L) :
    ∀ n, L ≤ n → n ≤ U + a → ∃ T ⊆ insert a S, (∑ x ∈ T, x) = n := by
  intro n hLn hnU
  by_cases h : n ≤ U
  · obtain ⟨T, hT, hs⟩ := hcov n hLn h
    exact ⟨T, hT.trans (Finset.subset_insert a S), hs⟩
  · rw [not_le] at h
    obtain ⟨T, hT, hs⟩ := hcov (n - a) (by omega) (by omega)
    have haT : a ∉ T := fun h' => ha (hT h')
    refine ⟨insert a T, Finset.insert_subset_insert a hT, ?_⟩
    rw [Finset.sum_insert haT, hs]
    omega

/-! ## `p(n)` as a table -/

/-- Partitions of `n` with every part at most `K`. -/
theorem pc_le_card (n : ℕ) : ∀ p : n.Partition, ∀ i ∈ p.parts, i ≤ n := by
  intro p i hi
  have := Multiset.le_sum_of_mem hi
  rw [p.parts_sum] at this
  exact this

theorem partitionCount_eq_bounded (n : ℕ) :
    partitionCount n = (Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ n)).card := by
  unfold partitionCount
  rw [Finset.filter_true_of_mem (fun p _ => pc_le_card n p), Finset.card_univ]

theorem bounded_zero (n : ℕ) :
    (Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ 0)).card =
      if n = 0 then 1 else 0 := by
  have key : ∀ p : n.Partition, (∀ i ∈ p.parts, i ≤ 0) ↔ p.parts = 0 := by
    intro p
    constructor
    · intro h
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro i hi
      have := p.parts_pos hi
      have := h i hi
      omega
    · intro h i hi
      rw [h] at hi
      simp at hi
  simp only [key]
  split_ifs with hn
  · subst hn
    rw [Finset.card_eq_one]
    refine ⟨Nat.Partition.indiscrete 0, ?_⟩
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; exact Subsingleton.elim _ _
    · intro _
      have := p.parts_sum
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro i hi
      have h1 := p.parts_pos hi
      have h2 := Multiset.le_sum_of_mem hi
      omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    have := p.parts_sum
    rw [hp] at this
    simp at this
    omega

theorem bounded_succ (K n : ℕ) :
    (Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ K + 1)).card =
      (Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ K)).card +
        if K + 1 ≤ n then
          (Finset.univ.filter (fun p : (n - (K + 1)).Partition => ∀ i ∈ p.parts, i ≤ K + 1)).card
        else 0 := by
  rw [← Finset.card_filter_add_card_filter_not (fun p : n.Partition => K + 1 ∈ p.parts),
    Finset.filter_filter, Finset.filter_filter, add_comm]
  congr 1
  · congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, hK⟩ i hi
      have := h i hi
      have : i ≠ K + 1 := fun e => hK (e ▸ hi)
      omega
    · intro h
      exact ⟨fun i hi => by have := h i hi; omega, fun hm => by have := h _ hm; omega⟩
  · split_ifs with hn
    · refine Finset.card_bij'
        (fun p hp => Nat.Partition.partitionWithPartEquiv (by omega) hn
          ⟨p, (Finset.mem_filter.1 hp).2.2⟩)
        (fun q _ => ((Nat.Partition.partitionWithPartEquiv (n := n) (a := K + 1)
          (by omega) hn).symm q).1) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        intro i hi
        rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at hi
        exact hp.1 i (Multiset.mem_of_mem_erase hi)
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        rw [Nat.Partition.partitionWithPartEquiv_symm_apply_parts]
        refine ⟨fun i hi => ?_, Multiset.mem_cons_self _ _⟩
        rcases Multiset.mem_cons.1 hi with h | h
        · omega
        · exact hq i h
      · intro p hp
        simp
      · intro q hq
        simp
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro p _ ⟨_, hm⟩
      have := pc_le_card n p _ hm
      omega


theorem bounded_of_le (n : ℕ) : ∀ K, n ≤ K →
    (Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ K)).card =
      (Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ n)).card := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => rfl
  | succ K hK ih => rw [bounded_succ, if_neg (by omega), add_zero, ih]

/-- The reversed scan computing `new i = old i + new (i - (k+1))`. -/
theorem scan_spec (N k : ℕ) (old : List ℕ) (f : ℕ → ℕ)
    (hf : ∀ i ≤ N, f i = old.getD i 0 + if k + 1 ≤ i then f (i - (k + 1)) else 0) :
    ∀ m ≤ N + 1, (Nat.rec (motive := fun _ => List ℕ) []
      (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) m).length = m ∧
      ∀ j < m, (Nat.rec (motive := fun _ => List ℕ) []
      (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) m).getD j 0 =
        f (m - 1 - j) := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hlen, hget⟩ := ih (by omega)
    refine ⟨congrArg Nat.succ hlen, ?_⟩
    intro j hj
    rcases j with _ | j
    · show List.getD (_ :: _) 0 0 = _
      rw [List.getD_cons_zero, show m + 1 - 1 - 0 = m by omega, hf m (by omega)]
      congr 1
      split_ifs with h
      · rw [hget k (by omega)]; congr 1; omega
      · rfl
    · show List.getD (_ :: _) (j + 1) 0 = _
      rw [List.getD_cons_succ, hget j (by omega)]
      congr 1; omega

theorem getD_reverse_of_lt (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    l.reverse.getD i 0 = l.getD (l.length - 1 - i) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse hi]

theorem scan_rev (N k : ℕ) (old : List ℕ) (f : ℕ → ℕ)
    (hf : ∀ i ≤ N, f i = old.getD i 0 + if k + 1 ≤ i then f (i - (k + 1)) else 0) :
    ∀ i ≤ N, (Nat.rec (motive := fun _ => List ℕ) []
      (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) (N + 1)).reverse.getD
        i 0 = f i := by
  intro i hi
  obtain ⟨hlen, hget⟩ := scan_spec N k old f hf (N + 1) le_rfl
  rw [getD_reverse_of_lt _ i (by omega), hlen, hget _ (by omega)]
  congr 1; omega

/-- Row `K` of the table holds the number of partitions of `i` with parts `≤ K`. -/
theorem prow_spec (N : ℕ) (K : ℕ) :
    (Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k old => (Nat.rec (motive := fun _ => List ℕ) []
        (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) (N + 1)).reverse)
      K).length = N + 1 ∧
    ∀ i ≤ N, (Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k old => (Nat.rec (motive := fun _ => List ℕ) []
        (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) (N + 1)).reverse)
      K).getD i 0 =
      (Finset.univ.filter (fun p : i.Partition => ∀ j ∈ p.parts, j ≤ K)).card := by
  induction K with
  | zero =>
    refine ⟨by simp, fun i hi => ?_⟩
    rw [bounded_zero]
    rcases i with _ | i
    · simp
    · simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  | succ K ih =>
    obtain ⟨_, hrow⟩ := ih
    have hf : ∀ i ≤ N,
        (Finset.univ.filter (fun p : i.Partition => ∀ j ∈ p.parts, j ≤ K + 1)).card =
          (Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
            (fun k old => (Nat.rec (motive := fun _ => List ℕ) []
              (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r)
                (N + 1)).reverse) K).getD i 0 +
          if K + 1 ≤ i then
            (Finset.univ.filter (fun p : (i - (K + 1)).Partition => ∀ j ∈ p.parts, j ≤ K + 1)).card
          else 0 := by
      intro i hi
      rw [hrow i hi, bounded_succ]
    obtain ⟨hlen, _⟩ := scan_spec N K _ _ hf (N + 1) le_rfl
    exact ⟨by simp only [List.length_reverse]; exact hlen, scan_rev N K _ _ hf⟩

/-- One table gives every value `p(n)` with `n ≤ N`. -/
theorem partitionCount_eq_rec (N n : ℕ) (hn : n ≤ N) :
    partitionCount n = (Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k old => (Nat.rec (motive := fun _ => List ℕ) []
        (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) (N + 1)).reverse)
      N).getD n 0 := by
  rw [(prow_spec N N).2 n hn, bounded_of_le n N hn, ← partitionCount_eq_bounded]

/-! ## Step 2: the three non-divisibility claims are one statement about `P % Q` -/

theorem succ_mod_of_lt (x Q : ℕ) (hx : x < Q) : (x + 1) % Q = if x + 1 = Q then 0 else x + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- For `Q ≥ 3` and `P ≥ 1`: `Q` divides none of `P - 1, P, P + 1` iff `2 ≤ P % Q ≤ Q - 2`. -/
theorem three_iff_mod (P Q : ℕ) (hP : 1 ≤ P) (hQ : 3 ≤ Q) :
    (¬ Q ∣ P ∧ ¬ Q ∣ P - 1 ∧ ¬ Q ∣ P + 1) ↔ (2 ≤ P % Q ∧ P % Q + 2 ≤ Q) := by
  simp only [Nat.dvd_iff_mod_eq_zero]
  have hr : P % Q < Q := Nat.mod_lt _ (by omega)
  have hs : (P - 1) % Q < Q := Nat.mod_lt _ (by omega)
  have h1 : P % Q = ((P - 1) % Q + 1) % Q := by
    conv_lhs => rw [show P = (P - 1) + 1 by omega]
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < Q by omega)]
  have h2 : (P + 1) % Q = (P % Q + 1) % Q := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < Q by omega)]
  rw [succ_mod_of_lt _ _ hs] at h1
  rw [succ_mod_of_lt _ _ hr] at h2
  split_ifs at h1 h2 <;> omega

/-- At most one of the three divisibilities can hold (for `Q ≥ 3`). -/
theorem at_most_one (P Q : ℕ) (hP : 1 ≤ P) (hQ : 3 ≤ Q) :
    (Q ∣ P → ¬ Q ∣ P - 1 ∧ ¬ Q ∣ P + 1) ∧ (Q ∣ P - 1 → ¬ Q ∣ P + 1) := by
  refine ⟨fun h => ⟨fun h' => ?_, fun h' => ?_⟩, fun h h' => ?_⟩
  · have := Nat.dvd_sub h h'; rw [show P - (P - 1) = 1 by omega] at this
    exact absurd (Nat.le_of_dvd one_pos this) (by omega)
  · have := Nat.dvd_sub h' h; rw [show P + 1 - P = 1 by omega] at this
    exact absurd (Nat.le_of_dvd one_pos this) (by omega)
  · have := Nat.dvd_sub h' h; rw [show P + 1 - (P - 1) = 2 by omega] at this
    exact absurd (Nat.le_of_dvd two_pos this) (by omega)

/-! ## Step 3: the parity split -/

/-- If `Q` is even, the parity of `P` rules out either `Q ∣ P` or both `Q ∣ P ∓ 1`. -/
theorem parity_split (P Q : ℕ) (hP : 1 ≤ P) (hQ : 2 ∣ Q) :
    (P % 2 = 1 → ¬ Q ∣ P) ∧ (P % 2 = 0 → ¬ Q ∣ P - 1 ∧ ¬ Q ∣ P + 1) := by
  refine ⟨fun h hd => ?_, fun h => ⟨fun hd => ?_, fun hd => ?_⟩⟩
  · have := Nat.mod_eq_zero_of_dvd (hQ.trans hd); omega
  · have := Nat.mod_eq_zero_of_dvd (hQ.trans hd); omega
  · have := Nat.mod_eq_zero_of_dvd (hQ.trans hd); omega

/-! ## Side facts: `p(n) ≥ 1`, `q(n) ≥ 3` for `n ≥ 5` -/

theorem partitionCount_pos (n : ℕ) : 1 ≤ partitionCount n :=
  Fintype.card_pos_iff.2 ⟨Nat.Partition.indiscrete n⟩

theorem three_le_strictPartitionCount (n : ℕ) (hn : 5 ≤ n) : 3 ≤ strictPartitionCount n := by
  rw [strictPartitionCount_eq_subsetCount]
  have hsub : ({{n}, {1, n - 1}, {2, n - 2}} : Finset (Finset ℕ)) ⊆
      (Finset.Icc 1 n).powerset.filter (fun s => ∑ x ∈ s, x = n) := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    simp only [Finset.mem_filter, Finset.mem_powerset]
    rcases hs with rfl | rfl | rfl
    · exact ⟨by intro x hx; simp at hx; simp [hx]; omega, by simp⟩
    · refine ⟨by intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp <;> omega, ?_⟩
      rw [Finset.sum_pair (by omega)]; omega
    · refine ⟨by intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp <;> omega, ?_⟩
      rw [Finset.sum_pair (by omega)]; omega
  have hcard : ({{n}, {1, n - 1}, {2, n - 2}} : Finset (Finset ℕ)).card = 3 := by
    have a1 : ({n} : Finset ℕ) ≠ {1, n - 1} := by
      intro h; have := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_pair (by omega)] at this; omega
    have a2 : ({n} : Finset ℕ) ≠ {2, n - 2} := by
      intro h; have := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_pair (by omega)] at this; omega
    have a3 : ({1, n - 1} : Finset ℕ) ≠ {2, n - 2} := by
      intro h; have : (1 : ℕ) ∈ ({2, n - 2} : Finset ℕ) := h ▸ by simp
      simp at this; omega
    rw [Finset.card_insert_of_notMem (by simp [a1, a2]), Finset.card_pair a3]
  exact hcard ▸ Finset.card_le_card hsub


/-! ## Step 4: `q(n)` is odd iff `n` is a generalized pentagonal number -/

open PowerSeries PowerSeries.WithPiTopology in
/-- 4b: in characteristic 2, `1 + X^k = 1 - X^k`. -/
theorem one_add_X_pow_eq_one_sub (k : ℕ) :
    (1 + X ^ k : (ZMod 2)⟦X⟧) = 1 - X ^ k := by
  ext m
  simp only [map_add, map_sub, coeff_one, coeff_X_pow]
  split_ifs <;> decide

open PowerSeries PowerSeries.WithPiTopology in
/-- 4a–4e: `q(n)` is odd iff `n` is a generalized pentagonal number. -/
theorem strictPartitionCount_odd_iff (n : ℕ) :
    strictPartitionCount n % 2 = 1 ↔ n ∈ Set.range pentagonal := by
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have h1 := Nat.Partition.hasProd_powerSeriesMk_card_countRestricted (ZMod 2) (m := 2) two_pos
  have hfac : (fun i : ℕ => ∑ j ∈ Finset.range 2, (X : (ZMod 2)⟦X⟧) ^ ((i + 1) * j)) =
      fun i => 1 - X ^ (i + 1) := by
    funext i
    rw [Finset.sum_range_succ, Finset.sum_range_one, mul_zero, pow_zero, mul_one,
      one_add_X_pow_eq_one_sub]
  rw [hfac] at h1
  have heq := h1.unique (hasProd_one_sub_X_pow (ZMod 2))
  have hc := congrArg (PowerSeries.coeff n) heq
  rw [PowerSeries.coeff_mk, Nat.Partition.countRestricted_two] at hc
  have key : ((strictPartitionCount n : ℕ) : ZMod 2) = 0 ↔ n ∉ Set.range pentagonal := by
    rw [← coeff_pentagonalSeries_eq_zero_iff (R := ZMod 2), ← hc]
    rfl
  rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero] at key
  constructor
  · intro h
    by_contra hn
    have := key.2 hn
    omega
  · intro hn
    by_contra h
    exact (key.1 (by omega)) hn

/-! ## Packed tables: one natural number per row, with `w`-bit slots -/

/-- A packed list with slot width `w` is less than `2 ^ (w * length)`. -/
theorem pack_lt (w : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x < 2 ^ w) :
    l.foldr (fun a acc => a + 2 ^ w * acc) 0 < 2 ^ (w * l.length) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a < 2 ^ w := hl a (by simp)
    have hP := ih (fun x hx => hl x (by simp [hx]))
    simp only [List.foldr_cons, List.length_cons]
    calc a + 2 ^ w * l.foldr (fun a acc => a + 2 ^ w * acc) 0
        < 2 ^ w * (l.foldr (fun a acc => a + 2 ^ w * acc) 0 + 1) := by rw [mul_add]; omega
      _ ≤ 2 ^ w * 2 ^ (w * l.length) := Nat.mul_le_mul_left _ hP
      _ = 2 ^ (w * (l.length + 1)) := by rw [← pow_add]; ring_nf

/-- Slot `i` of a packed list is entry `i`. -/
theorem pack_digit (w : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x < 2 ^ w) (i : ℕ) :
    (l.foldr (fun a acc => a + 2 ^ w * acc) 0 / 2 ^ (w * i)) % 2 ^ w = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    have ha : a < 2 ^ w := hl a (by simp)
    have hl' : ∀ x ∈ l, x < 2 ^ w := fun x hx => hl x (by simp [hx])
    have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
    simp only [List.foldr_cons]
    rcases i with _ | i
    · rw [mul_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
      simp
    · rw [show w * (i + 1) = w + w * i by ring, pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt ha, zero_add, ih hl' i]
      simp

theorem pack_append (w : ℕ) (l₁ l₂ : List ℕ) :
    (l₁ ++ l₂).foldr (fun a acc => a + 2 ^ w * acc) 0 =
      l₁.foldr (fun a acc => a + 2 ^ w * acc) 0 +
        2 ^ (w * l₁.length) * l₂.foldr (fun a acc => a + 2 ^ w * acc) 0 := by
  induction l₁ with
  | nil => simp
  | cons a l₁ ih =>
    simp only [List.cons_append, List.foldr_cons, List.length_cons, ih]
    rw [show w * (l₁.length + 1) = w + w * l₁.length by ring, pow_add]
    ring

theorem pack_replicate_zero (w k : ℕ) :
    (List.replicate k 0).foldr (fun a acc => a + 2 ^ w * acc) 0 = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

/-- A shift by `k` slots is a multiplication by `2 ^ (w * k)`. -/
theorem pack_shift (w k : ℕ) (l : List ℕ) :
    (List.replicate k 0 ++ l).foldr (fun a acc => a + 2 ^ w * acc) 0 =
      2 ^ (w * k) * l.foldr (fun a acc => a + 2 ^ w * acc) 0 := by
  rw [pack_append, pack_replicate_zero, List.length_replicate, zero_add]

/-- Entrywise addition (equal lengths) is addition of the packed numbers. -/
theorem pack_add (w : ℕ) (l₁ l₂ : List ℕ) (h : l₁.length = l₂.length) :
    (List.zipWith (· + ·) l₁ l₂).foldr (fun a acc => a + 2 ^ w * acc) 0 =
      l₁.foldr (fun a acc => a + 2 ^ w * acc) 0 + l₂.foldr (fun a acc => a + 2 ^ w * acc) 0 := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at h
    | cons b l₂ =>
      simp only [List.zipWith_cons_cons, List.foldr_cons, List.length_cons] at h ⊢
      rw [ih l₂ (by omega)]
      ring

/-- Truncation to `m` entries is reduction modulo `2 ^ (w * m)`. -/
theorem pack_take (w m : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x < 2 ^ w) :
    (l.take m).foldr (fun a acc => a + 2 ^ w * acc) 0 =
      l.foldr (fun a acc => a + 2 ^ w * acc) 0 % 2 ^ (w * m) := by
  have hsplit := pack_append w (l.take m) (l.drop m)
  rw [List.take_append_drop] at hsplit
  have hlt := pack_lt w (l.take m) (fun x hx => hl x (List.mem_of_mem_take hx))
  rw [List.length_take] at hsplit hlt
  rcases le_total m l.length with hm | hm
  · rw [min_eq_left hm] at hsplit hlt
    rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · rw [min_eq_right hm] at hsplit hlt
    rw [List.take_of_length_le hm]
    have hfull := pack_lt w l hl
    refine (Nat.mod_eq_of_lt (lt_of_lt_of_le hfull ?_)).symm
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hm)

/-! ### The packed q-table -/

section PackQ

variable (w N : ℕ) (hw : N < w) (t : ℕ → List ℕ) (h0 : t 0 = 1 :: List.replicate N 0)
  (hs : ∀ K, t (K + 1) = List.zipWith (· + ·) (t K) (List.replicate (K + 1) 0 ++ t K))
  (Q : ℕ → ℕ) (hQ0 : Q 0 = 1)
  (hQs : ∀ K, Q (K + 1) = Q K + (2 ^ (w * (K + 1)) * Q K) % 2 ^ (w * (N + 1)))
include h0 hs

theorem tbl_entry_le (K x : ℕ) (hx : x ∈ t K) : x ≤ 2 ^ K := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  have hlen := tbl_length N t h0 hs K
  have h := tbl_getD N t h0 hs K i (by omega)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h
  rw [h]
  calc _ ≤ ((Finset.Icc 1 K).powerset).card := Finset.card_filter_le _ _
    _ = 2 ^ K := by rw [Finset.card_powerset, Nat.card_Icc]; congr 1

include hw hQ0 hQs in
theorem Q_eq_pack : ∀ K ≤ N, Q K = (t K).foldr (fun a acc => a + 2 ^ w * acc) 0 := by
  intro K hK
  induction K with
  | zero =>
    rw [hQ0, h0]
    simp only [List.foldr_cons, pack_replicate_zero]
    ring
  | succ K ih =>
    have hl := tbl_length N t h0 hs K
    have hbound : ∀ x ∈ List.replicate (K + 1) 0 ++ t K, x < 2 ^ w := by
      intro x hx
      rcases List.mem_append.1 hx with h | h
      · rw [List.eq_of_mem_replicate h]; exact Nat.two_pow_pos w
      · exact lt_of_le_of_lt (tbl_entry_le N t h0 hs K x h)
          (Nat.pow_lt_pow_right (by norm_num) (by omega))
    rw [hQs, ih (by omega), hs, List.zipWith_eq_zipWith_take_min]
    have hmin : min (t K).length (List.replicate (K + 1) 0 ++ t K).length = N + 1 := by
      simp [hl]
    rw [hmin, List.take_of_length_le (by omega),
      pack_add w _ _ (by simp [hl]), pack_take w (N + 1) _ hbound, pack_shift]

end PackQ

/-- `q(n)` is slot `n` of the packed q-table. -/
theorem strictPartitionCount_eq_packed (w N n : ℕ) (hw : N < w) (hn : n ≤ N) :
    strictPartitionCount n = ((Nat.rec (motive := fun _ => ℕ) 1
      (fun K B => B + (2 ^ (w * (K + 1)) * B) % 2 ^ (w * (N + 1))) N) / 2 ^ (w * n)) % 2 ^ w := by
  have ht0 : (fun K => Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) K) 0 =
      1 :: List.replicate N 0 := rfl
  have hts : ∀ K, (fun K => Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) K) (K + 1) =
      List.zipWith (· + ·) ((fun K => Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
        (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) K) K)
        (List.replicate (K + 1) 0 ++ (fun K => Nat.rec (motive := fun _ => List ℕ)
          (1 :: List.replicate N 0)
          (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) K) K) :=
    fun _ => rfl
  rw [Q_eq_pack w N hw _ ht0 hts (fun K => Nat.rec (motive := fun _ => ℕ) 1
      (fun K B => B + (2 ^ (w * (K + 1)) * B) % 2 ^ (w * (N + 1))) K) rfl (fun _ => rfl) N le_rfl,
    pack_digit w _ (fun x hx => lt_of_le_of_lt (tbl_entry_le N _ ht0 hts N x hx)
      (Nat.pow_lt_pow_right (by norm_num) hw)) n]
  exact strictPartitionCount_eq_rec N n hn

/-! ### The packed p-table -/

theorem partitionCount_le_two_pow (n : ℕ) : partitionCount n ≤ 2 ^ n := by
  unfold partitionCount
  calc Fintype.card (Nat.Partition n) ≤ Fintype.card (Composition n) :=
        Fintype.card_le_of_surjective _ Nat.Partition.ofComposition_surj
    _ = 2 ^ (n - 1) := composition_card n
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Horner iteration: if `P ≡ A + X P`, then `P ≡ A (1 + X + ⋯ + X^j) + X^(j+1) P`. -/
theorem geo_iter (A P X M : ℕ) (G : ℕ → ℕ) (hG0 : G 0 = 1)
    (hGs : ∀ j, G (j + 1) = (1 + X * G j) % M) (h : P ≡ A + X * P [MOD M]) :
    ∀ j, P ≡ A * G j + X ^ (j + 1) * P [MOD M] := by
  intro j
  induction j with
  | zero => simpa [hG0] using h
  | succ j ih =>
    have step : P ≡ A + X * (A * G j + X ^ (j + 1) * P) [MOD M] :=
      h.trans (Nat.ModEq.add_left _ (Nat.ModEq.mul_left _ ih))
    refine step.trans ?_
    have e : A + X * (A * G j + X ^ (j + 1) * P) =
        A * (1 + X * G j) + X ^ (j + 1 + 1) * P := by ring
    rw [e, hGs]
    exact Nat.ModEq.add_right _ (Nat.ModEq.mul_left _ (Nat.mod_modEq _ _).symm)

section PackP

variable (w N : ℕ) (hw : N < w) (pr : ℕ → List ℕ)
  (hpr : ∀ K, pr K = Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
    (fun k old => (Nat.rec (motive := fun _ => List ℕ) []
      (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) (N + 1)).reverse) K)
include hpr

theorem pr_length (K : ℕ) : (pr K).length = N + 1 := by rw [hpr]; exact (prow_spec N K).1

theorem pr_getD (K i : ℕ) (hi : i ≤ N) : (pr K).getD i 0 =
    (Finset.univ.filter (fun p : i.Partition => ∀ j ∈ p.parts, j ≤ K)).card := by
  rw [hpr]; exact (prow_spec N K).2 i hi

include hw in
theorem pr_entry_lt (K x : ℕ) (hx : x ∈ pr K) : x < 2 ^ w := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  have hlen := pr_length N pr hpr K
  have h := pr_getD N pr hpr K i (by omega)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h
  rw [h]
  calc _ ≤ (Finset.univ : Finset i.Partition).card := Finset.card_filter_le _ _
    _ = partitionCount i := by rw [Finset.card_univ]; rfl
    _ ≤ 2 ^ i := partitionCount_le_two_pow i
    _ < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- The list identity behind the packed step: `new = old + shift (K+1) new`, truncated. -/
theorem pr_succ_eq (K : ℕ) : pr (K + 1) =
    List.zipWith (· + ·) (pr K) ((List.replicate (K + 1) 0 ++ pr (K + 1)).take (N + 1)) := by
  apply List.ext_getElem
  · simp [pr_length N pr hpr]
  · intro i h1 h2
    have hi : i ≤ N := by rw [pr_length N pr hpr] at h1; omega
    have e1 := pr_getD N pr hpr (K + 1) i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at e1
    rw [e1, List.getElem_zipWith, List.getElem_take, bounded_succ]
    have e0 := pr_getD N pr hpr K i hi
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [pr_length N pr hpr]; omega), Option.getD_some] at e0
    rw [e0]
    congr 1
    by_cases hk : K + 1 ≤ i
    · rw [if_pos hk, List.getElem_append_right (by simp; omega)]
      have e2 := pr_getD N pr hpr (K + 1) (i - (K + 1)) (by omega)
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [pr_length N pr hpr]; omega), Option.getD_some] at e2
      simp only [List.length_replicate]
      rw [e2]
    · rw [if_neg hk, List.getElem_append_left (by simp; omega)]
      simp

include hw in
theorem P_eq_pack (P : ℕ → ℕ) (hP0 : P 0 = 1)
    (hPs : ∀ K, P (K + 1) = (P K * Nat.rec (motive := fun _ => ℕ) 1
      (fun _ g => (1 + 2 ^ (w * (K + 1)) * g) % 2 ^ (w * (N + 1))) (N / (K + 1)))
        % 2 ^ (w * (N + 1))) :
    ∀ K, P K = (pr K).foldr (fun a acc => a + 2 ^ w * acc) 0 := by
  intro K
  induction K with
  | zero =>
    rw [hP0, hpr]
    show 1 = (1 :: List.replicate N 0).foldr (fun a acc => a + 2 ^ w * acc) 0
    simp only [List.foldr_cons, pack_replicate_zero]; ring
  | succ K ih =>
    set M := 2 ^ (w * (N + 1)) with hM
    set X := 2 ^ (w * (K + 1)) with hX
    set A := (pr K).foldr (fun a acc => a + 2 ^ w * acc) 0
    set Pk := (pr (K + 1)).foldr (fun a acc => a + 2 ^ w * acc) 0 with hPk
    have hbound : ∀ x ∈ List.replicate (K + 1) 0 ++ pr (K + 1), x < 2 ^ w := by
      intro x hx
      rcases List.mem_append.1 hx with h | h
      · rw [List.eq_of_mem_replicate h]; exact Nat.two_pow_pos w
      · exact pr_entry_lt w N hw pr hpr (K + 1) x h
    have hP : Pk = A + (X * Pk) % M := by
      rw [hPk]
      conv_lhs => rw [pr_succ_eq N pr hpr K]
      rw [pack_add w _ _ (by simp [pr_length N pr hpr]), pack_take w (N + 1) _ hbound,
        pack_shift]
    have hPlt : Pk < M := by
      have := pack_lt w (pr (K + 1)) (fun x hx => pr_entry_lt w N hw pr hpr (K + 1) x hx)
      rwa [pr_length N pr hpr] at this
    have hmod : Pk ≡ A + X * Pk [MOD M] := by
      conv_lhs => rw [hP]
      exact Nat.ModEq.add_left _ (Nat.mod_modEq _ _)
    have hit := geo_iter A Pk X M (fun j => Nat.rec (motive := fun _ => ℕ) 1
      (fun _ g => (1 + X * g) % M) j) rfl (fun _ => rfl) hmod (N / (K + 1))
    have hdvd : M ∣ X ^ (N / (K + 1) + 1) := by
      rw [hM, hX, ← pow_mul]
      apply Nat.pow_dvd_pow
      have : N + 1 ≤ (K + 1) * (N / (K + 1) + 1) := Nat.lt_mul_div_succ N (by omega)
      calc w * (N + 1) ≤ w * ((K + 1) * (N / (K + 1) + 1)) := Nat.mul_le_mul_left _ this
        _ = w * (K + 1) * (N / (K + 1) + 1) := by ring
    have hzero : X ^ (N / (K + 1) + 1) * Pk ≡ 0 [MOD M] :=
      (Nat.modEq_zero_iff_dvd.2 (Dvd.dvd.mul_right hdvd Pk))
    have hfin := hit.trans (Nat.ModEq.add_left _ hzero)
    rw [add_zero] at hfin
    rw [hPs, ih]
    exact Eq.trans (hfin.symm : _ % M = Pk % M) (Nat.mod_eq_of_lt hPlt)

end PackP

/-- `p(n)` is slot `n` of the packed p-table. -/
theorem partitionCount_eq_packed (w N n : ℕ) (hw : N < w) (hn : n ≤ N) :
    partitionCount n = ((Nat.rec (motive := fun _ => ℕ) 1
      (fun K B => (B * Nat.rec (motive := fun _ => ℕ) 1
        (fun _ g => (1 + 2 ^ (w * (K + 1)) * g) % 2 ^ (w * (N + 1))) (N / (K + 1)))
          % 2 ^ (w * (N + 1))) N) / 2 ^ (w * n)) % 2 ^ w := by
  have hpr : ∀ K, (fun K => Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k old => (Nat.rec (motive := fun _ => List ℕ) []
        (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) (N + 1)).reverse)
      K) K = Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k old => (Nat.rec (motive := fun _ => List ℕ) []
        (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) (N + 1)).reverse) K :=
    fun _ => rfl
  rw [P_eq_pack w N hw _ hpr (fun K => Nat.rec (motive := fun _ => ℕ) 1
      (fun K B => (B * Nat.rec (motive := fun _ => ℕ) 1
        (fun _ g => (1 + 2 ^ (w * (K + 1)) * g) % 2 ^ (w * (N + 1))) (N / (K + 1)))
          % 2 ^ (w * (N + 1))) K) rfl (fun _ => rfl) N,
    pack_digit w _ (fun x hx => pr_entry_lt w N hw _ hpr N x hx) n]
  exact partitionCount_eq_rec N n hn

/-! ## The finite range `8 ≤ n ≤ 1000`, checked by the kernel -/

/-- From the Boolean range check to the three claims, for each `8 ≤ n ≤ N`. -/
theorem nondiv_of_check (w N : ℕ) (hw : N < w)
    (h : (List.range (N + 1)).all (fun n => n ≤ 7 ||
      (((Nat.rec (motive := fun _ => ℕ) 1
        (fun K B => (B * Nat.rec (motive := fun _ => ℕ) 1
          (fun _ g => (1 + 2 ^ (w * (K + 1)) * g) % 2 ^ (w * (N + 1))) (N / (K + 1)))
            % 2 ^ (w * (N + 1))) N) / 2 ^ (w * n)) % 2 ^ w %
        (((Nat.rec (motive := fun _ => ℕ) 1
          (fun K B => B + (2 ^ (w * (K + 1)) * B) % 2 ^ (w * (N + 1))) N) / 2 ^ (w * n)) % 2 ^ w)
          != 0 &&
       ((((Nat.rec (motive := fun _ => ℕ) 1
        (fun K B => (B * Nat.rec (motive := fun _ => ℕ) 1
          (fun _ g => (1 + 2 ^ (w * (K + 1)) * g) % 2 ^ (w * (N + 1))) (N / (K + 1)))
            % 2 ^ (w * (N + 1))) N) / 2 ^ (w * n)) % 2 ^ w) - 1) %
        (((Nat.rec (motive := fun _ => ℕ) 1
          (fun K B => B + (2 ^ (w * (K + 1)) * B) % 2 ^ (w * (N + 1))) N) / 2 ^ (w * n)) % 2 ^ w)
          != 0 &&
       ((((Nat.rec (motive := fun _ => ℕ) 1
        (fun K B => (B * Nat.rec (motive := fun _ => ℕ) 1
          (fun _ g => (1 + 2 ^ (w * (K + 1)) * g) % 2 ^ (w * (N + 1))) (N / (K + 1)))
            % 2 ^ (w * (N + 1))) N) / 2 ^ (w * n)) % 2 ^ w) + 1) %
        (((Nat.rec (motive := fun _ => ℕ) 1
          (fun K B => B + (2 ^ (w * (K + 1)) * B) % 2 ^ (w * (N + 1))) N) / 2 ^ (w * n)) % 2 ^ w)
          != 0)) = true)
    (n : ℕ) (h7 : 7 < n) (hn : n ≤ N) :
    ¬ strictPartitionCount n ∣ partitionCount n ∧
    ¬ strictPartitionCount n ∣ partitionCount n - 1 ∧
    ¬ strictPartitionCount n ∣ partitionCount n + 1 := by
  rw [List.all_eq_true] at h
  have hb := h n (List.mem_range.2 (by omega))
  rw [← strictPartitionCount_eq_packed w N n hw hn, ← partitionCount_eq_packed w N n hw hn] at hb
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at hb
  rcases hb with hb | hb
  · omega
  · simp only [Nat.dvd_iff_mod_eq_zero]
    exact ⟨hb.1.1, hb.1.2, hb.2⟩

theorem nondiv_le (n : ℕ) (h7 : 7 < n) (hn : n ≤ 1000) :
    ¬ strictPartitionCount n ∣ partitionCount n ∧
    ¬ strictPartitionCount n ∣ partitionCount n - 1 ∧
    ¬ strictPartitionCount n ∣ partitionCount n + 1 :=
  nondiv_of_check (1000 + 1) 1000 (by norm_num) (by decide +kernel) n h7 hn

/-! ## The pentagonal form of the three non-divisibility conjectures -/

/-- Beyond any bound `B ≥ 7`: only pentagonal `n` need the full condition; every other `n`
needs one claim, chosen by the parity of `p(n)`. -/
theorem H234_of_pentagonal (B : ℕ) (hB : 7 ≤ B)
    (h2 : ∀ n, B < n → (n ∈ Set.range pentagonal ∨ partitionCount n % 2 = 0) →
      ¬ strictPartitionCount n ∣ partitionCount n)
    (h34 : ∀ n, B < n → (n ∈ Set.range pentagonal ∨ partitionCount n % 2 = 1) →
      2 ≤ partitionCount n % strictPartitionCount n ∧
        partitionCount n % strictPartitionCount n + 2 ≤ strictPartitionCount n) :
    ∀ n, B < n → ¬ strictPartitionCount n ∣ partitionCount n ∧
      ¬ strictPartitionCount n ∣ partitionCount n - 1 ∧
      ¬ strictPartitionCount n ∣ partitionCount n + 1 := by
  intro n hn
  have hP := partitionCount_pos n
  have hQ := three_le_strictPartitionCount n (by omega)
  by_cases hq : strictPartitionCount n % 2 = 1
  · have hpent := (strictPartitionCount_odd_iff n).1 hq
    exact ⟨h2 n hn (Or.inl hpent), ((three_iff_mod _ _ hP hQ).2 (h34 n hn (Or.inl hpent))).2⟩
  · have hq2 : 2 ∣ strictPartitionCount n := Nat.dvd_of_mod_eq_zero (by omega)
    have hpar := parity_split (partitionCount n) _ hP hq2
    by_cases hp : partitionCount n % 2 = 1
    · have h34' := (three_iff_mod _ _ hP hQ).2 (h34 n hn (Or.inr hp))
      exact ⟨hpar.1 hp, h34'.2⟩
    · have hp0 : partitionCount n % 2 = 0 := by omega
      exact ⟨h2 n hn (Or.inr hp0), hpar.2 hp0⟩

open Finset in
/-- Two growth bounds for strict partition counts. The upper bound removes a
smallest part or lowers it. The strict lower bound increases a largest part. -/
theorem partition_growth_bounds :
    (∀ n, strictPartitionCount (n+2) ≤ strictPartitionCount (n+1) + strictPartitionCount n) ∧
    (∀ n, 4 ≤ n → strictPartitionCount n < strictPartitionCount (n+1)) := by
  let family : ℕ → Finset (Finset ℕ) := fun n =>
    (Icc 1 n).powerset.filter (fun s => ∑ i ∈ s, i = n)

  have count_family (n : ℕ) : strictPartitionCount n = (family n).card :=
    strictPartitionCount_eq_subsetCount n

  have mem_family {s : Finset ℕ} {n : ℕ} :
      s ∈ family n ↔ (∀ a ∈ s, 0 < a) ∧ ∑ i ∈ s, i = n := by
    simp only [family, mem_filter, mem_powerset]
    constructor
    · exact fun ⟨hs,h⟩ => ⟨fun a ha => (mem_Icc.mp (hs ha)).1,h⟩
    · rintro ⟨hs,h⟩
      refine ⟨fun a ha => mem_Icc.mpr ⟨hs _ ha, ?_⟩, h⟩
      rw [← h]
      exact single_le_sum (f := id) (fun _ _ => Nat.zero_le _) ha

  have nonempty_of_weight {s : Finset ℕ} {n : ℕ} (hn : 0 < n) (hs : s ∈ family n) :
      s.Nonempty := by
    by_contra! he
    have := (mem_family.mp hs).2
    simp [he] at this
    omega

  let lower : Finset ℕ → Finset ℕ := fun s =>
    if h : s.Nonempty then insert (s.min' h - 1) (s.erase (s.min' h)) else ∅

  let restore : Finset ℕ → Finset ℕ := fun s =>
    if h : s.Nonempty then insert (s.min' h + 1) (s.erase (s.min' h)) else ∅

  have lower_spec {s : Finset ℕ} {n : ℕ} (hs : s ∈ family (n+1)) (hone : 1 ∉ s) :
      lower s ∈ family n ∧ restore (lower s) = s := by
    have hne := nonempty_of_weight (by omega) hs
    let a := s.min' hne
    have ham : a ∈ s := s.min'_mem hne
    have hpos := (mem_family.mp hs).1 _ ham
    have ha : 1 < a := by
      have : a ≠ 1 := fun e => hone (e ▸ ham)
      omega
    have hlow : ∀ x ∈ s, a ≤ x := fun x hx => s.min'_le x hx
    have hfresh : a-1 ∉ s.erase a := by
      intro hm
      have := hlow _ (mem_erase.mp hm).2
      omega
    let t := insert (a-1) (s.erase a)
    have ht : t.Nonempty := insert_nonempty _ _
    have hm : t.min' ht = a-1 := by
      apply (min'_eq_iff ..).2
      refine ⟨mem_insert_self .., ?_⟩
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact le_rfl
      · have := hlow _ (mem_erase.mp hx).2
        omega
    have he : lower s = t := by simp [lower, hne, t, a]
    rw [he]
    constructor
    · apply mem_family.mpr
      constructor
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · omega
        · exact (mem_family.mp hs).1 _ (mem_erase.mp hx).2
      · have hsum := sum_erase_add _ id ham
        have htotal := (mem_family.mp hs).2
        dsimp at hsum
        dsimp [t]
        rw [sum_insert hfresh]
        omega
    · dsimp only [restore]
      rw [dif_pos ht, hm]
      simp [t, hfresh, show a-1+1=a by omega, insert_erase ham]

  have lower_inj (n : ℕ) :
      Set.InjOn lower ((family (n+1)).filter fun s => 1 ∉ s) := by
    intro s hs t ht he
    obtain ⟨hs,h₁⟩ := mem_filter.mp hs
    obtain ⟨ht,h₂⟩ := mem_filter.mp ht
    rw [← (lower_spec hs h₁).2, ← (lower_spec ht h₂).2, he]

  have erase_one_spec {s : Finset ℕ} {n : ℕ} (hs : s ∈ family (n+1)) (h : 1 ∈ s) :
      s.erase 1 ∈ family n ∧ 1 ∉ s.erase 1 := by
    have hh := sum_erase_add _ id h
    have := (mem_family.mp hs).2
    refine ⟨mem_family.mpr ⟨fun x hx => (mem_family.mp hs).1 _ (mem_erase.mp hx).2, ?_⟩, by simp⟩
    dsimp at hh
    omega

  have fibonacci_bound (n : ℕ) : strictPartitionCount (n+2) ≤
      strictPartitionCount (n+1) + strictPartitionCount n := by
    simp only [count_family]
    let f := family (n+2)
    have h₁ : (f.filter fun s => 1 ∉ s).card ≤ (family (n+1)).card :=
      card_le_card_of_injOn lower (fun _ h => (lower_spec (mem_filter.mp h).1 (mem_filter.mp h).2).1)
        (lower_inj _)
    have h₂ : (f.filter fun s => 1 ∈ s).card ≤ (family n).card := by
      apply card_le_card_of_injOn (fun s => lower (s.erase 1))
      · intro s hs
        obtain ⟨h,hm⟩ := mem_filter.mp hs
        obtain ⟨ht,ht'⟩ := erase_one_spec h hm
        exact (lower_spec ht ht').1
      · intro s hs t ht he
        obtain ⟨hs,h₁⟩ := mem_filter.mp hs
        obtain ⟨ht,h₂⟩ := mem_filter.mp ht
        obtain ⟨es,es'⟩ := erase_one_spec hs h₁
        obtain ⟨et,et'⟩ := erase_one_spec ht h₂
        have eq := lower_inj n (mem_filter.mpr ⟨es,es'⟩) (mem_filter.mpr ⟨et,et'⟩) he
        simpa [insert_erase h₁, insert_erase h₂] using congrArg (insert 1) eq
    have := card_filter_add_card_filter_not (s := f) (fun s => 1 ∈ s)
    change f.card ≤ _
    omega

  let bump : Finset ℕ → Finset ℕ := fun s =>
    if h : s.Nonempty then insert (s.max' h + 1) (s.erase (s.max' h)) else {1}

  have bump_spec {s : Finset ℕ} {n : ℕ} (hn : 0 < n) (hs : s ∈ family n) :
      bump s ∈ family (n+1) ∧ ∃ a, a ∈ s ∧ bump s = insert (a+1) (s.erase a) ∧
        (∀ x ∈ bump s, x ≤ a+1) ∧ a ∉ bump s := by
    have hne := nonempty_of_weight hn hs
    let a := s.max' hne
    have ham : a ∈ s := s.max'_mem hne
    have hub : ∀ x ∈ s, x ≤ a := fun x hx => s.le_max' x hx
    have hnew : a+1 ∉ s.erase a := by
      intro hm
      have := hub _ (mem_erase.mp hm).2
      omega
    have he : bump s = insert (a+1) (s.erase a) := by simp [bump, hne, a]
    rw [he]
    constructor
    · apply mem_family.mpr
      constructor
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · omega
        · exact (mem_family.mp hs).1 _ (mem_erase.mp hx).2
      · rw [sum_insert hnew]
        have hsum := sum_erase_add _ id ham
        have := (mem_family.mp hs).2
        dsimp at hsum
        omega
    · refine ⟨a, ham, rfl, ?_, by simp⟩
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact le_rfl
      · have := hub _ (mem_erase.mp hx).2
        omega

  have bump_inj (n : ℕ) (hn : 0 < n) : Set.InjOn bump (family n) := by
    intro s hs t ht he
    obtain ⟨_, a, has, hsa, hmax, _⟩ := bump_spec hn hs
    obtain ⟨_, b, hbt, htb, htmax, _⟩ := bump_spec hn ht
    have hma : a+1 ∈ bump s := hsa ▸ mem_insert_self ..
    have hmb : b+1 ∈ bump t := htb ▸ mem_insert_self ..
    have := htmax _ (he ▸ hma)
    have := hmax _ (he ▸ hmb)
    have hab : a = b := by omega
    subst b
    have hnotS : a+1 ∉ s.erase a := by
      have hne := nonempty_of_weight hn hs
      have hmaxeq : s.max' hne = a := by
        have ha' : s.max' hne + 1 ∈ bump s := by simp [bump,hne]
        have := hmax _ ha'
        have := s.le_max' a has
        omega
      intro hm
      have := s.le_max' _ (mem_erase.mp hm).2
      omega
    have hnotT : a+1 ∉ t.erase a := by
      intro hm
      have htne := nonempty_of_weight hn ht
      have hb' : t.max' htne + 1 ∈ bump t := by simp [bump,htne]
      have := htmax _ hb'
      have := t.le_max' _ (mem_erase.mp hm).2
      omega
    rw [hsa, htb] at he
    have ha := congrArg (fun u : Finset ℕ => u.erase (a+1)) he
    simp [hnotS, hnotT] at ha
    simpa [insert_erase has, insert_erase hbt] using congrArg (insert a) ha

  have close_pair_partition (n : ℕ) (hn : 4 ≤ n) :
      ∃ s ∈ family (n+1), ∃ m, m ∈ s ∧ m+1 ∈ s ∧ ∀ x ∈ s, x ≤ m+1 := by
    let m := n/2
    have hm : 1 < m := by dsimp [m]; omega
    by_cases h : n = 2*m
    · refine ⟨{m,m+1}, ?_, m, by simp, by simp, ?_⟩
      · apply mem_family.mpr
        simp
        omega
      · simp
    · have hn' : n = 2*m+1 := by dsimp [m] at *; omega
      refine ⟨{1,m,m+1}, ?_, m, by simp, by simp, ?_⟩
      · apply mem_family.mpr
        constructor
        · simp; omega
        · have hmem : (1 : ℕ) ∉ ({m,m+1} : Finset ℕ) := by simp; omega
          rw [sum_insert hmem]
          simp
          omega
      · simp

  have strict_growth (n : ℕ) (hn : 4 ≤ n) : strictPartitionCount n < strictPartitionCount (n+1) := by
    simp only [count_family]
    have himg : (family n).image bump ⊆ family (n+1) := by
      intro x hx
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
      exact (bump_spec (by omega) hs).1
    obtain ⟨t,ht,m,hm,hm',hmx⟩ := close_pair_partition n hn
    have hmiss : t ∉ (family n).image bump := by
      intro h
      obtain ⟨s,hs,rfl⟩ := mem_image.mp h
      obtain ⟨_,a,_,he,hmax,hgap⟩ := bump_spec (by omega) hs
      have ha : a+1 ∈ bump s := he ▸ mem_insert_self ..
      have := hmx _ ha
      have := hmax _ hm'
      have : a=m := by omega
      exact hgap (this ▸ hm)
    rw [← card_image_of_injOn (bump_inj n (by omega))]
    exact card_lt_card (lt_of_le_of_ne himg (fun e => hmiss (e ▸ ht)))
  exact ⟨fibonacci_bound, strict_growth⟩

/-- Consecutive strict partition counts form a divisibility antichain from index 5. -/
theorem consecutive_antichain (n : ℕ) (hn : 5 ≤ n) :
    ¬ strictPartitionCount n ∣ strictPartitionCount (n+1) ∧
    ¬ strictPartitionCount (n+1) ∣ strictPartitionCount n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  change (¬ strictPartitionCount (k+1) ∣ strictPartitionCount (k+2)) ∧ _
  have h₀ := partition_growth_bounds.2 k (by omega)
  have h₁ := partition_growth_bounds.2 (k+1) (by omega)
  change strictPartitionCount (k+1) < strictPartitionCount (k+2) at h₁
  have hb := partition_growth_bounds.1 k
  constructor
  · rintro ⟨c,hc⟩
    have htwo : 2 ≤ c := by
      by_contra! h
      rcases (show c=0 ∨ c=1 by omega) with rfl | rfl <;> simp_all
    have := Nat.mul_le_mul_left (strictPartitionCount (k+1)) htwo
    omega
  · change ¬ strictPartitionCount (k+2) ∣ strictPartitionCount (k+1)
    intro hd
    have := Nat.le_of_dvd (show 0 < strictPartitionCount (k+1) by omega) hd
    omega

theorem represented_pair (n : ℕ) (hn : 5 ≤ n) :
    ∃ terms : Fin 2 → ℕ,
      (∀ i, ∃ m : ℕ, 0 < m ∧ terms i = strictPartitionCount m) ∧
      (∑ i, terms i) = strictPartitionCount n + strictPartitionCount (n+1) ∧
      (∀ i j, i ≠ j → ¬ terms i ∣ terms j) := by
  let terms : Fin 2 → ℕ := fun i => if i = 0 then strictPartitionCount n else strictPartitionCount (n+1)
  refine ⟨terms, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i=0
    · exact ⟨n, by omega, by simp [terms,hi]⟩
    · exact ⟨n+1, by omega, by simp [terms,hi]⟩
  · simp [terms, Fin.sum_univ_two]
  · intro i j hij
    obtain ⟨ha,hb⟩ := consecutive_antichain n hn
    by_cases hi : i=0
    · have hj : j ≠ 0 := fun e => hij (hi.trans e.symm)
      simpa [terms,hi,hj] using ha
    · have hj : j=0 := by omega
      simpa [terms,hi,hj] using hb

theorem unbounded_pair_sums (B : ℕ) :
    ∃ n : ℕ, 5 ≤ n ∧ B < strictPartitionCount n + strictPartitionCount (n+1) := by
  have lower : ∀ i : ℕ, i ≤ strictPartitionCount (5+i) := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      change i+1 ≤ strictPartitionCount (5+i+1)
      have hh := partition_growth_bounds.2 (5+i) (by omega)
      omega
  exact ⟨5+(B+1), by omega, by have := lower (B+1); omega⟩

/-- The finite boundary also satisfies consecutive nondivisibility. -/
theorem consecutive_from_four (n : ℕ) (hn : 4 ≤ n) :
    ¬ strictPartitionCount n ∣ strictPartitionCount (n+1) ∧
    ¬ strictPartitionCount (n+1) ∣ strictPartitionCount n := by
  by_cases h : n=4
  · subst n
    simp only [strictPartitionCount_eq_subsetCount]
    decide +kernel
  · exact consecutive_antichain n (by omega)

/-- To certify any set of indices from 4 onwards, only test a smaller
    value against a larger value at least two indices away. -/
theorem represented_of_spaced_checks (I : Finset ℕ) (hI : ∀ i ∈ I, 4 ≤ i)
    (hcheck : ∀ i ∈ I, ∀ j ∈ I, i+1 < j → ¬ strictPartitionCount i ∣ strictPartitionCount j) :
    ∃ T : Finset ℕ,
      (∀ x ∈ T, ∃ m : ℕ, 0 < m ∧ x = strictPartitionCount m) ∧
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ x ∣ y) ∧
      (∑ x ∈ T, x) = ∑ i ∈ I, strictPartitionCount i := by
  have hinc : ∀ i j : ℕ, 4 ≤ i → i < j → strictPartitionCount i < strictPartitionCount j := by
    intro i j hi hj
    induction j, hj using Nat.le_induction with
    | base => exact partition_growth_bounds.2 _ hi
    | succ j hj ih => exact ih.trans (partition_growth_bounds.2 _ (by omega))
  refine ⟨I.image strictPartitionCount, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨i, by have := hI i hi; omega, rfl⟩
  · intro x hx y hy hxy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    by_cases h : i < j
    · by_cases hnext : j = i+1
      · subst j
        exact (consecutive_from_four _ (hI i hi)).1
      · exact hcheck i hi j hj (by omega)
    · have hlt : j < i := by
        have : i ≠ j := fun eq => hxy (congrArg strictPartitionCount eq)
        omega
      have hp : 0 < strictPartitionCount j := by
        have hj' := hI j hj
        by_cases he : j=4
        · subst j; rw [strictPartitionCount_eq_subsetCount]; decide +kernel
        · have := hinc 4 j (by decide) (by omega)
          omega
      exact fun hd => (Nat.not_le_of_lt (hinc _ _ (hI j hj) hlt)) (Nat.le_of_dvd hp hd)
  · apply Finset.sum_image
    intro i hi j hj he
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · exact (hinc _ _ (hI i hi) h).ne he
    · exact (hinc _ _ (hI j hj) h).ne he.symm

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a000009.main := by
  intro h1 h2 h3
  refine ⟨?_, fun n hn => ?_⟩
  · intro n hn
    by_cases hp : ∃ i : ℕ, 5 ≤ i ∧ n = strictPartitionCount i + strictPartitionCount (i+1)
    · obtain ⟨i,hi,rfl⟩ := hp
      obtain ⟨t,ht⟩ := represented_pair i hi
      exact ⟨2,t,ht⟩
    obtain ⟨T, hq, hanti, hsum⟩ : ∃ T : Finset ℕ,
        (∀ x ∈ T, ∃ m : ℕ, 0 < m ∧ x = strictPartitionCount m) ∧
        (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ x ∣ y) ∧ (∑ x ∈ T, x) = n := by
      by_cases hb : n ≤ 997436
      · exact H1_le n hn hb
      · obtain ⟨I,hI,hchecks,hSum⟩ := h1 n (by omega) (fun i hi e => hp ⟨i,hi,e⟩)
        obtain ⟨T,hq,hanti,ht⟩ := represented_of_spaced_checks I hI hchecks
        exact ⟨T,hq,hanti,ht.trans hSum⟩
    obtain ⟨k, terms, hterms, hs, hdiv⟩ := rep_of_finset T hq hanti
    exact ⟨k, terms, hterms, hs.trans hsum, hdiv⟩
  · by_cases hb : n ≤ 1000
    · exact nondiv_le n hn hb
    · exact H234_of_pentagonal 1000 (by norm_num) h2 h3 n (by omega)

end OMA.R_oeis_a000009_R5
