import OMAStatements.S_oeis_a051179
import Mathlib.NumberTheory.Fermat
import Mathlib.Tactic.ReduceModChar

namespace OMA.A051179

open OMA.S_oeis_a051179 (a)

def IsRecord (n : ℕ) : Prop :=
  ∃ q ∈ (a (n + 1)).primeFactors, ∀ p ∈ (a n).primeFactors, p < q

private theorem prefix_product (n : ℕ) :
    a n = ∏ j ∈ Finset.range n, Nat.fermatNumber j := by
  rw [Nat.prod_fermatNumber, Nat.fermatNumber, a]
  omega

private theorem factor_from_prefix {n p : ℕ} (hp : p ∈ (a n).primeFactors) :
    ∃ j < n, p ∣ Nat.fermatNumber j := by
  have h := Nat.mem_primeFactors.mp hp
  have hd : p ∣ ∏ j ∈ Finset.range n, Nat.fermatNumber j := by
    rw [← prefix_product]
    exact h.2.1
  obtain ⟨j, hj, hd⟩ := (h.1.prime.dvd_finsetProd_iff Nat.fermatNumber).mp hd
  exact ⟨j, Finset.mem_range.mp hj, hd⟩

private theorem next_factor_mem {m q : ℕ} (hq : q.Prime)
    (hd : q ∣ Nat.fermatNumber m) : q ∈ (a (m + 1)).primeFactors := by
  apply Nat.mem_primeFactors.mpr
  refine ⟨hq, ?_, ?_⟩
  · rw [prefix_product, Finset.prod_range_succ]
    exact dvd_mul_of_dvd_right hd _
  · rw [prefix_product, Nat.prod_fermatNumber]
    have := Nat.three_le_fermatNumber (m + 1)
    omega

private theorem larger_than_prefix {n m q : ℕ} (hnm : n ≤ m) (hq : q.Prime)
    (hd : q ∣ Nat.fermatNumber m) (hbound : Nat.fermatNumber (n - 1) ≤ q) :
    ∀ p ∈ (a n).primeFactors, p < q := by
  intro p hp
  obtain ⟨j, hj, hjp⟩ := factor_from_prefix hp
  have hjm : j ≠ m := by omega
  have hpq : p ≠ q := by
    intro heq
    subst p
    have h := Nat.dvd_gcd hjp hd
    rw [show (Nat.fermatNumber j).gcd (Nat.fermatNumber m) = 1 from
      Nat.coprime_fermatNumber_fermatNumber hjm] at h
    exact hq.ne_one (Nat.dvd_one.mp h)
  have hpj : p ≤ Nat.fermatNumber j :=
    Nat.le_of_dvd (by have := Nat.three_le_fermatNumber j; omega) hjp
  exact lt_of_le_of_ne
    (hpj.trans ((Nat.fermatNumber_mono (by omega : j ≤ n - 1)).trans hbound)) hpq

private theorem list_prod_le_pow (xs : List ℕ) (b : ℕ) (h : ∀ p ∈ xs, p ≤ b) :
    xs.prod ≤ b ^ xs.length := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    simpa only [List.prod_cons, List.length_cons, pow_succ'] using
      Nat.mul_le_mul (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

/-- A bound on the number of prime factors of a Fermat number forces a new prime
    divisor to exceed every prime in a specified earlier prefix. -/
theorem exceeds_prefix_of_factor_count (r d : ℕ) (hd : 0 < d)
    (hlen : (Nat.fermatNumber (r + d)).primeFactorsList.length ≤ 2 ^ d) :
    ∃ q ∈ (a (r + d + 1)).primeFactors, ∀ p ∈ (a (r + 1)).primeFactors, p < q := by
  let f := Nat.fermatNumber (r + d)
  let b : ℕ := 2 ^ (2 ^ r)
  have hb : 1 ≤ b := Nat.one_le_two_pow
  have hf : 0 < f := by
    have := Nat.three_le_fermatNumber (r + d)
    omega
  have hsize : f = b ^ (2 ^ d) + 1 := by
    simp only [f, b, Nat.fermatNumber, ← pow_mul, ← pow_add]
  have hlarge : ∃ q ∈ f.primeFactorsList, b < q := by
    by_contra h
    have hall : ∀ q ∈ f.primeFactorsList, q ≤ b :=
      fun q hq => le_of_not_gt (fun hlt => h ⟨q, hq, hlt⟩)
    have hprod := list_prod_le_pow f.primeFactorsList b hall
    rw [Nat.prod_primeFactorsList hf.ne'] at hprod
    have hpow : b ^ f.primeFactorsList.length ≤ b ^ (2 ^ d) := Nat.pow_le_pow_right hb hlen
    omega
  obtain ⟨q, hq, hlarge⟩ := hlarge
  have hq' := Nat.mem_primeFactorsList'.mp hq
  refine ⟨q, next_factor_mem hq'.1 hq'.2.1, ?_⟩
  apply larger_than_prefix (by omega : r + 1 ≤ r + d) hq'.1 hq'.2.1
  simpa only [Nat.add_sub_cancel, Nat.fermatNumber] using (Nat.succ_le_of_lt hlarge)

/-- The conjectured strict increase holds whenever the incoming Fermat number
    has at most two prime factors, counted with multiplicity. -/
theorem record_of_at_most_two_factors (n : ℕ) (hn : 1 ≤ n)
    (hlen : (Nat.fermatNumber n).primeFactorsList.length ≤ 2) : IsRecord n := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact exceeds_prefix_of_factor_count r 1 (by decide) (by simpa using hlen)

private theorem record_between {n m : ℕ} (hnm : n ≤ m)
    (hnew : ∃ q ∈ (a (m + 1)).primeFactors, ∀ p ∈ (a n).primeFactors, p < q) :
    ∃ j, n ≤ j ∧ j ≤ m ∧ IsRecord j := by
  induction m, hnm using Nat.le_induction with
  | base => exact ⟨n, le_rfl, le_rfl, hnew⟩
  | succ m hnm ih =>
    by_cases hold : ∃ q ∈ (a (m + 1)).primeFactors, ∀ p ∈ (a n).primeFactors, p < q
    · obtain ⟨j, hn, hm, hj⟩ := ih hold
      exact ⟨j, hn, hm.trans (Nat.le_succ m), hj⟩
    · obtain ⟨q, hq, hqgt⟩ := hnew
      refine ⟨m + 1, hnm.trans (Nat.le_succ m), le_rfl, q, hq, fun p hp => ?_⟩
      by_contra h
      exact hold ⟨p, hp, fun x hx => (hqgt x hx).trans_le (le_of_not_gt h)⟩

/-- For every starting index at least two, a record occurs within an explicit
    interval. This gives infinitely many strict increases. -/
theorem exists_record_in_interval (n : ℕ) (hn : 2 ≤ n) :
    ∃ j, n ≤ j ∧ j ≤ max n (2 ^ (n - 1) - 2) ∧ IsRecord j := by
  let m := max n (2 ^ (n - 1) - 2)
  have hnm : n ≤ m := le_max_left _ _
  have hm : 1 < m := by omega
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (Nat.fermatNumber_ne_one m)
  obtain ⟨k, hk⟩ := Nat.fermat_primeFactors_one_lt m q hm hq hqd
  have hkpos : 1 ≤ k := by
    by_contra h
    have hkzero : k = 0 := by omega
    simp [hkzero] at hk
    exact hq.ne_one hk
  have hexp : 2 ^ (n - 1) ≤ m + 2 := by
    have hle : 2 ^ (n - 1) - 2 ≤ m := le_max_right _ _
    omega
  have hbound : Nat.fermatNumber (n - 1) ≤ q := by
    calc
      Nat.fermatNumber (n - 1) = 2 ^ (2 ^ (n - 1)) + 1 := rfl
      _ ≤ 2 ^ (m + 2) + 1 := Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hexp) 1
      _ ≤ q := by
        rw [hk]
        simpa using Nat.add_le_add_right (Nat.mul_le_mul_right (2 ^ (m + 2)) hkpos) 1
  exact record_between hnm ⟨q, next_factor_mem hq hqd, larger_than_prefix hnm hq hqd hbound⟩

/-- The largest prime factor sets a new record at infinitely many indices. -/
theorem infinitely_many_records : {n : ℕ | IsRecord n}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro n
  obtain ⟨j, hj, _, hrecord⟩ := exists_record_in_interval (n + 2) (by omega)
  exact ⟨j, hrecord, by omega⟩

private theorem lucas_from_prime_factors {p : ℕ} (base : ZMod p) (factors : List ℕ)
    (hp : 1 < p) (hprod : factors.prod = p - 1) (hprime : ∀ q ∈ factors, q.Prime)
    (hfull : base ^ (p - 1) = 1)
    (hproper : ∀ q ∈ factors, base ^ ((p - 1) / q) ≠ 1) : p.Prime := by
  have hperm := Nat.primeFactorsList_unique hprod hprime
  apply lucas_primality p base hfull
  intro q hq hd
  exact hproper q (hperm.mem_iff.mpr (Nat.mem_primeFactorsList'.mpr ⟨hq, hd, by omega⟩))

private theorem prime_6700417 : Nat.Prime 6700417 := by
  refine lucas_from_prime_factors 5 (List.replicate 7 2 ++ [3, 17449]) (by decide) (by decide) ?_ ?_ ?_
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl <;> norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    all_goals
      norm_num only [Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem prime_166571 : Nat.Prime 166571 := by
  refine lucas_from_prime_factors 2 [2, 5, 16657] (by decide) (by decide) ?_ ?_ ?_
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl <;> norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    all_goals
      norm_num only [Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem prime_2998279 : Nat.Prime 2998279 := by
  refine lucas_from_prime_factors 3 (List.replicate 2 3 ++ [2, 166571]) (by decide) (by decide) ?_ ?_ ?_
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl <;> first | exact prime_166571 | norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    all_goals
      norm_num only [Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem prime_67280421310721 : Nat.Prime 67280421310721 := by
  refine lucas_from_prime_factors 3 (List.replicate 8 2 ++ [5, 47, 373, 2998279]) (by decide) (by decide) ?_ ?_ ?_
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_2998279 | norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem prime_6939437 : Nat.Prime 6939437 := by
  refine lucas_from_prime_factors 2 (List.replicate 2 2 ++ [7, 139, 1783]) (by decide) (by decide) ?_ ?_ ?_
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem prime_55515497 : Nat.Prime 55515497 := by
  refine lucas_from_prime_factors 3 (List.replicate 3 2 ++ [6939437]) (by decide) (by decide) ?_ ?_ ?_
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl <;> first | exact prime_6939437 | norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    all_goals
      norm_num only [Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem prime_733803839347 : Nat.Prime 733803839347 := by
  refine lucas_from_prime_factors 2 [2, 3, 2203, 55515497] (by decide) (by decide) ?_ ?_ ?_
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact prime_55515497 | norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem prime_5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  refine lucas_from_prime_factors 21 (List.replicate 9 2 ++ List.replicate 5 3 ++ [5, 12497, 733803839347]) (by decide) (by decide) ?_ ?_ ?_
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_733803839347 | norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem record_of_large_factor (n q : ℕ) (hq : q.Prime)
    (hd : q ∣ Nat.fermatNumber n) (hle : Nat.fermatNumber (n - 1) ≤ q) :
    IsRecord n :=
  ⟨q, next_factor_mem hq hd, larger_than_prefix le_rfl hq hd hle⟩

/-- The first seven steps in the conjecture are strict increases. -/
theorem record_through_seven (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 7) : IsRecord n := by
  have hn : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact record_of_large_factor 1 5 (by norm_num) (by decide) (by decide)
  · exact record_of_large_factor 2 17 (by norm_num) (by decide) (by decide)
  · exact record_of_large_factor 3 257 (by norm_num) (by decide) (by decide)
  · exact record_of_large_factor 4 65537 (by norm_num) (by decide) (by decide)
  · exact record_of_large_factor 5 6700417 (prime_6700417) (by decide) (by decide)
  · exact record_of_large_factor 6 67280421310721 (prime_67280421310721) (by decide) (by decide)
  · exact record_of_large_factor 7 5704689200685129054721 (prime_5704689200685129054721) (by decide) (by decide)

end OMA.A051179
