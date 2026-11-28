import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Factorization.Basic

/-!
# OEIS A076481: partial result

The forward implication holds for every natural p. The converse is proved
when 2*p+1 has at most two distinct prime factors. Any counterexample to
the original conjecture must therefore have at least three distinct prime
factors in 2*p+1.
-/

private theorem a076481_geometric (q e : ℕ) (hq : q.Prime) :
    ArithmeticFunction.sigma 1 (q ^ e) * (q - 1) + 1 = q ^ (e + 1) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hq]
  simpa only [Nat.sub_add_cancel hq.one_lt.le] using geom_sum_mul_add (q - 1) (e + 1)

private theorem a076481_power_base (q e : ℕ) (hq : q.Prime) (he : 0 < e)
    (h : 2 * ArithmeticFunction.sigma 1 (q ^ e) + 1 = 3 * q ^ e) : q = 3 := by
  let s : ℕ := ArithmeticFunction.sigma 1 (q ^ e)
  have hg : (s : ℤ) * ((q : ℤ) - 1) + 1 = (q : ℤ) ^ e * (q : ℤ) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hq.one_lt.le, Nat.cast_one, Nat.cast_pow,
      pow_succ] using congrArg (fun t : ℕ => (t : ℤ)) (a076481_geometric q e hq)
  have hs : (2 : ℤ) * (s : ℤ) = 3 * (q : ℤ) ^ e - 1 := by
    have h' : (2 : ℤ) * (s : ℤ) + 1 = 3 * (q : ℤ) ^ e := by exact_mod_cast h
    omega
  have hz : ((q : ℤ) - 3) * ((q : ℤ) ^ e - 1) = 0 := calc
    _ = ((q : ℤ) - 1) * (3 * (q : ℤ) ^ e - 1) - 2 * ((q : ℤ) ^ e * (q : ℤ)) + 2 := by ring
    _ = 0 := by rw [← hs, ← hg]; ring
  have hgt : 1 < (q : ℤ) ^ e := by
    exact_mod_cast (one_lt_pow₀ hq.one_lt he.ne')
  have hbase := (mul_eq_zero.mp hz).resolve_right (by omega)
  omega

theorem a076481_forward (p : ℕ) (h : ∃ e : ℕ, 2 * p + 1 = 3 ^ e) :
    ArithmeticFunction.sigma 1 (2 * p + 1) = 3 * p + 1 := by
  obtain ⟨e, he⟩ := h
  have hσ := a076481_geometric 3 e (by decide)
  rw [pow_succ, ← he] at hσ
  norm_num only [Nat.reduceSub] at hσ
  omega

private theorem a076481_three_and_prime (q a b : ℕ) (hq : q.Prime) (hq3 : q ≠ 3)
    (_ha : 0 < a) (hb : 0 < b) :
    2 * ArithmeticFunction.sigma 1 (3 ^ a * q ^ b) + 1 ≠ 3 * (3 ^ a * q ^ b) := by
  let S := ∑ i ∈ Finset.range (a + 1), (3 : ℕ) ^ i
  let T := ∑ i ∈ Finset.range b, q ^ i
  have h3q : Nat.Coprime 3 q := Nat.prime_three.coprime_iff_not_dvd.mpr fun hd ↦
    hq3 ((Nat.dvd_prime_two_le hq (by decide : 2 ≤ 3)).mp hd).symm
  have hcop : Nat.Coprime (3 ^ a) (q ^ b) := (h3q.pow_left a).pow_right b
  have hS : 2 * S + 1 = 3 * 3 ^ a := by
    simpa [S, pow_succ', Nat.mul_comm] using (geom_sum_mul_add (2 : ℕ) (a + 1))
  have hq1 : 1 ≤ q := hq.one_lt.le
  have hT : T * (q - 1) + 1 = q ^ b := by
    simpa only [T, Nat.sub_add_cancel hq1] using geom_sum_mul_add (q - 1) b
  have hTpos : 0 < T := by
    have hle : q ^ (0 : ℕ) ≤ T :=
      Finset.single_le_sum (fun i _ ↦ Nat.zero_le (q ^ i)) (Finset.mem_range.mpr hb)
    simp only [pow_zero] at hle
    omega
  have hSsig : ArithmeticFunction.sigma 1 (3 ^ a) = S :=
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_three
  have hTsig : ArithmeticFunction.sigma 1 (q ^ b) = T + q ^ b := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hq, Finset.sum_range_succ]
  intro h
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, hSsig, hTsig] at h
  have he : 2 * S * (T + q ^ b) + 1 = (3 * 3 ^ a) * q ^ b := by
    simpa only [S, T, Nat.mul_assoc] using h
  rw [← hS, Nat.mul_add, Nat.add_mul, Nat.one_mul] at he
  have heq : (2 * S) * T = (q - 1) * T := by
    rw [Nat.mul_comm (q - 1) T]
    omega
  have hcancel := Nat.eq_of_mul_eq_mul_right hTpos heq
  have hqeq : q = 3 * 3 ^ a := by omega
  exact hq3 ((Nat.dvd_prime_two_le hq (by decide : 2 ≤ 3)).mp ⟨3 ^ a, hqeq⟩).symm

private theorem a076481_large_prime_pair (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hp5 : 5 ≤ p) (hq7 : 7 ≤ q) (ha : 0 < a) (hb : 0 < b) :
    2 * ArithmeticFunction.sigma 1 (p ^ a * q ^ b) + 1 ≠ 3 * (p ^ a * q ^ b) := by
  have bound (r e c : ℕ) (hr : r.Prime) (hc : c ≤ r - 1) :
      c * ArithmeticFunction.sigma 1 (r ^ e) < (c + 1) * r ^ e := by
    have hgeom := geom_sum_mul_of_one_le hr.one_le e
    have hpow : 0 < r ^ e := pow_pos hr.pos _
    have hsum : (∑ i ∈ Finset.range e, r ^ i) * c < r ^ e := by
      calc
        _ ≤ (∑ i ∈ Finset.range e, r ^ i) * (r - 1) := Nat.mul_le_mul_left _ hc
        _ < r ^ e := by rw [hgeom]; omega
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hr, Finset.sum_range_succ]
    calc
      _ = (∑ i ∈ Finset.range e, r ^ i) * c + c * r ^ e := by ring
      _ < r ^ e + c * r ^ e := Nat.add_lt_add_right hsum _
      _ = (c + 1) * r ^ e := by ring
  have hpBound : 4 * ArithmeticFunction.sigma 1 (p ^ a) < 5 * p ^ a :=
    bound p a 4 hp (by omega)
  have hqBound : 6 * ArithmeticFunction.sigma 1 (q ^ b) < 7 * q ^ b :=
    bound q b 6 hq (by omega)
  have hqPos : 0 < 7 * q ^ b := Nat.mul_pos (by decide) (pow_pos hq.pos _)
  have hN : 35 ≤ p ^ a * q ^ b :=
    Nat.mul_le_mul (hp5.trans (le_self_pow hp.one_le ha.ne'))
      (hq7.trans (le_self_pow hq.one_le hb.ne'))
  have hcop := Nat.coprime_pow_primes a b hp hq hpq
  have hlt : 24 * ArithmeticFunction.sigma 1 (p ^ a * q ^ b) < 35 * (p ^ a * q ^ b) := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
    calc
      _ = (4 * ArithmeticFunction.sigma 1 (p ^ a)) *
          (6 * ArithmeticFunction.sigma 1 (q ^ b)) := by ring
      _ < (5 * p ^ a) * (7 * q ^ b) :=
        Nat.mul_lt_mul_of_lt_of_le hpBound hqBound.le hqPos
      _ = 35 * (p ^ a * q ^ b) := by ring
  omega

private theorem a076481_two_factorization (n : ℕ) (hn : n ≠ 0) (hc : n.primeFactors.card = 2) :
    ∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ 0 < a ∧ 0 < b ∧ n = p ^ a * q ^ b := by
  obtain ⟨p, q, hpq, hset⟩ := Finset.card_eq_two.mp hc
  have hpMem : p ∈ n.primeFactors := by simp [hset]
  have hqMem : q ∈ n.primeFactors := by simp [hset]
  have hp := Nat.prime_of_mem_primeFactors hpMem
  have hq := Nat.prime_of_mem_primeFactors hqMem
  have ha := hp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hpMem)
  have hb := hq.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hqMem)
  have hprod : n = p ^ n.factorization p * q ^ n.factorization q := by
    calc
      n = ∏ r ∈ n.primeFactors, r ^ n.factorization r := Nat.prod_primeFactors_pow_factorization hn
      _ = _ := by simp [hset, hpq]
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · exact ⟨p, q, n.factorization p, n.factorization q, hp, hq, hlt, ha, hb, hprod⟩
  · exact ⟨q, p, n.factorization q, n.factorization p, hq, hp, hgt, hb, ha,
      hprod.trans (Nat.mul_comm _ _)⟩

private theorem a076481_of_odd_small_support (n : ℕ) (hn : 0 < n)
    (ho : Odd n) (hc : n.primeFactors.card ≤ 2)
    (hσ : 2 * ArithmeticFunction.sigma 1 n + 1 = 3 * n) :
    ∃ e : ℕ, n = 3 ^ e := by
  by_cases h1 : n = 1
  · exact ⟨0, by simpa using h1⟩
  have hn0 := hn.ne'
  have hgt : 1 < n := by omega
  have hnot2 : ¬ 2 ∣ n := by
    rintro ⟨a, ha⟩
    obtain ⟨b, hb⟩ := ho
    omega
  by_cases h2 : n.primeFactors.card = 2
  · obtain ⟨p, q, a, b, hp, hq, hpq, ha, hb, hn_eq⟩ :=
      a076481_two_factorization n hn0 h2
    have hp_dvd : p ∣ n := by
      rw [hn_eq]
      exact dvd_mul_of_dvd_left (dvd_pow_self p ha.ne') _
    have hp_ne2 : p ≠ 2 := fun h => hnot2 (h ▸ hp_dvd)
    have hp2 := hp.two_le
    have hq_ne3 : q ≠ 3 := by omega
    rw [hn_eq] at hσ
    by_cases hp3 : p = 3
    · subst p
      exact (a076481_three_and_prime q a b hq hq_ne3 ha hb hσ).elim
    · have hp_not4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
      have hq_not6 : q ≠ 6 := fun h => (by decide : ¬ Nat.Prime 6) (h ▸ hq)
      have hp5 : 5 ≤ p := by omega
      have hq7 : 7 ≤ q := by omega
      exact (a076481_large_prime_pair p q a b hp hq hpq.ne hp5 hq7 ha hb hσ).elim
  · have hcard : n.primeFactors.card = 1 := by
      have := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hgt)
      omega
    obtain ⟨q, hqF⟩ := Finset.card_eq_one.mp hcard
    have hqM : q ∈ n.primeFactors := by simp [hqF]
    have hq := Nat.prime_of_mem_primeFactors hqM
    have he := hq.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hqM)
    have hn_eq : n = q ^ n.factorization q := calc
      n = ∏ t ∈ n.primeFactors, t ^ n.factorization t := Nat.prod_primeFactors_pow_factorization hn0
      _ = _ := by rw [hqF, Finset.prod_singleton]
    have hq3 := a076481_power_base q (n.factorization q) hq he (hn_eq ▸ hσ)
    exact ⟨n.factorization q, hq3 ▸ hn_eq⟩

theorem a076481_for_at_most_two_prime_factors (p : ℕ)
    (hc : (2 * p + 1).primeFactors.card ≤ 2) :
    (∃ e : ℕ, 2 * p + 1 = 3 ^ e) ↔
      ArithmeticFunction.sigma 1 (2 * p + 1) = 3 * p + 1 := by
  refine ⟨a076481_forward p, ?_⟩
  intro h
  exact a076481_of_odd_small_support (2 * p + 1) (by omega) ⟨p, rfl⟩ hc (by omega)
