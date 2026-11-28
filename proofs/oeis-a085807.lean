import OMAStatements.S_oeis_a085807

/-!
We prove the congruence for every positive power of an odd prime, modulo that prime.
The cyclic action argument is due to Qiping Zhou, https://mathoverflow.net/questions/402745.
Row and column sign changes turn the matrix into a circulant over the field of p elements.
We verify permanent minimization through size five. The general case remains open.
-/

namespace OMA.A085807

open OMA.S_oeis_a085807
open MulAction

private theorem sum_eq_sum_fixed {p : ℕ} [Fact p.Prime] {G A : Type*}
    [Group G] [MulAction G A] [Fintype A] [Fintype (fixedPoints G A)]
    (hG : IsPGroup p G)
    (w : A → ZMod p) (hw : ∀ (g : G) (a : A), w (g • a) = w a) :
    ∑ a, w a = ∑ a : fixedPoints G A, w a.val := by
  classical
  let q : A → Quotient (orbitRel G A) := Quotient.mk''
  have fiber (a : A) : {b // q b = q a} ≃ orbit G a :=
    Equiv.subtypeEquivRight fun b => Quotient.eq''
  have key (a : A) :
      (∑ b : {b // q b = q a}, w b.val) =
        (Fintype.card (orbit G a) : ZMod p) * w a := by
    calc
      _ = ∑ _b : {b // q b = q a}, w a := by
        apply Finset.sum_congr rfl
        intro b _
        have hb : b.val ∈ orbit G a := Quotient.exact' b.property
        obtain ⟨g, hg⟩ := hb
        exact (congrArg w hg.symm).trans (hw g a)
      _ = _ := by simp [Fintype.card_congr (fiber a), nsmul_eq_mul]
  -- In characteristic p, only singleton orbits can contribute to the sum.
  rw [← Fintype.sum_fiberwise q w]
  symm
  refine Finset.sum_bij_ne_zero (fun a _ _ => q a.val) (by simp) ?_ ?_ ?_
  · intro a₁ _ _ a₂ _ _ h
    exact Subtype.ext (mem_fixedPoints'.mp a₂.property a₁.val (Quotient.exact' h))
  · intro b
    refine Quotient.inductionOn' b (fun a _ ha => ?_)
    rw [key a] at ha
    obtain ⟨k, hk⟩ := hG.card_orbit a
    rw [Nat.card_eq_fintype_card] at hk
    have hk0 : k = 0 := by
      by_contra h
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      simp [hk, pow_succ] at ha
    have hf : a ∈ fixedPoints G A :=
      mem_fixedPoints_iff_card_orbit_eq_one.mpr (by rw [hk, hk0, pow_zero])
    exact ⟨⟨a, hf⟩, Finset.mem_univ _, by simpa [hk, hk0] using ha, rfl⟩
  · intro a _ _
    rw [key, mem_fixedPoints_iff_card_orbit_eq_one.mp a.property, Nat.cast_one, one_mul]

private abbrev shiftAction (F : Type*) [AddCommGroup F] : MulAction (Multiplicative F) (Equiv.Perm F) where
  smul g σ := (Equiv.addRight g.toAdd).permCongr σ
  one_smul σ := by
    ext x
    change σ (x + -0) + 0 = σ x
    simp
  mul_smul g h σ := by
    ext x
    change σ (x + -(g.toAdd + h.toAdd)) + (g.toAdd + h.toAdd) =
      σ (x + -g.toAdd + -h.toAdd) + h.toAdd + g.toAdd
    rw [show x + -(g.toAdd + h.toAdd) = x + -g.toAdd + -h.toAdd by abel]
    abel

private def fixed_perm_equiv (F : Type*) [AddCommGroup F] :
    letI := shiftAction F
    F ≃ fixedPoints (Multiplicative F) (Equiv.Perm F) := by
  letI := shiftAction F
  refine {
    toFun := fun d => ⟨Equiv.addRight d, ?_⟩
    invFun := fun σ => σ.val 0
    left_inv := fun d => zero_add d
    right_inv := ?_
  }
  · rw [mem_fixedPoints]
    intro g
    ext x
    change (x + -g.toAdd) + d + g.toAdd = x + d
    abel
  · intro σ
    apply Subtype.ext
    ext x
    have h := congrArg (fun τ : Equiv.Perm F => τ x)
      (mem_fixedPoints.mp σ.property (Multiplicative.ofAdd x))
    change σ.val (x + -x) + x = σ.val x at h
    change x + σ.val 0 = σ.val x
    simpa [add_comm] using h

/-- A circulant of prime-power size over the corresponding prime field has permanent
equal to the sum of its weights. -/
theorem circulant_permanent (p n k : ℕ) [Fact p.Prime] [NeZero n]
    (hn : n = p ^ k) (w : ZMod n → ZMod p) :
    (∑ σ : Equiv.Perm (ZMod n), ∏ x : ZMod n, w (σ x - x)) = ∑ d : ZMod n, w d := by
  classical
  let _ := shiftAction (ZMod n)
  let weight (σ : Equiv.Perm (ZMod n)) := ∏ x : ZMod n, w (σ x - x)
  have hG : IsPGroup p (Multiplicative (ZMod n)) :=
    IsPGroup.of_card (n := k) (by
      rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card, hn])
  have hweight (g : Multiplicative (ZMod n)) (σ : Equiv.Perm (ZMod n)) :
      weight (g • σ) = weight σ := by
    unfold weight
    apply Fintype.prod_equiv (Equiv.addRight (-g.toAdd))
    intro x
    change w (σ (x + -g.toAdd) + g.toAdd - x) = w (σ (x + -g.toAdd) - (x + -g.toAdd))
    congr 1
    abel
  change ∑ σ, weight σ = _
  rw [sum_eq_sum_fixed hG weight hweight]
  symm
  apply Fintype.sum_equiv (fixed_perm_equiv (ZMod n))
  intro d
  change w d = ∏ x : ZMod n, w (x + d - x)
  have hdiff (x : ZMod n) : x + d - x = d := by abel
  simp only [hdiff, Finset.prod_const, Finset.card_univ, ZMod.card, hn, ZMod.pow_card_pow]

private def signedWeight {p n : ℕ} (x : ZMod n) : ZMod p :=
  (-1) ^ x.val * (x.val : ZMod p)

private theorem finEquiv_val {p : ℕ} [NeZero p] (i : Fin p) :
    (ZMod.finEquiv p i).val = i.val := by
  cases p
  · exact (NeZero.ne 0 rfl).elim
  · rfl

private theorem signedWeight_sub {p n : ℕ} [NeZero n] (hn : Odd n) (hn0 : (n : ZMod p) = 0)
    (i j : Fin n) :
    signedWeight (ZMod.finEquiv n j - ZMod.finEquiv n i) =
      (-1 : ZMod p) ^ i.val * (-1) ^ j.val *
        ((Int.natAbs ((i.val : ℤ) - j.val) : ℕ) : ZMod p) := by
  let x := ZMod.finEquiv n i
  let y := ZMod.finEquiv n j
  have hx : x.val = i.val := finEquiv_val i
  have hy : y.val = j.val := finEquiv_val j
  change signedWeight (y - x) = _
  by_cases hij : i.val ≤ j.val
  · have hval : (y - x).val = j.val - i.val := by
      rw [ZMod.val_sub (a := y) (b := x) (by simpa only [hx, hy] using hij), hx, hy]
    have habs : Int.natAbs ((i.val : ℤ) - j.val) = j.val - i.val := by omega
    have hsign : (-1 : ZMod p) ^ i.val * (-1) ^ j.val = (-1) ^ (j.val - i.val) := by
      rw [← pow_add, show i.val + j.val = 2 * i.val + (j.val - i.val) by omega,
        pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [signedWeight, hval, hsign, habs]
  · have hval : (x - y).val = i.val - j.val := by
      rw [ZMod.val_sub (a := x) (b := y)
        (by simpa only [hx, hy] using (show j.val ≤ i.val by omega)), hx, hy]
    have hne : x - y ≠ 0 := by
      intro h
      have he := congrArg ZMod.val h
      rw [hval, ZMod.val_zero] at he
      omega
    have hneg : (y - x).val = n - (i.val - j.val) := by
      rw [← neg_sub x y, ZMod.neg_val, if_neg hne, hval]
    have habs : Int.natAbs ((i.val : ℤ) - j.val) = i.val - j.val := by omega
    have hcast : ((n - (i.val - j.val) : ℕ) : ZMod p) = -((i.val - j.val : ℕ) : ZMod p) := by
      rw [Nat.cast_sub (by have hi := i.isLt; omega), hn0, zero_sub]
    have hpar : (n - (i.val - j.val)) % 2 = (i.val + j.val + 1) % 2 := by
      obtain ⟨k, hk⟩ := hn
      have hi := i.isLt
      omega
    have hsign : (-1 : ZMod p) ^ (n - (i.val - j.val)) = -((-1) ^ i.val * (-1) ^ j.val) := by
      calc
        _ = (-1 : ZMod p) ^ (i.val + j.val + 1) := by
          rw [neg_one_pow_eq_pow_mod_two (n - (i.val - j.val)),
            neg_one_pow_eq_pow_mod_two (i.val + j.val + 1), hpar]
        _ = _ := by rw [pow_succ, pow_add]; ring
    rw [signedWeight, hneg, habs, hcast, hsign]
    ring

private theorem alternating_sum (R : Type*) [CommRing R] (m : ℕ) :
    (∑ i ∈ Finset.range (2 * m + 1), (-1 : R) ^ i * (i : R)) = (m : R) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he : (-1 : R) ^ (2 * m + 2) = 1 := (show Even (2 * m + 2) from ⟨m + 1, by omega⟩).neg_one_pow
    have ho : (-1 : R) ^ (2 * m + 1) = -1 := (show Odd (2 * m + 1) from ⟨m, rfl⟩).neg_one_pow
    rw [show 2 * (m + 1) + 1 = (2 * m + 1 + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, ho,
      show 2 * m + 1 + 1 = 2 * m + 2 by omega, he]
    push_cast
    ring

/-- The permanent congruence holds at every positive power of an odd prime,
modulo the underlying prime. -/
theorem prime_power_congruence (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 0 < k) :
    (p : ℤ) ∣ 2 * a (p ^ k) + 1 := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let n := p ^ k
  let _ : NeZero n := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hodd : Odd n := (hp.odd_of_ne_two hp2).pow
  have hn0 : (n : ZMod p) = 0 := by
    simp [n, Nat.cast_pow, ne_of_gt hk]
  let e := (ZMod.finEquiv n).toEquiv
  have ha : (a n : ZMod p) = ∑ σ : Equiv.Perm (ZMod n), ∏ x : ZMod n,
      signedWeight (σ x - x) := by
    simp only [a, matrixPerm, toeplitzMatrix, Int.cast_sum, Int.cast_prod, Int.cast_natCast, id_eq]
    apply Fintype.sum_equiv (e.permCongr)
    intro σ
    rw [← Fintype.prod_equiv e (fun i => signedWeight (e (σ i) - e i)) _
      (fun i => by rw [Equiv.permCongr_apply, e.symm_apply_apply])]
    simp_rw [show ∀ i j : Fin n, signedWeight (e j - e i) = _ from signedWeight_sub hodd hn0,
      Finset.prod_mul_distrib]
    -- The row and column signs have the same product because σ permutes the indices.
    have hsigns : (∏ i : Fin n, (-1 : ZMod p) ^ (σ i).val) =
        ∏ i : Fin n, (-1 : ZMod p) ^ i.val :=
      Fintype.prod_equiv σ _ _ (fun _ => rfl)
    rw [hsigns, ← Finset.prod_mul_distrib]
    simp [← pow_add, ← two_mul, pow_mul]
  change (p : ℤ) ∣ 2 * a n + 1
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
    Int.cast_one, ha, circulant_permanent p n k rfl]
  have hsum : (∑ x : ZMod n, signedWeight x) =
      ∑ i ∈ Finset.range n, (-1 : ZMod p) ^ i * (i : ZMod p) := by
    rw [← Fin.sum_univ_eq_sum_range]
    symm
    apply Fintype.sum_equiv e
    intro i
    change _ = (-1 : ZMod p) ^ (e i).val * ((e i).val : ZMod p)
    rw [show (e i).val = i.val from finEquiv_val i]
  obtain ⟨m, hm⟩ := hodd
  have hbound : Finset.range n = Finset.range (2 * m + 1) := congrArg Finset.range hm
  rw [hsum, hbound, alternating_sum]
  have hcast : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rwa [← hm]
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hcast

/-- The first conjunct of A085807 holds for every odd prime. -/
theorem prime_congruence (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (p : ℤ) ∣ 2 * a p + 1 := by
  simpa only [pow_one] using prime_power_congruence p 1 hp hp2 Nat.one_pos

private def permWeight {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) : ℕ :=
  if hk : k < n then (σ ⟨k, hk⟩).val else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem small_perm_minimum (n : ℕ) (hn : n ≤ 5) :
    ∀ σ : Equiv.Perm (Fin n),
      (∀ i : Fin n, i.val = 0 → (σ i).val = 0) →
      a n ≤ matrixPerm (toeplitzMatrix n (permWeight σ)) := by
  have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

/-- The distance matrix minimizes the permanent in dimensions up to five. -/
theorem minimum_small (n : ℕ) (hn : n ≤ 5) (f : ℕ → ℕ) (hf : f 0 = 0)
    (h : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n)) :
    a n ≤ matrixPerm (toeplitzMatrix n f) := by
  have inside (i : Fin n) (hi : i.val ≠ 0) : i.val ∈ Set.Ico 1 n :=
    ⟨Nat.one_le_iff_ne_zero.mpr hi, i.isLt⟩
  let w (i : Fin n) : Fin n := ⟨f i.val, by
    by_cases hi : i.val = 0
    · rw [hi, hf]
      exact Nat.zero_lt_of_lt i.isLt
    · exact (h.mapsTo (inside i hi)).2⟩
  have inj : Function.Injective w := by
    intro i j hij
    have he : f i.val = f j.val := congrArg Fin.val hij
    apply Fin.ext
    by_cases hi : i.val = 0
    · by_cases hj : j.val = 0
      · exact hi.trans hj.symm
      · have hpos := (h.mapsTo (inside j hj)).1
        rw [hi, hf] at he
        omega
    · by_cases hj : j.val = 0
      · have hpos := (h.mapsTo (inside i hi)).1
        rw [hj, hf] at he
        omega
      · exact h.injOn (inside i hi) (inside j hj) he
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective w inj.bijective_of_finite
  have hz (i : Fin n) (hi : i.val = 0) : (σ i).val = 0 := by
    change f i.val = 0
    rw [hi, hf]
  have hm : toeplitzMatrix n (permWeight σ) = toeplitzMatrix n f := by
    apply Matrix.ext
    intro i j
    have hd : ((i.val : ℤ) - j.val).natAbs < n := by
      have hi := i.isLt
      have hj := j.isLt
      omega
    simp only [toeplitzMatrix, permWeight, dif_pos hd]
    rfl
  rw [← hm]
  exact small_perm_minimum n hn σ hz

/-- The exact target reduces to permanent minimization above the verified sizes. -/
theorem main_iff_remaining_minimization :
    (type_of% @OMA.S_oeis_a085807.main) ↔
      ∀ (n : ℕ) (f : ℕ → ℕ), 5 < n → f 0 = 0 →
        Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
        a n ≤ matrixPerm (toeplitzMatrix n f) := by
  constructor
  · intro h n f _ hf hbij
    exact h.2 n f hf hbij
  · intro h
    refine ⟨prime_congruence, ?_⟩
    intro n f hf hbij
    by_cases hn : n ≤ 5
    · exact minimum_small n hn f hf hbij
    · exact h n f (lt_of_not_ge hn) hf hbij

end OMA.A085807
