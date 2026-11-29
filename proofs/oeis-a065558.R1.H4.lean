import OMAReductions.R_oeis_a065558_R1
import Mathlib

/-! Step H4 of oeis-a065558.R1: the Dedekind psi function is multiplicative on coprime arguments.
The prime factors of a product of coprime nonzero numbers are the disjoint union of the prime
factors of the two numbers. If one argument is zero, the other is one. -/

theorem OMA.solution : OMA.R_oeis_a065558_R1.H4 := by
  intro m n h
  unfold OMA.S_oeis_a065558.psi
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]
  push_cast
  ring
