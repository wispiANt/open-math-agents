import OMAReductions.R_oeis_a242857_R1
import Mathlib

namespace A242857H2

lemma one_le_den (m : ℕ) (h : m = 0 ∨ ¬(GenContFract.of Real.pi).TerminatedAt (m - 1)) :
    (1 : ℝ) ≤ (GenContFract.of Real.pi).dens m := by
  have h1 := GenContFract.succ_nth_fib_le_of_nth_den (v := Real.pi) h
  have h2 : (1 : ℝ) ≤ (Nat.fib (m + 1) : ℝ) := by
    exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos m)
  linarith

lemma convs_pos (m : ℕ) : 0 < (GenContFract.of Real.pi).convs m := by
  by_cases ht : (GenContFract.of Real.pi).TerminatedAt m
  · rw [← GenContFract.of_correctness_of_terminatedAt ht]
    exact Real.pi_pos
  · have hm : 1 ≤ (GenContFract.of Real.pi).dens m := by
      apply one_le_den
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · exact Or.inl h0
      · right
        intro h'
        exact ht (GenContFract.terminated_stable (Nat.sub_le m 1) h')
    have hm1 : 1 ≤ (GenContFract.of Real.pi).dens (m + 1) := by
      apply one_le_den
      right
      simpa using ht
    have hab := GenContFract.abs_sub_convs_le ht
    have hprod : 1 ≤ (GenContFract.of Real.pi).dens m * (GenContFract.of Real.pi).dens (m + 1) := by
      nlinarith
    have hle : 1 / ((GenContFract.of Real.pi).dens m * (GenContFract.of Real.pi).dens (m + 1)) ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hprod
    have := (abs_le.mp (hab.trans hle)).2
    have := Real.pi_gt_three
    linarith

end A242857H2

theorem OMA.solution : OMA.R_oeis_a242857_R1.H2 := by
  intro n
  exact ne_of_gt (A242857H2.convs_pos (n - 1))
