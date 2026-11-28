import OMAReductions.R_oeis_a121571_R1
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort

/-!
T. D. Noe proposed the boundary value 340250525752 in OEIS A121571.
https://oeis.org/A121571

Fourth powers of primes above 5 are 1 modulo 240. Removing 2, 3 and 5
leaves either six or 71 terms, or at least 87 terms whose sum already exceeds
the boundary. The two exact-sum tests have finite domains.
-/

open Finset
open scoped List

namespace OMA.FourthPowers

private theorem primeBelowSeven (p : ℕ) (hp : p.Prime) (h : p < 7) :
    p = 2 ∨ p = 3 ∨ p = 5 := by
  have check : ∀ i : Fin 7, i.val.Prime → i.val = 2 ∨ i.val = 3 ∨ i.val = 5 := by
    decide +kernel
  exact check ⟨p, h⟩ hp

set_option maxRecDepth 10000 in
private theorem fourthPowerMod (p : ℕ) (hp : p.Prime) (hlo : 7 ≤ p) :
    p ^ 4 % 240 = 1 := by
  have avoid (d : ℕ) (hd : 2 ≤ d) (hlt : d < p) : p % d ≠ 0 := by
    intro heq
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero heq) with h | h <;> omega
  have check : ∀ i : Fin 240, i.val % 2 ≠ 0 → i.val % 3 ≠ 0 → i.val % 5 ≠ 0 →
      i.val ^ 4 % 240 = 1 := by decide +kernel
  rw [Nat.pow_mod]
  apply check ⟨p % 240, Nat.mod_lt _ (by decide)⟩
  · simpa only [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 240)] using avoid 2 (by decide) (by omega)
  · simpa only [Nat.mod_mod_of_dvd p (by decide : 3 ∣ 240)] using avoid 3 (by decide) (by omega)
  · simpa only [Nat.mod_mod_of_dvd p (by decide : 5 ∣ 240)] using avoid 5 (by decide) (by omega)

private theorem sumMod (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 7 ≤ p ∧ p ≤ 763) :
    (∑ p ∈ s, p ^ 4) % 240 = s.card % 240 := by
  calc
    (∑ p ∈ s, p ^ 4) % 240 = (∑ p ∈ s, p ^ 4 % 240) % 240 :=
      Finset.sum_nat_mod s 240 _
    _ = (∑ _ ∈ s, (1 : ℕ)) % 240 := by
      congr 1
      exact Finset.sum_congr rfl fun p hp =>
        fourthPowerMod p (hs p hp).1 (hs p hp).2.1
    _ = s.card % 240 := by simp

private theorem upperBound (s : Finset ℕ)
    (hsum : (∑ p ∈ s, p ^ 4) = 340250525752) (p : ℕ) (hp : p ∈ s) : p ≤ 763 := by
  have hsplit := Finset.sum_erase_add s (fun q : ℕ => q ^ 4) hp
  rw [hsum] at hsplit
  by_contra! beyond
  have h := Nat.pow_le_pow_left (show 764 ≤ p by omega) 4
  have tooLarge : 340250525752 < (764 : ℕ) ^ 4 := by decide
  omega

private theorem smallSum (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∑ p ∈ s.filter (fun p => ¬ 7 ≤ p), p ^ 4) =
      (if 2 ∈ s then 16 else 0) + (if 3 ∈ s then 81 else 0) +
        (if 5 ∈ s then 625 else 0) := by
  have small : s.filter (fun p => ¬ 7 ≤ p) =
      ({2, 3, 5} : Finset ℕ).filter (fun p => p ∈ s) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, not_le]
    constructor
    · rintro ⟨hp, hlow⟩
      exact ⟨primeBelowSeven p (hs p hp) hlow, hp⟩
    · rintro ⟨rfl | rfl | rfl, hp⟩ <;> exact ⟨hp, by decide⟩
  rw [small, Finset.sum_filter,
    Finset.sum_insert (by decide : 2 ∉ ({3, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : 3 ∉ ({5} : Finset ℕ)), Finset.sum_singleton]
  exact (Nat.add_assoc _ _ _).symm

/-- Remove the primes 2, 3 and 5. Each remaining fourth power is 1 modulo 240. -/
theorem remainderCases (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (hsum : (∑ p ∈ s, p ^ 4) = 340250525752) :
    ∃ t : Finset ℕ, (∀ p ∈ t, p.Prime ∧ 7 ≤ p ∧ p ≤ 763) ∧
      ((t.card = 6 ∧ (∑ p ∈ t, p ^ 4) = 340250525046) ∨
       (t.card = 71 ∧ (∑ p ∈ t, p ^ 4) = 340250525111) ∨
       (87 ≤ t.card ∧ (∑ p ∈ t, p ^ 4) ≤ 340250525752)) := by
  let t := s.filter (7 ≤ ·)
  have ht : ∀ p ∈ t, p.Prime ∧ 7 ≤ p ∧ p ≤ 763 := by
    intro p hp
    obtain ⟨hps, hlo⟩ := Finset.mem_filter.mp hp
    exact ⟨hs p hps, hlo, upperBound s hsum p hps⟩
  refine ⟨t, ht, ?_⟩
  have hmod := sumMod t ht
  have total := (Finset.sum_filter_add_sum_filter_not s (7 ≤ ·) (fun p => p ^ 4)).trans hsum
  change (∑ p ∈ t, p ^ 4) + (∑ p ∈ s.filter (fun p => ¬ 7 ≤ p), p ^ 4) = 340250525752 at total
  rw [smallSum s hs] at total
  by_cases h2 : 2 ∈ s <;> by_cases h3 : 3 ∈ s <;> by_cases h5 : 5 ∈ s <;>
    simp only [h2, h3, h5, if_true, if_false] at total <;> omega

end OMA.FourthPowers

namespace A121571

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma prime_count_300 :
    ((Finset.range 300).filter fun p => p.Prime ∧ 7 ≤ p).card = 59 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma prime_count_379 :
    ((Finset.range 379).filter fun p => p.Prime ∧ 7 ≤ p).card = 71 := by
  decide +kernel

private lemma large_count {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ 7 ≤ p ∧ p ≤ 763)
    {b m : ℕ} (hn : ((Finset.range b).filter fun p => p.Prime ∧ 7 ≤ p).card = m) :
    s.card ≤ m + (s.filter fun p => b ≤ p).card := by
  have hsmall : (s.filter fun p => p < b).card ≤ m := by
    rw [← hn]
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hps, hpb⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpb, (hs p hps).1, (hs p hps).2.1⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := s) (fun p => p < b)
  have heq : (s.filter fun p => ¬ p < b) = s.filter (fun p => b ≤ p) := by
    ext p
    simp only [Finset.mem_filter, not_lt]
  rw [heq] at hsplit
  omega

theorem minsum_large_primes (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 7 ≤ p ∧ p ≤ 763) (hc : 87 ≤ s.card) :
    340250525752 < ∑ p ∈ s, p ^ 4 := by
  have h300 : 28 ≤ (s.filter fun p => 300 ≤ p).card := by
    have := large_count hs prime_count_300
    omega
  have h379 : 16 ≤ (s.filter fun p => 379 ≤ p).card := by
    have := large_count hs prime_count_379
    omega
  have hterm (p : ℕ) :
      (if 300 ≤ p then 8100000000 else 0) + (if 379 ≤ p then 12532736881 else 0) ≤ p ^ 4 := by
    by_cases hp379 : 379 ≤ p
    · have hp300 : 300 ≤ p := by omega
      simpa only [if_pos hp300, if_pos hp379] using Nat.pow_le_pow_left hp379 4
    · by_cases hp300 : 300 ≤ p
      · simpa only [if_pos hp300, if_neg hp379, add_zero] using Nat.pow_le_pow_left hp300 4
      · simp [hp300, hp379]
  calc
    340250525752 < 28 * 8100000000 + 16 * 12532736881 := by decide
    _ ≤ (s.filter fun p => 300 ≤ p).card * 8100000000 +
        (s.filter fun p => 379 ≤ p).card * 12532736881 :=
      Nat.add_le_add (Nat.mul_le_mul_right _ h300) (Nat.mul_le_mul_right _ h379)
    _ = ∑ p ∈ s,
          ((if 300 ≤ p then 8100000000 else 0) + (if 379 ≤ p then 12532736881 else 0)) := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul]
    _ ≤ ∑ p ∈ s, p ^ 4 := Finset.sum_le_sum fun p _ => hterm p

end A121571

namespace OMA.FourthPowers

open scoped List

/-- Order the given primes and pass to the normalized weights used by the search. -/
theorem selectedWeights (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 7 ≤ p ∧ p ≤ 763) (hc : s.card = 71)
    (hsum : (∑ p ∈ s, p ^ 4) = 340250525111) :
    ∃ chosen : List ℕ,
      chosen <+ (((List.range' 7 757).filter fun p => decide p.Prime).map
        fun p => (p ^ 4 - 1) / 240) ∧
      chosen.length = 71 ∧ chosen.sum = (340250525111 - 71) / 240 := by
  let candidates := (List.range' 7 757).filter fun p => decide p.Prime
  let select := s.sort (· ≤ ·)
  let weight (p : ℕ) := (p ^ 4 - 1) / 240
  have sub : select ⊆ candidates := by
    intro p hp
    have hps : p ∈ s := (Finset.mem_sort _).mp hp
    obtain ⟨prime, hlo, hhi⟩ := hs p hps
    exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr (by omega), decide_eq_true prime⟩
  have candOrd : candidates.SortedLE :=
    ((List.pairwise_le_range' 1).sublist List.filter_sublist).sortedLE
  have chosenOrd : select.SortedLE := (s.pairwise_sort (· ≤ ·)).sortedLE
  have chosenNodup : select.Nodup := s.sort_nodup (· ≤ ·)
  have hsub : select <+ candidates :=
    List.sublist_of_subperm_of_sortedLE (chosenNodup.subperm sub) chosenOrd candOrd
  refine ⟨select.map weight, hsub.map _, ?_, ?_⟩
  · simpa [select] using hc
  have hnormalized (p : ℕ) (hp : p ∈ s) : p ^ 4 = 240 * weight p + 1 := by
    have hmod := fourthPowerMod p (hs p hp).1 (hs p hp).2.1
    change p ^ 4 = 240 * ((p ^ 4 - 1) / 240) + 1
    omega
  have htotal : (∑ p ∈ s, p ^ 4) = 240 * (∑ p ∈ s, weight p) + s.card := by
    rw [Finset.mul_sum]
    calc
      (∑ p ∈ s, p ^ 4) = ∑ p ∈ s, (240 * weight p + 1) := Finset.sum_congr rfl hnormalized
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul, mul_one]
  have hlist : (select.map weight).sum = ∑ p ∈ s, weight p := by
    change ((↑(select.map weight) : Multiset ℕ).sum) = _
    rw [← Multiset.map_coe, show (↑select : Multiset ℕ) = s.val from Finset.sort_eq _ _]
    rfl
  rw [hsum, hc, ← hlist] at htotal
  omega

end OMA.FourthPowers

open List

namespace OMA.FourthPowers

private theorem omittedSublist {α : Type} {chosen all : List α} (h : chosen <+ all) :
    ∃ omitted, omitted <+ all ∧ all ~ chosen ++ omitted := by
  induction h with
  | slnil => exact ⟨[], List.Sublist.slnil, List.Perm.nil⟩
  | cons x _ ih =>
    obtain ⟨omitted, hs, hp⟩ := ih
    exact ⟨x :: omitted, hs.cons_cons _, (hp.cons x).trans List.perm_middle.symm⟩
  | cons_cons x _ ih =>
    obtain ⟨omitted, hs, hp⟩ := ih
    exact ⟨omitted, hs.cons _, hp.cons x⟩

private theorem leftCostSum (pivot : ℕ) (l : List ℕ) (h : ∀ x ∈ l, x ≤ pivot) :
    (l.map (pivot - ·)).sum + l.sum = l.length * pivot := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := Nat.sub_add_cancel (h x (by simp))
    have hl := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem rightCostSum (pivot : ℕ) (l : List ℕ) (h : ∀ x ∈ l, pivot ≤ x) :
    (l.map (· - pivot)).sum + l.length * pivot = l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := Nat.sub_add_cancel (h x (by simp))
    have hl := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- With a fixed cardinality, replacing weights below the pivot by weights above it
adds the sum of the costs of the omissions and insertions. -/
theorem splitReplacementCosts {weights chosen : List ℕ} (pivot n : ℕ)
    (hlen : n ≤ weights.length) (hsub : chosen <+ weights) (hc : chosen.length = n)
    (hpre : ∀ w ∈ weights.take n, w ≤ pivot) (hsuf : ∀ w ∈ weights.drop n, pivot ≤ w) :
    ∃ a b : List ℕ, a <+ ((weights.take n).reverse.map (pivot - ·)) ∧
      b <+ ((weights.drop n).map (· - pivot)) ∧ a.length = b.length ∧
      a.sum + b.sum = chosen.sum - (weights.take n).sum := by
  have hsplit : chosen <+ weights.take n ++ weights.drop n := by simpa using hsub
  obtain ⟨pre, suf, rfl, hp, hs⟩ := List.sublist_append_iff.mp hsplit
  obtain ⟨gap, hg, hperm⟩ := omittedSublist hp
  have hlong := hperm.length_eq
  have hlength : (weights.take n).length = n := by simp [Nat.min_eq_left hlen]
  have heq : gap.length = suf.length := by
    simp only [List.length_append] at hlong hc
    omega
  let a := gap.reverse.map (pivot - ·)
  let b := suf.map (· - pivot)
  have ha := leftCostSum pivot gap.reverse
    (fun x hx => hpre x (hg.subset (List.mem_reverse.mp hx)))
  have hb := rightCostSum pivot suf (fun x hx => hsuf x (hs.subset hx))
  change a.sum + gap.reverse.sum = gap.reverse.length * pivot at ha
  change b.sum + suf.length * pivot = suf.sum at hb
  simp only [List.sum_reverse, List.length_reverse, heq] at ha
  refine ⟨a, b, hg.reverse.map _, hs.map _, by simp [a, b, heq], ?_⟩
  have hsum := hperm.sum_eq
  simp only [List.sum_append] at hsum ⊢
  omega

end OMA.FourthPowers

private theorem weightsAppend (start m n : ℕ) :
    (((List.range' start (m + n)).filter fun p => decide p.Prime).map
      fun p => (p ^ 4 - 1) / 240) =
    (((List.range' start m).filter fun p => decide p.Prime).map
      fun p => (p ^ 4 - 1) / 240) ++
    (((List.range' (start + m) n).filter fun p => decide p.Prime).map
      fun p => (p ^ 4 - 1) / 240) := by
  rw [← List.range'_append_1, List.filter_append, List.map_append]

set_option maxRecDepth 10000 in
private theorem weightsBlock0 :
    (((List.range' 7 128).filter fun p => decide p.Prime).map fun p => (p ^ 4 - 1) / 240) =
    [10, 61, 119, 348, 543, 1166, 2947, 3848,
      7809, 11774, 14245, 20332, 32877, 50489, 57691, 83963,
      105882, 118326, 162292, 197743, 261426, 368872, 433585, 468962,
      546165, 588159, 679364, 1083936, 1227083] := by decide +kernel

set_option maxRecDepth 10000 in
private theorem weightsBlock1 :
    (((List.range' 135 128).filter fun p => decide p.Prime).map fun p => (p ^ 4 - 1) / 240) =
    [1467814, 1555421, 2053685, 2166190, 2531555, 2941299, 3240818, 3732271,
      4277607, 4472013, 5545264, 5781200, 6275577, 6534330, 8258831, 10304056,
      11063491, 11458577, 12280398, 13595036, 14055844, 16538025, 18176960] := by decide +kernel

set_option maxRecDepth 10000 in
private theorem weightsBlock2 :
    (((List.range' 263 128).filter fun p => decide p.Prime).map fun p => (p ^ 4 - 1) / 240) =
    [19934794, 21817143, 22473252, 24530581, 25978498, 26726033, 30708545, 37011975,
      38978966, 39991354, 42075163, 50015053, 53741324, 60409697, 61814515, 64697512,
      69209634, 75588028, 80653661, 85969737, 89656928, 95408521] := by decide +kernel

set_option maxRecDepth 10000 in
private theorem weightsBlock3 :
    (((List.range' 391 128).filter fun p => decide p.Prime).map fun p => (p ^ 4 - 1) / 240) =
    [103502487, 107737340, 116595554, 128423603, 130893217, 143779788, 146467188, 154755766,
      160473625, 169345680, 181741270, 188188231, 191475284, 198178383, 219346552, 234371394,
      242166869, 258339575, 266723142, 279679019] := by decide +kernel

set_option maxRecDepth 10000 in
private theorem weightsBlock4 :
    (((List.range' 519 128).filter fun p => decide p.Prime).map fun p => (p ^ 4 - 1) / 240) =
    [307000902, 311742141, 356925699, 373025107, 401060175, 418622279, 436754938, 442928057,
      461840496, 494699149, 515237580, 536408990, 543609010, 565644440, 588343089, 603850478,
      611718133, 660550758, 703429984, 712250315] := by decide +kernel

set_option maxRecDepth 10000 in
private theorem weightsBlock5 :
    (((List.range' 647 117).filter fun p => decide p.Prime).map fun p => (p ^ 4 - 1) / 240) =
    [730139562, 757602647, 785833279, 795416501, 854769496, 875272801, 906716613, 949950439,
      1006145595, 1052867449, 1113536148, 1163928766, 1202831123, 1242700611, 1269825410, 1325404700,
      1368271485, 1397421386] := by decide +kernel

private theorem weightValues :
    (((List.range' 7 757).filter fun p => decide p.Prime).map fun p => (p ^ 4 - 1) / 240) =
    [10, 61, 119, 348, 543, 1166, 2947, 3848,
      7809, 11774, 14245, 20332, 32877, 50489, 57691, 83963,
      105882, 118326, 162292, 197743, 261426, 368872, 433585, 468962,
      546165, 588159, 679364, 1083936, 1227083, 1467814, 1555421, 2053685,
      2166190, 2531555, 2941299, 3240818, 3732271, 4277607, 4472013, 5545264,
      5781200, 6275577, 6534330, 8258831, 10304056, 11063491, 11458577, 12280398,
      13595036, 14055844, 16538025, 18176960, 19934794, 21817143, 22473252, 24530581,
      25978498, 26726033, 30708545, 37011975, 38978966, 39991354, 42075163, 50015053,
      53741324, 60409697, 61814515, 64697512, 69209634, 75588028, 80653661, 85969737,
      89656928, 95408521, 103502487, 107737340, 116595554, 128423603, 130893217, 143779788,
      146467188, 154755766, 160473625, 169345680, 181741270, 188188231, 191475284, 198178383,
      219346552, 234371394, 242166869, 258339575, 266723142, 279679019, 307000902, 311742141,
      356925699, 373025107, 401060175, 418622279, 436754938, 442928057, 461840496, 494699149,
      515237580, 536408990, 543609010, 565644440, 588343089, 603850478, 611718133, 660550758,
      703429984, 712250315, 730139562, 757602647, 785833279, 795416501, 854769496, 875272801,
      906716613, 949950439, 1006145595, 1052867449, 1113536148, 1163928766, 1202831123, 1242700611,
      1269825410, 1325404700, 1368271485, 1397421386]  := by
  rw [weightsAppend 7 128 629,
    weightsAppend 135 128 501,
    weightsAppend 263 128 373,
    weightsAppend 391 128 245,
    weightsAppend 519 128 117]
  rw [weightsBlock0, weightsBlock1, weightsBlock2, weightsBlock3, weightsBlock4, weightsBlock5]
  rfl

namespace OMA.R_oeis_a121571_R1_H1_R1

/-- The six-prime case, when the small primes were 3 and 5. -/
def H1 : Prop :=
  ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 7 ≤ p ∧ p ≤ 763) → s.card = 6 →
    (∑ p ∈ s, p ^ 4) ≠ 340250525046

/-- The 71-prime case compares replacement costs from the first 71 weights.
Both lists are sublists of fixed finite lists. -/
def H2 : Prop :=
  let weights : List ℕ := [10, 61, 119, 348, 543, 1166, 2947, 3848,
    7809, 11774, 14245, 20332, 32877, 50489, 57691, 83963,
    105882, 118326, 162292, 197743, 261426, 368872, 433585, 468962,
    546165, 588159, 679364, 1083936, 1227083, 1467814, 1555421, 2053685,
    2166190, 2531555, 2941299, 3240818, 3732271, 4277607, 4472013, 5545264,
    5781200, 6275577, 6534330, 8258831, 10304056, 11063491, 11458577, 12280398,
    13595036, 14055844, 16538025, 18176960, 19934794, 21817143, 22473252, 24530581,
    25978498, 26726033, 30708545, 37011975, 38978966, 39991354, 42075163, 50015053,
    53741324, 60409697, 61814515, 64697512, 69209634, 75588028, 80653661, 85969737,
    89656928, 95408521, 103502487, 107737340, 116595554, 128423603, 130893217, 143779788,
    146467188, 154755766, 160473625, 169345680, 181741270, 188188231, 191475284, 198178383,
    219346552, 234371394, 242166869, 258339575, 266723142, 279679019, 307000902, 311742141,
    356925699, 373025107, 401060175, 418622279, 436754938, 442928057, 461840496, 494699149,
    515237580, 536408990, 543609010, 565644440, 588343089, 603850478, 611718133, 660550758,
    703429984, 712250315, 730139562, 757602647, 785833279, 795416501, 854769496, 875272801,
    906716613, 949950439, 1006145595, 1052867449, 1113536148, 1163928766, 1202831123, 1242700611,
    1269825410, 1325404700, 1368271485, 1397421386]
  let pivot : ℕ := 80653661
  let excess : ℕ := 396518514
  ∀ a b : List ℕ,
    a <+ ((weights.take 71).reverse.map (pivot - ·)) →
    b <+ ((weights.drop 71).map (· - pivot)) →
    a.length = b.length → a.sum + b.sum ≠ excess

theorem main : H1 → H2 → OMA.R_oeis_a121571_R1.H1 := by
  intro six seventyOne representable
  have checkSeventyOne (s : Finset ℕ)
      (hs : ∀ p ∈ s, p.Prime ∧ 7 ≤ p ∧ p ≤ 763) (hc : s.card = 71) :
      (∑ p ∈ s, p ^ 4) ≠ 340250525111 := by
    intro hsum
    let weights : List ℕ := [10, 61, 119, 348, 543, 1166, 2947, 3848,
      7809, 11774, 14245, 20332, 32877, 50489, 57691, 83963,
      105882, 118326, 162292, 197743, 261426, 368872, 433585, 468962,
      546165, 588159, 679364, 1083936, 1227083, 1467814, 1555421, 2053685,
      2166190, 2531555, 2941299, 3240818, 3732271, 4277607, 4472013, 5545264,
      5781200, 6275577, 6534330, 8258831, 10304056, 11063491, 11458577, 12280398,
      13595036, 14055844, 16538025, 18176960, 19934794, 21817143, 22473252, 24530581,
      25978498, 26726033, 30708545, 37011975, 38978966, 39991354, 42075163, 50015053,
      53741324, 60409697, 61814515, 64697512, 69209634, 75588028, 80653661, 85969737,
      89656928, 95408521, 103502487, 107737340, 116595554, 128423603, 130893217, 143779788,
      146467188, 154755766, 160473625, 169345680, 181741270, 188188231, 191475284, 198178383,
      219346552, 234371394, 242166869, 258339575, 266723142, 279679019, 307000902, 311742141,
      356925699, 373025107, 401060175, 418622279, 436754938, 442928057, 461840496, 494699149,
      515237580, 536408990, 543609010, 565644440, 588343089, 603850478, 611718133, 660550758,
      703429984, 712250315, 730139562, 757602647, 785833279, 795416501, 854769496, 875272801,
      906716613, 949950439, 1006145595, 1052867449, 1113536148, 1163928766, 1202831123, 1242700611,
      1269825410, 1325404700, 1368271485, 1397421386]
    let pivot : ℕ := 80653661
    obtain ⟨chosen, hsub, hlen, htotal⟩ := OMA.FourthPowers.selectedWeights s hs hc hsum
    rw [weightValues] at hsub
    have hloCheck : (weights.take 71).all (fun w => decide (w ≤ pivot)) = true := by decide +kernel
    have hhiCheck : (weights.drop 71).all (fun w => decide (pivot ≤ w)) = true := by decide +kernel
    have hlow (w : ℕ) (hw : w ∈ weights.take 71) : w ≤ pivot :=
      of_decide_eq_true (List.all_eq_true.mp hloCheck w hw)
    have hhigh (w : ℕ) (hw : w ∈ weights.drop 71) : pivot ≤ w :=
      of_decide_eq_true (List.all_eq_true.mp hhiCheck w hw)
    have hsize : 71 ≤ weights.length := by decide +kernel
    obtain ⟨a, b, ha, hb, hlength, hcost⟩ :=
      OMA.FourthPowers.splitReplacementCosts pivot 71 hsize hsub hlen hlow hhigh
    have hexcess : (340250525111 - 71) / 240 - (weights.take 71).sum = 396518514 := by
      decide +kernel
    rw [htotal] at hcost
    exact seventyOne a b ha hb hlength (hcost.trans hexcess)
  obtain ⟨s, hprime, hsum⟩ := representable
  obtain ⟨t, ht, hcases⟩ := OMA.FourthPowers.remainderCases s hprime hsum.symm
  rcases hcases with ⟨hcard, heq⟩ | ⟨hcard, heq⟩ | ⟨hcard, hle⟩
  · exact six t ht hcard heq
  · exact checkSeventyOne t ht hcard heq
  · exact (not_lt_of_ge hle) (A121571.minsum_large_primes t ht hcard)

end OMA.R_oeis_a121571_R1_H1_R1
