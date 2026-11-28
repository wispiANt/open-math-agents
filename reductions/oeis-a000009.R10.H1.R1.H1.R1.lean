import OMAReductions.R_oeis_a000009_R10_H1_R1

/-!
# Supply of strict partition values after the small-divisor sieve

The first estimate concerns abundance of distinct partition values before
divisibility is considered. The second bounds the fraction of those values
lost to the sieve. Both estimates remain open.
-/
namespace OMA.R_oeis_a000009_R10_H1_R1_H1_R1
open Finset OMA.S_oeis_a000009

/-- Raw supply of distinct strict partition values in the window. -/
def H1 : Prop :=
  ∀ x : ℕ, 30020900773769688559070113208459541809716021698140392739697 ≤ x →
    let k := (3*x).log2 + 1
    let values := (Icc 1 (k*(k+1)/2+k)).image strictPartitionCount
    let window := values.filter (fun a => x ≤ a ∧ 2*a ≤ 3*x)
    2*(x.log2 / 32) < window.card

/-- At most half of the distinct values in the window have a small eligible
partition divisor. A value with several divisors is counted only once. -/
def H2 : Prop :=
  ∀ x : ℕ, 30020900773769688559070113208459541809716021698140392739697 ≤ x →
    let k := (3*x).log2 + 1
    let values := (Icc 1 (k*(k+1)/2+k)).image strictPartitionCount
    let window := values.filter (fun a => x ≤ a ∧ 2*a ≤ 3*x)
    let lost := window.filter (fun a => ∃ s ∈ values, 1000 ≤ s ∧ s*s ≤ x ∧ s ∣ a)
    2*lost.card ≤ window.card

/-- Every subset of {1,...,k} extends to a distinct partition of n by adding
a unique part greater than k. -/
theorem pow_le_strictCount (k n : ℕ) (hn : k*(k+1)/2 + k < n) :
    2^k ≤ strictPartitionCount n := by
  let base := Icc 1 k
  have hc : base.card = k := by simp [base, Nat.card_Icc]
  have weight {s : Finset ℕ} (h : s ∈ base.powerset) : ∑ i ∈ s, i ≤ k*(k+1)/2 := by
    calc ∑ i ∈ s, i ≤ ∑ i ∈ base, i :=
           sum_le_sum_of_subset_of_nonneg (mem_powerset.mp h) (by intros; omega)
         _ = k*(k+1)/2 := by
           have eq : insert 0 base = range (k+1) := by ext i; simp [base]; omega
           have total := Finset.sum_range_id (k+1)
           rw [← eq,sum_insert (by simp [base])] at total
           simpa [Nat.mul_comm] using total
  let pad (s : Finset ℕ) := n - ∑ i ∈ s, i
  have large {s : Finset ℕ} (h : s ∈ base.powerset) : k < pad s := by
    have := weight h
    dsimp [pad]
    omega
  rw [OMA.R_oeis_a000009_R10.strictPartitionCount_eq_subsetCount, ← hc, ← card_powerset]
  apply card_le_card_of_injOn (fun s => insert (pad s) s)
  · intro s hs
    have hl := large hs
    have hf : pad s ∉ s := fun h => (Nat.not_lt_of_ge (mem_Icc.mp (mem_powerset.mp hs h)).2) hl
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | h
      · exact mem_Icc.mpr ⟨by omega, Nat.sub_le ..⟩
      · have := mem_Icc.mp (mem_powerset.mp hs h)
        exact mem_Icc.mpr ⟨this.1, by omega⟩
    · rw [sum_insert hf]
      have := weight hs
      dsimp [pad]
      omega
  · intro s hs t ht he
    have recover {u : Finset ℕ} (hu : u ∈ base.powerset) :
        (insert (pad u) u).filter (· ≤ k) = u := by
      ext i
      have := large hu
      simp only [mem_filter, mem_insert]
      exact ⟨fun ⟨h, hk⟩ => h.resolve_left (by omega),
        fun h => ⟨Or.inr h, (mem_Icc.mp (mem_powerset.mp hu h)).2⟩⟩
    exact (recover hs).symm.trans ((congrArg (fun u : Finset ℕ => u.filter (· ≤ k)) he).trans (recover ht))

/-- All strict partition values below 2^k occur among these first indices. -/
theorem index_bound {n k : ℕ} (h : strictPartitionCount n < 2^k) : n ≤ k*(k+1)/2+k := by
  by_contra hn
  exact (Nat.not_lt_of_ge (pow_le_strictCount k n (by omega))) h

/-- The index cutoff includes every positive-index partition count through 3x. -/
theorem mem_values {x s : ℕ} (qs : ∃ m : ℕ, 0 < m ∧ s = strictPartitionCount m)
    (hi : s ≤ 3*x) :
    let k := (3*x).log2 + 1
    s ∈ (Icc 1 (k*(k+1)/2+k)).image strictPartitionCount := by
  obtain ⟨m,hm,rfl⟩ := qs
  exact mem_image.mpr ⟨m,mem_Icc.mpr ⟨hm,index_bound (hi.trans_lt Nat.lt_log2_self)⟩,rfl⟩

/-- Increasing the largest part embeds the distinct partitions of n into
those of n+1. A partition with consecutive largest parts is missed. -/
theorem strict_growth (n : ℕ) (hn : 4 ≤ n) : strictPartitionCount n < strictPartitionCount (n+1) := by
  let family : ℕ → Finset (Finset ℕ) := fun n =>
    (Icc 1 n).powerset.filter (fun s => ∑ i ∈ s, i = n)

  have count_family (n : ℕ) : strictPartitionCount n = (family n).card :=
    OMA.R_oeis_a000009_R10.strictPartitionCount_eq_subsetCount n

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

/-- A run of increasing partition counts supplies the raw estimate using its
two endpoint values. The index cutoff is a consequence of the upper endpoint. -/
theorem raw_of_index_blocks (blocks : ∀ x : ℕ,
    30020900773769688559070113208459541809716021698140392739697 ≤ x →
    let d := 2*(x.log2/32)
    ∃ m : ℕ, 4 ≤ m ∧ x ≤ strictPartitionCount m ∧
      2*strictPartitionCount (m+d) ≤ 3*x) : H1 := by
  intro x hx
  let d := 2*(x.log2/32)
  obtain ⟨m,hm,low,high⟩ := blocks x hx
  let I := Icc m (m+d)
  have shifted : StrictMono (fun j => strictPartitionCount (m+j)) :=
    strictMono_nat_of_lt_succ fun j => strict_growth (m+j) (by omega)
  have inc : StrictMonoOn strictPartitionCount (I : Set ℕ) := by
    intro a ha b hb hab
    have aLow := (mem_Icc.mp ha).1
    have bLow := (mem_Icc.mp hb).1
    have h := shifted (show a-m < b-m by omega)
    simpa only [Nat.add_sub_of_le aLow,Nat.add_sub_of_le bLow] using h
  have left : m ∈ I := mem_Icc.mpr ⟨le_rfl,by omega⟩
  have right : m+d ∈ I := mem_Icc.mpr ⟨by omega,le_rfl⟩
  have size : (I.image strictPartitionCount).card = d+1 := by
    rw [card_image_of_injOn inc.injOn,Nat.card_Icc]; omega
  apply lt_of_lt_of_le (show d < (I.image strictPartitionCount).card by omega)
  apply card_le_card
  intro a ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
  have steps := mem_Icc.mp hj
  have aLow := inc.monotoneOn left hj steps.1
  have aHigh := inc.monotoneOn hj right steps.2
  apply mem_filter.mpr
  exact ⟨mem_values ⟨j,by omega,rfl⟩ (by dsimp [d] at *; omega),low.trans aLow,by dsimp [d] at *; omega⟩

/-- It suffices to control growth on one block after each integer index. The
first q-value reaching x supplies the left endpoint for that window. -/
theorem raw_of_spacing (spacing : ∀ j : ℕ, 4 ≤ j →
    30020900773769688559070113208459541809716021698140392739697 ≤ strictPartitionCount (j+1) →
    2*strictPartitionCount (j+1+2*((strictPartitionCount (j+1)).log2/32)) ≤
      3*strictPartitionCount j) : H1 := by
  apply raw_of_index_blocks
  intro x hx
  let k := x.log2+1
  let n := k*(k+1)/2+k+5
  have big : 2^k ≤ strictPartitionCount n := pow_le_strictCount _ _ (by dsimp [n]; omega)
  have existsIndex : ∃ i : ℕ, 4 ≤ i ∧ x ≤ strictPartitionCount i :=
    ⟨n,by dsimp [n]; omega,(Nat.lt_log2_self (n := x)).le.trans big⟩
  let m := Nat.find existsIndex
  obtain ⟨hm,hit⟩ := Nat.find_spec existsIndex
  change 4 ≤ m at hm
  change x ≤ strictPartitionCount m at hit
  have q4 : strictPartitionCount 4 = 2 := by
    rw [OMA.R_oeis_a000009_R10.strictPartitionCount_eq_rec 4 4 le_rfl]; decide
  have lt : 4 < m := by
    by_contra! small
    have eq : m = 4 := by omega
    rw [eq,q4] at hit
    omega
  have prev : strictPartitionCount (m-1) < x := by
    by_contra! ge
    have early := Nat.find_min' existsIndex (show 4 ≤ m-1 ∧ x ≤ strictPartitionCount (m-1) from ⟨by omega,ge⟩)
    change m ≤ m-1 at early
    omega
  have sp := spacing (m-1) (by omega) (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ m)] using hx.trans hit)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at sp
  have logs : x.log2 ≤ (strictPartitionCount m).log2 :=
    (Nat.le_log2 (by omega : strictPartitionCount m ≠ 0)).2 ((Nat.log2_self_le (by omega : x ≠ 0)).trans hit)
  have bound : x.log2/32 ≤ (strictPartitionCount m).log2/32 := Nat.div_le_div_right logs
  have grows : StrictMono (fun j => strictPartitionCount (m+j)) :=
    strictMono_nat_of_lt_succ fun j => strict_growth (m+j) (by omega)
  have h := grows.monotone (Nat.mul_le_mul_left 2 bound)
  exact ⟨m,hm,hit,by omega⟩

/-- Count values hit by common divisors jointly, then use incidence counts for the rest. -/
theorem small_divisor_loss_le (W C D : Finset ℕ) (size : ℕ) :
    let hit := fun s a : ℕ => 1000 ≤ s ∧ s*s ≤ size ∧ s ∣ a
    let core := W.filter (fun a => ∃ s ∈ C, hit s a)
    let lost := W.filter (fun a => ∃ s ∈ D, hit s a)
    lost.card ≤ core.card + ∑ s ∈ D \ C, ((W \ core).filter (hit s)).card := by
  intro hit core lost
  let rest := fun s => (W \ core).filter (hit s)
  have sub : lost ⊆ core ∪ (D \ C).biUnion rest := by
    intro a ha
    obtain ⟨hw,s,hs,d⟩ := mem_filter.mp ha
    by_cases hc : a ∈ core
    · exact mem_union_left _ hc
    · have off : s ∉ C := fun h => hc (mem_filter.mpr ⟨hw,s,h,d⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨s,mem_sdiff.mpr ⟨hs,off⟩,
        mem_filter.mpr ⟨mem_sdiff.mpr ⟨hw,hc⟩,d⟩⟩)
  exact (card_le_card sub).trans (le_trans (card_union_le _ _)
    (Nat.add_le_add_left (card_biUnion_le) _))

/-- Removing at most half preserves more than t values from a supply larger than 2t. -/
theorem remaining_card (window : Finset ℕ) (lost : Finset ℕ) (t : ℕ)
    (sub : lost ⊆ window) (raw : 2*t < window.card) (loss : 2*lost.card ≤ window.card) :
    t < (window \ lost).card := by
  rw [Finset.card_sdiff_of_subset sub]
  omega

theorem main : H1 → H2 → OMA.R_oeis_a000009_R10_H1_R1.H1 := by
  intro raw losses x hx _
  let k := (3*x).log2+1
  let values := (Icc 1 (k*(k+1)/2+k)).image strictPartitionCount
  let window := values.filter (fun a => x ≤ a ∧ 2*a ≤ 3*x)
  let lost := window.filter (fun a => ∃ s ∈ values, 1000 ≤ s ∧ s*s ≤ x ∧ s ∣ a)
  refine ⟨window \ lost,remaining_card window lost _ (filter_subset _ _) (raw x hx) (losses x hx),?_⟩
  intro a ha
  obtain ⟨hw,hl⟩ := mem_sdiff.mp ha
  obtain ⟨hv,lo,hi⟩ := mem_filter.mp hw
  obtain ⟨m,hm,eq⟩ := mem_image.mp hv
  refine ⟨⟨m,(mem_Icc.mp hm).1,eq.symm⟩,lo,hi,?_⟩
  intro s hs qs square divides
  apply hl
  exact mem_filter.mpr ⟨hw,s,mem_values qs (by nlinarith),hs,square,divides⟩

end OMA.R_oeis_a000009_R10_H1_R1_H1_R1
