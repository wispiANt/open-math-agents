import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R1

namespace Erdos151Counting

/-- A list of positive lone-neighbor multiplicities. The multiplicities equal to one
are the exclusive neighbors, and each incidence after the second contributes excess. -/
theorem count_positive_multiplicities (degrees : List Nat)
    (positive : ∀ d ∈ degrees, 0 < d) :
    degrees.sum + (degrees.filter (· == 1)).length =
      2 * degrees.length + (degrees.map (· - 2)).sum := by
  induction degrees with
  | nil => simp
  | cons d ds ih =>
    have hd := positive d (by simp)
    have tail := ih (fun x hx => positive x (by simp [hx]))
    by_cases h : d = 1
    · subst d
      simp_all [List.sum_cons]
      omega
    · simp [h, List.sum_cons]
      omega

/-- Two independent parts with no lone edge between them contain neither a lone
edge nor a triangle. Instantiate E with G.Adj and the predicates with membership. -/
theorem two_independent_parts_are_free {V : Type} (E : V → V → Prop)
    (symmetric : ∀ x y, E x y → E y x) (A B : V → Prop)
    (indA : ∀ x y, A x → A y → ¬ E x y)
    (indB : ∀ x y, B x → B y → ¬ E x y)
    (cross : ∀ x y, A x → B y → E x y → ∃ z, E x z ∧ E y z) :
    (∀ x y, (A x ∨ B x) → (A y ∨ B y) → E x y → ∃ z, E x z ∧ E y z) ∧
    (∀ x y z, (A x ∨ B x) → (A y ∨ B y) → (A z ∨ B z) →
      E x y → E y z → ¬ E z x) := by
  constructor
  · intro x y hx hy edge
    rcases hx with ax | bx <;> rcases hy with ay | by'
    · exact False.elim (indA x y ax ay edge)
    · exact cross x y ax by' edge
    · obtain ⟨z, hyz, hxz⟩ := cross y x ay bx (symmetric x y edge)
      exact ⟨z, hxz, hyz⟩
    · exact False.elim (indB x y bx by' edge)
  · grind


/-- List formulation of a maximum independent set in an ambient residual vertex set. -/
def MaximumIndependent {V : Type} (E : V → V → Prop) (R : V → Prop) (B : List V) : Prop :=
  B.Nodup ∧ (∀ x ∈ B, R x) ∧ B.Pairwise (fun x y => ¬ E x y) ∧
  ∀ S : List V, S.Nodup → (∀ x ∈ S, R x) → S.Pairwise (fun x y => ¬ E x y) →
    S.length ≤ B.length

def PrivateNeighbor {V : Type} (E : V → V → Prop) (R : V → Prop)
    (B : List V) (v x : V) : Prop :=
  R x ∧ x ∉ B ∧ E x v ∧ ∀ w ∈ B, w ≠ v → ¬ E x w

theorem private_neighbors_adjacent {V : Type} [DecidableEq V] {E : V → V → Prop}
    {R : V → Prop} {B : List V} {v x y : V}
    (maximum : MaximumIndependent E R B) (hv : v ∈ B) (hne : x ≠ y)
    (hx : PrivateNeighbor E R B v x) (hy : PrivateNeighbor E R B v y) : E x y := by
  obtain ⟨hB, hR, hind, hmax⟩ := maximum
  obtain ⟨hrx, houtx, _, onlyx⟩ := hx
  obtain ⟨hry, houty, _, onlyy⟩ := hy
  have sub := List.erase_sublist (a := v) (l := B)
  have removed : v ∉ B.erase v := hB.not_mem_erase
  have hx' : x ∉ B.erase v := fun h => houtx (sub.subset h)
  have hy' : y ∉ B.erase v := fun h => houty (sub.subset h)
  apply Classical.byContradiction
  intro nonedge
  have bound := hmax (x :: y :: B.erase v)
    (by simpa [List.nodup_cons, hne, hx', hy'] using hB.sublist sub)
    (by intro z hz; simp only [List.mem_cons] at hz; rcases hz with rfl | rfl | hz
        · exact hrx
        · exact hry
        · exact hR _ (sub.subset hz))
    (by simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
        exact ⟨⟨nonedge, fun w hw => onlyx w (sub.subset hw) (fun e => removed (e ▸ hw))⟩,
          (fun w hw => onlyy w (sub.subset hw) (fun e => removed (e ▸ hw))), hind.sublist sub⟩)
  simp only [List.length_cons, List.length_erase_of_mem hv] at bound
  omega

/-- The list contains actual distinct residual vertices private to v. -/
theorem private_neighbors_length_le_two {V : Type} [DecidableEq V] {E : V → V → Prop}
    {R : V → Prop} {B : List V} {v : V}
    (maximum : MaximumIndependent E R B) (hv : v ∈ B)
    (noFour : ∀ x y z w, E x y → E x z → E y z → E x w → E y w → ¬ E z w)
    (P : List V) (distinct : P.Nodup) (privateTo : ∀ x ∈ P, PrivateNeighbor E R B v x) :
    P.length ≤ 2 := by
  match P with
  | [] | [_] | [_, _] => simp
  | x :: y :: z :: rest =>
    have hx := privateTo x (by simp)
    have hy := privateTo y (by simp)
    have hz := privateTo z (by simp)
    simp only [List.nodup_cons, List.mem_cons, not_or] at distinct
    exact False.elim (noFour x y z v
      (private_neighbors_adjacent maximum hv distinct.1.1 hx hy)
      (private_neighbors_adjacent maximum hv distinct.1.2.1 hx hz)
      (private_neighbors_adjacent maximum hv distinct.2.1.1 hy hz)
      hx.2.2.1 hy.2.2.1 hz.2.2.1)

private theorem filter_split_length {V : Type} (p : V → Bool) (xs : List V) :
    (xs.filter p).length + (xs.filter (fun x => !(p x))).length = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases h : p x <;> simp [h] <;> omega

/-- Sum a uniform bound on each fiber over a list of possible owners. -/
private theorem covered_length {V W : Type} (P : W → V → Prop)
    (owners : List W) (xs : List V) (distinct : xs.Nodup)
    (covered : ∀ x ∈ xs, ∃ w ∈ owners, P w x)
    (cap : ∀ w ∈ owners, ∀ ys : List V, ys.Nodup → (∀ y ∈ ys, P w y) → ys.length ≤ 2) :
    xs.length ≤ 2 * owners.length := by
  classical
  induction owners generalizing xs with
  | nil =>
    cases xs with
    | nil => simp
    | cons x xs => simpa using covered x (by simp)
  | cons w ws ih =>
    let p := fun x => decide (P w x)
    let rest := xs.filter (fun x => !(p x))
    have first := cap w (by simp) (xs.filter p) (distinct.sublist List.filter_sublist)
      (fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2)
    have tail := ih rest (distinct.sublist List.filter_sublist)
      (by intro x hx
          obtain ⟨hmem, hnot⟩ := List.mem_filter.mp hx
          obtain ⟨v, hv, hp⟩ := covered x hmem
          refine ⟨v, ?_, hp⟩
          rcases List.mem_cons.mp hv with rfl | h
          · simp [p, hp] at hnot
          · exact h)
      (fun v hv => cap v (by simp [hv]))
    have := filter_split_length p xs
    dsimp [rest] at tail
    simp only [List.length_cons]
    omega

theorem residual_incidence_lower_bound {V : Type} [DecidableEq V]
    (E : V → V → Prop) [DecidableRel E] (R : V → Prop) (B C : List V)
    (maximum : MaximumIndependent E R B)
    (noFour : ∀ x y z w, E x y → E x z → E y z → E x w → E y w → ¬ E z w)
    (distinct : C.Nodup) (outside : ∀ x ∈ C, R x ∧ x ∉ B) :
    2 * C.length ≤
      (C.map (fun x => (B.filter (fun v => decide (E x v))).length)).sum + 2 * B.length := by
  let ns := fun x => B.filter (fun v => decide (E x v))
  let degree := fun x => (ns x).length
  have positive : ∀ x ∈ C, 0 < degree x := by
    intro x hx
    obtain ⟨hr, hout⟩ := outside x hx
    apply Classical.byContradiction
    intro hempty
    have hn : ns x = [] := List.length_eq_zero_iff.mp (by change ¬ 0 < (ns x).length at hempty; omega)
    have none := List.filter_eq_nil_iff.mp hn
    have bound := maximum.2.2.2 (x :: B) (by simp [hout, maximum.1])
      (by intro y hy; rcases List.mem_cons.mp hy with rfl | h
          · exact hr
          · exact maximum.2.1 y h)
      (List.pairwise_cons.mpr ⟨fun y hy => by simpa using none y hy, maximum.2.2.1⟩)
    simp only [List.length_cons] at bound
    omega
  let singles := C.filter (fun x => degree x == 1)
  have cap := covered_length (PrivateNeighbor E R B) B singles
    (distinct.sublist List.filter_sublist)
    (by intro x hx
        obtain ⟨hc, hone⟩ := List.mem_filter.mp hx
        obtain ⟨v,hv⟩ := List.length_eq_one_iff.mp (show (ns x).length = 1 from by simpa using hone)
        have only : ∀ w, w ∈ ns x ↔ w = v := by simp [hv]
        have h := List.mem_filter.mp ((only v).mpr rfl)
        exact ⟨v, h.1, (outside x hc).1, (outside x hc).2, of_decide_eq_true h.2,
          fun w hw ne edge => ne ((only w).mp (List.mem_filter.mpr ⟨hw, by simpa using edge⟩))⟩)
    (fun _ hv => private_neighbors_length_le_two maximum hv noFour)
  have count := count_positive_multiplicities (C.map degree)
    (by intro d hd; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd; exact positive x hx)
  have lengths : ((C.map degree).filter (· == 1)).length = singles.length := by
    simp [singles, List.filter_map, Function.comp_def]
  rw [lengths, List.length_map] at count
  change 2 * C.length ≤ (C.map degree).sum + 2 * B.length
  omega

/-- For disjoint independent lists A and S with no lone edge between them,
record both the distinctness and the two conditions defining a free union. -/
private theorem free_append {V : Type} {E : V → V → Prop}
    (symm : ∀ x y, E x y → E y x) (A S : List V)
    (ha : A.Nodup) (hs : S.Nodup) (disj : ∀ x ∈ A, x ∉ S)
    (ia : ∀ x ∈ A, ∀ y ∈ A, ¬ E x y) (is : ∀ x ∈ S, ∀ y ∈ S, ¬ E x y)
    (cross : ∀ x ∈ A, ∀ y ∈ S, E x y → ∃ z, E x z ∧ E y z) :
    (A ++ S).Nodup ∧
    (∀ x ∈ A ++ S, ∀ y ∈ A ++ S, E x y → ∃ z, E x z ∧ E y z) ∧
    (∀ x ∈ A ++ S, ∀ y ∈ A ++ S, ∀ z ∈ A ++ S, E x y → E y z → ¬ E z x) := by
  have uf := two_independent_parts_are_free E symm (· ∈ A) (· ∈ S)
    (fun x y hx hy => ia x hx y hy) (fun x y hx hy => is x hx y hy)
    (fun x y hx hy => cross x hx y hy)
  refine ⟨List.nodup_append.mpr ⟨ha, hs, ?_⟩, ?_, ?_⟩
  · intro x hx y hy e
    exact disj x hx (e ▸ hy)
  · intro x hx y hy
    exact uf.1 x y (List.mem_append.mp hx) (List.mem_append.mp hy)
  · intro x hx y hy z hz
    exact uf.2 x y z (List.mem_append.mp hx) (List.mem_append.mp hy) (List.mem_append.mp hz)

private theorem zero_rows_and_incidences (rows : List Nat) :
    rows.length ≤ (rows.filter (· == 0)).length + rows.sum := by
  induction rows with
  | nil => simp
  | cons d ds ih => by_cases hd : d = 0 <;> simp [hd] <;> omega

/-- A is the retained part of I, X one group of exclusive lone neighbors, and B
the residual independent set. Keep all of X and the vertices of B missing X. -/
theorem exclusive_group_incidence_bound {V : Type} (E : V → V → Prop) [DecidableRel E]
    (symm : ∀ x y, E x y → E y x) (D : Nat)
    (limit : ∀ S : List V, S.Nodup →
      (∀ x ∈ S, ∀ y ∈ S, E x y → ∃ z, E x z ∧ E y z) →
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, E x y → E y z → ¬ E z x) → S.length ≤ D)
    (A X B : List V) (distinct : (A ++ (X ++ B)).Nodup)
    (ia : ∀ x ∈ A, ∀ y ∈ A, ¬ E x y) (ix : ∀ x ∈ X, ∀ y ∈ X, ¬ E x y)
    (ib : ∀ x ∈ B, ∀ y ∈ B, ¬ E x y)
    (cross : ∀ x ∈ A, ∀ y ∈ X ++ B, E x y → ∃ z, E x z ∧ E y z) :
    A.length + X.length + B.length ≤ D +
      (B.map (fun b => (X.filter (fun x => decide (E b x))).length)).sum := by
  let d := fun b => (X.filter (fun x => decide (E b x))).length
  let kept := B.filter (fun b => d b == 0)
  have sub : kept.Sublist B := List.filter_sublist
  have noEdge : ∀ b ∈ kept, ∀ x ∈ X, ¬ E b x := by
    intro b hb x hx
    have hz : d b = 0 := by simpa using (List.mem_filter.mp hb).2
    have hn := List.filter_eq_nil_iff.mp (List.length_eq_zero_iff.mp hz)
    simpa using hn x hx
  have fullSub : (X ++ kept).Sublist (X ++ B) := sub.append_left X
  obtain ⟨ha, hxb, disj⟩ := List.nodup_append.mp distinct
  have free := free_append symm A (X ++ kept) ha (hxb.sublist fullSub)
    (fun x hx h => disj x hx x (fullSub.subset h) rfl) ia
    (by intro x hx y hy
        rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hy with hy | hy
        · exact ix x hx y hy
        · exact fun edge => noEdge y hy x hx (symm x y edge)
        · exact noEdge x hx y hy
        · exact ib x (sub.subset hx) y (sub.subset hy))
    (fun x hx y hy => cross x hx y (fullSub.subset hy))
  have size := limit _ free.1 free.2.1 free.2.2
  have rows := zero_rows_and_incidences (B.map d)
  have eqLen : ((B.map d).filter (· == 0)).length = kept.length := by
    simp [kept, List.filter_map, Function.comp_def]
  rw [eqLen, List.length_map] at rows
  simp only [List.length_append] at size
  change A.length + X.length + B.length ≤ D + (B.map d).sum
  omega

/-- Count incidences with one endpoint in each list. -/
def incidences {V : Type} (E : V → V → Prop) [DecidableRel E] (A B : List V) : Nat :=
  (A.map (fun x => (B.filter (fun y => decide (E x y))).length)).sum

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

/-- Summing all group inequalities. The flattened list counts actual edges, so
a disjoint family does not spend a residual vertex's degree more than once. -/
theorem sum_exclusive_groups {V : Type} (E : V → V → Prop) [DecidableRel E]
    (owners B : List V) (X : V → List V) (D t : Nat)
    (localBound : ∀ i ∈ owners, t + (X i).length + B.length ≤
      D + 1 + incidences E B (X i)) :
    owners.length * t + (owners.flatMap X).length + owners.length * B.length ≤
      owners.length * (D + 1) + incidences E B (owners.flatMap X) := by
  induction owners with
  | nil =>
    have zero : incidences E B [] = 0 := by induction B <;> simp_all [incidences]
    simp [zero]
  | cons i is ih =>
    have first := localBound i (by simp)
    have tail := ih (fun j hj => localBound j (by simp [hj]))
    simp only [List.flatMap_cons, List.length_append, incidences_append, List.length_cons, Nat.add_mul]
    omega

/-- All the neighbors in a list of distinct targets form a free set. -/
theorem degree_bound_of_free_limit {V : Type} (E : V → V → Prop) [DecidableRel E]
    (symm : ∀ x y, E x y → E y x)
    (noFour : ∀ x y z w, E x y → E x z → E y z → E x w → E y w → ¬ E z w)
    (D : Nat) (limit : ∀ S : List V, S.Nodup →
      (∀ x ∈ S, ∀ y ∈ S, E x y → ∃ z, E x z ∧ E y z) →
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, E x y → E y z → ¬ E z x) → S.length ≤ D)
    (v : V) (targets : List V) (distinct : targets.Nodup) :
    (targets.filter (fun x => decide (E v x))).length ≤ D := by
  apply limit _ (distinct.sublist List.filter_sublist)
  · intro x hx y hy _
    exact ⟨v, symm v x (of_decide_eq_true (List.mem_filter.mp hx).2),
      symm v y (of_decide_eq_true (List.mem_filter.mp hy).2)⟩
  · intro x hx y hy z hz exy eyz ezx
    exact noFour v x y z (of_decide_eq_true (List.mem_filter.mp hx).2)
      (of_decide_eq_true (List.mem_filter.mp hy).2) exy
      (of_decide_eq_true (List.mem_filter.mp hz).2) (symm z x ezx) eyz

/-- Removing from B all vertices that see I leaves an independent set together
with I. Every vertex removed costs at least one edge. -/
theorem cross_incidence_lower_bound {V : Type} (E : V → V → Prop) [DecidableRel E]
    (symm : ∀ x y, E x y → E y x) (a : Nat)
    (limit : ∀ S : List V, S.Nodup → S.Pairwise (fun x y => ¬ E x y) → S.length ≤ a)
    (I B : List V) (distinct : (I ++ B).Nodup)
    (indI : I.Pairwise (fun x y => ¬ E x y)) (indB : B.Pairwise (fun x y => ¬ E x y)) :
    I.length + B.length ≤ a + incidences E B I := by
  let d := fun b => (I.filter (fun x => decide (E b x))).length
  let kept := B.filter (fun b => d b == 0)
  have sub : kept.Sublist B := List.filter_sublist
  have size := limit (I ++ kept) (distinct.sublist (sub.append_left I))
    (List.pairwise_append.mpr ⟨indI, indB.sublist sub, by
      intro x hx b hb e
      have hz : d b = 0 := by simpa using (List.mem_filter.mp hb).2
      have none := List.filter_eq_nil_iff.mp (List.length_eq_zero_iff.mp hz)
      exact (none x hx) (by simpa using symm x b e)⟩)
  have rows := zero_rows_and_incidences (B.map d)
  have eqLen : ((B.map d).filter (· == 0)).length = kept.length := by
    simp [kept, List.filter_map, Function.comp_def]
  rw [eqLen, List.length_map] at rows
  rw [List.length_append] at size
  change I.length + B.length ≤ a + (B.map d).sum
  omega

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

/-- Combine the external degree budget with the group bounds. C enumerates
the residual vertices outside B. The three target classes are C, I, and all
exclusive neighbors. -/
theorem residual_group_budget {V : Type} (E : V → V → Prop) [DecidableRel E]
    (symm : ∀ x y, E x y → E y x) (I B C : List V) (X : V → List V) (D a : Nat)
    (degree : ∀ b ∈ B,
      ((C ++ (I ++ I.flatMap X)).filter (fun y => decide (E b y))).length ≤ D)
    (privateCount : 2 * C.length ≤ incidences E C B + 2 * B.length)
    (indepCount : I.length + B.length ≤ a + incidences E B I)
    (groupCount : ∀ i ∈ I, I.length + (X i).length + B.length ≤ D + 1 + incidences E B (X i)) :
    (I.flatMap X).length + I.length * B.length + (I.length + B.length - a) +
        2 * (B.length + C.length) + I.length * I.length ≤
      (D + 4) * B.length + I.length * (D + 1) := by
  have cap := incidence_capacity E B _ D degree
  rw [incidences_append, incidences_append] at cap
  rw [incidences_swap E symm C B] at privateCount
  have groups := sum_exclusive_groups E I B X D I.length groupCount
  have adjBudget : I.length + B.length - a ≤ incidences E B I := by omega
  rw [Nat.add_mul, Nat.mul_comm D B.length]
  omega

private theorem natural_count_from_budget (n D a t b c p total excess hits : Nat)
    (ha : a ≤ D) (size : t + b ≤ D) (partition : hits + (t + (b + c)) = n)
    (identity : total + p = 2 * hits + excess)
    (budget : p + t*b + (t+b-a) + 2*(b+c) + t*t ≤ (D+4)*b + t*(D+1)) :
    2*n + (D+1)*t + (D-a) + excess ≤ (D+4)*D + total := by
  have intProd := Int.mul_nonneg (show (0 : Int) ≤ (D : Int) + 3 - t by omega)
    (show (0 : Int) ≤ (D : Int) - t - b by omega)
  grind

private theorem all_multiplicities (ds : List Nat) :
    ds.sum + (ds.filter (· == 1)).length =
      2 * (ds.filter (· != 0)).length + (ds.map (· - 2)).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    by_cases hz : d = 0
    · subst d; simp_all
    · by_cases ho : d = 1
      · subst d; simp_all; omega
      · simp [hz, ho]; omega

theorem independent_pairwise_members {V : Type} (E : V → V → Prop)
    (symm : ∀ x y, E x y → E y x) (irrefl : ∀ x, ¬ E x x)
    (bs : List V) (pair : bs.Pairwise (fun x y => ¬ E x y)) :
    ∀ x ∈ bs, ∀ y ∈ bs, ¬ E x y := by
  induction bs with
  | nil => simp
  | cons v bs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp pair
    intro x hx y hy e
    rcases List.mem_cons.mp hx with rfl | hx <;> rcases List.mem_cons.mp hy with eq | hy
    · exact irrefl x (eq ▸ e)
    · exact head _ hy e
    · exact head _ hx (eq ▸ symm _ _ e)
    · exact ih tail x hx y hy e

set_option maxHeartbeats 1000000 in
/-- The list-level counting theorem uses a single enumeration U of the vertices.
B is maximum independent in the residual outside I and its lone neighbors. -/
theorem lone_edge_count_on_vertices {V : Type} [DecidableEq V]
    (E L : V → V → Prop) [DecidableRel E] [DecidableRel L]
    (symm : ∀ x y, E x y → E y x) (irrefl : ∀ x, ¬ E x x)
    (lone : ∀ x y, L x y ↔ E x y ∧ ¬ ∃ z, E x z ∧ E y z)
    (noFour : ∀ x y z w, E x y → E x z → E y z → E x w → E y w → ¬ E z w)
    (U : List V) (hu : U.Nodup) (complete : ∀ x, x ∈ U)
    (D a : Nat) (haD : a ≤ D)
    (freeLimit : ∀ S : List V, S.Nodup →
      (∀ x ∈ S, ∀ y ∈ S, E x y → ∃ z, E x z ∧ E y z) →
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, E x y → E y z → ¬ E z x) → S.length ≤ D)
    (indLimit : ∀ S : List V, S.Nodup → S.Pairwise (fun x y => ¬ E x y) → S.length ≤ a)
    (I B : List V) (hi : I.Nodup) (indI : ∀ x ∈ I, ∀ y ∈ I, ¬ E x y)
    (maximum : MaximumIndependent E (fun x => x ∉ I ∧ ∀ i ∈ I, ¬ L x i) B) :
    2 * U.length + (D + 1) * I.length + (D - a) +
        (U.map (fun x => (I.filter (fun i => decide (L x i))).length - 2)).sum ≤
      (D + 4) * D + incidences L I U := by
  let ns := fun x => I.filter (fun i => decide (L x i))
  let d := fun x => (ns x).length
  let X := fun i => U.filter (fun x => decide (ns x = [i]))
  let R := U.filter (fun x => decide (x ∉ I ∧ ns x = []))
  let C := R.filter (fun x => decide (x ∉ B))
  let hit := U.filter (fun x => d x != 0)
  have hns (x i) : i ∈ ns x ↔ i ∈ I ∧ L x i := by simp [ns]
  have hX (x i) : x ∈ X i ↔ ns x = [i] := by simp [X,complete]
  have hR (x) : x ∈ R ↔ x ∉ I ∧ ∀ i ∈ I, ¬ L x i := by
    simp [R, complete, ns, List.filter_eq_nil_iff]
  have hC (x) : x ∈ C ↔ x ∈ R ∧ x ∉ B := by simp [C]
  have rB (x) (hx : x ∈ B) := (hR x).mpr (maximum.2.1 x hx)
  have loneSym (x y) (h : L x y) : L y x := by
    obtain ⟨edge, nope⟩ := (lone x y).mp h
    exact (lone y x).mpr ⟨symm x y edge, fun ⟨z, hy, hx⟩ => nope ⟨z,hx,hy⟩⟩
  have avoid (x y) (h : ¬ L y x) (edge : E x y) : ∃ z, E x z ∧ E y z := by
    apply Classical.byContradiction
    intro nh
    exact h (loneSym x y ((lone x y).mpr ⟨edge, nh⟩))
  have nsI (x) (hx : x ∈ I) : ns x = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y hy
    obtain ⟨hyI, edge⟩ := (hns x y).mp hy
    exact indI x hx y hyI ((lone x y).mp edge).1
  have owner (x i) (hx : x ∈ X i) : i ∈ I ∧ L x i :=
    (hns x i).mp (by simp [(hX x i).mp hx])
  have uniqueOwner (x i j) (hx : x ∈ X i) (hj : j ∈ I) (edge : L x j) : j = i := by
    have := (hns x j).mpr ⟨hj,edge⟩
    simpa [(hX x i).mp hx] using this
  have xNotI (x i) (hx : x ∈ X i) : x ∉ I := by
    intro h
    have := (hX x i).mp hx
    simp [nsI x h] at this
  have xNotR (x i) (hx : x ∈ X i) (hr : x ∈ R) : False := by
    obtain ⟨hi',edge⟩ := owner x i hx
    exact ((hR x).mp hr).2 i hi' edge
  have hnR : R.Nodup := hu.sublist List.filter_sublist
  have hnC : C.Nodup := hnR.sublist List.filter_sublist
  have hnX (i) : (X i).Nodup := hu.sublist List.filter_sublist
  have hnGroups : (I.flatMap X).Nodup := List.pairwise_flatMap.mpr
    ⟨fun i _ => hnX i, hi.imp (by
      intro i j ne x hx y hy eq
      subst y
      have h1 := (hX x i).mp hx
      have h2 := (hX x j).mp hy
      exact ne (List.cons.inj (h1.symm.trans h2)).1)⟩
  have distinctIB : (I ++ B).Nodup := List.nodup_append.mpr
    ⟨hi, maximum.1, fun x hx y hy eq => (maximum.2.1 y hy).1 (eq ▸ hx)⟩
  have independentB := independent_pairwise_members E symm irrefl B maximum.2.2.1
  have sizeIB := free_append symm I B hi maximum.1
    (fun x hx hb => (maximum.2.1 x hb).1 hx) indI independentB
    (fun x hx y hy => avoid x y ((maximum.2.1 y hy).2 x hx))
  have size := freeLimit _ sizeIB.1 sizeIB.2.1 sizeIB.2.2
  rw [List.length_append] at size
  have targets : (C ++ (I ++ I.flatMap X)).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hnC,List.nodup_append.mpr ⟨hi,hnGroups,?_⟩,?_⟩
    · intro i hi' y hy eq
      obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hy
      exact xNotI y j hj (eq ▸ hi')
    · intro x hx y hy eq
      subst y
      have hr := ((hC x).mp hx).1
      rcases List.mem_append.mp hy with h | h
      · exact ((hR x).mp hr).1 h
      · obtain ⟨i,_,hx'⟩ := List.mem_flatMap.mp h
        exact xNotR x i hx' hr
  have priv := residual_incidence_lower_bound E _ B C maximum noFour hnC
    (fun x hx => ⟨(hR x).mp ((hC x).mp hx).1, ((hC x).mp hx).2⟩)
  have ib := cross_incidence_lower_bound E symm a indLimit I B distinctIB
    (hi.imp_of_mem (fun hx hy _ => indI _ hx _ hy)) maximum.2.2.1
  have bud := residual_group_budget E symm I B C X D a
    (fun b _ => degree_bound_of_free_limit E symm noFour D freeLimit b _ targets) priv ib (by
      intro i hi'
      have disj : ((I.erase i) ++ (X i ++ B)).Nodup := by
        apply List.nodup_append.mpr
        refine ⟨hi.sublist List.erase_sublist, List.nodup_append.mpr ⟨hnX i, maximum.1, ?_⟩, ?_⟩
        · intro x hx y hy eq
          exact xNotR x i hx (eq.symm ▸ rB y hy)
        · intro x hx y hy eq
          subst y
          have mem := (hi.mem_erase_iff.mp hx).2
          rcases List.mem_append.mp hy with h | h
          · exact xNotI x i h mem
          · exact (maximum.2.1 x h).1 mem
      have step := exclusive_group_incidence_bound E symm D freeLimit (I.erase i) (X i) B disj
        (fun x hx y hy => indI x (hi.mem_erase_iff.mp hx).2 y (hi.mem_erase_iff.mp hy).2)
        (fun x hx y hy e => ((lone x i).mp (owner x i hx).2).2
          ⟨y, e, symm y i ((lone y i).mp (owner y i hy).2).1⟩) independentB
        (by intro x hx y hy; obtain ⟨hne,hmem⟩ := hi.mem_erase_iff.mp hx
            apply avoid x y
            rcases List.mem_append.mp hy with h | h
            · exact fun e => hne (uniqueOwner y i x h hmem e)
            · exact (maximum.2.1 y h).2 x hmem)
      rw [List.length_erase_of_mem hi'] at step
      change _ + _ + _ ≤ _ + incidences E B (X i) at step
      omega)
  have pcount : (I.flatMap X).length = (U.filter (fun x => d x == 1)).length := by
    apply List.Perm.length_eq
    apply (List.perm_ext_iff_of_nodup hnGroups (hu.sublist List.filter_sublist)).mpr
    intro x
    simp only [List.mem_filter, complete, true_and, beq_iff_eq, List.mem_flatMap]
    constructor
    · rintro ⟨i, _, hx⟩
      simp [d,(hX x i).mp hx]
    · intro h
      obtain ⟨i,hx⟩ := List.length_eq_one_iff.mp h
      exact ⟨i,(owner x i ((hX x i).mpr hx)).1,(hX x i).mpr hx⟩
  have bc : (B ++ C).Perm R := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr
      ⟨maximum.1, hnC, fun b hb c hc eq => ((hC c).mp hc).2 (eq ▸ hb)⟩) hnR).mpr
    intro x; simp only [List.mem_append, hC]
    constructor
    · rintro (h | ⟨h,_⟩)
      · exact rB x h
      · exact h
    · intro hr
      by_cases h : x ∈ B
      · exact Or.inl h
      · exact Or.inr ⟨hr,h⟩
  have ir : (I ++ R).Perm (U.filter (fun x => !(d x != 0))) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr
      ⟨hi, hnR, fun i hi' r hr eq => ((hR r).mp hr).1 (eq ▸ hi')⟩)
      (hu.sublist List.filter_sublist)).mpr
    intro x
    simp only [List.mem_append, List.mem_filter, complete, true_and]
    by_cases h : x ∈ I
    · simp [h, d, nsI x h]
    · simp [h, R, complete, d, List.length_eq_zero_iff]
  have partition := filter_split_length (fun x => d x != 0) U
  rw [← ir.length_eq, List.length_append, ← bc.length_eq, List.length_append] at partition
  have mult := all_multiplicities (U.map d)
  simp only [List.filter_map, List.length_map, List.map_map] at mult
  have identity : incidences L I U + (I.flatMap X).length =
      2 * hit.length + (U.map (fun x => d x - 2)).sum := by
    rw [incidences_swap L loneSym, pcount]
    exact mult
  change 2 * U.length + (D + 1) * I.length + (D - a) +
    (U.map (fun x => d x - 2)).sum ≤ (D + 4) * D + incidences L I U
  change hit.length + (I.length + (B.length + C.length)) = U.length at partition
  exact natural_count_from_budget U.length D a I.length B.length C.length
    (I.flatMap X).length (incidences L I U) (U.map (fun x => d x - 2)).sum hit.length
    haD size partition identity bud


end Erdos151Counting

open SimpleGraph Finset
open scoped Classical

namespace Erdos151Counting

private theorem list_free_bound {n D : ℕ} (G : SimpleGraph (Fin n))
    (hn : n ≤ cliqueTransversalNumber G + D) (S : List (Fin n)) (hd : S.Nodup)
    (noLone : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (noTriangle : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, G.Adj x y → G.Adj y z → ¬ G.Adj z x) :
    S.length ≤ D := by
  classical
  have cover : G.IsCliqueTransversal S.toFinsetᶜ := by
    intro C hC
    by_contra! miss
    have inside {x} (hx : x ∈ C) : x ∈ S := by simpa using miss x hx
    obtain ⟨x, y, hx, hy, ne⟩ := Finset.one_lt_card_iff.mp hC.2
    have xy := hC.1.1 hx hy ne
    obtain ⟨w, xw, yw⟩ := noLone x (inside hx) y (inside hy) xy
    have adjAll : ∀ z ∈ C, G.Adj w z := by
      intro z hz
      by_cases ex : z = x
      · simpa [ex] using xw.symm
      by_cases ey : z = y
      · simpa [ey] using yw.symm
      exact False.elim (noTriangle x (inside hx) y (inside hy) z (inside hz)
        xy (hC.1.1 hy hz (Ne.symm ey)) (hC.1.1 hz hx ex))
    have larger : G.IsClique ((insert w C : Finset (Fin n)) : Set (Fin n)) := by
      rw [Finset.coe_insert, SimpleGraph.isClique_insert]
      exact ⟨hC.1.1, fun z hz _ => adjAll z hz⟩
    have hw := hC.1.2 larger (Finset.subset_insert w C) (Finset.mem_insert_self w C)
    exact G.irrefl (adjAll w hw)
  have tau : cliqueTransversalNumber G ≤ S.toFinsetᶜ.card := csInf_le' ⟨_,cover,rfl⟩
  have card := S.toFinset.card_le_univ
  rw [Finset.card_compl, Fintype.card_fin, List.toFinset_card_of_nodup hd] at tau
  rw [List.toFinset_card_of_nodup hd, Fintype.card_fin] at card
  omega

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

private theorem sum_on_list {V : Type} [DecidableEq V] (T : Finset V) (f : V → ℕ) :
    (T.toList.map f).sum = ∑ x ∈ T, f x := by
  rw [← List.sum_toFinset f T.nodup_toList, T.toList_toFinset]

private theorem neighbors_on_list {V : Type} [DecidableEq V] (T : Finset V)
    (p : V → Prop) [DecidablePred p] :
    (T.toList.filter (fun x => decide (p x))).length = (T.filter p).card := by
  simpa [List.countP_eq_length_filter] using (T.nodup_toList.card_eq_countP (P := p)).symm

/-- The first hypothesis of the threshold-13 reduction, stated independently so
it can be checked against the pinned graph library before the reduction merges. -/
theorem counting_inequality :
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 4 →
    ∀ D : ℕ, n ≤ cliqueTransversalNumber G + D →
    let lone := fun (x y : Fin n) => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z
    ∀ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) →
      2 * n + (D + 1) * I.card + (D - G.indepNum) +
          (∑ x : Fin n, ((I.filter (lone x)).card - 2)) ≤
        (D + 4) * D + ∑ x ∈ I, (univ.filter (lone x)).card := by
  classical
  intro n G h4 D hn
  dsimp only
  intro I ind
  let L := fun (x y : Fin n) => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z
  obtain ⟨B,hB⟩ := maximum_residual_list G (fun x => x ∉ I.toList ∧ ∀ i ∈ I.toList, ¬ L x i)
  have ha : G.indepNum ≤ D := by
    obtain ⟨A,hA⟩ := G.exists_isNIndepSet_indepNum
    have ai := independent_members G hA.isIndepSet
    have bound := list_free_bound G hn A.toList A.nodup_toList
      (fun x hx y hy e => False.elim (ai x hx y hy e))
      (fun x hx y hy _ _ e => False.elim (ai x hx y hy e))
    simpa [hA.card_eq] using bound
  have four : ∀ x y z w, G.Adj x y → G.Adj x z → G.Adj y z →
      G.Adj x w → G.Adj y w → ¬ G.Adj z w := by
    intro x y z w xy xz yz xw yw zw
    have tri : G.IsNClique 3 {x,y,z} := is3Clique_triple_iff.mpr ⟨xy,xz,yz⟩
    apply h4 _ (tri.insert (a := w) ?_)
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact xw.symm
    · exact yw.symm
    · exact zw.symm
  have key := lone_edge_count_on_vertices G.Adj L (fun _ _ => Adj.symm) (fun _ => G.irrefl)
    (fun _ _ => Iff.rfl) four (univ : Finset (Fin n)).toList (Finset.nodup_toList _)
    (by simp) D G.indepNum ha (list_free_bound G hn)
    (fun S hs si => by simpa [List.toFinset_card_of_nodup hs] using
      (list_independent G S si).card_le_indepNum)
    I.toList B I.nodup_toList (independent_members G ind) hB
  simpa only [incidences, neighbors_on_list, sum_on_list, Finset.length_toList,
    Finset.card_univ, Fintype.card_fin, L] using key


end Erdos151Counting

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R1.H1 :=
  Erdos151Counting.counting_inequality
