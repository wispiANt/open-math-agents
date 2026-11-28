import Erdos151TripleExtension

open Finset SimpleGraph
open scoped Classical

namespace Erdos151SharedWitnesses

private theorem sum_mono {α : Type*} {f g : α → ℕ} (S : Finset α)
    (h : ∀ x ∈ S, f x ≤ g x) : (∑ x ∈ S, f x) ≤ ∑ x ∈ S, g x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact Nat.add_le_add (h a (mem_insert_self a S))
      (ih fun x hx => h x (mem_insert_of_mem hx))

def Outside {n} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (v : Fin n) : Prop :=
  ∀ u ∈ T, v ≠ u ∧ ¬ G.Adj u v

private theorem outside_count (G : SimpleGraph (Fin 61)) {x y : Fin 61}
    (xy : G.Adj x y) (T : Finset (Fin 61)) (three : T.card = 3)
    (pages : ∀ u ∈ T, G.Adj x u ∧ G.Adj y u)
    (deg : ∀ u, (univ.filter (G.Adj u)).card ≤ 12) :
    26 ≤ (univ.filter (Outside G T)).card := by
  classical
  let ends : Finset (Fin 61) := {x,y}
  let rest := fun u => (univ.filter (G.Adj u)) \ ends
  have ec : ends.card = 2 := card_pair xy.ne
  have ten (u) (hu : u ∈ T) : (rest u).card ≤ 10 := by
    have sub : ends ⊆ univ.filter (G.Adj u) := by
      intro v hv
      rcases (Finset.mem_insert.mp hv) with h | h
      · exact mem_filter.mpr ⟨mem_univ _, h ▸ (pages u hu).1.symm⟩
      · exact mem_filter.mpr ⟨mem_univ _, (mem_singleton.mp h) ▸ (pages u hu).2.symm⟩
    change ((univ.filter (G.Adj u)) \ ends).card ≤ 10
    rw [card_sdiff_of_subset sub,ec]
    have := deg u
    omega
  have cap := (Finset.card_biUnion_le (s := T) (t := rest)).trans (sum_mono T ten)
  simp only [sum_const, smul_eq_mul, three] at cap
  let B := (ends ∪ T) ∪ T.biUnion rest
  have bc : B.card ≤ 35 := by
    have a := card_union_le ends T
    have b := card_union_le (ends ∪ T) (T.biUnion rest)
    dsimp [B]
    omega
  have sub : Bᶜ ⊆ univ.filter (Outside G T) := by
    intro v hv
    have out := mem_compl.mp hv
    apply mem_filter.mpr
    refine ⟨mem_univ _, fun u hu => ⟨?_, ?_⟩⟩
    · rintro rfl
      exact out (mem_union_left _ (mem_union_right _ hu))
    · intro e
      by_cases he : v ∈ ends
      · exact out (mem_union_left _ (mem_union_left _ he))
      · exact out (mem_union_right _ (mem_biUnion.mpr ⟨u,hu,
          mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, e⟩, he⟩⟩))
  have h := card_le_card sub
  rw [card_compl, Fintype.card_fin] at h
  omega

theorem nine_witnesses (G C : SimpleGraph (Fin 61)) (sub : C ≤ G)
    (tri : ∀ u v, C.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z)
    (h4 : G.CliqueFree 4) (bad : 61 ≤ cliqueTransversalNumber G + 12)
    (deg : ∀ u, (univ.filter (G.Adj u)).card ≤ 12)
    (h1 : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R1.H1)
    {x y : Fin 61} (xy : G.Adj x y) (T : Finset (Fin 61)) (three : T.card = 3)
    (pages : ∀ u ∈ T, G.Adj x u ∧ G.Adj y u)
    (d : ℕ) (heavy : 64 ≤ (∑ u ∈ T, (univ.filter (C.Adj u)).card) + 4*d + (12-G.indepNum)) :
    9 ≤ ((univ.filter (fun v => (univ.filter (C.Adj v)).card < d)).filter (Outside G T)).card := by
  classical
  have cap := Erdos151TripleExtension.book_extension G C sub tri h4 bad deg h1 xy T three pages d heavy
  have total := outside_count G xy T three pages deg
  let A := univ.filter (Outside G T)
  let high := fun v => d ≤ (univ.filter (C.Adj v)).card
  have hi : A.filter high ⊆ univ.filter (fun v => v ∉ T ∧ (∀ u ∈ T, ¬ G.Adj u v) ∧ high v) := by
    intro v hv
    obtain ⟨ha,hh⟩ := mem_filter.mp hv
    have out : Outside G T v := (mem_filter.mp ha).2
    exact mem_filter.mpr ⟨mem_univ _, fun ht => (out v ht).1 rfl, fun u hu => (out u hu).2, hh⟩
  have lo : A.filter (fun v => ¬ high v) =
      (univ.filter (fun v => (univ.filter (C.Adj v)).card < d)).filter (Outside G T) := by
    ext v
    simp [A,high,and_comm]
  have split := card_filter_add_card_filter_not (s := A) high
  rw [lo] at split
  have h := (card_le_card hi).trans cap
  change 26 ≤ A.card at total
  omega

theorem shared_count {n} (G : SimpleGraph (Fin n)) (P L : Finset (Fin n)) (four : P.card = 4)
    (each : ∀ p ∈ P, 9 ≤ (L.filter (Outside G (P.erase p))).card) :
    36 ≤ L.card + 3*(L.filter (Outside G P)).card := by
  classical
  let hits := fun v => P.filter (fun p => Outside G (P.erase p) v)
  have upper (v) : (hits v).card ≤ 1 + 3*(if Outside G P v then 1 else 0) := by
    by_cases all : Outside G P v
    · have h := card_le_card (filter_subset (fun p => Outside G (P.erase p) v) P)
      simpa [hits,all,four] using h
    · simp only [all, if_false, Nat.mul_zero, Nat.add_zero]
      have blocked : ∃ u ∈ P, ¬ (v ≠ u ∧ ¬ G.Adj u v) := by
        by_contra! none
        exact all none
      obtain ⟨u,hu,stop⟩ := blocked
      have only {p} (hp : p ∈ hits v) : p = u := by
        by_contra ne
        exact stop ((mem_filter.mp hp).2 u (mem_erase.mpr ⟨Ne.symm ne,hu⟩))
      exact card_le_one.mpr fun p hp q hq => (only hp).trans (only hq).symm
  have rows := sum_mono P each
  have cols := sum_mono L (fun v _ => upper v)
  have transpose : (∑ p ∈ P, (L.filter (Outside G (P.erase p))).card) =
      ∑ v ∈ L, (hits v).card := by
    simp only [hits, Finset.card_filter]
    exact Finset.sum_comm
  rw [transpose] at rows
  simp only [sum_const, smul_eq_mul, four] at rows
  have scaled (S : Finset (Fin n)) :
      (∑ v ∈ S, 3*(if Outside G P v then 1 else 0)) = 3*(S.filter (Outside G P)).card := by
    rw [Finset.card_filter]
    induction S using Finset.induction_on with
    | empty => simp
    | @insert v S hv ih => rw [sum_insert hv, sum_insert hv, Nat.mul_add, ih]
  rw [sum_add_distrib, scaled] at cols
  simp only [sum_const, smul_eq_mul, Nat.mul_one] at cols
  exact rows.trans cols

/-- All four triples must meet the same degree-cutoff condition. -/
theorem four_pages (G C : SimpleGraph (Fin 61)) (sub : C ≤ G)
    (tri : ∀ u v, C.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z)
    (h4 : G.CliqueFree 4) (bad : 61 ≤ cliqueTransversalNumber G + 12)
    (deg : ∀ u, (univ.filter (G.Adj u)).card ≤ 12)
    (h1 : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R1.H1)
    {x y : Fin 61} (xy : G.Adj x y) (P : Finset (Fin 61)) (four : P.card = 4)
    (pages : ∀ u ∈ P, G.Adj x u ∧ G.Adj y u) (d : ℕ)
    (heavy : ∀ p ∈ P, 64 ≤ (∑ u ∈ P.erase p, (univ.filter (C.Adj u)).card) + 4*d + (12-G.indepNum)) :
    let L := univ.filter (fun v => (univ.filter (C.Adj v)).card < d)
    36 ≤ L.card + 3*(L.filter (Outside G P)).card := by
  apply shared_count G P _ four
  intro p hp
  exact nine_witnesses G C sub tri h4 bad deg h1 xy (P.erase p)
    (by rw [card_erase_of_mem hp,four]) (fun u hu => pages u (mem_erase.mp hu).2) d (heavy p hp)

end Erdos151SharedWitnesses
