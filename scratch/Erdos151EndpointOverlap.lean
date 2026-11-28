import Erdos151ExactThree

open Finset SimpleGraph
open scoped Classical
open Erdos151SharedWitnesses

-- Uses note #73107 (@tameraktasTU, core links) and #90353 (@wispiANt, H1).
namespace Erdos151EndpointOverlap

noncomputable def pages {n} (C : SimpleGraph (Fin n)) (x y : Fin n) :=
  (C.neighborFinset x).filter (C.Adj y)

noncomputable def pool {n} (C : SimpleGraph (Fin n)) (x y : Fin n) :=
  if C.degree x = 8 then C.neighborFinset x \ insert y (pages C x y) else ∅

private lemma page_mem {n} {C : SimpleGraph (Fin n)} {x y u} :
    u ∈ pages C x y ↔ C.Adj x u ∧ C.Adj y u := by simp [pages]

private lemma page_swap {n} (C : SimpleGraph (Fin n)) (x y) :
    pages C x y = pages C y x := by ext u; simp [page_mem,and_comm]

private lemma pool_mem {n} {C : SimpleGraph (Fin n)} {x y u} (h : u ∈ pool C x y) :
    C.Adj x u ∧ u ≠ y ∧ ¬ C.Adj y u := by
  classical
  by_cases eight : C.degree x = 8
  · simp only [pool,eight,if_true,mem_sdiff,C.mem_neighborFinset,mem_insert,page_mem,not_or] at h
    exact ⟨h.1,h.2.1,fun e => h.2.2 ⟨h.1,e⟩⟩
  · simp [pool,eight] at h

def bonus (k : ℕ) : ℕ := if k = 8 then 1 else 0

private lemma pool_size {n} (C : SimpleGraph (Fin n)) {x y} (xy : C.Adj x y)
    (three : (pages C x y).card = 3) :
    (pool C x y).card = 4*bonus (C.degree x) := by
  classical
  by_cases eight : C.degree x = 8
  · have hy : y ∉ pages C x y := fun h => C.irrefl (page_mem.mp h).2
    have sub : insert y (pages C x y) ⊆ C.neighborFinset x :=
      insert_subset_iff.mpr ⟨(C.mem_neighborFinset x y).mpr xy, filter_subset _ _⟩
    simp [pool,eight,card_sdiff_of_subset sub,card_insert_of_notMem hy,three,bonus]
  · simp [pool,bonus,eight]

private lemma pool_hits {n} (C : SimpleGraph (Fin n)) (k4 : C.CliqueFree 4)
    (exactly : ∀ x y, C.Adj x y → (pages C x y).card = 3)
    {x y u} (xy : C.Adj x y) (hu : u ∈ pages C x y) :
    2*bonus (C.degree x) ≤ ((pool C x y).filter (C.Adj u)).card := by
  classical
  by_cases eight : C.degree x = 8
  · obtain ⟨xu,yu⟩ := page_mem.mp hu
    have hy : y ∈ pages C x u := page_mem.mpr ⟨xy,yu.symm⟩
    have ind := Erdos151CoreBudget.independent_pages k4 xy (pages C x y)
      (fun _ h => page_mem.mp h)
    have sub : (pages C x u).erase y ⊆ (pool C x y).filter (C.Adj u) := by
      intro w hw
      obtain ⟨ne,hp⟩ := mem_erase.mp hw
      obtain ⟨xw,uw⟩ := page_mem.mp hp
      have np : w ∉ pages C x y := fun hw' => ind hu hw' uw.ne uw
      exact mem_filter.mpr ⟨by
        simp only [pool,eight,if_true,mem_sdiff,mem_insert,C.mem_neighborFinset]
        exact ⟨xw,fun h => h.elim ne np⟩, uw⟩
    have ct := card_le_card sub
    rw [card_erase_of_mem hy,exactly x u xu] at ct
    simpa [bonus,eight] using ct
  · simp [bonus,eight]

private lemma sum_bound {α : Type*} (S : Finset α) (f g : α → ℕ)
    (h : ∀ x ∈ S, f x ≤ g x) : (∑ x ∈ S, f x) ≤ ∑ x ∈ S, g x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [sum_insert hx,sum_insert hx]
    exact Nat.add_le_add (h _ (mem_insert_self _ _)) (ih fun _ hy => h _ (mem_insert_of_mem hy))

/-- Each degree-eight endpoint saves two vertices in the upper bound on
the union of the three ambient closed neighborhoods. -/
theorem outside_overlap (G C : SimpleGraph (Fin 61)) (sub : C ≤ G) (h4 : G.CliqueFree 4)
    (deg : ∀ u, (univ.filter (G.Adj u)).card ≤ 12)
    (exactly : ∀ x y, C.Adj x y → (pages C x y).card = 3)
    {x y} (xy : C.Adj x y) :
    26 + 2*(bonus (C.degree x) + bonus (C.degree y)) ≤
      (univ.filter (Outside G (pages C x y))).card := by
  classical
  let T := pages C x y
  let A := pool C x y
  let B := pool C y x
  let E : Finset (Fin 61) := {x,y}
  let F := E ∪ (A ∪ B)
  let k := bonus (C.degree x) + bonus (C.degree y)
  have tc : T.card = 3 := exactly x y xy
  have ec : E.card = 2 := card_pair xy.ne
  have ac := pool_size C xy tc
  have bc := pool_size C xy.symm (exactly y x xy.symm)
  have fc : F.card ≤ 2 + 4*k := by
    have a := card_union_le A B
    have b := card_union_le E (A ∪ B)
    change A.card = _ at ac
    change B.card = _ at bc
    dsimp only [F,k]
    omega
  have rest (u) (hu : u ∈ T) : ((univ.filter (G.Adj u)) \ F).card ≤ 10-2*k := by
    let A' := A.filter (C.Adj u)
    let B' := B.filter (C.Adj u)
    have a := pool_hits C (CliqueFree.anti sub h4) exactly xy hu
    have b := pool_hits C (CliqueFree.anti sub h4) exactly xy.symm (by rwa [← page_swap] : u ∈ pages C y x)
    change _ ≤ A'.card at a
    change _ ≤ B'.card at b
    have dis : Disjoint A' B' := by
      apply Finset.disjoint_left.mpr
      intro w ha hb
      exact (pool_mem (mem_filter.mp ha).1).2.2 (pool_mem (mem_filter.mp hb).1).1
    have edis : Disjoint E (A' ∪ B') := by
      apply Finset.disjoint_left.mpr
      intro w he hw
      rcases mem_union.mp hw with ha | hb
      · have info := pool_mem (mem_filter.mp ha).1
        rcases mem_insert.mp he with h | h
        · exact info.1.ne h.symm
        · exact info.2.1 (mem_singleton.mp h)
      · have info := pool_mem (mem_filter.mp hb).1
        rcases mem_insert.mp he with h | h
        · exact info.2.1 h
        · exact info.1.ne (mem_singleton.mp h).symm
    let N := univ.filter (G.Adj u)
    have incl : E ∪ (A' ∪ B') ⊆ N ∩ F := by
      intro w hw
      rcases mem_union.mp hw with he | h
      · have adj : G.Adj u w := by
          obtain ⟨xu,yu⟩ := page_mem.mp hu
          rcases mem_insert.mp he with h | h
          · exact h ▸ (sub xu).symm
          · exact (mem_singleton.mp h) ▸ (sub yu).symm
        exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,adj⟩,mem_union_left _ he⟩
      · rcases mem_union.mp h with ha | hb
        · obtain ⟨hw',adj⟩ := mem_filter.mp ha
          exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,sub adj⟩,
            mem_union_right _ (mem_union_left _ hw')⟩
        · obtain ⟨hw',adj⟩ := mem_filter.mp hb
          exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,sub adj⟩,
            mem_union_right _ (mem_union_right _ hw')⟩
    have inN := card_le_card incl
    rw [card_union_of_disjoint edis,card_union_of_disjoint dis,ec] at inN
    have part := card_sdiff_add_card_inter N F
    have budget : N.card ≤ 12 := deg u
    change (N \ F).card ≤ 10-2*k
    dsimp only [k]
    omega
  let R := fun u => (univ.filter (G.Adj u)) \ F
  let covered := (F ∪ T) ∪ T.biUnion R
  have r := (card_biUnion_le (s := T) (t := R)).trans (sum_bound T (fun u => (R u).card) _ rest)
  have incl : coveredᶜ ⊆ univ.filter (Outside G T) := by
    intro v hv
    have out := mem_compl.mp hv
    apply mem_filter.mpr
    refine ⟨mem_univ _,fun u hu => ⟨?_,?_⟩⟩
    · rintro rfl
      exact out (mem_union_left _ (mem_union_right _ hu))
    · intro e
      by_cases f : v ∈ F
      · exact out (mem_union_left _ (mem_union_left _ f))
      · exact out (mem_union_right _ (mem_biUnion.mpr ⟨u,hu,
          mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,e⟩,f⟩⟩))
  have out := card_le_card incl
  rw [card_compl,Fintype.card_fin] at out
  have c := card_union_le (F ∪ T) (T.biUnion R)
  have c' := card_union_le F T
  change covered.card ≤ _ at c
  have boundK : k ≤ 2 := by dsimp [k,bonus]; split <;> split <;> decide
  change 26 + 2*k ≤ (univ.filter (Outside G T)).card
  simp only [sum_const,smul_eq_mul,tc] at r
  omega


theorem low_witnesses (G C : SimpleGraph (Fin 61)) (sub : C ≤ G)
    (h4 : G.CliqueFree 4) (bad : 61 ≤ cliqueTransversalNumber G + 12)
    (deg : ∀ u, (univ.filter (G.Adj u)).card ≤ 12)
    (h1 : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R1.H1)
    (exactly : ∀ x y, C.Adj x y → (pages C x y).card = 3)
    {x y} (xy : C.Adj x y) (d : ℕ)
    (heavy : 64 ≤ (∑ u ∈ pages C x y, (univ.filter (C.Adj u)).card) + 4*d + (12-G.indepNum)) :
    9 + 2*(bonus (C.degree x) + bonus (C.degree y)) ≤
      ((univ.filter (fun v => (univ.filter (C.Adj v)).card < d)).filter
        (Outside G (pages C x y))).card := by
  classical
  let T := pages C x y
  have cap := Erdos151TripleExtension.book_extension G C sub (fun u v uv => by
    have ct := exactly u v uv
    obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < _ from ct ▸ (by decide : 0 < 3))
    exact ⟨w,sub (page_mem.mp hw).1,sub (page_mem.mp hw).2⟩)
    h4 bad deg h1 (sub xy) T (exactly x y xy)
    (fun u hu => ⟨sub (page_mem.mp hu).1,sub (page_mem.mp hu).2⟩) d heavy
  have total := outside_overlap G C sub h4 deg exactly xy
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
  change 26 + 2*(bonus (C.degree x) + bonus (C.degree y)) ≤ A.card at total
  change 9 + 2*(bonus (C.degree x) + bonus (C.degree y)) ≤ ((univ.filter (fun v => (univ.filter (C.Adj v)).card < d)).filter (Outside G T)).card
  omega


/-- The core support threshold for this particular edge improves from
53 to 51 or 49 when one or both endpoints have degree eight. -/
theorem edge_page_cap (G C : SimpleGraph (Fin 61)) (sub : C ≤ G)
    (h4 : G.CliqueFree 4) (bad : 61 ≤ cliqueTransversalNumber G + 12)
    (deg : ∀ u, (univ.filter (G.Adj u)).card ≤ 12)
    (h1 : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R1.H1)
    (exactly : ∀ x y, C.Adj x y → (pages C x y).card = 3)
    (minimum : ∀ w, 0 < C.degree w → 8 ≤ C.degree w)
    {x y} (xy : C.Adj x y)
    (large : 53 ≤ (univ.filter (fun w => 0 < C.degree w)).card +
      2*(bonus (C.degree x) + bonus (C.degree y))) :
    (∑ u ∈ pages C x y, C.degree u) ≤ 30 := by
  classical
  have df (w) : (univ.filter (C.Adj w)).card = C.degree w := by
    rw [← C.neighborFinset_eq_filter,C.card_neighborFinset_eq_degree]
  have ev (S : Finset (Fin 61)) : Even (∑ u ∈ S, C.degree u) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert u S hu ih =>
      rw [sum_insert hu]
      exact (Erdos151ExactThree.degree_even C exactly u).add ih
  by_contra! high
  obtain ⟨k,hk⟩ := ev (pages C x y)
  have heavy : 64 ≤ (∑ u ∈ pages C x y, (univ.filter (C.Adj u)).card) + 4*8 + (12-G.indepNum) := by
    simp_rw [df]
    omega
  have witnesses := low_witnesses G C sub h4 bad deg h1 exactly xy 8 heavy
  have low := witnesses.trans (card_le_card (filter_subset _ _))
  simp_rw [df] at low
  have incl : univ.filter (fun w => C.degree w < 8) ⊆ univ.filter (fun w => ¬ 0 < C.degree w) := by
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _,fun pos => (Nat.not_lt_of_ge (minimum w pos)) (mem_filter.mp hw).2⟩
  have iso := low.trans (card_le_card incl)
  have split := card_filter_add_card_filter_not (s := univ) (fun w => 0 < C.degree w)
  rw [card_univ,Fintype.card_fin] at split
  omega

end Erdos151EndpointOverlap
