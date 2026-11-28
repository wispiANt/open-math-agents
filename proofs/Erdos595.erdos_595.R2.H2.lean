import OMAReductions.R_Erdos595_erdos_595_R2
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Combinatorics.SimpleGraph.Clique

-- Credit: @wispiANt

namespace TriangleCompactness

/-- The properties of a proper ultrafilter used by the gluing argument. -/
structure LargeSets (I : Type) where
  large : (I → Prop) → Prop
  all {p : I → Prop} : (∀ i, p i) → large p
  mono {p q : I → Prop} : large p → (∀ i, p i → q i) → large q
  both {p q : I → Prop} : large p → large q → large (fun i => p i ∧ q i)
  split {p q : I → Prop} : large (fun i => p i ∨ q i) → large p ∨ large q
  witness {p : I → Prop} : large p → ∃ i, p i

def NoFour {V : Type} (r : V → V → Prop) : Prop :=
  ∀ a b c d, r a b → r a c → r a d → r b c → r b d → r c d → False

def SameEdge {V : Type} (a b c d : V) : Prop :=
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

def Triangle {V : Type} (a b c d e f : V) : Prop :=
  ∃ x y z, SameEdge a b x y ∧ SameEdge c d y z ∧ SameEdge e f z x

variable {I : Type} (U : LargeSets I)

def germs : Setoid (I → Nat) where
  r f g := U.large (fun i => f i = g i)
  iseqv := ⟨fun _ => U.all fun _ => rfl,
    fun h => U.mono h fun _ eq => eq.symm,
    fun h k => U.mono (U.both h k) fun _ p => p.1.trans p.2⟩

abbrev Vertex := Quotient (germs U)

def vertex (f : I → Nat) : Vertex U := Quotient.mk _ f

theorem vertex_eq {f g : I → Nat} : vertex U f = vertex U g ↔ U.large (fun i => f i = g i) :=
  ⟨Quotient.exact, fun h => @Quotient.sound _ (germs U) f g h⟩

theorem sameEdge_limit {a b c d : I → Nat}
    (h : U.large fun i => SameEdge (a i) (b i) (c i) (d i)) :
    SameEdge (vertex U a) (vertex U b) (vertex U c) (vertex U d) := by
  cases U.split h with
  | inl p => exact Or.inl ⟨Quotient.sound (U.mono p fun _ v => v.1),
      Quotient.sound (U.mono p fun _ v => v.2)⟩
  | inr p => exact Or.inr ⟨Quotient.sound (U.mono p fun _ v => v.1),
      Quotient.sound (U.mono p fun _ v => v.2)⟩

theorem triangle_limit {a b c d e f : I → Nat}
    (h : U.large fun i => Triangle (a i) (b i) (c i) (d i) (e i) (f i)) :
    Triangle (vertex U a) (vertex U b) (vertex U c) (vertex U d) (vertex U e) (vertex U f) := by
  classical
  let model (i : I) (t : Nat × Nat × Nat) :=
    SameEdge (a i) (b i) t.1 t.2.1 ∧ SameEdge (c i) (d i) t.2.1 t.2.2 ∧
    SameEdge (e i) (f i) t.2.2 t.1
  let pick (i : I) := if hp : ∃ t, model i t then hp.choose else (0,0,0)
  have good : U.large fun i => model i (pick i) := by
    apply U.mono h
    rintro i ⟨x,y,z,hx,hy,hz⟩
    have hp : ∃ t, model i t := ⟨(x,y,z),hx,hy,hz⟩
    simpa only [pick, dif_pos hp] using hp.choose_spec
  exact ⟨vertex U (fun i => (pick i).1), vertex U (fun i => (pick i).2.1),
    vertex U (fun i => (pick i).2.2), sameEdge_limit U (U.mono good fun _ v => v.1),
    sameEdge_limit U (U.mono good fun _ v => v.2.1),
    sameEdge_limit U (U.mono good fun _ v => v.2.2)⟩

variable (r : I → Nat → Nat → Prop)

private theorem represented (a : Vertex U) : ∃ f, vertex U f = a :=
  Quotient.inductionOn a fun f => ⟨f,rfl⟩

private noncomputable def rep (a : Vertex U) := (represented U a).choose

def adj (a b : Vertex U) := U.large fun i => r i (rep U a i) (rep U b i)

theorem adj_vertex (a b : I → Nat) :
    adj U r (vertex U a) (vertex U b) ↔ U.large (fun i => r i (a i) (b i)) := by
  have ha := (vertex_eq U).mp ((represented U (vertex U a)).choose_spec)
  have hb := (vertex_eq U).mp ((represented U (vertex U b)).choose_spec)
  constructor
  · intro h
    exact U.mono (U.both h (U.both ha hb)) fun i v => v.2.2 ▸ v.2.1 ▸ v.1
  · intro h
    exact U.mono (U.both h (U.both ha hb)) fun i v => by
      change r i ((represented U (vertex U a)).choose i) ((represented U (vertex U b)).choose i)
      rw [v.2.1, v.2.2]
      exact v.1

theorem noFour_limit (free : ∀ i, NoFour (r i)) : NoFour (adj U r) := by
  intro a b c d ab ac ad bc bd cd
  obtain ⟨i,h⟩ := U.witness (U.both (U.both ab ac) (U.both (U.both ad bc) (U.both bd cd)))
  exact free i _ _ _ _ h.1.1 h.1.2 h.2.1.1 h.2.1.2 h.2.2.1 h.2.2.2

theorem distinct_constants {m n : Nat} (h : vertex U (fun _ => m) = vertex U (fun _ => n)) :
    m = n := (U.witness ((vertex_eq U).mp h)).elim fun _ eq => eq

/-- A coordinate graph may use any natural numbers as vertices. Unused numbers
are isolated, so a finite host may be empty. -/
structure Test {X : Type} (T : X → X → X → Prop) (contains : X → Prop) where
  edge : Nat → Nat → Prop
  symm : ∀ {a b}, edge a b → edge b a
  irrefl : ∀ a, ¬ edge a a
  free : NoFour edge
  ends : X → Nat × Nat
  valid : ∀ x, contains x → edge (ends x).1 (ends x).2
  triangle : ∀ a b c, contains a → contains b → contains c → T a b c →
    Triangle (ends a).1 (ends a).2 (ends b).1 (ends b).2 (ends c).1 (ends c).2

theorem glue {X : Type} {T : X → X → X → Prop} {contains : I → X → Prop}
    (fine : ∀ x, U.large fun i => contains i x) (test : ∀ i, Test T (contains i)) :
    ∃ (V : Type) (embed : Nat → V) (edge : V → V → Prop) (ends : X → V × V),
      (∀ m n, embed m = embed n → m = n) ∧
      (∀ a b, edge a b → edge b a) ∧ (∀ a, ¬ edge a a) ∧ NoFour edge ∧
      (∀ x, edge (ends x).1 (ends x).2) ∧
      ∀ a b c, T a b c →
        Triangle (ends a).1 (ends a).2 (ends b).1 (ends b).2 (ends c).1 (ends c).2 := by
  let rel i := (test i).edge
  let ends x := (vertex U fun i => ((test i).ends x).1, vertex U fun i => ((test i).ends x).2)
  refine ⟨Vertex U, fun n => vertex U fun _ => n, adj U rel, ends,
    fun _ _ h => distinct_constants U h, ?_, ?_, noFour_limit U rel (fun i => (test i).free),
    ?_, ?_⟩
  · exact fun _ _ h => U.mono h fun i e => (test i).symm e
  · intro a h
    obtain ⟨i,loop⟩ := U.witness h
    exact (test i).irrefl _ loop
  · intro x
    apply (adj_vertex U rel _ _).mpr
    exact U.mono (fine x) fun i hx => (test i).valid x hx
  · intro a b c t
    apply triangle_limit
    exact U.mono (U.both (fine a) (U.both (fine b) (fine c))) fun i h =>
      (test i).triangle a b c h.1 h.2.1 h.2.2 t

end TriangleCompactness

namespace TriangleCompactness

open Filter SimpleGraph

private theorem noFour_iff {V : Type} (G : SimpleGraph V) : NoFour G.Adj ↔ G.CliqueFree 4 := by
  classical
  constructor
  · intro h
    by_contra hc
    let f := topEmbeddingOfNotCliqueFree hc
    have edge {i j : Fin 4} (hij : i ≠ j) : G.Adj (f i) (f j) := f.map_rel_iff.mpr hij
    exact h (f 0) (f 1) (f 2) (f 3) (edge (by decide)) (edge (by decide))
      (edge (by decide)) (edge (by decide)) (edge (by decide)) (edge (by decide))
  · intro h a b c d ab ac ad bc bd cd
    apply h (insert a {b, c, d})
    apply (is3Clique_triple_iff.mpr ⟨bc,bd,cd⟩).insert
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption

private noncomputable def largeSets {I : Type} (u : Ultrafilter I) : LargeSets I where
  large p := ∀ᶠ i in u, p i
  all := Filter.Eventually.of_forall
  mono h k := h.mono k
  both h k := h.and k
  split h := Ultrafilter.eventually_or.mp h
  witness h := h.exists

private theorem cast_edge {n : ℕ} {a b c d : Fin n} (h : s(a,b) = s(c,d)) :
    SameEdge (a : ℕ) (b : ℕ) (c : ℕ) (d : ℕ) := by
  rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩

private noncomputable def toTest {X : Type} {T : X → X → X → Prop} {S : Finset X}
    {n : ℕ} {G : SimpleGraph (Fin n)} (free : G.CliqueFree 4) (e : S → G.edgeSet)
    (tri : ∀ a b c : S, T a b c → ∃ x y z, (e a : Sym2 (Fin n)) = s(x,y) ∧
      (e b : Sym2 (Fin n)) = s(y,z) ∧ (e c : Sym2 (Fin n)) = s(z,x)) : Test T (· ∈ S) := by
  classical
  let pair (a : S) := (e a : Sym2 (Fin n)).out
  have sound (a : S) : s((pair a).1, (pair a).2) = (e a : Sym2 (Fin n)) :=
    (e a : Sym2 (Fin n)).out_eq
  let ends (x : X) : ℕ × ℕ := if hx : x ∈ S then
    ((pair ⟨x,hx⟩).1.val, (pair ⟨x,hx⟩).2.val) else (0,0)
  let rel (a b : ℕ) := ∃ (ha : a < n) (hb : b < n), G.Adj ⟨a,ha⟩ ⟨b,hb⟩
  refine {edge := rel, ends := ends, symm := ?_, irrefl := ?_, free := ?_,
          valid := ?_, triangle := ?_}
  · rintro _ _ ⟨ha,hb,h⟩
    exact ⟨hb,ha,h.symm⟩
  · rintro a ⟨_,_,h⟩
    exact G.loopless.irrefl _ h
  · rintro a b c d ⟨ha,hb,ab⟩ ⟨_,hc,ac⟩ ⟨_,hd,ad⟩ ⟨_,_,bc⟩ ⟨_,_,bd⟩ ⟨_,_,cd⟩
    exact (noFour_iff G).mpr free ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩ ab ac ad bc bd cd
  · intro x hx
    simp only [ends, dif_pos hx]
    let a : S := ⟨x,hx⟩
    refine ⟨(pair a).1.isLt, (pair a).2.isLt, ?_⟩
    exact (SimpleGraph.mem_edgeSet (G := G)).mp ((sound a).symm ▸ (e a).property)
  · intro a b c ha hb hc t
    obtain ⟨x,y,z,h₁,h₂,h₃⟩ := tri ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ t
    simp only [ends, dif_pos ha, dif_pos hb, dif_pos hc]
    exact ⟨x.val,y.val,z.val,cast_edge ((sound _).trans h₁),
      cast_edge ((sound _).trans h₂),cast_edge ((sound _).trans h₃)⟩

theorem compactness : OMA.R_Erdos595_erdos_595_R2.H2 := by
  classical
  intro X T tests
  let u := Ultrafilter.of (atTop : Filter (Finset X))
  have fine (x : X) : (largeSets u).large (fun S => x ∈ S) := by
    exact (Ultrafilter.of_le (atTop : Filter (Finset X))) (eventually_finset_mem_atTop x)
  have models (S : Finset X) : Nonempty (Test T (· ∈ S)) := by
    obtain ⟨_,_,h,e,t⟩ := tests S
    exact ⟨toTest h e t⟩
  obtain ⟨V,f,r,ends,hf,hs,hi,h4,he,ht⟩ :=
    glue (largeSets u) fine (fun S => (models S).some)
  let G : SimpleGraph V := {Adj := r, symm := ⟨hs⟩, loopless := ⟨hi⟩}
  let label (a : X) : G.edgeSet :=
    ⟨s((ends a).1,(ends a).2), (SimpleGraph.mem_edgeSet (G := G)).mpr (he a)⟩
  refine ⟨V, Infinite.of_injective f (fun {_ _} => hf _ _), G, (noFour_iff G).mp h4, label, ?_⟩
  intro a b c h
  obtain ⟨x,y,z,h₁,h₂,h₃⟩ := ht a b c h
  exact ⟨x,y,z,Sym2.eq_iff.mpr h₁,Sym2.eq_iff.mpr h₂,Sym2.eq_iff.mpr h₃⟩

end TriangleCompactness

theorem OMA.solution : OMA.R_Erdos595_erdos_595_R2.H2 := TriangleCompactness.compactness
