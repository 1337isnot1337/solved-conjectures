import Conjectures.SimplifiedDeBruijn.Cert
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.Dist

/-!
# Word-representability of simplified de Bruijn graphs

A graph is word-representable if some word over its vertices has the property that
two different letters alternate in the word exactly when the vertices are adjacent.
The graph $`S(n,k)`$ (`deBruijn n k`) has as vertices the words of length $`n`$
over $`k`$ letters; two different words are adjacent when one is obtained from the
other by deleting the first letter and adding a letter at the end. The graph
$`S_m(n,k)`$ (`restricted m n k`) is induced on the words in which consecutive
letters differ by at least $`m`$.

* `deBruijn_wordRepresentable`: $`S(n,k)`$ is word-representable for $`n\ge4`$.
* `restricted_wordRepresentable`: so is $`S_m(n,k)`$ for $`n\ge4`$ and every $`m`$.
* `restricted_three_wordRepresentable_iff`: for $`m\ge1`$, $`S_m(3,k)`$ is
  word-representable if and only if $`k\le4m`$.

All three use `wordRepresentable_iff_semiTransitive`, the theorem of
Halldórsson, Kitaev and Pyatkin, which is proved here. The negative half of
`restricted_three_wordRepresentable_iff` uses a unit-propagation refutation that the kernel checks; see
`Conjectures.SimplifiedDeBruijn.Checker`, `Data` and `Cert`.
-/

namespace SimplifiedDeBruijn

open Relation

/-! ## Word-representable graphs and semi-transitive orientations -/

section Representation

variable {V : Type*} [DecidableEq V]

/-- The word `w` uses every vertex, and two different vertices are adjacent exactly
when deleting all other letters leaves a word without two equal consecutive letters. -/
def Represents (G : SimpleGraph V) (w : List V) : Prop :=
  (∀ v, v ∈ w) ∧
    ∀ x y, x ≠ y → (G.Adj x y ↔ (w.filter fun z => z = x ∨ z = y).IsChain (· ≠ ·))

/-- A graph is word-representable if some word represents it. -/
def WordRepresentable (G : SimpleGraph V) : Prop := ∃ w, Represents G w

/-- `D` is a semi-transitive orientation of `G`: it directs every edge, it has no
directed cycle, and whenever an arc joins the first and the last vertex of a
directed path, all arcs from earlier to later vertices of the path are present. -/
structure SemiTransitive (G : SimpleGraph V) (D : V → V → Prop) : Prop where
  orient : ∀ x y, G.Adj x y ↔ D x y ∨ D y x
  acyclic : ∀ x, ¬ TransGen D x x
  shortcutFree : ∀ p : List V, p.IsChain D → ∀ a b, p.head? = some a → p.getLast? = some b →
    D a b → p.Pairwise D

/-- In every prefix `x` has occurred as often as `y`, or once more. -/
def Lead (x y : V) (w : List V) : Prop :=
  ∀ p, p <+: w → p.count y ≤ p.count x ∧ p.count x ≤ p.count y + 1

theorem lead_cons {x y : V} (hxy : x ≠ y) (l : List V) :
    Lead x y (x :: l) ↔ Lead y x l := by
  constructor
  · intro h p hp
    have := h (x :: p) (List.cons_prefix_cons.2 ⟨rfl, hp⟩)
    rw [List.count_cons_self, List.count_cons_of_ne hxy] at this
    omega
  · intro h p hp
    rcases List.prefix_cons_iff.1 hp with rfl | ⟨q, rfl, hq⟩
    · simp
    · have := h q hq
      rw [List.count_cons_self, List.count_cons_of_ne hxy]
      omega

theorem lead_iff_isChain {x y : V} (hxy : x ≠ y) (l : List V) (hl : ∀ z ∈ l, z = x ∨ z = y) :
    Lead x y l ↔ l.IsChain (· ≠ ·) ∧ ∀ a, l.head? = some a → a = x := by
  induction l generalizing x y with
  | nil =>
    refine ⟨fun _ => ⟨.nil, by simp⟩, fun _ p hp => ?_⟩
    rw [List.prefix_nil.1 hp]
    simp
  | cons a l ih =>
    have hl' : ∀ z ∈ l, z = y ∨ z = x := fun z hz => (hl z (List.mem_cons_of_mem _ hz)).symm
    by_cases ha : a = x
    · subst ha
      rw [lead_cons hxy, ih hxy.symm hl', List.isChain_cons]
      simp only [List.head?_cons, Option.some.injEq, forall_eq', Option.mem_def, and_true]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun b hb => h2 b hb ▸ hxy, h1⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h2, fun b hb => ?_⟩
        exact (hl' b (List.mem_of_head? hb)).resolve_right (h1 b hb).symm
    · have hay : a = y := (hl a List.mem_cons_self).resolve_left ha
      refine ⟨fun h => ?_, fun h => absurd (h.2 a rfl) ha⟩
      have := h [a] (by simp)
      subst hay
      rw [List.count_cons_self, List.count_cons_of_ne hxy.symm] at this
      simp at this

theorem lead_filter_iff (x y : V) (w : List V) :
    Lead x y (w.filter fun z => z = x ∨ z = y) ↔ Lead x y w := by
  have hc : ∀ p : List V,
      (p.filter fun z => z = x ∨ z = y).count x = p.count x ∧
      (p.filter fun z => z = x ∨ z = y).count y = p.count y := fun p =>
    ⟨List.count_filter (by simp), List.count_filter (by simp)⟩
  constructor
  · intro h p hp
    have := h _ (hp.filter _)
    rwa [(hc p).1, (hc p).2] at this
  · intro h q hq
    obtain ⟨t, ht⟩ := hq
    obtain ⟨p, r, rfl, hp, -⟩ := List.filter_eq_append_iff.1 ht.symm
    have := h p (List.prefix_append _ _)
    rw [← hp, (hc p).1, (hc p).2]
    exact this

/-- Alternation of two letters says that one of them leads the other. -/
theorem isChain_filter_iff {x y : V} (hxy : x ≠ y) (w : List V) :
    (w.filter fun z => z = x ∨ z = y).IsChain (· ≠ ·) ↔ Lead x y w ∨ Lead y x w := by
  have hl : ∀ z ∈ w.filter (fun z => z = x ∨ z = y), z = x ∨ z = y := fun z hz => by
    simpa using (List.mem_filter.1 hz).2
  have e : Lead y x w ↔ Lead y x (w.filter fun z => z = x ∨ z = y) := by
    rw [← lead_filter_iff y x]
    simp only [or_comm]
  rw [e, ← lead_filter_iff x y, lead_iff_isChain hxy _ hl,
    lead_iff_isChain hxy.symm _ fun z hz => (hl z hz).symm]
  constructor
  · intro h
    cases hh : (w.filter fun z => z = x ∨ z = y).head? with
    | none => exact Or.inl ⟨h, by simp⟩
    | some a =>
      rcases hl a (List.mem_of_head? hh) with rfl | rfl
      · exact Or.inl ⟨h, fun b hb => (Option.some.inj hb).symm⟩
      · exact Or.inr ⟨h, fun b hb => (Option.some.inj hb).symm⟩
  · rintro (h | h) <;> exact h.1

theorem idxOf_lt_of_lead {x y : V} (hxy : x ≠ y) {w : List V} (hy : y ∈ w) (h : Lead x y w) :
    w.idxOf x < w.idxOf y := by
  have hyi : w.idxOf y < w.length := List.idxOf_lt_length_of_mem hy
  have h1 := h _ (List.take_prefix (w.idxOf y + 1) w)
  have h2 : 0 < (w.take (w.idxOf y + 1)).count y := by
    rw [List.count_pos_iff, List.take_succ_eq_append_getElem hyi, List.getElem_idxOf]
    simp
  have h3 : x ∈ w.take (w.idxOf y + 1) := List.count_pos_iff.1 (by omega)
  rw [List.take_succ_eq_append_getElem hyi, List.getElem_idxOf, List.mem_append,
    List.mem_singleton] at h3
  have h4 := h3.resolve_right hxy
  have h5 := List.idxOf_lt_length_of_mem h4
  have h6 : w.idxOf x = (w.take (w.idxOf y)).idxOf x := by
    conv_lhs => rw [← List.take_append_drop (w.idxOf y) w]
    exact List.idxOf_append_of_mem h4
  rw [h6]
  exact lt_of_lt_of_le h5 (List.length_take_le _ _)

/-- Orient every edge from the letter that appears first. This is semi-transitive
for every representing word. -/
theorem semiTransitive_of_represents {G : SimpleGraph V} {w : List V} (hw : Represents G w) :
    SemiTransitive G fun a b => G.Adj a b ∧ w.idxOf a < w.idxOf b := by
  have hlead : ∀ a b, G.Adj a b → w.idxOf a < w.idxOf b → Lead a b w := by
    intro a b hab hlt
    rcases (isChain_filter_iff hab.ne w).1 ((hw.2 a b hab.ne).1 hab) with h | h
    · exact h
    · exact absurd (idxOf_lt_of_lead hab.ne.symm (hw.1 a) h) (by omega)
  have htrans : IsTrans V fun a b => w.idxOf a < w.idxOf b := ⟨fun _ _ _ => Nat.lt_trans⟩
  refine ⟨fun x y => ⟨fun h => ?_, ?_⟩, fun x hx => ?_, fun p hp a b ha hb hab => ?_⟩
  · have : w.idxOf x ≠ w.idxOf y := fun e => h.ne ((List.idxOf_inj (hw.1 x)).1 e)
    rcases Nat.lt_or_lt_of_ne this with h' | h'
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h.symm, h'⟩
  · rintro (h | h)
    · exact h.1
    · exact h.1.symm
  · have : ∀ a b, TransGen (fun a b => G.Adj a b ∧ w.idxOf a < w.idxOf b) a b →
        w.idxOf a < w.idxOf b := by
      intro a b h
      induction h with
      | single h => exact h.2
      | tail _ h ih => exact Nat.lt_trans ih h.2
    exact Nat.lt_irrefl _ (this x x hx)
  · have hidx : p.Pairwise fun u v => w.idxOf u < w.idxOf v :=
      List.isChain_iff_pairwise.1 (hp.imp fun _ _ h => h.2)
    have hcount : ∀ q, q <+: w → p.Pairwise fun u v => q.count v ≤ q.count u := by
      intro q hq
      have : IsTrans V fun u v => q.count v ≤ q.count u := ⟨fun _ _ _ h h' => Nat.le_trans h' h⟩
      exact List.isChain_iff_pairwise.1 (hp.imp fun u v h => (hlead u v h.1 h.2 q hq).1)
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have h0 : 0 < p.length := by omega
    have hfirst : p[0] = a := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0] at ha
      exact Option.some.inj ha
    have hlast : p[p.length - 1] = b := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hb
      exact Option.some.inj hb
    have hlt := List.pairwise_iff_getElem.1 hidx i j hi hj hij
    have huv : p[i] ≠ p[j] := fun e => by rw [e] at hlt; exact Nat.lt_irrefl _ hlt
    have hL : Lead p[i] p[j] w := by
      intro q hq
      have hc := List.pairwise_iff_getElem.1 (hcount q hq)
      have h1 := hc i j hi hj hij
      have h2 : q.count p[i] ≤ q.count a := by
        rcases Nat.eq_zero_or_pos i with h | h
        · subst h
          rw [hfirst]
        · exact hfirst ▸ hc 0 i h0 hi h
      have h3 : q.count b ≤ q.count p[j] := by
        rcases Nat.lt_or_ge j (p.length - 1) with h | h
        · exact hlast ▸ hc j (p.length - 1) hj (by omega) h
        · have e : j = p.length - 1 := by omega
          subst e
          rw [hlast]
      have h4 := (hlead a b hab.1 hab.2 q hq).2
      omega
    exact ⟨(hw.2 _ _ huv).2 ((isChain_filter_iff huv w).2 (Or.inl hL)), hlt⟩

/-! ### From an orientation back to a word -/

/-- A relation without cycles on a finite type has a linear extension. -/
theorem exists_rank {α : Type*} [Finite α] (r : α → α → Prop) (h : ∀ a, ¬ TransGen r a a) :
    ∃ σ : α → ℕ, Function.Injective σ ∧ ∀ a b, r a b → σ a < σ b := by
  classical
  have := Fintype.ofFinite α
  let e := Fintype.equivFin α
  let N := Fintype.card α
  let below (a : α) : Finset α := Finset.univ.filter fun b => TransGen r b a
  have key : ∀ a b : α, (below a).card < (below b).card →
      (below a).card * N + e a < (below b).card * N + e b := by
    intro a b hab
    have h1 := (e a).isLt
    have h2 := Nat.mul_le_mul_right N (Nat.succ_le_of_lt hab)
    rw [Nat.succ_mul] at h2
    omega
  refine ⟨fun a => (below a).card * N + e a, fun a b hab => ?_, fun a b hab => key a b ?_⟩
  · have hmod : ∀ (c : ℕ) (a : α), (c * N + e a) % N = (e a).val := fun c a => by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (show (e a).val < N from (e a).isLt)]
    have hm := congrArg (· % N) hab
    simp only [hmod] at hm
    exact e.injective (Fin.ext hm)
  · refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun c hc => ?_, fun he => ?_⟩)
    · simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact hc.tail hab
    · have : a ∈ below b := by simpa [below] using TransGen.single hab
      rw [← he] at this
      exact h a (by simpa [below] using this)

/-- Adding one arc that closes no cycle keeps a linear extension possible. -/
theorem exists_rank_add {α : Type*} [Finite α] (r : α → α → Prop) (h : ∀ a, ¬ TransGen r a a)
    (s t : α) (hst : ¬ ReflTransGen r t s) :
    ∃ σ : α → ℕ, Function.Injective σ ∧ (∀ a b, r a b → σ a < σ b) ∧ σ s < σ t := by
  have key : ∀ a b, TransGen (fun a b => r a b ∨ (a = s ∧ b = t)) a b →
      TransGen r a b ∨ (ReflTransGen r a s ∧ ReflTransGen r t b) := by
    intro a b hab
    induction hab with
    | single hab =>
      rcases hab with hab | ⟨rfl, rfl⟩
      · exact Or.inl (.single hab)
      · exact Or.inr ⟨.refl, .refl⟩
    | tail _ hbc ih =>
      rcases hbc with hbc | ⟨rfl, rfl⟩
      · rcases ih with ih | ⟨h1, h2⟩
        · exact Or.inl (ih.tail hbc)
        · exact Or.inr ⟨h1, h2.tail hbc⟩
      · rcases ih with ih | ⟨h1, h2⟩
        · exact Or.inr ⟨ih.to_reflTransGen, .refl⟩
        · exact absurd h2 hst
  obtain ⟨σ, hσ, hr⟩ := exists_rank (fun a b => r a b ∨ (a = s ∧ b = t)) fun a ha => by
    rcases key a a ha with ha | ⟨h1, h2⟩
    · exact h a ha
    · exact hst (h2.trans h1)
  exact ⟨σ, hσ, fun a b hab => hr a b (Or.inl hab), hr s t (Or.inr ⟨rfl, rfl⟩)⟩

/-- A word in which every vertex occurs twice, in the order given by `ρ`. -/
noncomputable def twoWord [Fintype V] (ρ : V × Bool → ℕ) : List V :=
  ((Finset.univ : Finset (V × Bool)).toList.mergeSort fun a b => decide (ρ a ≤ ρ b)).map Prod.fst

theorem filter_twoWord [Fintype V] {ρ : V × Bool → ℕ} (hρ : Function.Injective ρ) {x y : V}
    (s : List (V × Bool)) (hs : s.Pairwise fun a b => ρ a < ρ b)
    (hmem : ∀ a, a ∈ s ↔ a.1 = x ∨ a.1 = y) :
    ((twoWord ρ).filter fun z => z = x ∨ z = y) = s.map Prod.fst := by
  unfold twoWord
  rw [List.filter_map]
  congr 1
  set L := (Finset.univ : Finset (V × Bool)).toList.mergeSort fun a b => decide (ρ a ≤ ρ b) with hL
  have hperm : L.Perm (Finset.univ : Finset (V × Bool)).toList := List.mergeSort_perm _ _
  have hnd : L.Nodup := hperm.nodup_iff.2 (Finset.nodup_toList _)
  have hle : L.Pairwise fun a b => decide (ρ a ≤ ρ b) = true :=
    List.pairwise_mergeSort (fun a b c h h' => by
      simp only [decide_eq_true_eq] at h h' ⊢
      omega) (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega) _
  have hlt : L.Pairwise fun a b => ρ a < ρ b := by
    refine (hle.and hnd).imp fun h => ?_
    exact lt_of_le_of_ne (by simpa using h.1) fun e => h.2 (hρ e)
  have hsnd : s.Nodup := hs.imp fun h e => by
    rw [e] at h
    exact Nat.lt_irrefl _ h
  refine List.Perm.eq_of_pairwise (le := fun a b => ρ a < ρ b)
    (fun a b _ _ h h' => absurd h (Nat.lt_asymm h')) (hlt.filter _) hs ?_
  refine (List.perm_ext_iff_of_nodup (hnd.filter _) hsnd).2 fun a => ?_
  rw [List.mem_filter, hmem, hperm.mem_iff]
  simp

omit [DecidableEq V] in
theorem mem_twoWord [Fintype V] (ρ : V × Bool → ℕ) (v : V) : v ∈ twoWord ρ :=
  List.mem_map.2 ⟨(v, false), (List.mergeSort_perm _ _).mem_iff.2 (by simp), rfl⟩

/-- The order `ρ` of the two copies of the vertices respects every arc: restricted
to the ends of an arc `x → y` the word reads `x y x y`. -/
structure Respects (D : V → V → Prop) (ρ : V × Bool → ℕ) : Prop where
  inj : Function.Injective ρ
  twice : ∀ x, ρ (x, false) < ρ (x, true)
  low : ∀ x y, D x y → ρ (x, false) < ρ (y, false)
  mid : ∀ x y, D x y → ρ (y, false) < ρ (x, true)
  high : ∀ x y, D x y → ρ (x, true) < ρ (y, true)

theorem filter_of_respects [Fintype V] {D : V → V → Prop} {ρ : V × Bool → ℕ}
    (h : Respects D ρ) {x y : V} (hxy : D x y) :
    ((twoWord ρ).filter fun z => z = x ∨ z = y) = [x, y, x, y] := by
  have h1 := h.low x y hxy
  have h2 := h.mid x y hxy
  have h3 := h.high x y hxy
  refine filter_twoWord h.inj [(x, false), (y, false), (x, true), (y, true)] ?_ ?_
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
    omega
  · rintro ⟨z, i⟩
    cases i <;> simp

/-- Two copies of linear extensions, one after the other. -/
theorem respects_two [Finite V] (D : V → V → Prop) {σ τ : V → ℕ} (hσ : Function.Injective σ)
    (hτ : Function.Injective τ) (hσD : ∀ a b, D a b → σ a < σ b)
    (hτD : ∀ a b, D a b → τ a < τ b) :
    ∃ ρ : V × Bool → ℕ, Respects D ρ ∧ (∀ a, ρ (a, false) = σ a) ∧
      ∃ N, (∀ a, σ a < N) ∧ ∀ a, ρ (a, true) = N + τ a := by
  obtain ⟨N, hN⟩ := (Set.finite_range σ).bddAbove
  have hN' : ∀ a, σ a < N + 1 := fun a => Nat.lt_succ_of_le (hN ⟨a, rfl⟩)
  let ρ : V × Bool → ℕ := fun a => bif a.2 then N + 1 + τ a.1 else σ a.1
  refine ⟨ρ, ⟨?_, fun x => ?_, fun x y h => hσD x y h, fun x y _ => ?_, fun x y h => ?_⟩,
    fun _ => rfl, N + 1, hN', fun _ => rfl⟩
  · rintro ⟨a, i⟩ ⟨b, j⟩ e
    have ha := hN' a
    have hb := hN' b
    cases i <;> cases j <;> simp only [ρ, Bool.cond_true, Bool.cond_false] at e
    · rw [hσ e]
    · omega
    · omega
    · rw [hτ (Nat.add_left_cancel e)]
  · have := hN' x
    show σ x < N + 1 + τ x
    omega
  · have := hN' y
    show σ y < N + 1 + τ x
    omega
  · have := hτD x y h
    show N + 1 + τ x < N + 1 + τ y
    omega

/-- For every non-adjacent pair there is a two-fold word that respects all arcs
and in which the pair does not alternate. -/
theorem exists_separating [Fintype V] {G : SimpleGraph V} {D : V → V → Prop}
    (hD : SemiTransitive G D) {u v : V} (huv : u ≠ v) (hn : ¬ G.Adj u v) :
    ∃ ρ : V × Bool → ℕ, Respects D ρ ∧
      ¬ ((twoWord ρ).filter fun z => z = u ∨ z = v).IsChain (· ≠ ·) := by
  obtain ⟨σ, hσ, hσD⟩ := exists_rank D hD.acyclic
  have path : ∀ u v : V, u ≠ v → ¬ G.Adj u v → TransGen D u v →
      ∃ ρ : V × Bool → ℕ, Respects D ρ ∧
        ¬ ((twoWord ρ).filter fun z => z = u ∨ z = v).IsChain (· ≠ ·) := by
    intro u v huv hn hpath
    let B : V × Bool → V × Bool → Prop := fun a b =>
      (a.2 = b.2 ∧ D a.1 b.1) ∨ (a.2 = false ∧ b.2 = true ∧ (a.1 = b.1 ∨ D b.1 a.1))
    have hB : ∀ a, ¬ TransGen B a a := by
      intro a ha
      let key : V × Bool → ℕ ×ₗ ℕ := fun a => toLex (a.2.toNat, σ a.1)
      have step : ∀ a b, B a b → key a < key b := by
        rintro a b (⟨h1, h2⟩ | ⟨h1, h2, -⟩)
        · exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨congrArg Bool.toNat h1, hσD _ _ h2⟩)
        · exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (by simp [h1, h2]))
      have : ∀ a b, TransGen B a b → key a < key b := by
        intro a b h
        induction h with
        | single h => exact step _ _ h
        | tail _ h ih => exact lt_trans ih (step _ _ h)
      exact lt_irrefl _ (this a a ha)
    have hback : ¬ ReflTransGen B (v, false) (u, true) := by
      intro h
      have reach : ∀ a, ReflTransGen B (v, false) a →
          (a.2 = false ∧ ReflTransGen D v a.1) ∨
          (a.2 = true ∧ ∃ s t, ReflTransGen D v t ∧ (s = t ∨ D s t) ∧ ReflTransGen D s a.1) := by
        intro a ha
        induction ha with
        | refl => exact Or.inl ⟨rfl, .refl⟩
        | tail _ hbc ih =>
          rcases hbc with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
          · rcases ih with ⟨e, ih⟩ | ⟨e, s, t, hvt, hst, hs⟩
            · exact Or.inl ⟨h1 ▸ e, ih.tail h2⟩
            · exact Or.inr ⟨h1 ▸ e, s, t, hvt, hst, hs.tail h2⟩
          · rcases ih with ⟨_, ih⟩ | ⟨e, _⟩
            · exact Or.inr ⟨h2, _, _, ih, h3.imp_left Eq.symm, .refl⟩
            · rw [h1] at e
              exact absurd e Bool.false_ne_true
      rcases reach _ h with ⟨e, -⟩ | ⟨-, s, t, hvt, hst, hsu⟩
      · exact Bool.false_ne_true e.symm
      rcases hst with rfl | hst
      · exact hD.acyclic u (hpath.trans_left (hvt.trans hsu))
      obtain ⟨l1, c1, e1⟩ := List.exists_isChain_cons_of_relationReflTransGen hsu
      obtain ⟨l2, c2, e2⟩ :=
        List.exists_isChain_cons_of_relationReflTransGen hpath.to_reflTransGen
      obtain ⟨l3, c3, e3⟩ := List.exists_isChain_cons_of_relationReflTransGen hvt
      have hl2 : l2 ≠ [] := by
        rintro rfl
        exact huv e2
      have last1 : (s :: l1).getLast? = some u := by
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), e1]
      have last2 : l2.getLast? = some v := by
        rw [List.getLast?_eq_some_getLast hl2, ← e2, List.getLast_cons hl2]
      have c12 : (s :: l1 ++ l2).IsChain D := by
        refine c1.append c2.tail fun x hx y hy => ?_
        rw [last1] at hx
        cases hx
        exact (List.isChain_cons.1 c2).1 y hy
      have last12 : (s :: l1 ++ l2).getLast? = some v := by
        rw [List.getLast?_append_of_ne_nil _ hl2, last2]
      have c123 : (s :: l1 ++ l2 ++ l3).IsChain D := by
        refine c12.append c3.tail fun x hx y hy => ?_
        rw [last12] at hx
        cases hx
        exact (List.isChain_cons.1 c3).1 y hy
      have last123 : (s :: l1 ++ l2 ++ l3).getLast? = some t := by
        cases l3 with
        | nil => simpa [← e3] using last12
        | cons z l3 =>
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), ← e3,
            List.getLast_cons (List.cons_ne_nil z l3)]
      have hp := hD.shortcutFree _ c123 s t rfl last123 hst
      have := (List.pairwise_append.1 (List.pairwise_append.1 hp).1).2.2 u
        (List.mem_of_getLast? last1) v (List.mem_of_getLast? last2)
      exact hn ((hD.orient u v).2 (Or.inl this))
    obtain ⟨ρ, hρ, hρB, hlt⟩ := exists_rank_add B hB (u, true) (v, false) hback
    have hR : Respects D ρ :=
      ⟨hρ, fun x => hρB _ _ (Or.inr ⟨rfl, rfl, Or.inl rfl⟩),
        fun x y h => hρB _ _ (Or.inl ⟨rfl, h⟩),
        fun x y h => hρB _ _ (Or.inr ⟨rfl, rfl, Or.inr h⟩),
        fun x y h => hρB _ _ (Or.inl ⟨rfl, h⟩)⟩
    refine ⟨ρ, hR, ?_⟩
    have h1 := hR.twice u
    have h2 := hR.twice v
    rw [filter_twoWord hρ [(u, false), (u, true), (v, false), (v, true)]]
    · simp
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
      omega
    · rintro ⟨z, i⟩
      cases i <;> simp
  by_cases h1 : TransGen D u v
  · exact path u v huv hn h1
  by_cases h2 : TransGen D v u
  · obtain ⟨ρ, hR, h⟩ := path v u huv.symm (fun h => hn h.symm) h2
    refine ⟨ρ, hR, ?_⟩
    simpa only [or_comm] using h
  have nr : ∀ a b : V, a ≠ b → ¬ TransGen D a b → ¬ ReflTransGen D a b := fun a b hab h h' =>
    (reflTransGen_iff_eq_or_transGen.1 h').elim (fun e => hab e.symm) h
  obtain ⟨σ1, i1, m1, l1⟩ := exists_rank_add D hD.acyclic u v (nr v u huv.symm h2)
  obtain ⟨σ2, i2, m2, l2⟩ := exists_rank_add D hD.acyclic v u (nr u v huv h1)
  obtain ⟨ρ, hR, hlow, N, hN, hhigh⟩ := respects_two D i1 i2 m1 m2
  refine ⟨ρ, hR, ?_⟩
  have hu := hN u
  have hv := hN v
  rw [filter_twoWord hR.inj [(u, false), (v, false), (v, true), (u, true)]]
  · simp
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true, hlow, hhigh]
    omega
  · rintro ⟨z, i⟩
    cases i <;> simp [or_comm]

omit [DecidableEq V] in
theorem isChain_flatten_replicate {x y : V} (hxy : x ≠ y) :
    ∀ l : List (List V), (∀ b ∈ l, b = [x, y, x, y]) → l.flatten.IsChain (· ≠ ·) ∧
      ∀ a, l.flatten.head? = some a → a = x
  | [], _ => by simp
  | b :: l, h => by
    obtain ⟨ih1, ih2⟩ := isChain_flatten_replicate hxy l fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [h b List.mem_cons_self, List.flatten_cons]
    refine ⟨?_, fun a ha => by simpa using ha.symm⟩
    have h4 : [x, y, x, y].IsChain (· ≠ ·) :=
      .cons_cons hxy (.cons_cons hxy.symm (.cons_cons hxy (.singleton y)))
    refine h4.append ih1 fun a ha b hb => ?_
    obtain rfl : y = a := by simpa using ha
    rw [ih2 b hb]
    exact hxy.symm

/-- A finite graph with a semi-transitive orientation is word-representable. -/
theorem wordRepresentable_of_semiTransitive [Finite V] {G : SimpleGraph V} {D : V → V → Prop}
    (hD : SemiTransitive G D) : WordRepresentable G := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨σ, hσ, hσD⟩ := exists_rank D hD.acyclic
  obtain ⟨ρ₀, h₀, -⟩ := respects_two D hσ hσ hσD hσD
  have sep : ∀ q : V × V, ∃ ρ : V × Bool → ℕ, Respects D ρ ∧
      (q.1 ≠ q.2 → ¬ G.Adj q.1 q.2 →
        ¬ ((twoWord ρ).filter fun z => z = q.1 ∨ z = q.2).IsChain (· ≠ ·)) := by
    intro q
    by_cases h : q.1 ≠ q.2 ∧ ¬ G.Adj q.1 q.2
    · obtain ⟨ρ, hR, hρ⟩ := exists_separating hD h.1 h.2
      exact ⟨ρ, hR, fun _ _ => hρ⟩
    · exact ⟨ρ₀, h₀, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose ρ hR hsep using sep
  let blocks : List (List V) := twoWord ρ₀ :: (Finset.univ : Finset (V × V)).toList.map
    fun q => twoWord (ρ q)
  refine ⟨blocks.flatten, fun v => ?_, fun x y hxy => ⟨fun hadj => ?_, fun hch => ?_⟩⟩
  · exact List.mem_flatten.2 ⟨_, List.mem_cons_self, mem_twoWord _ _⟩
  · have key : ∀ x y : V, x ≠ y → D x y →
        (blocks.flatten.filter fun z => z = x ∨ z = y).IsChain (· ≠ ·) := by
      intro x y hxy h
      rw [List.filter_flatten]
      refine (isChain_flatten_replicate hxy _ fun b hb => ?_).1
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
      rcases List.mem_cons.1 hc with rfl | hc
      · exact filter_of_respects h₀ h
      · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hc
        exact filter_of_respects (hR q) h
    rcases (hD.orient x y).1 hadj with h | h
    · exact key x y hxy h
    · simpa only [or_comm] using key y x hxy.symm h
  · by_contra hn
    refine hsep (x, y) hxy hn (hch.infix (List.IsInfix.filter _ ?_))
    exact List.infix_of_mem_flatten
      (List.mem_cons_of_mem _ (List.mem_map.2 ⟨(x, y), by simp, rfl⟩))

/-- **Halldórsson–Kitaev–Pyatkin.** A finite graph is word-representable if and
only if it has a semi-transitive orientation. -/
theorem wordRepresentable_iff_semiTransitive [Finite V] (G : SimpleGraph V) :
    WordRepresentable G ↔ ∃ D, SemiTransitive G D :=
  ⟨fun ⟨_, hw⟩ => ⟨_, semiTransitive_of_represents hw⟩,
    fun ⟨_, hD⟩ => wordRepresentable_of_semiTransitive hD⟩

/-- Word-representability passes to pullbacks of finite graphs along arbitrary
maps, in particular to induced subgraphs. -/
theorem WordRepresentable.comap {W : Type*} [DecidableEq W] [Finite V] [Finite W]
    {G : SimpleGraph V} (h : WordRepresentable G) (f : W → V) :
    WordRepresentable (G.comap f) := by
  obtain ⟨D, hD⟩ := (wordRepresentable_iff_semiTransitive G).1 h
  refine wordRepresentable_of_semiTransitive (D := fun a b => D (f a) (f b))
    ⟨fun x y => hD.orient _ _, fun x hx => hD.acyclic (f x) (hx.lift f fun _ _ h => h), ?_⟩
  intro p hp a b ha hb hab
  have := hD.shortcutFree (p.map f) ((List.isChain_map f).2 hp) (f a) (f b)
    (by rw [List.head?_map, ha]; rfl) (by rw [List.getLast?_map, hb]; rfl) hab
  exact List.pairwise_map.1 this

/-- Finite 3-colourable graphs are word-representable. -/
theorem wordRepresentable_of_coloring [Finite V] {G : SimpleGraph V} (c : G.Coloring (Fin 3)) :
    WordRepresentable G := by
  refine wordRepresentable_of_semiTransitive (D := fun a b => G.Adj a b ∧ c a < c b)
    ⟨fun x y => ⟨fun h => ?_, ?_⟩, fun x hx => ?_, fun p hp a b ha hb hab => ?_⟩
  · rcases lt_or_gt_of_ne (c.valid h) with h' | h'
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h.symm, h'⟩
  · rintro (h | h)
    · exact h.1
    · exact h.1.symm
  · have : ∀ a b, TransGen (fun a b => G.Adj a b ∧ c a < c b) a b → c a < c b := by
      intro a b h
      induction h with
      | single h => exact h.2
      | tail _ h ih => exact lt_trans ih h.2
    exact lt_irrefl _ (this x x hx)
  · match p, hp, ha, hb with
    | [_], _, _, _ => exact List.pairwise_singleton _ _
    | [_, _], h, _, _ =>
      simpa using h
    | [u, v, z], h, ha, hb =>
      simp only [List.head?_cons, Option.some.injEq] at ha
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hb
      subst ha hb
      simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true] at h
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
        and_true]
      exact ⟨⟨h.1, hab⟩, h.2⟩
    | u :: v :: z :: t :: q, h, _, _ =>
      simp only [List.isChain_cons_cons] at h
      have h1 := h.1.2
      have h2 := h.2.1.2
      have h3 := h.2.2.1.2
      omega

end Representation

/-! ## The graphs -/

/-- `v` is obtained from `u` by deleting the first letter and adding a last one. -/
def Shift {n k : ℕ} (u v : Fin n → Fin k) : Prop :=
  ∀ i j : Fin n, j.val = i.val + 1 → v i = u j

/-- The simplified de Bruijn graph `S(n,k)`. -/
def deBruijn (n k : ℕ) : SimpleGraph (Fin n → Fin k) where
  Adj u v := u ≠ v ∧ (Shift u v ∨ Shift v u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The words in which consecutive letters differ by at least `m`. -/
abbrev Word (m n k : ℕ) : Type :=
  {w : Fin n → Fin k // ∀ i j : Fin n, j.val = i.val + 1 → m ≤ Nat.dist (w i) (w j)}

/-- The graph `S_m(n,k)`, induced by `S(n,k)` on those words. -/
def restricted (m n k : ℕ) : SimpleGraph (Word m n k) := (deBruijn n k).comap Subtype.val

/-! ## Words of length at least four -/

/-- The type of the four letters from position `t` is DDD, DAA, DAD or AAD, where
D means that a letter is at least the next one and A that it is smaller. -/
def Pat (x : ℕ → ℕ) (t : ℕ) : Prop :=
  (x (t + 1) ≤ x t ∧ x (t + 2) ≤ x (t + 1) ∧ x (t + 3) ≤ x (t + 2)) ∨
  (x (t + 1) ≤ x t ∧ x (t + 1) < x (t + 2) ∧ x (t + 2) < x (t + 3)) ∨
  (x (t + 1) ≤ x t ∧ x (t + 1) < x (t + 2) ∧ x (t + 3) ≤ x (t + 2)) ∨
  (x t < x (t + 1) ∧ x (t + 1) < x (t + 2) ∧ x (t + 3) ≤ x (t + 2))

theorem antitone_run {x : ℕ → ℕ} {N : ℕ} (h : ∀ p < N, x (p + 1) ≤ x p) :
    ∀ a b, a ≤ b → b ≤ N → x b ≤ x a := by
  intro a b hab
  induction hab with
  | refl => exact fun _ => le_refl _
  | step _ ih => exact fun hb => le_trans (h _ (by omega)) (ih (by omega))

theorem strict_run {x : ℕ → ℕ} {N : ℕ} (h : ∀ p < N, x p < x (p + 1)) :
    ∀ a b, a < b → b ≤ N → x a < x b := by
  intro a b hab
  induction hab with
  | refl => exact fun hb => h _ (by omega)
  | step _ ih => exact fun hb => lt_trans (ih (by omega)) (h _ (by omega))

/-- A run of at least two windows of the first kind is nonincreasing, or has
pattern DAAD. -/
theorem run_pos {x : ℕ → ℕ} {r : ℕ} (hr : 2 ≤ r) (h : ∀ t < r, Pat x t) :
    (∀ p < r + 2, x (p + 1) ≤ x p) ∨
      (r = 2 ∧ x 1 ≤ x 0 ∧ x 1 < x 2 ∧ x 2 < x 3 ∧ x 4 ≤ x 3) := by
  have pair : ∀ t, t + 1 < r →
      (x (t + 1) ≤ x t ∧ x (t + 2) ≤ x (t + 1) ∧ x (t + 3) ≤ x (t + 2) ∧
        x (t + 4) ≤ x (t + 3)) ∨
      (x (t + 1) ≤ x t ∧ x (t + 1) < x (t + 2) ∧ x (t + 2) < x (t + 3) ∧
        x (t + 4) ≤ x (t + 3)) := by
    intro t ht
    have h1 := h t (by omega)
    have h2 := h (t + 1) ht
    unfold Pat at h1 h2
    simp only [Nat.add_assoc, Nat.reduceAdd] at h2
    omega
  rcases eq_or_lt_of_le hr with rfl | h3
  · rcases pair 0 (by omega) with h | h <;> simp only [Nat.zero_add] at h
    · refine Or.inl fun p hp => ?_
      have : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp only [Nat.zero_add, Nat.reduceAdd] <;> omega
    · exact Or.inr ⟨rfl, h⟩
  · have all : ∀ t, t + 1 < r → x (t + 1) ≤ x t ∧ x (t + 2) ≤ x (t + 1) ∧
        x (t + 3) ≤ x (t + 2) ∧ x (t + 4) ≤ x (t + 3) := by
      intro t ht
      rcases pair t ht with h | h
      · exact h
      exfalso
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · have := pair 1 (by omega)
        simp only [Nat.zero_add, Nat.reduceAdd] at this h
        omega
      · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
        have := pair s (by omega)
        simp only [Nat.add_assoc, Nat.reduceAdd] at this h
        omega
    refine Or.inl fun p hp => ?_
    rcases Nat.lt_or_ge (p + 1) r with h | h
    · exact (all p h).1
    · have := all (r - 2) (by omega)
      have : p = r - 2 + 1 ∨ p = r - 2 + 2 ∨ p = r - 2 + 3 := by omega
      rcases this with rfl | rfl | rfl <;> simp only [Nat.add_assoc, Nat.reduceAdd] <;> omega

/-- A run of at least two windows of the second kind is increasing, or has
pattern ADDA. -/
theorem run_neg {x : ℕ → ℕ} {r : ℕ} (hr : 2 ≤ r) (h : ∀ t < r, ¬ Pat x t) :
    (∀ p < r + 2, x p < x (p + 1)) ∨
      (r = 2 ∧ x 0 < x 1 ∧ x 2 ≤ x 1 ∧ x 3 ≤ x 2 ∧ x 3 < x 4) := by
  have pair : ∀ t, t + 1 < r →
      (x t < x (t + 1) ∧ x (t + 1) < x (t + 2) ∧ x (t + 2) < x (t + 3) ∧
        x (t + 3) < x (t + 4)) ∨
      (x t < x (t + 1) ∧ x (t + 2) ≤ x (t + 1) ∧ x (t + 3) ≤ x (t + 2) ∧
        x (t + 3) < x (t + 4)) := by
    intro t ht
    have h1 := h t (by omega)
    have h2 := h (t + 1) ht
    unfold Pat at h1 h2
    simp only [Nat.add_assoc, Nat.reduceAdd] at h2
    omega
  rcases eq_or_lt_of_le hr with rfl | h3
  · rcases pair 0 (by omega) with h | h <;> simp only [Nat.zero_add] at h
    · refine Or.inl fun p hp => ?_
      have : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp only [Nat.zero_add, Nat.reduceAdd] <;> omega
    · exact Or.inr ⟨rfl, h⟩
  · have all : ∀ t, t + 1 < r → x t < x (t + 1) ∧ x (t + 1) < x (t + 2) ∧
        x (t + 2) < x (t + 3) ∧ x (t + 3) < x (t + 4) := by
      intro t ht
      rcases pair t ht with h | h
      · exact h
      exfalso
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · have := pair 1 (by omega)
        simp only [Nat.zero_add, Nat.reduceAdd] at this h
        omega
      · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
        have := pair s (by omega)
        simp only [Nat.add_assoc, Nat.reduceAdd] at this h
        omega
    refine Or.inl fun p hp => ?_
    rcases Nat.lt_or_ge (p + 1) r with h | h
    · exact (all p h).1
    · have := all (r - 2) (by omega)
      have : p = r - 2 + 1 ∨ p = r - 2 + 2 ∨ p = r - 2 + 3 := by omega
      rcases this with rfl | rfl | rfl <;> simp only [Nat.add_assoc, Nat.reduceAdd] <;> omega

/-- A sequence that agrees with its shift by `d` on the first `M` positions is
constant there if it is constant on its first period. -/
theorem const_of_period {x : ℕ → ℕ} {d M : ℕ} (hd : 0 < d) (hper : ∀ p < M, x (p + d) = x p)
    (h0 : ∀ p < d, x p = x 0) : ∀ p < M + d, x p = x 0 := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro hp
    rcases Nat.lt_or_ge p d with h | h
    · exact h0 p h
    · have e := hper (p - d) (by omega)
      rw [Nat.sub_add_cancel h] at e
      rw [e]
      exact ih (p - d) (by omega) (by omega)

/-- The case analysis behind Theorem 1. The first `i` arcs of a path read off the
sequence `x`, the remaining `j` arcs, taken backwards, read off `y`; the last two
hypotheses are the arc from the first to the last word of the path. -/
theorem no_shortcut {n i j : ℕ} (hn : 4 ≤ n) (hij : 3 ≤ i + j) (x y : ℕ → ℕ)
    (hx : ∀ t < i, Pat x t) (hy : ∀ t < j, ¬ Pat y t)
    (hmeet : ∀ r < n, y (j + r) = x (i + r))
    (hne : ∀ t < i, ∃ r < n, x (t + r) ≠ x (t + r + 1))
    (harc : (Pat x 0 ∧ ∀ r, r + 1 < n → y r = x (r + 1)) ∨
      (¬ Pat y 0 ∧ ∀ r, r + 1 < n → x r = y (r + 1))) : False := by
  have constant : ∀ t < i, (∀ p, t ≤ p → p ≤ t + n → x p = x t) → False := by
    intro t ht h
    obtain ⟨r, hr, hr'⟩ := hne t ht
    exact hr' (by rw [h (t + r) (by omega) (by omega), h (t + r + 1) (by omega) (by omega)])
  have m0 := hmeet 0 (by omega)
  have m1 := hmeet 1 (by omega)
  have m2 := hmeet 2 (by omega)
  have m3 := hmeet 3 (by omega)
  simp only [Nat.add_zero] at m0
  rcases harc with ⟨hu, hs⟩ | ⟨hv, hs⟩
  · have s0 := hs 0 (by omega)
    have s1 := hs 1 (by omega)
    have s2 := hs 2 (by omega)
    simp only [Nat.zero_add, Nat.reduceAdd] at s0 s1 s2
    rcases Nat.lt_or_ge i 2 with hi | hi
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · have hj : 3 ≤ j := by omega
        have m := hmeet 1 (by omega)
        simp only [Nat.zero_add] at m
        rcases run_neg (r := j) (by omega) hy with h | h
        · have := strict_run h 0 (j + 1) (by omega) (by omega)
          omega
        · omega
      · obtain rfl : i = 1 := by omega
        have hj : 2 ≤ j := by omega
        have per : ∀ r, r + 1 < n → y (j + r) = y r := fun r hr => by
          rw [hmeet r (by omega), hs r hr, Nat.add_comm]
        have p0 := per 0 (by omega)
        have p1 := per 1 (by omega)
        simp only [Nat.add_zero] at p0
        rcases run_neg (r := j) hj hy with h | ⟨rfl, h⟩
        · have := strict_run h 0 j (by omega) (by omega)
          omega
        · simp only [Nat.reduceAdd] at p1
          omega
    · rcases run_pos (r := i) hi hx with h | ⟨rfl, h⟩
      · rcases Nat.eq_zero_or_pos j with rfl | hj
        · have hi3 : 3 ≤ i := by omega
          simp only [Nat.zero_add] at hmeet
          have e : ∀ r, r + 1 < n → x (i + r) = x (r + 1) := fun r hr => by
            rw [← hmeet r (by omega), hs r hr]
          have e0 := e 0 (by omega)
          simp only [Nat.add_zero, Nat.zero_add] at e0
          have anti := antitone_run h
          have c := const_of_period (x := fun p => x (p + 1)) (d := i - 1) (M := n - 1)
            (by omega) (fun p hp => by
              show x (p + (i - 1) + 1) = x (p + 1)
              rw [← e p (by omega)]
              congr 1
              omega) (fun p hp => by
              show x (p + 1) = x 1
              have h1 := anti 1 (p + 1) (by omega) (by omega)
              have h2 := anti (p + 1) i (by omega) (by omega)
              omega)
          exact constant 1 (by omega) fun p hp hp' => by
            have := c (p - 1) (by omega)
            rwa [show p - 1 + 1 = p by omega] at this
        · have anti := antitone_run h
          have a1 := anti 1 2 (by omega) (by omega)
          have a2 := anti 2 3 (by omega) (by omega)
          have v0 := hy 0 hj
          unfold Pat at v0
          simp only [Nat.zero_add] at v0
          have v1 : y 2 < y 3 := by omega
          rcases Nat.lt_or_ge j 2 with hj2 | hj2
          · obtain rfl : j = 1 := by omega
            have m1' : y 2 = x (i + 1) := m1
            have m2' : y 3 = x (i + 2) := m2
            have := anti (i + 1) (i + 2) (by omega) (by omega)
            omega
          · rcases run_neg (r := j) hj2 hy with h' | h'
            · have := h' 0 (by omega)
              simp only [Nat.zero_add] at this
              omega
            · omega
      · rcases Nat.eq_zero_or_pos j with rfl | hj
        · omega
        have v0 := hy 0 hj
        unfold Pat at v0
        simp only [Nat.zero_add] at v0
        have v1 : y 2 < y 3 := by omega
        have inc : ∀ p < 3, y p < y (p + 1) := fun p hp => by
          have : p = 0 ∨ p = 1 ∨ p = 2 := by omega
          rcases this with rfl | rfl | rfl <;> simp only [Nat.zero_add, Nat.reduceAdd] <;> omega
        rcases Nat.lt_or_ge j 2 with hj2 | hj2
        · obtain rfl : j = 1 := by omega
          simp only [Nat.reduceAdd] at m1 m2
          omega
        · rcases run_neg (r := j) hj2 hy with h' | ⟨-, h'⟩
          · have := strict_run h' 1 j (by omega) (by omega)
            omega
          · omega
  · have s0 := hs 0 (by omega)
    have s1 := hs 1 (by omega)
    have s2 := hs 2 (by omega)
    simp only [Nat.zero_add, Nat.reduceAdd] at s0 s1 s2
    have aad : 1 ≤ i → x 0 < x 1 → x 1 < x 2 → i = 1 ∧ x 3 ≤ x 2 := by
      intro hi h1 h2
      have u0 := hx 0 hi
      unfold Pat at u0
      simp only [Nat.zero_add] at u0
      refine ⟨?_, by omega⟩
      by_contra hne
      rcases run_pos (r := i) (by omega) hx with h | ⟨-, h⟩
      · have := h 0 (by omega)
        simp only [Nat.zero_add] at this
        omega
      · omega
    rcases Nat.lt_or_ge j 3 with hj | hj
    · rcases Nat.lt_or_ge j 2 with hj1 | hj2
      · rcases Nat.eq_zero_or_pos j with rfl | hj0
        · have hi3 : 3 ≤ i := by omega
          simp only [Nat.zero_add] at hmeet
          have e : ∀ r, r + 1 < n → x (r + (i + 1)) = x r := fun r hr => by
            rw [hs r hr, hmeet (r + 1) hr]
            congr 1
            omega
          have e0 := e 0 (by omega)
          simp only [Nat.zero_add] at e0
          rcases run_pos (r := i) (by omega) hx with h | h
          swap
          · omega
          have anti := antitone_run h
          have c := const_of_period (x := x) (d := i + 1) (M := n - 1) (by omega)
            (fun p hp => e p (by omega)) (fun p hp => by
              have h1 := anti 0 p (by omega) (by omega)
              have h2 := anti p (i + 1) (by omega) (by omega)
              omega)
          exact constant 0 (by omega) fun p _ hp => c p (by omega)
        · obtain rfl : j = 1 := by omega
          have hi : 2 ≤ i := by omega
          have e : ∀ r, r + 1 < n → x (r + i) = x r := fun r hr => by
            rw [hs r hr, Nat.add_comm r i, ← hmeet r (by omega), Nat.add_comm]
          have e0 := e 0 (by omega)
          have e1 := e 1 (by omega)
          simp only [Nat.zero_add] at e0
          rcases run_pos (r := i) hi hx with h | ⟨rfl, h⟩
          swap
          · simp only [Nat.reduceAdd] at e1
            omega
          have anti := antitone_run h
          have c := const_of_period (x := x) (d := i) (M := n - 1) (by omega)
            (fun p hp => e p (by omega)) (fun p hp => by
              have h1 := anti 0 p (by omega) (by omega)
              have h2 := anti p i (by omega) (by omega)
              omega)
          exact constant 0 (by omega) fun p _ hp => c p (by omega)
      · obtain rfl : j = 2 := by omega
        have hi : 1 ≤ i := by omega
        simp only [Nat.reduceAdd] at m1 m2
        have shape : y 3 < y 4 ∧ ((y 1 < y 2 ∧ y 2 < y 3) ∨ (y 2 ≤ y 1 ∧ y 3 ≤ y 2)) := by
          rcases run_neg (r := 2) (le_refl 2) hy with h | h
          · have h1 := h 1 (by omega)
            have h2 := h 2 (by omega)
            have h3 := h 3 (by omega)
            simp only [Nat.reduceAdd] at h1 h2 h3
            exact ⟨h3, Or.inl ⟨h1, h2⟩⟩
          · exact ⟨h.2.2.2.2, Or.inr ⟨h.2.2.1, h.2.2.2.1⟩⟩
        obtain ⟨h34, h | h⟩ := shape
        · obtain ⟨rfl, h3⟩ := aad hi (by omega) (by omega)
          simp only [Nat.reduceAdd] at m1 m2
          omega
        · have u0 := hx 0 hi
          unfold Pat at u0
          simp only [Nat.zero_add] at u0
          have dec : ∀ p < i + 2, x (p + 1) ≤ x p := by
            rcases Nat.lt_or_ge i 2 with hi2 | hi2
            · obtain rfl : i = 1 := by omega
              intro p hp
              have : p = 0 ∨ p = 1 ∨ p = 2 := by omega
              rcases this with rfl | rfl | rfl <;> simp only [Nat.zero_add, Nat.reduceAdd] <;> omega
            · rcases run_pos (r := i) hi2 hx with h | h
              · exact h
              · omega
          have := antitone_run dec (i + 1) (i + 2) (by omega) (by omega)
          omega
    · rcases run_neg (r := j) (by omega) hy with h | h
      swap
      · omega
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · have := strict_run h 1 j (by omega) (by omega)
        omega
      · have h1 := h 1 (by omega)
        have h2 := h 2 (by omega)
        simp only [Nat.reduceAdd] at h1 h2
        obtain ⟨rfl, -⟩ := aad hi (by omega) (by omega)
        simp only [Nat.reduceAdd] at m1
        have := strict_run h 3 (j + 1) (by omega) (by omega)
        omega

/-! ## The orientation of `S(n,k)` -/

section Orientation

variable {n k : ℕ}

/-- The letters of a word as a sequence. -/
def seq (u : Fin n → Fin k) (p : ℕ) : ℕ := if h : p < n then (u ⟨p, h⟩).val else 0

/-- The word is of the first kind. -/
def Plus (u : Fin n → Fin k) : Prop := Pat (seq u) 0

/-- A forward arc. -/
def Fwd (u v : Fin n → Fin k) : Prop := u ≠ v ∧ Shift u v ∧ Plus u

/-- A backward arc. -/
def Bwd (u v : Fin n → Fin k) : Prop := u ≠ v ∧ Shift v u ∧ ¬ Plus v

/-- The orientation of `S(n,k)`. -/
def Arrow (u v : Fin n → Fin k) : Prop := Fwd u v ∨ Bwd u v

/-- The words of a chain of shifts are the windows of one sequence. -/
theorem exists_seq (hn : 4 ≤ n) (z : ℕ → Fin n → Fin k) (L : ℕ)
    (h : ∀ t < L, Shift (z t) (z (t + 1))) :
    ∃ x : ℕ → ℕ, ∀ t ≤ L, ∀ r < n, seq (z t) r = x (t + r) := by
  refine ⟨fun p => if p < n then seq (z 0) p else seq (z (p - (n - 1))) (n - 1), fun t => ?_⟩
  induction t with
  | zero =>
    intro _ r hr
    simp [hr]
  | succ t ih =>
    intro ht r hr
    rcases Nat.lt_or_ge (r + 1) n with hr' | hr'
    · have e : seq (z (t + 1)) r = seq (z t) (r + 1) := by
        have := h t (by omega) ⟨r, hr⟩ ⟨r + 1, hr'⟩ rfl
        simp only [seq, dite_eq_left hr, dite_eq_left hr', this]
      rw [e, ih (by omega) (r + 1) hr', show t + 1 + r = t + (r + 1) by omega]
    · show seq (z (t + 1)) r = ite _ _ _
      rw [ite_eq_right (show ¬ t + 1 + r < n by omega),
        show t + 1 + r - (n - 1) = t + 1 by omega, show n - 1 = r by omega]

theorem plus_iff_pat (hn : 4 ≤ n) {u : Fin n → Fin k} {x : ℕ → ℕ} {t : ℕ}
    (h : ∀ r < n, seq u r = x (t + r)) : Plus u ↔ Pat x t := by
  unfold Plus Pat
  simp only [Nat.zero_add]
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]
  simp only [Nat.add_zero]

theorem exists_ne_of_ne {u v : Fin n → Fin k} {x : ℕ → ℕ} {t : ℕ}
    (hu : ∀ r < n, seq u r = x (t + r)) (hv : ∀ r < n, seq v r = x (t + 1 + r))
    (h : u ≠ v) : ∃ r < n, x (t + r) ≠ x (t + r + 1) := by
  by_contra hc
  refine h (funext fun i => Fin.ext ?_)
  have e := hu i.val i.isLt
  have e' := hv i.val i.isLt
  simp only [seq, dite_eq_left i.isLt, Fin.eta] at e e'
  rw [e, e', Nat.add_right_comm]
  by_contra hne
  exact hc ⟨i.val, i.isLt, hne⟩

theorem path_of_transGen {α : Type*} {R : α → α → Prop} {a b : α} (h : TransGen R a b) :
    ∃ i, 0 < i ∧ ∃ w : ℕ → α, w 0 = a ∧ w i = b ∧ ∀ t < i, R (w t) (w (t + 1)) := by
  induction h using TransGen.head_induction_on with
  | @single a h =>
    refine ⟨1, one_pos, fun t => if t = 0 then a else b, rfl, rfl, fun t ht => ?_⟩
    obtain rfl : t = 0 := by omega
    exact h
  | @head a c h _ ih =>
    obtain ⟨i, _, w, h0, h1, hw⟩ := ih
    refine ⟨i + 1, by omega, fun t => if t = 0 then a else w (t - 1), rfl, by simp [h1],
      fun t ht => ?_⟩
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · simpa [h0] using h
    · have := hw (t - 1) (by omega)
      rw [Nat.sub_add_cancel ht0] at this
      simpa [show t ≠ 0 by omega] using this

/-- A directed cycle can be traversed again and again. -/
theorem periodic_of_cycle {α : Type*} {R : α → α → Prop} {a : α} (h : TransGen R a a) :
    ∃ i, 0 < i ∧ ∃ w : ℕ → α, (∀ t, R (w t) (w (t + 1))) ∧ ∀ c, w (c * i) = w 0 := by
  obtain ⟨i, hi, w, h0, h1, hw⟩ := path_of_transGen h
  refine ⟨i, hi, fun t => w (t % i), fun t => ?_, fun c => by simp⟩
  have hlt := Nat.mod_lt t hi
  have := hw _ hlt
  show R (w (t % i)) (w ((t + 1) % i))
  rcases Nat.lt_or_ge (t % i + 1) i with h | h
  · rwa [← Nat.mod_add_mod, Nat.mod_eq_of_lt h]
  · have e : t % i + 1 = i := by omega
    rw [← Nat.mod_add_mod, e, Nat.mod_self, h0, ← h1]
    rwa [e] at this

theorem no_fwd_cycle (hn : 4 ≤ n) (u : Fin n → Fin k) : ¬ TransGen Fwd u u := by
  intro h
  obtain ⟨i, hi, w, hw, hper⟩ := periodic_of_cycle h
  set L := (n + 3) * i with hL
  have hLn : n + 3 ≤ L := Nat.le_mul_of_pos_right _ hi
  obtain ⟨x, hx⟩ := exists_seq hn w L fun t _ => (hw t).2.1
  have hP : ∀ t < L, Pat x t := fun t ht =>
    (plus_iff_pat hn (hx t ht.le)).1 (hw t).2.2
  rcases run_pos (r := L) (by omega) hP with h | h
  swap
  · omega
  have anti := antitone_run h
  have e0 : x L = x 0 := by
    have e1 := hx L le_rfl 0 (by omega)
    have e2 := hx 0 (by omega) 0 (by omega)
    rw [hper] at e1
    simpa using e1.symm.trans e2
  have const : ∀ p ≤ L, x p = x 0 := fun p hp => by
    have h1 := anti 0 p (by omega) (by omega)
    have h2 := anti p L hp (by omega)
    omega
  obtain ⟨r, hr, hne⟩ := exists_ne_of_ne (t := 0) (hx 0 (by omega)) (hx 1 (by omega)) (hw 0).1
  rw [Nat.zero_add] at hne
  exact hne (by rw [const r (by omega), const (r + 1) (by omega)])

theorem no_bwd_cycle (hn : 4 ≤ n) (u : Fin n → Fin k) : ¬ TransGen Bwd u u := by
  intro h
  obtain ⟨i, hi, w, hw, hper⟩ := periodic_of_cycle h
  set L := (n + 3) * i with hL
  have hLn : n + 3 ≤ L := Nat.le_mul_of_pos_right _ hi
  have harc : ∀ t < L, Bwd (w (L - (t + 1))) (w (L - t)) := fun t ht => by
    have := hw (L - (t + 1))
    rwa [show L - (t + 1) + 1 = L - t by omega] at this
  obtain ⟨x, hx⟩ := exists_seq hn (fun t => w (L - t)) L fun t ht => (harc t ht).2.1
  have hN : ∀ t < L, ¬ Pat x t := fun t ht =>
    fun h => (harc t ht).2.2 ((plus_iff_pat hn (hx t ht.le)).2 h)
  rcases run_neg (r := L) (by omega) hN with h | h
  swap
  · omega
  have e0 : x L = x 0 := by
    have e1 := hx L le_rfl 0 (by omega)
    have e2 := hx 0 (by omega) 0 (by omega)
    simp only [Nat.sub_self, Nat.add_zero] at e1
    simp only [Nat.sub_zero, Nat.zero_add] at e2
    rw [hL, hper] at e2
    exact (e2.symm.trans e1).symm
  have := strict_run h 0 L (by omega) (by omega)
  omega

theorem arrow_acyclic (hn : 4 ≤ n) (u : Fin n → Fin k) : ¬ TransGen Arrow u u := by
  have split : ∀ a b : Fin n → Fin k, ReflTransGen Arrow a b →
      ∃ c, ReflTransGen Fwd a c ∧ ReflTransGen Bwd c b := by
    intro a b h
    induction h using ReflTransGen.head_induction_on with
    | refl => exact ⟨b, .refl, .refl⟩
    | @head a d h _ ih =>
      obtain ⟨c, h1, h2⟩ := ih
      rcases h with h | h
      · exact ⟨c, h1.head h, h2⟩
      · rcases h1.cases_head with rfl | ⟨e, he, -⟩
        · exact ⟨a, .refl, h2.head h⟩
        · exact absurd he.2.2 h.2.2
  intro h
  obtain ⟨a, ha, hau⟩ := TransGen.head'_iff.1 h
  obtain ⟨c, h1, h2⟩ := split a u hau
  rcases ha with ha | ha
  · have h1' : TransGen Fwd u c := .head' ha h1
    rcases h2.cases_tail with rfl | ⟨e, -, he⟩
    · exact no_fwd_cycle hn _ h1'
    · exact he.2.2 ha.2.2
  · rcases h1.cases_head with rfl | ⟨e, he, -⟩
    · exact no_bwd_cycle hn u (.head' ha h2)
    · exact ha.2.2 he.2.2

/-- No directed path with at least three arcs joins two adjacent words. -/
theorem no_long_path (hn : 4 ≤ n) (w : ℕ → Fin n → Fin k) (l : ℕ) (hl : 3 ≤ l)
    (hw : ∀ t < l, Arrow (w t) (w (t + 1))) (hend : Arrow (w 0) (w l)) : False := by
  classical
  have hex : ∃ t, t = l ∨ ¬ Fwd (w t) (w (t + 1)) := ⟨l, Or.inl rfl⟩
  obtain ⟨i, hil, hF, hB⟩ : ∃ i ≤ l, (∀ t < i, Fwd (w t) (w (t + 1))) ∧
      ∀ t, i ≤ t → t < l → Bwd (w t) (w (t + 1)) := by
    have hil : Nat.find hex ≤ l := Nat.find_min' hex (Or.inl rfl)
    refine ⟨Nat.find hex, hil, fun t ht => ?_, fun t ht => ?_⟩
    · exact not_not.1 (not_or.1 (Nat.find_min hex ht)).2
    · induction ht with
      | refl =>
        intro h
        exact (hw _ h).resolve_left ((Nat.find_spec hex).resolve_left (by omega))
      | @step m _ ih =>
        intro h
        refine (hw _ h).resolve_left fun hf => ?_
        exact (ih (by omega)).2.2 hf.2.2
  obtain ⟨j, rfl⟩ : ∃ j, l = i + j := ⟨l - i, by omega⟩
  obtain ⟨x, hx⟩ := exists_seq hn w i fun t ht => (hF t ht).2.1
  have harc : ∀ t < j, Bwd (w (i + j - (t + 1))) (w (i + j - t)) := fun t ht => by
    have := hB (i + j - (t + 1)) (by omega) (by omega)
    rwa [show i + j - (t + 1) + 1 = i + j - t by omega] at this
  obtain ⟨y, hy⟩ := exists_seq hn (fun t => w (i + j - t)) j fun t ht => (harc t ht).2.1
  have hu := hx 0 (by omega)
  have hv := hy 0 (by omega)
  simp only [Nat.zero_add, Nat.sub_zero] at hu hv
  refine no_shortcut hn hl x y (fun t ht => (plus_iff_pat hn (hx t ht.le)).1 (hF t ht).2.2)
    (fun t ht h => (harc t ht).2.2 ((plus_iff_pat hn (hy t ht.le)).2 h))
    (fun r hr => ?_) (fun t ht => exists_ne_of_ne (hx t ht.le) (hx (t + 1) ht) (hF t ht).1) ?_
  · rw [← hy j le_rfl r hr, ← hx i le_rfl r hr, Nat.add_sub_cancel]
  · have val : ∀ {a b : Fin n → Fin k} {r : ℕ}, Shift a b → r + 1 < n →
        seq b r = seq a (r + 1) := by
      intro a b r h hr
      have := h ⟨r, by omega⟩ ⟨r + 1, hr⟩ rfl
      simp only [seq, dite_eq_left (show r < n by omega), dite_eq_left hr, this]
    rcases hend with h | h
    · refine Or.inl ⟨(plus_iff_pat hn (t := 0) (by simpa using hu)).1 h.2.2, fun r hr => ?_⟩
      rw [← hv r (by omega), ← hu (r + 1) hr, val h.2.1 hr]
    · refine Or.inr ⟨fun hp => h.2.2 ((plus_iff_pat hn (t := 0) (by simpa using hv)).2 hp),
        fun r hr => ?_⟩
      rw [← hu r (by omega), ← hv (r + 1) hr, val h.2.1 hr]

theorem semiTransitive_arrow (hn : 4 ≤ n) (k : ℕ) :
    SemiTransitive (deBruijn n k) Arrow := by
  refine ⟨fun u v => ⟨?_, ?_⟩, arrow_acyclic hn, fun p hp a b ha hb hab => ?_⟩
  · rintro ⟨hne, h | h⟩
    · by_cases hu : Plus u
      · exact Or.inl (Or.inl ⟨hne, h, hu⟩)
      · exact Or.inr (Or.inr ⟨hne.symm, h, hu⟩)
    · by_cases hv : Plus v
      · exact Or.inr (Or.inl ⟨hne.symm, h, hv⟩)
      · exact Or.inl (Or.inr ⟨hne, h, hv⟩)
  · rintro ((h | h) | (h | h))
    · exact ⟨h.1, Or.inl h.2.1⟩
    · exact ⟨h.1, Or.inr h.2.1⟩
    · exact ⟨h.1.symm, Or.inr h.2.1⟩
    · exact ⟨h.1.symm, Or.inl h.2.1⟩
  · match p, hp, ha, hb with
    | [_], _, _, _ => exact List.pairwise_singleton _ _
    | [_, _], h, _, _ => simpa using h
    | [u, v, z], h, ha, hb =>
      simp only [List.head?_cons, Option.some.injEq] at ha
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hb
      subst ha hb
      simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true] at h
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
        and_true]
      exact ⟨⟨h.1, hab⟩, h.2⟩
    | u :: v :: z :: t :: q, h, ha, hb =>
      exfalso
      set p := u :: v :: z :: t :: q with hp
      have hlen : 4 ≤ p.length := by simp [hp]
      let f : ℕ → Fin n → Fin k := fun s => p.getD s u
      have hf : ∀ s (hs : s < p.length), f s = p[s] := fun s hs => by
        simp only [f, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some]
      have h0 : f 0 = a := by
        rw [hp, List.head?_cons] at ha
        exact Option.some.inj ha
      have h1 : f (p.length - 1) = b := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hb
        rw [hf _ (by omega)]
        exact Option.some.inj hb
      refine no_long_path hn f (p.length - 1) (by omega) (fun s hs => ?_) (by rwa [h0, h1])
      rw [hf s (by omega), hf (s + 1) (by omega)]
      exact h.getElem s (by omega)

end Orientation

/-- **Theorem 1.** The simplified de Bruijn graph `S(n,k)` is word-representable
for every `n ≥ 4` and every `k`. -/
theorem deBruijn_wordRepresentable (n k : ℕ) (hn : 4 ≤ n) :
    WordRepresentable (deBruijn n k) :=
  wordRepresentable_of_semiTransitive (semiTransitive_arrow hn k)

/-- **Theorem 1**, restricted graphs: `S_m(n,k)` is word-representable for every
`n ≥ 4`, every `m` and every `k`. -/
theorem restricted_wordRepresentable (m n k : ℕ) (hn : 4 ≤ n) :
    WordRepresentable (restricted m n k) :=
  (deBruijn_wordRepresentable n k hn).comap Subtype.val

/-! ## Words of length three: the colouring -/

/-- A 3-colouring of `S_1(3,4)`, two bits for each word `abc` at `16a + 4b + c`. -/
def colour (a b c : ℕ) : Fin 3 :=
  ⟨(0x400542a0000542646005428080000 / 4 ^ (16 * a + 4 * b + c)) % 4 % 3, Nat.mod_lt _ (by omega)⟩

theorem colour_spec : ∀ a b c d : Fin 4, a ≠ b → b ≠ c → c ≠ d →
    colour a b c ≠ colour b c d := by decide +kernel

/-- `S_m(3,k)` is word-representable for `m ≥ 1` and `k ≤ 4m`. -/
theorem restricted_three_wordRepresentable {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ 4 * m) :
    WordRepresentable (restricted m 3 k) := by
  have hq : ∀ a : Fin k, a.val / m < 4 := fun a =>
    Nat.div_lt_of_lt_mul (by have := a.isLt; omega)
  have hne : ∀ a b : ℕ, m ≤ Nat.dist a b → a / m ≠ b / m := by
    intro a b h e
    have h1 := Nat.div_add_mod a m
    have h2 := Nat.div_add_mod b m
    have h3 := Nat.mod_lt a (show 0 < m by omega)
    have h4 := Nat.mod_lt b (show 0 < m by omega)
    rw [e] at h1
    unfold Nat.dist at h
    omega
  refine wordRepresentable_of_coloring (SimpleGraph.Coloring.mk
    (fun w => colour ((w.1 0).val / m) ((w.1 1).val / m) ((w.1 2).val / m)) ?_)
  have key : ∀ u v : Word m 3 k, Shift u.1 v.1 →
      colour ((u.1 0).val / m) ((u.1 1).val / m) ((u.1 2).val / m) ≠
        colour ((v.1 0).val / m) ((v.1 1).val / m) ((v.1 2).val / m) := by
    intro u v h
    have e0 : v.1 0 = u.1 1 := h 0 1 rfl
    have e1 : v.1 1 = u.1 2 := h 1 2 rfl
    rw [e0, e1]
    exact colour_spec ⟨_, hq (u.1 0)⟩ ⟨_, hq (u.1 1)⟩ ⟨_, hq (u.1 2)⟩ ⟨_, hq (v.1 2)⟩
      (fun e => hne _ _ (u.2 0 1 rfl) (Fin.mk.inj e))
      (fun e => hne _ _ (u.2 1 2 rfl) (Fin.mk.inj e))
      (fun e => hne _ _ (v.2 1 2 rfl) (by rw [e1]; exact Fin.mk.inj e))
  rintro u v ⟨-, h | h⟩
  · exact key u v h
  · exact (key v u h).symm

/-! ## Words of length three: `S_1(3,5)` -/

/-- The graph `S_1(3,5)` on the 80 vertex numbers of `Checker`. -/
def graph80 : SimpleGraph (Fin 80) where
  Adj i j := adjN i j = true
  symm := ⟨fun i j h => by
    have : ∀ i j : Fin 80, adjN i j = adjN j i := by decide +kernel
    rwa [this]⟩
  loopless := ⟨fun i h => by
    have : ∀ i : Fin 80, adjN i i = false := by decide +kernel
    rw [this] at h
    exact Bool.false_ne_true h⟩

/-- A representing word can be chosen with all letters occurring equally often. -/
theorem exists_uniform {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    (h : WordRepresentable G) : ∃ w c, Represents G w ∧ ∀ v, w.count v = c := by
  obtain ⟨w, hw⟩ := h
  have hbal : ∀ x y, G.Adj x y → ∀ w, Represents G w → w.count x ≤ w.count y + 1 := by
    intro x y hxy w hw
    rcases (isChain_filter_iff hxy.ne w).1 ((hw.2 x y hxy.ne).1 hxy) with h | h
    · exact (h w List.prefix_rfl).2
    · have := (h w List.prefix_rfl).1
      omega
  obtain ⟨c, hc⟩ : ∃ c, ∀ v, w.count v ≤ c :=
    ⟨w.length, fun v => List.count_le_length⟩
  induction hd : ∑ v, (c - w.count v) using Nat.strong_induction_on generalizing w with
  | _ d ih =>
    by_cases hall : ∀ v, w.count v = c
    · exact ⟨w, c, hw, hall⟩
    obtain ⟨v₀, hv₀⟩ := not_forall.1 hall
    -- the letters that occur too rarely, in the order of their first occurrence
    let q : List V := (Finset.univ.filter fun v => w.count v < c).toList.mergeSort
      fun a b => decide (w.idxOf a ≤ w.idxOf b)
    have hperm : q.Perm (Finset.univ.filter fun v => w.count v < c).toList :=
      List.mergeSort_perm _ _
    have hqn : q.Nodup := hperm.nodup_iff.2 (Finset.nodup_toList _)
    have hqm : ∀ v, v ∈ q ↔ w.count v < c := fun v => by
      simp [hperm.mem_iff]
    have hqs : q.Pairwise fun a b => w.idxOf a < w.idxOf b := by
      have hle : q.Pairwise fun a b => decide (w.idxOf a ≤ w.idxOf b) = true :=
        List.pairwise_mergeSort (fun a b c h h' => by
          simp only [decide_eq_true_eq] at h h' ⊢
          omega) (fun a b => by
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          omega) _
      refine (hle.and hqn).imp fun {a b} h => ?_
      exact lt_of_le_of_ne (by simpa using h.1) fun e => h.2 ((List.idxOf_inj (hw.1 a)).1 e)
    have hcount : ∀ v, (q ++ w).count v = w.count v + if w.count v < c then 1 else 0 := by
      intro v
      rw [List.count_append, Nat.add_comm]
      split_ifs with h
      · rw [List.count_eq_one_of_mem hqn ((hqm v).2 h)]
      · rw [List.count_eq_zero_of_not_mem fun hv => h ((hqm v).1 hv)]
    have hle : ∀ v, (q ++ w).count v ≤ c := fun v => by
      rw [hcount]
      split_ifs <;> have := hc v <;> omega
    have hrep : Represents G (q ++ w) := by
      refine ⟨fun v => List.mem_append_right _ (hw.1 v), fun x y hxy => ⟨fun hadj => ?_,
        fun hch => (hw.2 x y hxy).2 (hch.infix ?_)⟩⟩
      swap
      · exact (List.suffix_append _ _).isInfix.filter _
      -- the new first occurrences come in the same order as the old ones
      have key : ∀ x y, G.Adj x y → Lead x y w →
          ((q ++ w).filter fun z => z = x ∨ z = y).IsChain (· ≠ ·) := by
        intro x y hadj hL
        have hxy := hadj.ne
        have hfin := hL w List.prefix_rfl
        have htot : w.filter (fun z => z = x ∨ z = y) ≠ [] :=
          List.ne_nil_of_mem (List.mem_filter.2 ⟨hw.1 x, by simp⟩)
        have hA := (lead_iff_isChain hxy (w.filter fun z => z = x ∨ z = y) fun z hz => by
          simpa using (List.mem_filter.1 hz).2).1 ((lead_filter_iff x y w).2 hL)
        obtain ⟨t, ht⟩ : ∃ t, w.filter (fun z => z = x ∨ z = y) = x :: t := by
          cases e : w.filter (fun z => z = x ∨ z = y) with
          | nil => exact absurd e htot
          | cons a t => exact ⟨t, by rw [hA.2 a (by rw [e]; rfl)]⟩
        have hchain : (x :: t).IsChain (· ≠ ·) := ht ▸ hA.1
        have hqmem : ∀ z, z ∈ q.filter (fun z => z = x ∨ z = y) ↔
            (z = x ∨ z = y) ∧ w.count z < c := fun z => by
          rw [List.mem_filter, hqm, decide_eq_true_eq, and_comm]
        have hxlt : w.idxOf x < w.idxOf y := idxOf_lt_of_lead hxy (hw.1 y) hL
        have sorted : ∀ e : List V, e.Pairwise (fun a b => w.idxOf a < w.idxOf b) →
            (∀ z, z ∈ e ↔ (z = x ∨ z = y) ∧ w.count z < c) →
            (q.filter fun z => z = x ∨ z = y) = e := by
          intro e he hm
          have hen : e.Nodup := he.imp fun {a b} h hab => by
            rw [hab] at h
            exact Nat.lt_irrefl _ h
          exact List.Perm.eq_of_pairwise (le := fun a b => w.idxOf a < w.idxOf b)
            (fun a b _ _ h h' => absurd h (Nat.lt_asymm h')) (hqs.filter _) he
            ((List.perm_ext_iff_of_nodup (hqn.filter _) hen).2 fun z => by rw [hqmem, hm])
        rw [List.filter_append, ht]
        by_cases hy : w.count y < c
        · by_cases hx : w.count x < c
          · rw [sorted [x, y] (by simpa using hxlt) fun z => by
              rw [List.mem_cons, List.mem_singleton]
              exact ⟨fun h => ⟨h, h.elim (fun e => e ▸ hx) (fun e => e ▸ hy)⟩, And.left⟩]
            simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
            exact ⟨hxy, hxy.symm, hchain⟩
          · rw [sorted [y] (List.pairwise_singleton _ _) fun z => by
              rw [List.mem_singleton]
              refine ⟨fun e => ⟨Or.inr e, e ▸ hy⟩, fun h => h.1.resolve_left fun e => ?_⟩
              exact hx (e ▸ h.2)]
            exact List.isChain_cons_cons.2 ⟨hxy.symm, hchain⟩
        · have hx : ¬ w.count x < c := by omega
          rw [sorted [] List.Pairwise.nil fun z => by
            refine ⟨fun h => absurd h List.not_mem_nil, fun ⟨h, h'⟩ => ?_⟩
            rcases h with rfl | rfl
            · exact absurd h' hx
            · exact absurd h' hy]
          exact hchain
      rcases (isChain_filter_iff hxy w).1 ((hw.2 x y hxy).1 hadj) with h | h
      · exact key x y hadj h
      · simpa only [or_comm] using key y x hadj.symm h
    refine ih _ ?_ (q ++ w) hrep hle rfl
    rw [← hd]
    refine Finset.sum_lt_sum (fun v _ => ?_) ⟨v₀, Finset.mem_univ _, ?_⟩
    · rw [hcount]
      omega
    · have := hc v₀
      rw [hcount, ite_eq_left (by omega)]
      omega

/-- Alternating letters that occur equally often stay alternating when the word is
rotated. -/
theorem isChain_rotate {V : Type*} [DecidableEq V] {x y : V} (hxy : x ≠ y) {a b : List V}
    (hmem : ∀ z ∈ a ++ b, z = x ∨ z = y) (hch : (a ++ b).IsChain (· ≠ ·))
    (hcount : (a ++ b).count x = (a ++ b).count y) : (b ++ a).IsChain (· ≠ ·) := by
  have last : ∀ (l : List V) (x y : V), x ≠ y → (∀ z ∈ x :: l, z = x ∨ z = y) →
      (x :: l).IsChain (· ≠ ·) → (x :: l).count x = (x :: l).count y →
      (x :: l).getLast? ≠ some x := by
    intro l x y hxy hm hc he hl
    have hL := (lead_iff_isChain hxy (x :: l) hm).2 ⟨hc, fun a ha => (Option.some.inj ha).symm⟩
    obtain ⟨p, hp⟩ := List.getLast?_eq_some_iff.1 hl
    have h1 := (hL p (hp ▸ List.prefix_append _ _)).1
    rw [hp] at he
    simp [List.count_append, hxy] at he
    omega
  rcases a with - | ⟨u, a⟩
  · simpa using hch
  rcases b with - | ⟨v, b⟩
  · simpa using hch
  obtain ⟨h1, h2, -⟩ := List.isChain_append.1 hch
  refine List.isChain_append.2 ⟨h2, h1, fun s hs t ht e => ?_⟩
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ht
  subst ht e
  have hlast : (s :: a ++ v :: b).getLast? = some s := by
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    exact hs
  have hu : s = x ∨ s = y := hmem s (by simp)
  rcases hu with e | e <;> rw [e] at hmem hch hcount hlast
  · exact last _ x y hxy hmem hch hcount hlast
  · exact last _ y x hxy.symm (fun z hz => (hmem z hz).symm) hch hcount.symm hlast

/-- The order of first occurrences in a suitable representing word of `S_1(3,5)`
satisfies the input clauses of the refutation, apart from the symmetry ones. -/
theorem exists_order (h : WordRepresentable graph80) : ∃ f, Order f := by
  obtain ⟨w, c, hw, hc⟩ := exists_uniform h
  obtain ⟨a, b, hab⟩ := List.append_of_mem (hw.1 1)
  have hrot : Represents graph80 ((1 :: b) ++ a) := by
    have hmem : ∀ v, v ∈ (1 :: b) ++ a ↔ v ∈ a ++ 1 :: b := fun v => by
      simp only [List.mem_append, or_comm]
    refine ⟨fun v => (hmem v).2 (hab ▸ hw.1 v), fun x y hxy => ?_⟩
    have hf : ∀ l : List (Fin 80), ∀ z ∈ l.filter (fun z => z = x ∨ z = y), z = x ∨ z = y :=
      fun l z hz => by simpa using (List.mem_filter.1 hz).2
    have hcnt : ∀ l : List (Fin 80), l.Perm w →
        (l.filter fun z => z = x ∨ z = y).count x =
          (l.filter fun z => z = x ∨ z = y).count y := fun l hl => by
      rw [List.count_filter (by simp), List.count_filter (by simp), hl.count_eq, hl.count_eq,
        hc, hc]
    rw [hw.2 x y hxy, hab, List.filter_append, List.filter_append]
    constructor
    · intro h
      refine isChain_rotate hxy (by rw [← List.filter_append]; exact hf _) h ?_
      rw [← List.filter_append]
      exact hcnt _ (hab ▸ .refl _)
    · intro h
      refine isChain_rotate hxy (by rw [← List.filter_append]; exact hf _) h ?_
      rw [← List.filter_append]
      exact hcnt _ (hab ▸ List.perm_append_comm)
  set w' := (1 :: b) ++ a with hw'
  have hD := semiTransitive_of_represents hrot
  let f : ℕ → ℕ := fun i => if h : i < 80 then w'.idxOf ⟨i, h⟩ else 0
  have fval : ∀ i : Fin 80, f i.val = w'.idxOf i := fun i => by
    simp only [f, dite_eq_left i.isLt, Fin.eta]
  have inj : ∀ i j, i < 80 → j < 80 → f i = f j → i = j := by
    intro i j hi hj e
    rw [fval ⟨i, hi⟩, fval ⟨j, hj⟩] at e
    exact congrArg Fin.val ((List.idxOf_inj (hrot.1 _)).1 e)
  have bound : ∀ i j, adjN i j = true → i < 80 ∧ j < 80 := fun i j h => by
    simp only [adjN, Bool.and_eq_true, Nat.blt_eq] at h
    exact h.1.1
  refine ⟨f, inj, fun y hy => ?_, fun p hp x y hx hy hxy => ?_⟩
  · have hy80 := (bound _ _ hy).2
    have e1 : f 1 = 0 := by
      show f (1 : Fin 80).val = 0
      rw [fval 1, hw', List.cons_append, List.idxOf_cons_self]
    have : f 1 ≠ f y := fun e => by
      have := inj 1 y (by omega) hy80 e
      subst this
      revert hy
      decide
    omega
  · have hx80 := (bound _ _ hxy).1
    have hp80 : ∀ z ∈ p, z < 80 := by
      refine List.IsChain.induction (· < 80) p hp (fun _ _ h _ => (bound _ _ h.1).2) fun hne => ?_
      rw [List.head?_eq_some_head hne, Option.some.injEq] at hx
      rw [hx]
      exact hx80
    let g : ℕ → Fin 80 := fun i => if h : i < 80 then ⟨i, h⟩ else 0
    have gval : ∀ z ∈ p, (g z).val = z := fun z hz => by simp only [g, dite_eq_left (hp80 z hz)]
    have hmap : (p.map g).map Fin.val = p := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id p]
      exact List.map_congr_left gval
    have hch : (p.map g).IsChain fun a b => graph80.Adj a b ∧ w'.idxOf a < w'.idxOf b := by
      rw [List.isChain_map]
      refine hp.imp_of_mem_imp fun a b ha hb h => ?_
      refine ⟨?_, ?_⟩
      · show adjN (g a).val (g b).val = true
        rw [gval a ha, gval b hb]
        exact h.1
      · rw [← fval, ← fval, gval a ha, gval b hb]
        exact h.2
    have hxp : x ∈ p := List.mem_of_head? hx
    have hyp : y ∈ p := List.mem_of_getLast? hy
    have harc : graph80.Adj (g x) (g y) ∧ w'.idxOf (g x) < w'.idxOf (g y) := by
      have hadj : graph80.Adj (g x) (g y) := by
        show adjN (g x).val (g y).val = true
        rw [gval x hxp, gval y hyp]
        exact hxy
      refine ⟨hadj, ?_⟩
      have htr : IsTrans (Fin 80) fun a b => w'.idxOf a < w'.idxOf b :=
        ⟨fun _ _ _ => Nat.lt_trans⟩
      have hpw := List.isChain_iff_pairwise.1 (hch.imp fun _ _ h => h.2)
      cases e : p.map g with
      | nil => simp [List.map_eq_nil_iff.1 e] at hx
      | cons s t =>
        have hs : (p.map g).head? = some (g x) := by rw [List.head?_map, hx]; rfl
        have hl : (p.map g).getLast? = some (g y) := by rw [List.getLast?_map, hy]; rfl
        rw [e] at hs hl hpw
        obtain rfl : s = g x := Option.some.inj hs
        rcases List.mem_cons.1 (List.mem_of_getLast? hl) with h | h
        · exact absurd (h ▸ hadj) (graph80.irrefl)
        · exact (List.pairwise_cons.1 hpw).1 _ h
    have := hD.shortcutFree (p.map g) hch (g x) (g y) (by rw [List.head?_map, hx]; rfl)
      (by rw [List.getLast?_map, hy]; rfl) harc
    refine (List.pairwise_map.1 this).imp_of_mem fun {a b} ha hb h => ?_
    have h' : adjN (g a).val (g b).val = true := h.1
    rwa [gval a ha, gval b hb] at h'

/-! ### The symmetries fixing the word `012` -/

/-- The number of the word `abc`. -/
def enc (a b c : ℕ) : ℕ :=
  16 * a + 4 * (if a < b then b - 1 else b) + (if b < c then c - 1 else c)

/-- Exchange the letters `3` and `4`. -/
def s34 (a : ℕ) : ℕ := if a = 3 then 4 else if a = 4 then 3 else a

/-- Exchange the letters `0` and `2`. -/
def s02 (a : ℕ) : ℕ := if a = 0 then 2 else if a = 2 then 0 else a

/-- The four automorphisms of `S_1(3,5)` fixing `012`: exchange `3` and `4`, or
reverse the word and exchange `0` and `2`, or both. -/
def sym (g : Fin 4) (i : ℕ) : ℕ :=
  if i < 80 then
    match g with
    | 0 => i
    | 1 => enc (s34 (c1 i)) (s34 (c2 i)) (s34 (c3 i))
    | 2 => enc (s02 (c3 i)) (s02 (c2 i)) (s02 (c1 i))
    | 3 => enc (s02 (s34 (c3 i))) (s02 (s34 (c2 i))) (s02 (s34 (c1 i)))
  else i

/-- Composition of the four symmetries. -/
def mul (a b : Fin 4) : Fin 4 := ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] a b

theorem sym_table : ∀ g : Fin 4, ∀ i < 80, sym g i < 80 ∧ ∀ j < 80,
    adjN (sym g i) (sym g j) = adjN i j := by decide +kernel

theorem sym_mul : ∀ a b : Fin 4, ∀ i < 80, sym a (sym b i) = sym (mul a b) i := by decide +kernel

theorem sym_invol : ∀ g : Fin 4, ∀ i < 80, sym g (sym g i) = i := by decide +kernel

theorem sym_adjN (g : Fin 4) (i j : ℕ) : adjN (sym g i) (sym g j) = adjN i j := by
  have out : ∀ i, ¬ i < 80 → sym g i = i := fun i h => ite_eq_right h
  have no : ∀ i j, ¬ (i < 80 ∧ j < 80) → adjN i j = false := by
    intro i j h
    rw [Bool.eq_false_iff]
    intro e
    simp only [adjN, Bool.and_eq_true, Nat.blt_eq] at e
    exact h e.1.1
  have iff : ∀ i, sym g i < 80 ↔ i < 80 := fun i => by
    rcases Nat.lt_or_ge i 80 with h | h
    · exact iff_of_true (sym_table g i h).1 h
    · rw [out i (by omega)]
  by_cases h : i < 80 ∧ j < 80
  · exact (sym_table g i h.1).2 j h.2
  · rw [no i j h, no _ _ (by rwa [iff, iff])]

theorem Order.comp_sym {f : ℕ → ℕ} (ho : Order f) (g : Fin 4) : Order (f ∘ sym g) := by
  refine ⟨fun i j hi hj e => ?_, fun y hy => ?_, fun p hp a b ha hb hab => ?_⟩
  · have := ho.inj _ _ (sym_table g i hi).1 (sym_table g j hj).1 e
    rw [← sym_invol g i hi, ← sym_invol g j hj, this]
  · have h1 : sym g 1 = 1 := by revert g; decide +kernel
    show f (sym g 1) < f (sym g y)
    rw [h1]
    refine ho.source _ ?_
    have := sym_adjN g 1 y
    rw [h1] at this
    rwa [this]
  · have hch : (p.map (sym g)).IsChain (Arc f) := by
      rw [List.isChain_map]
      exact hp.imp fun x y h => ⟨(sym_adjN g x y).trans h.1, h.2⟩
    have := ho.semi _ hch (sym g a) (sym g b) (by rw [List.head?_map, ha]; rfl)
      (by rw [List.getLast?_map, hb]; rfl) ((sym_adjN g a b).trans hab)
    exact (List.pairwise_map.1 this).imp fun {x y} h => (sym_adjN g x y).symm.trans h

instance (f : ℕ → ℕ) (k : ℕ) : Decidable (val f k) := inferInstanceAs (Decidable (_ ∧ _))

/-- The value of three literals, read as a binary number. -/
def score (f : ℕ → ℕ) (a b c : ℕ) : ℕ :=
  (if val f a then 4 else 0) + (if val f b then 2 else 0) + (if val f c then 1 else 0)

theorem score_sym (f : ℕ → ℕ) (g : Fin 4) {a b c a' b' c' : ℕ}
    (ha : val (f ∘ sym g) a ↔ val f a') (hb : val (f ∘ sym g) b ↔ val f b')
    (hc : val (f ∘ sym g) c ↔ val f c') : score (f ∘ sym g) a b c = score f a' b' c' := by
  simp only [score, ha, hb, hc]

theorem val_sym (f : ℕ → ℕ) (g : Fin 4) {a a' : ℕ} (ha : a < 620) (ha' : a' < 620)
    (h1 : tl a' = sym g (tl a)) (h2 : hd a' = sym g (hd a)) :
    val (f ∘ sym g) a ↔ val f a' := by
  simp only [val, ha, ha', h1, h2, Function.comp]

/-- The symmetry-breaking clauses of the database. -/
def symClauses : List (List ℕ) :=
  [[439, 440], [71, 440], [441, 71, 278, 437], [440, 70, 278, 437], [441, 71, 437, 279, 274, 64],
    [69, 440], [441, 69, 276, 437], [441, 69, 437, 277, 274, 64], [440, 68, 436, 276, 274, 64]]

/-- **Proposition 3**, on vertex numbers: the refutation. -/
theorem not_wordRepresentable_graph80 : ¬ WordRepresentable graph80 := by
  intro h
  obtain ⟨f₀, h₀⟩ := exists_order h
  -- among the four symmetric orders take one whose three chosen literals are largest
  obtain ⟨g₀, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
    (fun g => score (f₀ ∘ sym g) 440 437 64) Finset.univ_nonempty
  set f := f₀ ∘ sym g₀ with hf
  have ho : Order f := h₀.comp_sym g₀
  have hbest : ∀ g, score (f ∘ sym g) 440 437 64 ≤ score f 440 437 64 := by
    intro g
    have e : ∀ i < 80, (f ∘ sym g) i = (f₀ ∘ sym (mul g₀ g)) i := fun i hi => by
      simp only [hf, Function.comp, sym_mul g₀ g i hi]
    have ev : ∀ k < 620, val (f ∘ sym g) k ↔ val (f₀ ∘ sym (mul g₀ g)) k := by
      intro k hk
      have hadj := (ends_spec k hk).1
      simp only [adjN, Bool.and_eq_true, Nat.blt_eq] at hadj
      simp only [val, e _ hadj.1.1.1, e _ hadj.1.1.2]
    have : score (f ∘ sym g) 440 437 64 = score (f₀ ∘ sym (mul g₀ g)) 440 437 64 := by
      simp only [score, ev 440 (by omega), ev 437 (by omega), ev 64 (by omega)]
    rw [this]
    exact hmax _ (Finset.mem_univ _)
  have h1 := hbest 1
  have h2 := hbest 2
  have h3 := hbest 3
  rw [score_sym f 1 (a' := 438) (b' := 435) (c' := 64)] at h1
  rotate_left
  iterate 3
    exact val_sym f 1 (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  rw [score_sym f 2 (a' := 70) (b' := 279) (c' := 275)] at h2
  rotate_left
  iterate 3
    exact val_sym f 2 (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  rw [score_sym f 3 (a' := 68) (b' := 277) (c' := 275)] at h3
  rotate_left
  iterate 3
    exact val_sym f 3 (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  have neg : ∀ k < 620, val f (k ^^^ 1) ↔ ¬ val f k := fun k hk =>
    ⟨fun h h' => val_asymm h' h, val_total ho.inj hk⟩
  have n438 : val f 439 ↔ ¬ val f 438 := neg 438 (by omega)
  have n440 : val f 441 ↔ ¬ val f 440 := neg 440 (by omega)
  have n70 : val f 71 ↔ ¬ val f 70 := neg 70 (by omega)
  have n279 : val f 278 ↔ ¬ val f 279 := neg 279 (by omega)
  have n275 : val f 274 ↔ ¬ val f 275 := neg 275 (by omega)
  have n68 : val f 69 ↔ ¬ val f 68 := neg 68 (by omega)
  have n277 : val f 276 ↔ ¬ val f 277 := neg 277 (by omega)
  have n437 : val f 436 ↔ ¬ val f 437 := neg 437 (by omega)
  -- the symmetry-breaking clauses of the database
  refine no_order ho fun j hj hj' => ?_
  have hlits : lits (db.get j) 64 ∈ symClauses := by
    have : ∀ t < 9, lits (db.get (ncyc + t)) 64 ∈ symClauses := by decide +kernel
    have e : nin = ncyc + 9 := by decide +kernel
    have := this (j - ncyc) (by omega)
    rwa [Nat.add_sub_cancel' hj] at this
  unfold Holds
  by_contra hD
  have no : ∀ k ∈ lits (db.get j) 64, ¬ val f k := fun k hk hv => hD ⟨k, hk, hv⟩
  revert no
  generalize lits (db.get j) 64 = c at hlits
  intro no
  simp only [symClauses, List.mem_cons, List.not_mem_nil, or_false] at hlits
  rcases hlits with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.forall_mem_cons, n438, n440, n70, n279, n275, n68, n277, n437,
      not_not] at no <;>
    simp only [score, no, ite_true, ite_false] at h1 h2 h3 <;>
    split_ifs at h1 h2 h3 <;> omega

/-! ## Words of length three: the equivalence -/

/-- **Theorem 2.** For `m ≥ 1` the graph `S_m(3,k)` is word-representable if and
only if `k ≤ 4m`. -/
theorem restricted_three_wordRepresentable_iff {m k : ℕ} (hm : 1 ≤ m) :
    WordRepresentable (restricted m 3 k) ↔ k ≤ 4 * m := by
  refine ⟨fun h => ?_, restricted_three_wordRepresentable hm⟩
  by_contra hk
  -- the letters `0, m, 2m, 3m, 4m` induce a copy of `S_1(3,5)`
  have digits : ∀ i : Fin 80, c1 i < 5 ∧ c2 i < 5 ∧ c3 i < 5 ∧ c1 i ≠ c2 i ∧ c2 i ≠ c3 i := by
    decide +kernel
  have inj : ∀ i j : Fin 80, c1 i = c1 j → c2 i = c2 j → c3 i = c3 j → i = j := by
    decide +kernel
  have lt : ∀ c < 5, m * c < k := fun c hc => by
    have := Nat.mul_le_mul_left m (Nat.le_of_lt_succ hc)
    omega
  have far : ∀ a b : ℕ, a ≠ b → m ≤ Nat.dist (m * a) (m * b) := fun a b hab => by
    rw [Nat.dist_mul_left]
    exact Nat.le_mul_of_pos_right m (Nat.dist_pos_of_ne hab)
  let e : Fin 80 → Word m 3 k := fun i =>
    ⟨![⟨m * c1 i, lt _ (digits i).1⟩, ⟨m * c2 i, lt _ (digits i).2.1⟩,
        ⟨m * c3 i, lt _ (digits i).2.2.1⟩], fun a b hab => by
      have : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 2 := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact far _ _ (digits i).2.2.2.1
      · exact far _ _ (digits i).2.2.2.2⟩
  have cancel : ∀ a b : ℕ, m * a = m * b ↔ a = b := fun a b =>
    ⟨Nat.eq_of_mul_eq_mul_left hm, congrArg _⟩
  have einj : Function.Injective e := by
    intro i j h
    have h' := congrArg Subtype.val h
    have h0 : m * c1 i = m * c1 j := congrArg Fin.val (congrFun h' 0)
    have h1 : m * c2 i = m * c2 j := congrArg Fin.val (congrFun h' 1)
    have h2 : m * c3 i = m * c3 j := congrArg Fin.val (congrFun h' 2)
    exact inj i j ((cancel _ _).1 h0) ((cancel _ _).1 h1) ((cancel _ _).1 h2)
  have shift : ∀ i j : Fin 80, Shift (e i).1 (e j).1 ↔ c2 i = c1 j ∧ c3 i = c2 j := by
    intro i j
    constructor
    · intro h
      have h0 : m * c1 j = m * c2 i := congrArg Fin.val (h 0 1 rfl)
      have h1 : m * c2 j = m * c3 i := congrArg Fin.val (h 1 2 rfl)
      exact ⟨((cancel _ _).1 h0).symm, ((cancel _ _).1 h1).symm⟩
    · rintro ⟨h0, h1⟩ a b hab
      have : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 2 := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Fin.ext (congrArg (m * ·) h0.symm)
      · exact Fin.ext (congrArg (m * ·) h1.symm)
  have hG : (restricted m 3 k).comap e = graph80 := by
    ext i j
    show (e i).1 ≠ (e j).1 ∧ (Shift (e i).1 (e j).1 ∨ Shift (e j).1 (e i).1) ↔ adjN i j = true
    have hi : Nat.blt i.val 80 = true := by simp
    have hj : Nat.blt j.val 80 = true := by simp
    have hne : (!Nat.beq i.val j.val) = true ↔ i ≠ j := by
      rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq, Ne, Fin.val_inj]
    have einj' : Function.Injective fun i => (e i).1 := Subtype.val_injective.comp einj
    rw [shift, shift, show ((e i).1 ≠ (e j).1) = (i ≠ j) from propext einj'.ne_iff]
    simp only [adjN, hi, hj, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true, hne, Nat.beq_eq]
  exact not_wordRepresentable_graph80 (hG ▸ h.comap e)

/-- **Proposition 3.** `S_1(3,5)` has no semi-transitive orientation. -/
theorem not_semiTransitive_one_three_five :
    ¬ ∃ D, SemiTransitive (restricted 1 3 5) D := by
  rw [← wordRepresentable_iff_semiTransitive,
    restricted_three_wordRepresentable_iff le_rfl]
  omega

end SimplifiedDeBruijn