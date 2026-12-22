import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# Disjoint unions of Lagrangian-perfect hypergraphs: definitions and the clique bound

The notions of uniform hypergraph, Lagrangian and Lagrangian density agree with those of the
module `YanPengSparsePerfection`, except that patterns live on an arbitrary finite type
instead of `Fin t`.  The clique bound and the facts on `dval` follow that module.
-/

open Finset

set_option linter.unusedSectionVars false

namespace YanPengDisjointUnions

section Defs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An `r`-graph: every edge has exactly `r` vertices. -/
def IsUniform {V : Type*} (r : ℕ) (G : Finset (Finset V)) : Prop := ∀ e ∈ G, e.card = r

/-- The probability simplex of weightings of `V`. -/
def simplex (V : Type*) [Fintype V] : Set (V → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- The normalized Lagrangian polynomial `r! ∑_{e ∈ G} ∏_{i ∈ e} x_i`. -/
noncomputable def lagPoly (r : ℕ) (G : Finset (Finset V)) (x : V → ℝ) : ℝ :=
  (r.factorial : ℝ) * ∑ e ∈ G, ∏ i ∈ e, x i

/-- The (normalized) Lagrangian `r! λ(G)`: the supremum over the simplex. -/
noncomputable def lagrangian (r : ℕ) (G : Finset (Finset V)) : ℝ :=
  sSup (lagPoly r G '' simplex V)

/-- `F` embeds in `G`: an injection of all the vertices mapping edges to edges. -/
def Embeds {α : Type*} (F : Finset (Finset α)) (G : Finset (Finset V)) : Prop :=
  ∃ φ : α → V, Function.Injective φ ∧ ∀ e ∈ F, e.image φ ∈ G

/-- The link probability at `i`. -/
noncomputable def link (r : ℕ) (G : Finset (Finset V)) (i : V) (x : V → ℝ) : ℝ :=
  ((r - 1).factorial : ℝ) * ∑ e ∈ G.filter (fun e => i ∈ e), ∏ k ∈ e.erase i, x k

end Defs

/-- The complete `r`-graph on `n` vertices. -/
def complete (r n : ℕ) : Finset (Finset (Fin n)) := powersetCard r univ

/-- The Lagrangian density `π_λ(F)`: the supremum of `r! λ(G)` over all `F`-free finite
`r`-graphs `G`. -/
noncomputable def lagrangianDensity {α : Type*} (r : ℕ) (F : Finset (Finset α)) : ℝ :=
  sSup {l : ℝ | ∃ (n : ℕ) (G : Finset (Finset (Fin n))), IsUniform r G ∧ ¬ Embeds F G ∧
    lagrangian r G = l}

/-- `F` is Lagrangian-perfect: `π_λ(F) = r! λ(K^r_{t-1})`, where `t` is the number of vertices
of `F` (isolated vertices included). -/
def IsLagrangianPerfect {α : Type*} [Fintype α] (r : ℕ) (F : Finset (Finset α)) : Prop :=
  lagrangianDensity r F = lagrangian r (complete r (Fintype.card α - 1))

/-- The disjoint union of two hypergraphs, on the disjoint sum of the vertex types. -/
def disjointUnion {α β : Type*} [DecidableEq α] [DecidableEq β] (F₁ : Finset (Finset α))
    (F₂ : Finset (Finset β)) : Finset (Finset (α ⊕ β)) :=
  F₁.image (fun e => e.map Function.Embedding.inl) ∪
    F₂.image (fun e => e.map Function.Embedding.inr)

/-- `d_q = (q)_r / q^r`. -/
noncomputable def dval (r q : ℕ) : ℝ := (q.descFactorial r : ℝ) / (q : ℝ) ^ r

section Sym

variable {V : Type*} [DecidableEq V]

/-! ## Elementary symmetric sums and the clique bound -/

/-- `e_k` over a finite set. -/
noncomputable def esym (k : ℕ) (S : Finset V) (x : V → ℝ) : ℝ :=
  ∑ T ∈ powersetCard k S, ∏ i ∈ T, x i

theorem esym_insert (k : ℕ) {a : V} {S : Finset V} (ha : a ∉ S) (x : V → ℝ) :
    esym (k + 1) (insert a S) x = esym (k + 1) S x + x a * esym k S x := by
  unfold esym
  rw [powersetCard_succ_insert ha, sum_union, sum_image, mul_sum]
  · congr 1
    refine sum_congr rfl fun T hT => ?_
    have : a ∉ T := fun h => ha ((mem_powersetCard.1 hT).1 h)
    rw [prod_insert this]
  · intro T hT U hU h
    have hT' : a ∉ T := fun h => ha ((mem_powersetCard.1 hT).1 h)
    have hU' : a ∉ U := fun h => ha ((mem_powersetCard.1 hU).1 h)
    rw [← erase_insert hT', ← erase_insert hU']
    exact congrArg (fun s => s.erase a) h
  · rw [disjoint_left]
    intro T hT hT2
    obtain ⟨U, _, rfl⟩ := mem_image.1 hT2
    exact ha ((mem_powersetCard.1 hT).1 (mem_insert_self a U))

theorem esym_congr (k : ℕ) (S : Finset V) {x y : V → ℝ} (h : ∀ i ∈ S, x i = y i) :
    esym k S x = esym k S y := by
  unfold esym
  exact sum_congr rfl fun T hT => prod_congr rfl fun i hi => h i ((mem_powersetCard.1 hT).1 hi)

theorem esym_nonneg (k : ℕ) (S : Finset V) {x : V → ℝ} (h : ∀ i ∈ S, 0 ≤ x i) :
    0 ≤ esym k S x :=
  sum_nonneg fun _ hT => prod_nonneg fun i hi => h i ((mem_powersetCard.1 hT).1 hi)

theorem esym_two (m : ℕ) {i j : V} {U : Finset V} (hij : i ≠ j) (hi : i ∉ U) (hj : j ∉ U)
    (x : V → ℝ) :
    esym (m + 2) (insert i (insert j U)) x = esym (m + 2) U x + (x i + x j) * esym (m + 1) U x +
      x i * x j * esym m U x := by
  have hi' : i ∉ insert j U := by simp [hij, hi]
  rw [esym_insert (m + 1) hi', esym_insert (m + 1) hj, esym_insert m hj]
  ring

theorem esym_le_uniform_aux (m : ℕ) (S : Finset V) (hs : 0 < S.card) :
    ∀ (n : ℕ) (x : V → ℝ), (S.filter (fun i => x i ≠ 1 / S.card)).card = n →
      (∀ i ∈ S, 0 ≤ x i) → ∑ i ∈ S, x i = 1 →
      esym (m + 2) S x ≤ esym (m + 2) S (fun _ => 1 / (S.card : ℝ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hn hx hsum
  set u : ℝ := 1 / (S.card : ℝ) with hu
  have hsu : (S.card : ℝ) * u = 1 := by rw [hu]; field_simp
  by_cases h0 : n = 0
  · subst h0
    apply le_of_eq
    apply esym_congr
    intro i hi
    by_contra hne
    have : i ∈ S.filter (fun i => x i ≠ u) := mem_filter.2 ⟨hi, hne⟩
    rw [card_eq_zero.1 hn] at this
    exact notMem_empty i this
  · obtain ⟨i₀, hi₀⟩ : (S.filter (fun i => x i ≠ u)).Nonempty := by
      rw [← card_pos, hn]; omega
    rw [mem_filter] at hi₀
    have hsumu : ∑ i ∈ S, u = 1 := by rw [sum_const, nsmul_eq_mul, hsu]
    obtain ⟨i, hiS, hiu⟩ : ∃ i ∈ S, u < x i := by
      by_contra hc
      push Not at hc
      have hlt : ∑ i ∈ S, x i < ∑ i ∈ S, u := by
        apply sum_lt_sum hc
        exact ⟨i₀, hi₀.1, lt_of_le_of_ne (hc i₀ hi₀.1) hi₀.2⟩
      linarith
    obtain ⟨j, hjS, hju⟩ : ∃ j ∈ S, x j < u := by
      by_contra hc
      push Not at hc
      have hlt : ∑ i ∈ S, u < ∑ i ∈ S, x i := by
        apply sum_lt_sum hc
        exact ⟨i₀, hi₀.1, lt_of_le_of_ne (hc i₀ hi₀.1) (Ne.symm hi₀.2)⟩
      linarith
    have hij : i ≠ j := by rintro rfl; linarith
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (x i - u) (u - x j) := ⟨_, rfl⟩
    have hδpos : 0 < δ := hδ ▸ lt_min (by linarith) (by linarith)
    have hδ1 : δ ≤ x i - u := hδ ▸ min_le_left _ _
    have hδ2 : δ ≤ u - x j := hδ ▸ min_le_right _ _
    obtain ⟨y, hy⟩ : ∃ y : V → ℝ,
        y = fun l => if l = i then x i - δ else if l = j then x j + δ else x l := ⟨_, rfl⟩
    have hyi : y i = x i - δ := by rw [hy]; simp only [↓reduceIte]
    have hyj : y j = x j + δ := by rw [hy]; simp only [hij.symm, ↓reduceIte]
    have hyl : ∀ l, l ≠ i → l ≠ j → y l = x l := fun l h1 h2 => by rw [hy]; simp only [h1, h2, ↓reduceIte]
    have hupos : 0 < u := by
      have hc : (0:ℝ) < S.card := by exact_mod_cast hs
      by_contra hneg
      have : (S.card : ℝ) * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le (not_lt.1 hneg)
      linarith
    have hy0 : ∀ l ∈ S, 0 ≤ y l := by
      intro l hl
      by_cases h1 : l = i
      · subst h1; rw [hyi]; linarith
      by_cases h2 : l = j
      · subst h2; rw [hyj]; linarith [hx l hl]
      rw [hyl l h1 h2]; exact hx l hl
    -- decomposition
    set U := (S.erase i).erase j with hU
    have hjU : j ∉ U := by simp [hU]
    have hiU : i ∉ U := by simp [hU]
    have hSU : S = insert i (insert j U) := by
      rw [hU, insert_erase (mem_erase.2 ⟨Ne.symm hij, hjS⟩), insert_erase hiS]
    have hagree : ∀ l ∈ U, x l = y l := by
      intro l hl
      have h1 : l ≠ i := by rintro rfl; exact hiU hl
      have h2 : l ≠ j := by rintro rfl; exact hjU hl
      rw [hyl l h1 h2]
    have hsumy : ∑ l ∈ S, y l = 1 := by
      rw [hSU] at hsum ⊢
      rw [sum_insert (by simp [hij, hiU]), sum_insert hjU] at hsum ⊢
      rw [hyi, hyj, ← sum_congr rfl hagree]
      linarith
    have hcmp : esym (m + 2) S x ≤ esym (m + 2) S y := by
      rw [hSU, esym_two m hij hiU hjU, esym_two m hij hiU hjU, esym_congr (m + 2) U hagree,
        esym_congr (m + 1) U hagree, esym_congr m U hagree, hyi, hyj]
      have hE : 0 ≤ esym m U y := by
        apply esym_nonneg
        intro l hl
        rw [← hagree l hl]
        exact hx l (by rw [hSU]; exact mem_insert_of_mem (mem_insert_of_mem hl))
      have : x i * x j ≤ (x i - δ) * (x j + δ) := by nlinarith
      nlinarith
    -- fewer non-uniform coordinates
    have hsub : S.filter (fun l => y l ≠ u) ⊂ S.filter (fun l => x l ≠ u) := by
      rw [Finset.ssubset_iff_subset_ne]
      constructor
      · intro l hl
        rw [mem_filter] at hl ⊢
        refine ⟨hl.1, ?_⟩
        by_cases h1 : l = i
        · subst h1; exact ne_of_gt hiu
        by_cases h2 : l = j
        · subst h2; exact ne_of_lt hju
        rw [← hyl l h1 h2]; exact hl.2
      · intro heq
        rcases le_total (x i - u) (u - x j) with hc | hc
        · have : y i = u := by rw [hyi, hδ, min_eq_left hc]; ring
          have hmem : i ∈ S.filter (fun l => x l ≠ u) := mem_filter.2 ⟨hiS, ne_of_gt hiu⟩
          rw [← heq, mem_filter] at hmem
          exact hmem.2 this
        · have : y j = u := by rw [hyj, hδ, min_eq_right hc]; ring
          have hmem : j ∈ S.filter (fun l => x l ≠ u) := mem_filter.2 ⟨hjS, ne_of_lt hju⟩
          rw [← heq, mem_filter] at hmem
          exact hmem.2 this
    have hlt := card_lt_card hsub
    rw [hn] at hlt
    exact hcmp.trans (ih _ hlt y rfl hy0 hsumy)

theorem esym_uniform (k : ℕ) (S : Finset V) (u : ℝ) :
    esym k S (fun _ => u) = (S.card.choose k : ℝ) * u ^ k := by
  unfold esym
  rw [sum_congr rfl (g := fun _ => u ^ k), sum_const, card_powersetCard, nsmul_eq_mul]
  intro T hT
  rw [prod_const, (mem_powersetCard.1 hT).2]

variable [Fintype V]

/-- Maclaurin-type clique bound: `r! e_r(x) ≤ d_s` for a weighting supported on `s` vertices. -/
theorem clique_bound {r : ℕ} (hr : 2 ≤ r) {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (hsum : ∑ v, x v = 1) :
    (r.factorial : ℝ) * ∑ T ∈ powersetCard r (univ : Finset V), ∏ i ∈ T, x i ≤
      dval r (univ.filter (fun i => 0 < x i)).card := by
  set S := univ.filter (fun i => 0 < x i) with hS
  have hoff : ∀ i, i ∉ S → x i = 0 := by
    intro i hi
    rw [hS, mem_filter] at hi
    push Not at hi
    exact le_antisymm (hi (mem_univ i)) (hx i)
  have hsumS : ∑ i ∈ S, x i = 1 := by
    rw [← hsum]
    exact sum_subset (subset_univ S) (fun i _ hi => hoff i hi)
  have hspos : 0 < S.card := by
    rw [card_pos]
    by_contra hc
    rw [not_nonempty_iff_eq_empty] at hc
    rw [hc, sum_empty] at hsumS
    exact zero_ne_one hsumS
  have hsub : ∑ T ∈ powersetCard r (univ : Finset V), ∏ i ∈ T, x i = esym r S x := by
    unfold esym
    symm
    apply sum_subset (powersetCard_mono (subset_univ S))
    intro T hT hTS
    rw [mem_powersetCard] at hT hTS
    have : ¬ T ⊆ S := fun h => hTS ⟨h, hT.2⟩
    obtain ⟨l, hlT, hlS⟩ := not_subset.1 this
    exact prod_eq_zero hlT (hoff l hlS)
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
  rw [hsub]
  have hmac := esym_le_uniform_aux m S hspos _ x rfl (fun i _ => hx i) hsumS
  rw [esym_uniform] at hmac
  unfold dval
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  calc ((m + 2).factorial : ℝ) * esym (m + 2) S x
      ≤ ((m + 2).factorial : ℝ) * ((S.card.choose (m + 2) : ℝ) * (1 / (S.card : ℝ)) ^ (m + 2)) := by
        gcongr
    _ = ((m + 2).factorial : ℝ) * (S.card.choose (m + 2) : ℝ) / (S.card : ℝ) ^ (m + 2) := by
        rw [div_pow, one_pow]; ring

theorem lagPoly_le_complete {r : ℕ} {G : Finset (Finset V)} (hG : IsUniform r G) {x : V → ℝ}
    (hx : ∀ i, 0 ≤ x i) :
    lagPoly r G x ≤ (r.factorial : ℝ) * ∑ T ∈ powersetCard r (univ : Finset V), ∏ i ∈ T, x i := by
  unfold lagPoly
  gcongr
  · intro T _ _; exact prod_nonneg fun i _ => hx i
  · intro e he; rw [mem_powersetCard]; exact ⟨subset_univ _, hG e he⟩

end Sym

/-! ## The numbers `d_q` -/

theorem dval_eq_zero {r q : ℕ} (h : q < r) : dval r q = 0 := by
  unfold dval; rw [Nat.descFactorial_eq_zero_iff_lt.2 h]; simp

theorem dval_eq_prod {r q : ℕ} (h : r ≤ q) (hq : 0 < q) :
    dval r q = ∏ i ∈ range r, (1 - (i : ℝ) / q) := by
  unfold dval
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod,
    show ((q : ℝ)) ^ r = ∏ _i ∈ range r, (q : ℝ) by rw [prod_const, card_range]]
  · rw [← prod_div_distrib]
    refine prod_congr rfl fun i hi => ?_
    have hi' : i ≤ q := by have := mem_range.1 hi; omega
    rw [Nat.cast_sub hi']
    have : (q : ℝ) ≠ 0 := by positivity
    field_simp

theorem prod_one_sub_ge (s : Finset ℕ) (a : ℕ → ℝ) (h0 : ∀ i ∈ s, 0 ≤ a i)
    (h1 : ∀ i ∈ s, a i ≤ 1) : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [sum_insert hb, prod_insert hb]
    have ih' := ih (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => h1 i (mem_insert_of_mem hi))
    have hP0 : 0 ≤ ∏ i ∈ s, (1 - a i) :=
      prod_nonneg fun i hi => by linarith [h1 i (mem_insert_of_mem hi)]
    have hP1 : ∏ i ∈ s, (1 - a i) ≤ 1 :=
      prod_le_one₀ (fun i hi => by linarith [h1 i (mem_insert_of_mem hi)])
        (fun i hi => by linarith [h0 i (mem_insert_of_mem hi)])
    have ha0 := h0 b (mem_insert_self b s)
    nlinarith

theorem sum_range_cast (r : ℕ) : ∑ i ∈ range r, (i : ℝ) = (r : ℝ) * (r - 1) / 2 := by
  induction r with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

theorem one_sub_dval_le {r q : ℕ} (h : r ≤ q) (hq : 0 < q) :
    1 - dval r q ≤ (r : ℝ) * (r - 1) / 2 / q := by
  rw [dval_eq_prod h hq]
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have := prod_one_sub_ge (range r) (fun i => (i : ℝ) / q) (fun i _ => by positivity)
    (fun i hi => by
      rw [div_le_one hqr]
      have := mem_range.1 hi
      exact_mod_cast (by omega : i ≤ q))
  rw [← sum_div, sum_range_cast] at this
  linarith

theorem dval_nonneg (r q : ℕ) : 0 ≤ dval r q := by unfold dval; positivity

theorem dval_le_one {r q : ℕ} (hq : 0 < q) : dval r q ≤ 1 := by
  rcases lt_or_ge q r with h | h
  · rw [dval_eq_zero h]; norm_num
  · rw [dval_eq_prod h hq]
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    apply prod_le_one₀
    · intro i hi
      have : (i : ℝ) ≤ q := by have := mem_range.1 hi; exact_mod_cast (by omega : i ≤ q)
      rw [sub_nonneg, div_le_one hqr]; exact this
    · intro i _; have : 0 ≤ (i : ℝ) / q := by positivity
      linarith

theorem dval_mono {r q q' : ℕ} (hq : 0 < q) (hqq : q ≤ q') : dval r q ≤ dval r q' := by
  rcases lt_or_ge q r with h | h
  · rw [dval_eq_zero h]; exact dval_nonneg r q'
  · have hq' : 0 < q' := by omega
    rw [dval_eq_prod h hq, dval_eq_prod (h.trans hqq) hq']
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    have hqq' : (q : ℝ) ≤ q' := by exact_mod_cast hqq
    apply prod_le_prod₀
    · intro i hi
      have : (i : ℝ) ≤ q := by have := mem_range.1 hi; exact_mod_cast (by omega : i ≤ q)
      rw [sub_nonneg, div_le_one hqr]; exact this
    · intro i _
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have : (i : ℝ) / q' ≤ i / q := div_le_div_of_nonneg_left hi0 hqr hqq'
      linarith

end YanPengDisjointUnions
