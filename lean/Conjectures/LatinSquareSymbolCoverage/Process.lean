import Conjectures.LatinSquareSymbolCoverage.EdgeProb
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.List.GetD

/-!
# The successive random matchings

Starting from a bipartite graph, choose a uniform perfect matching of what is left, delete it,
and repeat.  `Ex k H f` is the expectation of `f` over `k` such steps.
-/

namespace LatinSquareSymbolCoverage

open Finset

variable {n : ℕ}

/-- The pairs used by a matching. -/
def graphOf (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) := univ.image fun x => (x, σ x)

/-- Delete a matching. -/
def del (H : Finset (Fin n × Fin n)) (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  H \ graphOf σ

/-- What is left after deleting the matchings `l`. -/
def after (H : Finset (Fin n × Fin n)) (l : List (Equiv.Perm (Fin n))) : Finset (Fin n × Fin n) :=
  l.foldl del H

/-- Expectation over `k` successive uniform perfect matchings. -/
noncomputable def Ex : ℕ → Finset (Fin n × Fin n) → (List (Equiv.Perm (Fin n)) → ℝ) → ℝ
  | 0, _, f => f []
  | k + 1, H, f => (∑ σ ∈ PM H, Ex k (del H σ) fun l => f (σ :: l)) / (PM H).card

/-- Each matching is a perfect matching of what is left before it. -/
def IsPath : Finset (Fin n × Fin n) → List (Equiv.Perm (Fin n)) → Prop
  | _, [] => True
  | H, σ :: l => σ ∈ PM H ∧ IsPath (del H σ) l

/-- The sum of a step function along a sequence of matchings. -/
def along (h : Finset (Fin n × Fin n) → Equiv.Perm (Fin n) → ℝ) :
    Finset (Fin n × Fin n) → List (Equiv.Perm (Fin n)) → ℝ
  | _, [] => 0
  | H, σ :: l => h H σ + along h (del H σ) l

lemma mem_graphOf {σ : Equiv.Perm (Fin n)} {x y : Fin n} : (x, y) ∈ graphOf σ ↔ σ x = y := by
  simp [graphOf]

lemma Regular.del {H : Finset (Fin n × Fin n)} {d : ℕ} (hH : Regular H d)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ PM H) : Regular (del H σ) (d - 1) := by
  rw [mem_PM] at hσ
  constructor
  · intro x
    have : (univ.filter fun y => (x, y) ∈ LatinSquareSymbolCoverage.del H σ)
        = (univ.filter fun y => (x, y) ∈ H).erase (σ x) := by
      ext y
      simp only [LatinSquareSymbolCoverage.del, mem_filter, mem_univ, true_and, mem_sdiff,
        mem_graphOf, mem_erase]
      rw [and_comm, ne_comm]
    have hm : σ x ∈ univ.filter fun y => (x, y) ∈ H := mem_filter.2 ⟨mem_univ _, hσ x⟩
    rw [this, card_erase_of_mem hm, hH.row]
  · intro y
    have : (univ.filter fun x => (x, y) ∈ LatinSquareSymbolCoverage.del H σ)
        = (univ.filter fun x => (x, y) ∈ H).erase (σ.symm y) := by
      ext x
      simp only [LatinSquareSymbolCoverage.del, mem_filter, mem_univ, true_and, mem_sdiff,
        mem_graphOf, mem_erase]
      rw [and_comm, Ne, Equiv.eq_symm_apply]
    have hm : σ.symm y ∈ univ.filter fun x => (x, y) ∈ H := by
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      simpa using hσ (σ.symm y)
    rw [this, card_erase_of_mem hm, hH.col]

/-- A regular bipartite graph of positive degree has a perfect matching (Hall). -/
lemma Regular.PM_nonempty {H : Finset (Fin n × Fin n)} {d : ℕ} (hH : Regular H d) (hd : 0 < d) :
    (PM H).Nonempty := by
  have hall : ∀ S : Finset (Fin n),
      S.card ≤ (S.biUnion fun x => univ.filter fun y => (x, y) ∈ H).card := by
    intro S
    set N := S.biUnion fun x => univ.filter fun y => (x, y) ∈ H with hN
    have h1 : edges H S N = S.card * d := by
      rw [edges_eq_sum, sum_const_nat fun x hx => ?_]
      rw [← hH.row x]
      congr 1
      ext y
      simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      intro hy
      exact mem_biUnion.2 ⟨x, hx, mem_filter.2 ⟨mem_univ _, hy⟩⟩
    have h2 : edges H S N ≤ N.card * d := by
      have : edges H S N = ∑ y ∈ N, (S.filter fun x => (x, y) ∈ H).card := by
        unfold edges
        rw [card_filter, sum_product_right]
        exact sum_congr rfl fun y _ => (card_filter _ _).symm
      rw [this, ← smul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun y _ => ?_
      rw [← hH.col y]
      exact card_le_card (filter_subset_filter _ (subset_univ _))
    exact Nat.le_of_mul_le_mul_right (h1 ▸ h2) hd
  obtain ⟨f, hf, hmem⟩ := (all_card_le_biUnion_card_iff_exists_injective _).1 hall
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), mem_PM.2 fun x => ?_⟩
  exact (mem_filter.1 (hmem x)).2

/-! ## Expectations -/

lemma Ex_sum {ι : Type*} (I : Finset ι) (k : ℕ) (H : Finset (Fin n × Fin n))
    (f : ι → List (Equiv.Perm (Fin n)) → ℝ) :
    Ex k H (fun l => ∑ i ∈ I, f i l) = ∑ i ∈ I, Ex k H (f i) := by
  induction k generalizing H f with
  | zero => rfl
  | succ k ih =>
    simp only [Ex]
    rw [← sum_div]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun σ _ => ih (del H σ) fun i l => f i (σ :: l)

lemma Ex_const_mul (c : ℝ) (k : ℕ) (H : Finset (Fin n × Fin n))
    (f : List (Equiv.Perm (Fin n)) → ℝ) : Ex k H (fun l => c * f l) = c * Ex k H f := by
  induction k generalizing H f with
  | zero => rfl
  | succ k ih =>
    simp only [Ex]
    rw [← mul_div_assoc, mul_sum]
    congr 1
    exact sum_congr rfl fun σ _ => ih (del H σ) fun l => f (σ :: l)

/-- Supermartingale bound: if every step has exponential mean at most one, so does every prefix. -/
lemma Ex_exp_le_one {h : Finset (Fin n × Fin n) → Equiv.Perm (Fin n) → ℝ} {k j : ℕ}
    {H : Finset (Fin n × Fin n)} {d : ℕ} (hH : Regular H d)
    (hstep : ∀ H' d', Regular H' d' → d' ≤ d → d < d' + j →
      ∑ σ ∈ PM H', Real.exp (h H' σ) ≤ (PM H').card) :
    Ex k H (fun l => Real.exp (along h H (l.take j))) ≤ 1 := by
  induction k generalizing H j d with
  | zero => simp [Ex, along]
  | succ k ih =>
    rw [Ex]
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    cases j with
    | zero =>
      have hone : ∀ (k : ℕ) (H : Finset (Fin n × Fin n)), Ex k H (fun _ => (1 : ℝ)) ≤ 1 := by
        intro k
        induction k with
        | zero => intro H; exact le_rfl
        | succ k ih =>
          intro H
          rw [Ex]
          refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
          refine (sum_le_sum fun σ _ => ih (del H σ)).trans ?_
          simp
      refine (sum_le_sum fun σ _ => ?_).trans (by simp : ∑ _σ ∈ PM H, (1 : ℝ) ≤ (PM H).card)
      simpa [along] using hone k (del H σ)
    | succ j =>
      have key : ∀ σ ∈ PM H,
          Ex k (del H σ) (fun l => Real.exp (along h H ((σ :: l).take (j + 1))))
            ≤ Real.exp (h H σ) := by
        intro σ hσ
        have e : (fun l => Real.exp (along h H ((σ :: l).take (j + 1))))
            = fun l => Real.exp (h H σ) * Real.exp (along h (del H σ) (l.take j)) := by
          funext l
          rw [List.take_succ_cons, along, Real.exp_add]
        rw [e, Ex_const_mul]
        refine mul_le_of_le_one_right (Real.exp_nonneg _) ?_
        exact ih (hH.del hσ) fun H' d' h1 h2 h3 => hstep H' d' h1 (by omega) (by omega)
      exact (sum_le_sum key).trans (hstep H d hH le_rfl (by omega))

/-- If `f` has expectation below one, some sequence of matchings has `f < 1`. -/
lemma exists_path_of_Ex_lt_one {k d : ℕ} {H : Finset (Fin n × Fin n)} (hH : Regular H d)
    (hk : k ≤ d) {f : List (Equiv.Perm (Fin n)) → ℝ} (h : Ex k H f < 1) :
    ∃ l, l.length = k ∧ IsPath H l ∧ f l < 1 := by
  induction k generalizing H d f with
  | zero => exact ⟨[], rfl, trivial, h⟩
  | succ k ih =>
    have hne := hH.PM_nonempty (by omega)
    have hpos : (0 : ℝ) < (PM H).card := by exact_mod_cast card_pos.2 hne
    rw [Ex, div_lt_one hpos] at h
    have : ∑ σ ∈ PM H, Ex k (del H σ) (fun l => f (σ :: l)) < ∑ _σ ∈ PM H, (1 : ℝ) := by
      simpa using h
    obtain ⟨σ, hσ, h1⟩ := exists_lt_of_sum_lt this
    obtain ⟨l, hl, hp, hf⟩ := ih (hH.del hσ) (by omega) h1
    exact ⟨σ :: l, by simp [hl], ⟨hσ, hp⟩, hf⟩

/-! ## Paths -/

lemma isPath_take {H : Finset (Fin n × Fin n)} {l : List (Equiv.Perm (Fin n))} (h : IsPath H l)
    (i : ℕ) : IsPath H (l.take i) := by
  induction l generalizing H i with
  | nil => simp [IsPath]
  | cons σ l ih =>
    cases i with
    | zero => trivial
    | succ i => exact ⟨h.1, ih h.2 i⟩

lemma regular_after {H : Finset (Fin n × Fin n)} {d : ℕ} (hH : Regular H d)
    {l : List (Equiv.Perm (Fin n))} (h : IsPath H l) : Regular (after H l) (d - l.length) := by
  induction l generalizing H d with
  | nil => exact hH
  | cons σ l ih =>
    have := ih (hH.del h.1) h.2
    rw [show d - (σ :: l).length = d - 1 - l.length by simp; omega]
    exact this

lemma after_take_succ (H : Finset (Fin n × Fin n)) (l : List (Equiv.Perm (Fin n))) {i : ℕ}
    (hi : i < l.length) : after H (l.take (i + 1)) = del (after H (l.take i)) (l.getD i 1) := by
  rw [List.take_succ_eq_append_getElem hi, after, List.foldl_append, List.getD_eq_getElem _ _ hi]
  rfl

lemma mem_PM_of_isPath {H : Finset (Fin n × Fin n)} {l : List (Equiv.Perm (Fin n))}
    (h : IsPath H l) {i : ℕ} (hi : i < l.length) : l.getD i 1 ∈ PM (after H (l.take i)) := by
  induction l generalizing H i with
  | nil => simp at hi
  | cons σ l ih =>
    cases i with
    | zero => exact h.1
    | succ i => exact ih h.2 (by simpa using hi)

lemma along_eq_sum (h : Finset (Fin n × Fin n) → Equiv.Perm (Fin n) → ℝ)
    (H : Finset (Fin n × Fin n)) (l : List (Equiv.Perm (Fin n))) :
    along h H l = ∑ i ∈ range l.length, h (after H (l.take i)) (l.getD i 1) := by
  induction l generalizing H with
  | nil => simp [along]
  | cons σ l ih =>
    rw [along, ih, List.length_cons, sum_range_succ', add_comm]
    rfl

lemma along_take (h : Finset (Fin n × Fin n) → Equiv.Perm (Fin n) → ℝ)
    (H : Finset (Fin n × Fin n)) (l : List (Equiv.Perm (Fin n))) {j : ℕ} (hj : j ≤ l.length) :
    along h H (l.take j) = ∑ i ∈ range j, h (after H (l.take i)) (l.getD i 1) := by
  rw [along_eq_sum, List.length_take, min_eq_left hj]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [List.take_take, min_eq_left hi.le]
  congr 1
  rw [List.getD_eq_getElem _ _ (by rw [List.length_take]; omega),
    List.getD_eq_getElem _ _ (by omega), List.getElem_take]

/-- A regular graph is a disjoint union of perfect matchings. -/
lemma exists_full_path {H : Finset (Fin n × Fin n)} {d : ℕ} (hH : Regular H d) :
    ∃ l, l.length = d ∧ IsPath H l := by
  induction d generalizing H with
  | zero => exact ⟨[], rfl, trivial⟩
  | succ d ih =>
    obtain ⟨σ, hσ⟩ := hH.PM_nonempty (Nat.succ_pos d)
    obtain ⟨l, hl, hp⟩ := ih (hH.del hσ)
    exact ⟨σ :: l, by simp [hl], hσ, hp⟩

/-! ## Exposing a matching row by row -/

lemma sum_PMQ_split (H Q : Finset (Fin n × Fin n)) (x : Fin n) (F : Equiv.Perm (Fin n) → ℝ) :
    ∑ σ ∈ PMQ H Q, F σ = ∑ y, ∑ σ ∈ PMQ H (insert (x, y) Q), F σ := by
  rw [← sum_fiberwise (PMQ H Q) (fun σ => σ x) F]
  simp_rw [PMQ_insert]

/-- Upper bound for a product over rows, exposing one partner at a time. -/
lemma sum_prod_le (H : Finset (Fin n × Fin n)) (f : Fin n → Fin n → ℝ) (hf : ∀ x y, 0 ≤ f x y)
    (c : Fin n → ℝ) (hc : ∀ x, 0 ≤ c x) (s : ℕ) (B : Finset (Fin n))
    (h : ∀ x ∈ B, ∀ Q : Finset (Fin n × Fin n), Q.card < s → x ∈ freeRows Q →
      ∑ σ ∈ PMQ H Q, f x (σ x) ≤ c x * (PMQ H Q).card)
    (Q : Finset (Fin n × Fin n)) (hQ : Q.card + B.card ≤ s) (hfree : ∀ x ∈ B, x ∈ freeRows Q) :
    ∑ σ ∈ PMQ H Q, ∏ x ∈ B, f x (σ x) ≤ (∏ x ∈ B, c x) * (PMQ H Q).card := by
  induction B using Finset.induction_on generalizing Q with
  | empty => simp
  | insert x B hx ih =>
    rw [card_insert_of_notMem hx] at hQ
    have h1 : ∀ y, ∑ σ ∈ PMQ H (insert (x, y) Q), ∏ z ∈ insert x B, f z (σ z)
        ≤ (∏ z ∈ B, c z) * ∑ σ ∈ PMQ H (insert (x, y) Q), f x (σ x) := by
      intro y
      have e : ∀ σ ∈ PMQ H (insert (x, y) Q),
          (∏ z ∈ insert x B, f z (σ z)) = f x y * ∏ z ∈ B, f z (σ z) := by
        intro σ hσ
        rw [prod_insert hx, ((mem_PMQ.1 hσ).2 _ (mem_insert_self _ _) : σ x = y)]
      have e' : ∑ σ ∈ PMQ H (insert (x, y) Q), f x (σ x)
          = (PMQ H (insert (x, y) Q)).card * f x y := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_congr rfl fun σ hσ => by
          rw [((mem_PMQ.1 hσ).2 _ (mem_insert_self _ _) : σ x = y)]
      rw [sum_congr rfl e, ← mul_sum, e']
      have := ih (fun z hz => h z (mem_insert_of_mem hz)) (insert (x, y) Q)
        (by have := card_insert_le (x, y) Q; omega) (fun z hz => by
          rw [mem_freeRows]
          rintro q hq
          rcases mem_insert.1 hq with rfl | hq
          · exact fun (e : x = z) => hx (e ▸ hz)
          · exact (mem_freeRows Q).1 (hfree z (mem_insert_of_mem hz)) q hq)
      refine le_trans (mul_le_mul_of_nonneg_left this (hf x y)) (le_of_eq (by ring))
    rw [sum_PMQ_split H Q x]
    refine (sum_le_sum fun y _ => h1 y).trans ?_
    rw [← mul_sum, ← sum_PMQ_split H Q x (fun σ => f x (σ x)), prod_insert hx]
    have := h x (mem_insert_self _ _) Q (by omega) (hfree x (mem_insert_self _ _))
    refine le_trans (mul_le_mul_of_nonneg_left this (prod_nonneg fun z _ => hc z))
      (le_of_eq (by ring))

/-- Lower bound for a product over rows, exposing one partner at a time. -/
lemma le_sum_prod (H : Finset (Fin n × Fin n)) (f : Fin n → Fin n → ℝ) (hf : ∀ x y, 0 ≤ f x y)
    (c : Fin n → ℝ) (hc : ∀ x, 0 ≤ c x) (s : ℕ) (B : Finset (Fin n))
    (h : ∀ x ∈ B, ∀ Q : Finset (Fin n × Fin n), Q.card < s → x ∈ freeRows Q →
      c x * (PMQ H Q).card ≤ ∑ σ ∈ PMQ H Q, f x (σ x))
    (Q : Finset (Fin n × Fin n)) (hQ : Q.card + B.card ≤ s) (hfree : ∀ x ∈ B, x ∈ freeRows Q) :
    (∏ x ∈ B, c x) * (PMQ H Q).card ≤ ∑ σ ∈ PMQ H Q, ∏ x ∈ B, f x (σ x) := by
  induction B using Finset.induction_on generalizing Q with
  | empty => simp
  | insert x B hx ih =>
    rw [card_insert_of_notMem hx] at hQ
    have h1 : ∀ y, (∏ z ∈ B, c z) * ∑ σ ∈ PMQ H (insert (x, y) Q), f x (σ x)
        ≤ ∑ σ ∈ PMQ H (insert (x, y) Q), ∏ z ∈ insert x B, f z (σ z) := by
      intro y
      have e : ∀ σ ∈ PMQ H (insert (x, y) Q),
          (∏ z ∈ insert x B, f z (σ z)) = f x y * ∏ z ∈ B, f z (σ z) := by
        intro σ hσ
        rw [prod_insert hx, ((mem_PMQ.1 hσ).2 _ (mem_insert_self _ _) : σ x = y)]
      have e' : ∑ σ ∈ PMQ H (insert (x, y) Q), f x (σ x)
          = (PMQ H (insert (x, y) Q)).card * f x y := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_congr rfl fun σ hσ => by
          rw [((mem_PMQ.1 hσ).2 _ (mem_insert_self _ _) : σ x = y)]
      rw [sum_congr rfl e, ← mul_sum, e']
      have := ih (fun z hz => h z (mem_insert_of_mem hz)) (insert (x, y) Q)
        (by have := card_insert_le (x, y) Q; omega) (fun z hz => by
          rw [mem_freeRows]
          rintro q hq
          rcases mem_insert.1 hq with rfl | hq
          · exact fun (e : x = z) => hx (e ▸ hz)
          · exact (mem_freeRows Q).1 (hfree z (mem_insert_of_mem hz)) q hq)
      refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left this (hf x y))
    rw [sum_PMQ_split H Q x (fun σ => ∏ z ∈ insert x B, f z (σ z))]
    refine le_trans ?_ (sum_le_sum fun y _ => h1 y)
    rw [← mul_sum, ← sum_PMQ_split H Q x (fun σ => f x (σ x)), prod_insert hx]
    have := h x (mem_insert_self _ _) Q (by omega) (hfree x (mem_insert_self _ _))
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left this (prod_nonneg fun z _ => hc z))

end LatinSquareSymbolCoverage
