import Conjectures.EdgeCriticalTreeTriples.Template
import Mathlib.Data.Nat.Choose.Cast

/-!
# The eventual formula for triple systems
-/

namespace EdgeCriticalTreeTriples

open Finset

/-- Among finitely many linear functions one with the largest slope is eventually the largest. -/
lemma exists_best {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (A B : ι → ℝ) :
    ∃ s ∈ S, (∀ s' ∈ S, A s' ≤ A s) ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ s' ∈ S,
      A s' * n + B s' ≤ A s * n + B s := by
  classical
  obtain ⟨s₀, hs₀, hA⟩ := exists_max_image S A hS
  obtain ⟨s, hs, hB⟩ := exists_max_image {s ∈ S | A s = A s₀} B ⟨s₀, by simp [hs₀]⟩
  obtain ⟨hsS, hsA⟩ := mem_filter.1 hs
  refine ⟨s, hsS, fun s' hs' => hsA ▸ hA s' hs',
    S.sup fun s' => ⌈(B s' - B s) / (A s - A s')⌉₊, fun n hn s' hs' => ?_⟩
  rcases (hA s' hs').eq_or_lt with h | h
  · rw [h, hsA]; have := hB s' (mem_filter.2 ⟨hs', h⟩); linarith
  · have h1 : (B s' - B s) / (A s - A s') ≤ n :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Finset.le_sup (f := fun s' =>
        ⌈(B s' - B s) / (A s - A s')⌉₊) hs').trans hn)
    rw [div_le_iff₀ (by linarith)] at h1
    linarith

variable {α : Type*} [Fintype α] [DecidableEq α] {T : SimpleGraph α} {t : ℕ}

omit [Fintype α] [DecidableEq α] in
lemma IsCriticalEdge.ne_bot {e : Sym2 α} (he : IsCriticalEdge T e) : T ≠ ⊥ := by
  rintro rfl
  simpa using he.1

/-- Every large extremal system has the size of a template from a fixed finite list. -/
theorem exists_template (hT : T.IsTree) (ht : 1 ≤ t) (hτ : T.vertexCoverNum = (t + 1 : ℕ))
    (hσ : crosscutNum T = (t + 1 : ℕ)) {e : Sym2 α} (he : IsCriticalEdge T e) :
    ∃ A n₀ : ℕ, ∀ n, n₀ ≤ n → ∃ a e₀ f k : ℕ, a ≤ A ∧ e₀ ≤ A ^ 3 ∧ f ≤ A ^ 2 ∧ a + k = n ∧
      exTriples n T = e₀ + f * k + t * k.choose 2 ∧
      ∀ k', e₀ + f * k' + t * k'.choose 2 ≤ exTriples (a + k') T := by
  classical
  let M := Fintype.card α + Fintype.card α * Fintype.card α
  have hM : Big α M := le_refl M
  obtain ⟨b₀, n₀, hcore⟩ := triple_core.{0} hT ht hτ hσ he hM (t * (2 * t + 1) / 2)
  let h := Fintype.card α + #T.edgeFinset
  let g : ℕ → ℕ := fun c => c ^ 3 + c ^ 2 * (c ^ 3 + 2 ^ c ^ 2 * ((c ^ 2 + 1) * (c ^ 2 + 1) * h))
  let m := (range (t + b₀ + 1)).sup g
  let g' : ℕ → ℕ := fun c => c + 2 * m + 2 ^ c ^ 2 * h
  let A := (range (t + b₀ + 1)).sup g'
  refine ⟨A, n₀ + A + t + 1, fun n hn => ?_⟩
  obtain ⟨H, hfree, hex⟩ := exists_card_eq_exTriples (n := n) he.ne_bot
  have hcov : ∀ k, k ≤ n - t → t * k.choose 2 ≤ #H := by
    intro k hk
    have h1 := cover_lower hτ (n - t)
    rw [Nat.add_sub_cancel' (by omega : t ≤ n), ← hex] at h1
    exact (Nat.mul_le_mul_left _ (Nat.choose_le_choose 2 hk)).trans h1
  obtain ⟨W, Y, hW, hY, hb, -, -⟩ := hcore (Fin n) (by rw [Fintype.card_fin]; omega) H hfree (by
    have h1 : (t * (n - t).choose 2 : ℝ) ≤ #H := by exact_mod_cast hcov _ le_rfl
    rw [Nat.cast_choose_two, Nat.cast_sub (by omega : t ≤ n)] at h1
    rw [Fintype.card_fin]
    have h2 : (0 : ℝ) ≤ t * (t * (t + 1)) := by positivity
    linarith)
  have hYc : Yᶜ = W ∪ (W ∪ Y)ᶜ := by
    ext v; simp only [mem_compl, mem_union]
    have := hY.notMem v; tauto
  have hWC : W ⊆ Yᶜ := by rw [hYc]; exact subset_union_left
  have hc : #Yᶜ ≤ t + b₀ := by
    rw [hYc]; exact (card_union_le _ _).trans (by omega)
  have htwo : ∀ x z y, {x, z, y} ∈ H → z ∈ Yᶜᶜ → y ∈ Yᶜᶜ → x ∈ W := by
    intro x z y hh hz hy
    rw [compl_compl] at hz hy
    by_contra hx
    exact no_two_good hT ht hτ hσ he hM hfree hW hY hh hx hz hy
  have hex' : #H = exTriples (Fintype.card (Fin n)) T := by rw [Fintype.card_fin, hex]
  have hYn : #Y ≤ n - t := by
    have h1 := card_le_card hWC
    have h2 := card_add_card_compl Y
    rw [Fintype.card_fin] at h2; omega
  have hmis := missing_le hfree hWC htwo hex' (by rw [compl_compl, hW]; exact hcov _ hYn)
  have hm : #(missing H W Yᶜᶜ) ≤ m :=
    hmis.trans (Finset.le_sup (f := g) (mem_range.2 (Nat.lt_succ_of_le hc)))
  have hA : g' #Yᶜ ≤ A := Finset.le_sup (f := g') (mem_range.2 (Nat.lt_succ_of_le hc))
  obtain ⟨a, e₀, f, k, h1, h2, h3, h4, h5, h6⟩ := template_of hfree hWC htwo hex' hm (by
    rw [Fintype.card_fin]; change g' #Yᶜ < n; omega)
  rw [Fintype.card_fin] at h4 h5
  rw [hW] at h5 h6
  have haA : a ≤ A := h1.trans hA
  exact ⟨a, e₀, f, k, haA, h2.trans (Nat.pow_le_pow_left haA 3),
    h3.trans (Nat.pow_le_pow_left haA 2), h4, h5, h6⟩

/-- **The eventual formula for triple systems.** Let `T` be a tree with a critical edge whose
vertex cover number and crosscut number are both `t + 1`, with `t ≥ 1`.  Then `ex(n, T³)` equals
`(t/2) n² + a n + b` for all large `n`, with constants depending only on `T`. -/
theorem exTriples_formula (hT : T.IsTree) (ht : 1 ≤ t) (hτ : T.vertexCoverNum = (t + 1 : ℕ))
    (hσ : crosscutNum T = (t + 1 : ℕ)) (he : ∃ e, IsCriticalEdge T e) :
    ∃ a b : ℝ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      (exTriples n T : ℝ) = t / 2 * (n : ℝ) ^ 2 + a * n + b := by
  classical
  obtain ⟨e, he⟩ := he
  obtain ⟨A, n₀, h⟩ := exists_template hT ht hτ hσ he
  let S : Finset (ℕ × ℕ × ℕ) := {s ∈ range (A + 1) ×ˢ range (A ^ 3 + 1) ×ˢ range (A ^ 2 + 1) |
    ∀ k, s.2.1 + s.2.2 * k + t * k.choose 2 ≤ exTriples (s.1 + k) T}
  let sl : ℕ × ℕ × ℕ → ℝ := fun s => s.2.2 - t * (2 * s.1 + 1) / 2
  let co : ℕ × ℕ × ℕ → ℝ := fun s => s.2.1 - s.2.2 * s.1 + t * (s.1 * (s.1 + 1)) / 2
  have hval : ∀ (s : ℕ × ℕ × ℕ) (k : ℕ), ((s.2.1 + s.2.2 * k + t * k.choose 2 : ℕ) : ℝ) =
      t / 2 * ((s.1 + k : ℕ) : ℝ) ^ 2 + (sl s * (s.1 + k : ℕ) + co s) := by
    intro s k
    simp only [sl, co]
    push_cast
    rw [Nat.cast_choose_two]; ring
  have hmem : ∀ n, n₀ ≤ n → ∃ s ∈ S, (exTriples n T : ℝ) =
      t / 2 * (n : ℝ) ^ 2 + (sl s * n + co s) := by
    intro n hn
    obtain ⟨a, e₀, f, k, h1, h2, h3, h4, h5, h6⟩ := h n hn
    refine ⟨(a, e₀, f), mem_filter.2 ⟨by simp only [mem_product, mem_range]; omega, h6⟩, ?_⟩
    have := hval (a, e₀, f) k
    simp only at this
    rw [h4] at this
    rw [h5, this]
  obtain ⟨s₀, hs₀, -⟩ := hmem n₀ le_rfl
  obtain ⟨s, hs, -, N, hN⟩ := exists_best S ⟨s₀, hs₀⟩ sl co
  refine ⟨sl s, co s, n₀ + N + A, fun n hn => ?_⟩
  obtain ⟨s', hs', hv⟩ := hmem n (by omega)
  have h1 := hN n (by omega) s' hs'
  obtain ⟨hs1, hs2⟩ := mem_filter.1 hs
  have ha : s.1 ≤ n := by
    have := mem_range.1 (mem_product.1 hs1).1; omega
  have h2 := hs2 (n - s.1)
  have h3 : ((s.2.1 + s.2.2 * (n - s.1) + t * (n - s.1).choose 2 : ℕ) : ℝ) ≤ exTriples n T := by
    rw [Nat.add_sub_cancel' ha] at h2; exact_mod_cast h2
  rw [hval, Nat.add_sub_cancel' ha] at h3
  linarith

end EdgeCriticalTreeTriples
