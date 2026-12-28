import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting in one triangle

The points of a triangle are the pairs `(x, y)` of natural numbers with `x + y ≤ m`, and the row
`ρ` consists of the points with `x + y = m - ρ`. Let `E` contain all points with `x ≥ α ν` and
`y ≥ β ν` for each of `k` corners `(α ν, β ν)`, and all points in the rows `ρ ≥ ρ₀`. The lemmas
bound the size of `E` from below in terms of the number `σ` of points of the top row that lie in
one of the corners.
-/

namespace PureOTypeFive

/-- The pairs with sum less than `n`. -/
def tri (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n).filter fun p => p.1 + p.2 < n

theorem mem_tri {n x y : ℕ} : (x, y) ∈ tri n ↔ x + y < n := by
  simp only [tri, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

theorem two_mul_card_tri (n : ℕ) : 2 * (tri n).card = n * (n + 1) := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    have h : tri (n + 1) = tri n ∪ (Finset.range (n + 1)).image fun x => (x, n - x) := by
      ext ⟨x, y⟩
      simp only [mem_tri, Finset.mem_union, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
      constructor
      · intro h
        by_cases h1 : x + y < n
        · exact Or.inl h1
        · exact Or.inr ⟨x, by omega, rfl, by omega⟩
      · rintro (h | ⟨a, h1, rfl, rfl⟩) <;> omega
    rw [h, Finset.card_union_of_disjoint, Finset.card_image_of_injective _
      (fun x y h => (Prod.mk.inj h).1), Finset.card_range, mul_add, ih]
    · ring
    · rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      obtain ⟨a, h3, h4⟩ := Finset.mem_image.1 h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
      have := mem_tri.1 h1
      have := Finset.mem_range.1 h3
      omega

section

variable {ι : Type*} (I : Finset ι) (α β : ι → ℕ) (m : ℕ)

open Classical in
/-- The first coordinates of the points in row `ρ` that lie in one of the corners. -/
noncomputable def row (ρ : ℕ) : Finset ℕ :=
  (Finset.range (m + 1)).filter fun x => ∃ ν ∈ I, α ν ≤ x ∧ β ν + x + ρ ≤ m

variable {I α β m}

theorem mem_row {ρ x : ℕ} :
    x ∈ row I α β m ρ ↔ x + ρ ≤ m ∧ ∃ ν ∈ I, α ν ≤ x ∧ β ν + x + ρ ≤ m := by
  classical
  simp only [row, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨-, ν, h1, h2, h3⟩
    exact ⟨by omega, ν, h1, h2, h3⟩
  · rintro ⟨h, h'⟩
    exact ⟨by omega, h'⟩

/-- The next row loses at most one point for each corner. -/
theorem card_row_succ (ρ : ℕ) :
    (row I α β m ρ).card ≤ (row I α β m (ρ + 1)).card + I.card := by
  classical
  have h : row I α β m ρ ⊆ row I α β m (ρ + 1) ∪ I.image fun ν => m - ρ - β ν := by
    intro x hx
    obtain ⟨h1, ν, h2, h3, h4⟩ := mem_row.1 hx
    rcases Nat.lt_or_ge (β ν + x + ρ) m with h5 | h5
    · exact Finset.mem_union_left _ (mem_row.2 ⟨by omega, ν, h2, h3, by omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨ν, h2, by omega⟩)
  exact (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_image_le _))

theorem card_row_zero_le (ρ : ℕ) :
    (row I α β m 0).card ≤ (row I α β m ρ).card + I.card * ρ := by
  induction ρ with
  | zero => simp
  | succ ρ ih =>
    have := card_row_succ (I := I) (α := α) (β := β) (m := m) ρ
    rw [Nat.mul_succ]
    omega

theorem sum_row (n : ℕ) : 2 * n * (row I α β m 0).card ≤
    2 * ∑ ρ ∈ Finset.range n, (row I α β m ρ).card + I.card * (n * (n - 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := card_row_zero_le (I := I) (α := α) (β := β) (m := m) n
    rw [Finset.sum_range_succ]
    rcases n with - | n
    · simp
    · simp only [Nat.add_sub_cancel] at ih ⊢
      nlinarith

variable {E : Finset (ℕ × ℕ)}

/-- The rows below `n` and the triangle of the rows from `ρ₀ ≥ n` on are disjoint. -/
theorem card_ge {n ρ₀ : ℕ} (hn : n ≤ ρ₀)
    (h1 : ∀ ν ∈ I, ∀ x y, α ν ≤ x → β ν ≤ y → x + y ≤ m → (x, y) ∈ E)
    (h2 : ∀ x y, ρ₀ + x + y ≤ m → (x, y) ∈ E) :
    ∑ ρ ∈ Finset.range n, (row I α β m ρ).card + (tri (m + 1 - ρ₀)).card ≤ E.card := by
  classical
  rw [← Finset.card_sigma]
  set P := (Finset.range n).sigma (row I α β m)
  have hP : ∀ p ∈ P, p.1 < n ∧ p.2 ∈ row I α β m p.1 := fun p hp => by
    simpa [P, Finset.mem_sigma] using hp
  have hinj : Set.InjOn (fun p : (_ : ℕ) × ℕ => (p.2, m - p.1 - p.2)) P := by
    rintro ⟨r, x⟩ hp ⟨r', x'⟩ hp' h
    have g1 := (mem_row.1 (hP _ hp).2).1
    have g2 := (mem_row.1 (hP _ hp').2).1
    obtain ⟨h3, h4⟩ := Prod.mk.inj h
    simp only at g1 g2 h3 h4
    obtain rfl := h3
    obtain rfl : r = r' := by omega
    rfl
  rw [← Finset.card_image_of_injOn hinj, ← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card (Finset.union_subset (fun q hq => ?_) fun q hq => ?_)
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨g1, ν, g2, g3, g4⟩ := mem_row.1 (hP _ hp).2
      exact h1 ν g2 _ _ g3 (by omega) (by omega)
    · obtain ⟨x, y⟩ := q
      have := mem_tri.1 hq
      exact h2 _ _ (by omega)
  · rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ hq hq'
    obtain ⟨p, hp, h3⟩ := Finset.mem_image.1 hq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
    have := mem_tri.1 hq'
    have := (hP _ hp).1
    have := (mem_row.1 (hP _ hp).2).1
    omega

/-- The numerical estimate when the relevant rows end before `ρ₀`. -/
theorem exists_rows (k σ : ℕ) (hk : 0 < k) : ∃ n, (∀ ρ, σ ≤ k * ρ → n ≤ ρ) ∧
    ∀ S : ℕ, 2 * n * σ ≤ 2 * S + k * (n * (n - 1)) → σ * σ ≤ k * (2 * S) := by
  refine ⟨(σ + k - 1) / k, fun ρ h => ?_, fun S hS => ?_⟩
  · rw [Nat.div_le_iff_le_mul_add_pred hk]
    omega
  · obtain ⟨n, hn⟩ : ∃ n, n = (σ + k - 1) / k := ⟨_, rfl⟩
    rw [← hn] at hS
    have h1 : k * n ≤ σ + k - 1 := by rw [hn]; exact Nat.mul_div_le _ _
    have h2 : σ ≤ k * n := by
      have := Nat.lt_mul_div_succ (σ + k - 1) hk
      rw [← hn, mul_add, mul_one] at this
      omega
    rcases n with - | n
    · have : σ = 0 := by omega
      subst this
      simp
    · simp only [Nat.add_sub_cancel] at hS
      obtain ⟨t, ht⟩ : ∃ t, k * (n + 1) = σ + t := ⟨k * (n + 1) - σ, by omega⟩
      have h3 : t < k := by omega
      have h4 : k * (2 * (n + 1) * σ) ≤ k * (2 * S + k * ((n + 1) * n)) := Nat.mul_le_mul_left _ hS
      have h5 : k * n = σ + t - k := by rw [mul_add, mul_one] at ht; omega
      have h6 : k ≤ σ + t := by rw [← ht]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
      zify [h6] at ht h4 h5 h3 ⊢
      have h7 : (k : ℤ) * (2 * (n + 1) * σ) = 2 * (σ + t) * σ := by rw [← ht]; ring
      have h8 : (k : ℤ) * (2 * S + k * ((n + 1) * n)) = k * (2 * S) + (σ + t) * (σ + t - k) := by
        rw [← h5, ← ht]; ring
      rw [h7, h8] at h4
      nlinarith [Int.natCast_nonneg σ, Int.natCast_nonneg t]

/-- **The bound for one triangle**, with at least three corners. -/
theorem triangle_bound {σ w ρ₀ : ℕ} (hI : 3 ≤ I.card) (hσ : σ = (row I α β m 0).card)
    (hw : w ≤ m + 1 - ρ₀)
    (h1 : ∀ ν ∈ I, ∀ x y, α ν ≤ x → β ν ≤ y → x + y ≤ m → (x, y) ∈ E)
    (h2 : ∀ x y, ρ₀ + x + y ≤ m → (x, y) ∈ E) :
    (σ + w) * (σ + w) ≤ (I.card + 1) * (2 * E.card) := by
  classical
  have hσm : σ ≤ m + 1 := by
    rw [hσ]
    exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  set k := I.card with hk
  set γ := m + 1 - ρ₀ with hγ
  have ht := two_mul_card_tri γ
  have hγγ : γ * γ ≤ 2 * (tri γ).card := by rw [ht]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hww : (σ + w) * (σ + w) ≤ (σ + γ) * (σ + γ) :=
    Nat.mul_le_mul (Nat.add_le_add_left hw _) (Nat.add_le_add_left hw _)
  refine hww.trans ?_
  rcases le_or_gt σ (k * ρ₀) with hc | hc
  · obtain ⟨n, hn1, hn2⟩ := exists_rows k σ (by omega)
    have h3 := card_ge (hn1 ρ₀ hc) h1 h2
    rw [← hγ] at h3
    have h4 := sum_row (I := I) (α := α) (β := β) (m := m) n
    rw [← hσ] at h4
    have h5 := hn2 _ h4
    set S := ∑ ρ ∈ Finset.range n, (row I α β m ρ).card
    have h6 : 2 * S + γ * γ ≤ 2 * E.card := by omega
    have h7 : (k + 1) * (2 * S + γ * γ) ≤ (k + 1) * (2 * E.card) := Nat.mul_le_mul_left _ h6
    refine le_trans ?_ h7
    have h8 : 0 < k := by omega
    refine Nat.le_of_mul_le_mul_left ?_ h8
    zify at h5 h8 ⊢
    nlinarith [sq_nonneg ((σ : ℤ) - k * γ)]
  · have h3 := card_ge le_rfl h1 h2
    rw [← hγ] at h3
    have h4 := sum_row (I := I) (α := α) (β := β) (m := m) ρ₀
    rw [← hσ] at h4
    set S := ∑ ρ ∈ Finset.range ρ₀, (row I α β m ρ).card
    have h6 : 2 * S + γ * γ ≤ 2 * E.card := by omega
    have h7 : (k + 1) * (2 * S + γ * γ) ≤ (k + 1) * (2 * E.card) := Nat.mul_le_mul_left _ h6
    refine le_trans ?_ h7
    obtain ⟨u, hu⟩ : ∃ u, σ = k * ρ₀ + u := ⟨σ - k * ρ₀, by omega⟩
    have h8 : 3 * ρ₀ ≤ k * ρ₀ := Nat.mul_le_mul_right _ hI
    obtain ⟨z, hz⟩ : ∃ z, γ = ρ₀ + z := ⟨γ - ρ₀, by omega⟩
    have h9 : u ≤ z := by omega
    have h10 : ρ₀ * (ρ₀ - 1) ≤ ρ₀ * ρ₀ := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h11 : 2 * ρ₀ * σ ≤ 2 * S + k * (ρ₀ * ρ₀) := h4.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ h10) _)
    rw [hu] at h11 ⊢
    rw [hz]
    clear_value k γ S
    clear h1 h2 h3 h4 h6 h7 hγγ hww ht hu hz h8 h10
    have h12 : k * (ρ₀ * ρ₀) + 2 * ρ₀ * u ≤ 2 * S := by nlinarith
    have h13 : (k + 1) * (k * (ρ₀ * ρ₀) + 2 * ρ₀ * u + (ρ₀ + z) * (ρ₀ + z)) ≤
        (k + 1) * (2 * S + (ρ₀ + z) * (ρ₀ + z)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right h12 _)
    refine le_trans ?_ h13
    have h14 : u * u ≤ z * z := Nat.mul_le_mul h9 h9
    have h15 : u * z ≤ z * z := Nat.mul_le_mul_right _ h9
    have h16 : 3 * (z * z) ≤ k * (z * z) := Nat.mul_le_mul_right _ hI
    nlinarith

/-- With two corners, ignoring the rows from `ρ₀` on. -/
theorem triangle_bound_two {σ : ℕ} (hI : I.card = 2) (hσ : σ = (row I α β m 0).card)
    (h1 : ∀ ν ∈ I, ∀ x y, α ν ≤ x → β ν ≤ y → x + y ≤ m → (x, y) ∈ E) :
    σ * σ ≤ 3 * (2 * E.card) := by
  obtain ⟨n, -, hn⟩ := exists_rows 2 σ (by omega)
  have h3 := card_ge (n := n) (ρ₀ := n + m + 1) (by omega) h1 (fun x y h => by omega)
  have h4 := sum_row (I := I) (α := α) (β := β) (m := m) n
  rw [← hσ, hI] at h4
  have := hn _ h4
  omega

end

end PureOTypeFive
