import Conjectures.BksSkewNormality.Lines
import Conjectures.BksSkewNormality.SmallArc
import Conjectures.BksSkewNormality.Variance

/-!
# The mean and the variance of the major index of a straight shape

The mean is `(n (n - 1) / 2 - C) / 2` with the content sum `C`, and twelve times the variance is
the sum of the squares up to `n ^ 2` minus the sum of the squared hook lengths.  The variance is
compared for two shapes with almost the same longest rows and columns, and computed for a shape with
a dominant row.
-/

open scoped Classical
open Finset

namespace BksSkewNormality

open Straight

variable {ν : Diagram}

/-- The transposed diagram. -/
local notation "τ" => BksSkewNormality.tr

/-- Twelve times the variance of the major index. -/
noncomputable def D12 (ν : Diagram) : ℝ :=
  ∑ j ∈ range ν.card, ((j : ℝ) + 1) ^ 2 - ∑ p ∈ ν, (hk ν p : ℝ) ^ 2

theorem straight.hk_eq (hν : straight ν) {i j : ℕ} (h : (i, j) ∈ ν) :
    hk ν (i, j) = (rowSize ν i - 1 - j) + (rowSize (τ ν) j - 1 - i) + 1 := by
  have h1 : Shp (i + 1 + ν.sup Prod.fst) (rowSize ν) ν := fun a b => by
    rw [hν.prof.mem]
    constructor
    · intro hab
      have : a ≤ ν.sup Prod.fst := le_sup (f := Prod.fst) ((hν.prof.mem a b).2 hab)
      exact ⟨by omega, hab.2⟩
    · exact fun hab => ⟨Nat.zero_le _, hab.2⟩
  have h2 : ∀ a b, (a, b) ∈ ν ↔ a < rowSize (τ ν) b := fun a b => by
    rw [← mem_tr, hν.tr.prof.mem]; simp
  rw [Straight.hk_eq h1 h2 h]; omega

theorem straight.mem_iff (hν : straight ν) {i j : ℕ} : (i, j) ∈ ν ↔ j < rowSize ν i := by
  rw [hν.prof.mem]; simp

theorem straight.mem_iff' (hν : straight ν) {i j : ℕ} : (i, j) ∈ ν ↔ i < rowSize (τ ν) j := by
  rw [← mem_tr, hν.tr.mem_iff]

/-- Summation over the cells, row by row. -/
theorem straight.sum_cells {M : Type*} [AddCommMonoid M] (hν : straight ν) (g : ℕ → ℕ → M) :
    ∑ p ∈ ν, g p.1 p.2 = ∑ i ∈ ν.image Prod.fst, ∑ j ∈ range (rowSize ν i), g i j := by
  rw [sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.1, p.2⟩) (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ h
    exact mem_sigma.2 ⟨mem_image_of_mem _ h, mem_range.2 (hν.mem_iff.1 h)⟩
  · rintro ⟨i, j⟩ h
    exact hν.mem_iff.2 (mem_range.1 (mem_sigma.1 h).2)
  all_goals simp

theorem sum_tr {M : Type*} [AddCommMonoid M] (s : Diagram) (g : ℕ × ℕ → M) :
    ∑ p ∈ tr s, g p = ∑ p ∈ s, g p.swap := by
  rw [tr, sum_image fun _ _ _ _ h => Prod.swap_injective h]

theorem straight.sum_arm (hν : straight ν) (G : ℕ → ℝ) :
    ∑ p ∈ ν, G (rowSize ν p.1 - 1 - p.2) = ∑ p ∈ ν, G p.2 := by
  rw [hν.sum_cells fun i j => G (rowSize ν i - 1 - j), hν.sum_cells fun _ j => G j]
  exact sum_congr rfl fun i _ => sum_range_reflect G _

theorem straight.sum_leg (hν : straight ν) (G : ℕ → ℝ) :
    ∑ p ∈ ν, G (rowSize (τ ν) p.2 - 1 - p.1) = ∑ p ∈ ν, G p.1 := by
  have := hν.tr.sum_arm G
  rw [sum_tr, sum_tr] at this
  exact this

theorem straight.sum_hk (hν : straight ν) :
    ∑ p ∈ ν, (hk ν p : ℝ) = ∑ p ∈ ν, (p.2 : ℝ) + ∑ p ∈ ν, (p.1 : ℝ) + ν.card := by
  rw [← hν.sum_arm fun x => (x : ℝ), ← hν.sum_leg fun x => (x : ℝ), ← sum_add_distrib,
    card_eq_sum_ones, Nat.cast_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [hν.hk_eq (i := p.1) (j := p.2) hp]; push_cast; ring

/-- The characteristic function near zero, the variance and the mean. -/
theorem straight.small (hν : straight ν) (h0 : 0 < ν.card) :
    (∀ z : ℂ, ‖z‖ * ν.card ≤ 1 → ∃ E : ℂ, ‖E‖ ≤ 2 * (aft ν : ℝ) * (ν.card : ℝ) ^ 4 * ‖z‖ ^ 4 ∧
      Ph ν z = Complex.exp (-((sd ν) ^ 2 : ℝ) * z ^ 2 / 2 + E)) ∧
    12 * sd ν ^ 2 = D12 ν ∧ avg ν = (ν.card * (ν.card - 1) / 2 - content ν) / 2 ∧
    D12 ν ≤ aft ν * (ν.card : ℝ) ^ 2 ∧
    (16 ≤ ν.card → aft ν * (ν.card : ℝ) ^ 2 / 12 ≤ D12 ν) := by
  obtain ⟨s, l, lam, cn, h1, h2, h3, h4, h5⟩ := exists_SD ν hν (card_pos.1 h0)
  obtain ⟨-, k1, k2, k3, -⟩ := small_arc hν h1 h2 h4
  have hs : ∀ F : ℕ → ℝ, ∑ p ∈ s, F (hk s p) = ∑ p ∈ ν, F (hk ν p) := fun F => by
    have := congrArg (fun M => (M.map F).sum) h5
    rw [Multiset.map_map, Multiset.map_map] at this
    exact this
  have hD : Dl s (lam 0) = D12 ν := by
    have := h1.sumS fun j => (j : ℝ) ^ 2
    rw [hs fun j => (j : ℝ) ^ 2, h2] at this
    rw [Dl, ← this, D12]; push_cast; rfl
  have ha : s.card - lam 0 = aft ν := by rw [aft, h3, h2]
  have hu := Dl_upper h1
  have hl := Dl_lower h1
  rw [ha, hD, h2] at hu hl
  rw [ha, h2] at k2
  refine ⟨k2, by rw [k1, hD]; ring, ?_, hu, hl⟩
  have h6 := h1.sumS fun j => (j : ℝ)
  rw [hs fun j => (j : ℝ), h2, hν.sum_hk] at h6
  rw [k3, ← h6]
  have h7 : ∑ j ∈ range ν.card, ((j + 1 : ℕ) : ℝ) = ν.card * (ν.card + 1) / 2 := by
    generalize ν.card = n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [h7, content, sum_sub_distrib]; push_cast; ring

/-! ## Comparison of two shapes -/

/-- The sum of the squared column indices. -/
def Sq (ν : Diagram) : ℝ := ∑ p ∈ ν, (p.2 : ℝ) ^ 2

theorem sum_rowSize_card (s : Diagram) (A : Finset ℕ) : ∑ i ∈ A, rowSize s i ≤ s.card := by
  rw [sum_rowSize]; exact card_le_card (filter_subset _ _)

theorem straight.lt_card (hν : straight ν) {p : ℕ × ℕ} (hp : p ∈ ν) :
    (p.1 + 1) * (p.2 + 1) ≤ ν.card := by
  have : (range (p.1 + 1) ×ˢ range (p.2 + 1)) ⊆ ν := fun q hq => by
    obtain ⟨h1, h2⟩ := mem_product.1 hq
    rw [mem_range] at h1 h2
    exact hν p hp q ⟨by omega, by omega⟩
  simpa using card_le_card this

/-- The squared hook lengths, up to a quadratic error. -/
theorem straight.sum_hk_sq (hν : straight ν) :
    Sq ν + Sq (τ ν) ≤ ∑ p ∈ ν, (hk ν p : ℝ) ^ 2 ∧
      ∑ p ∈ ν, (hk ν p : ℝ) ^ 2 ≤ Sq ν + Sq (τ ν) + 7 * (ν.card : ℝ) ^ 2 := by
  have e1 : Sq ν = ∑ p ∈ ν, ((rowSize ν p.1 - 1 - p.2 : ℕ) : ℝ) ^ 2 :=
    (hν.sum_arm fun x => (x : ℝ) ^ 2).symm
  have e2 : Sq (τ ν) = ∑ p ∈ ν, ((rowSize (τ ν) p.2 - 1 - p.1 : ℕ) : ℝ) ^ 2 := by
    rw [hν.sum_leg fun x => (x : ℝ) ^ 2, Sq, sum_tr]; rfl
  have e3 : ∀ p ∈ ν, (hk ν p : ℝ) = (rowSize ν p.1 - 1 - p.2 : ℕ) +
      (rowSize (τ ν) p.2 - 1 - p.1 : ℕ) + 1 := fun p hp => by
    rw [hν.hk_eq (i := p.1) (j := p.2) hp]; push_cast; ring
  rw [e1, e2, ← sum_add_distrib]
  constructor
  · refine sum_le_sum fun p hp => ?_
    rw [e3 p hp]
    have hx : (0 : ℝ) ≤ (rowSize ν p.1 - 1 - p.2 : ℕ) := Nat.cast_nonneg _
    have hy : (0 : ℝ) ≤ (rowSize (τ ν) p.2 - 1 - p.1 : ℕ) := Nat.cast_nonneg _
    nlinarith
  · have hc : ∑ p ∈ ν, (rowSize ν p.1 : ℝ) * rowSize (τ ν) p.2 ≤ (ν.card : ℝ) ^ 2 := by
      calc _ ≤ ∑ p ∈ (ν.image Prod.fst) ×ˢ (ν.image Prod.snd),
            (rowSize ν p.1 : ℝ) * rowSize (τ ν) p.2 := by
              refine sum_le_sum_of_subset_of_nonneg (fun p hp => mem_product.2
                ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩) fun _ _ _ => by positivity
        _ = (∑ i ∈ ν.image Prod.fst, (rowSize ν i : ℝ)) *
              ∑ j ∈ ν.image Prod.snd, (rowSize (τ ν) j : ℝ) := by
              rw [sum_mul_sum, sum_product]
        _ ≤ (ν.card : ℝ) * ν.card := by
              have h1 : ∑ i ∈ ν.image Prod.fst, (rowSize ν i : ℝ) ≤ ν.card := by
                exact_mod_cast sum_rowSize_card ν _
              have h2 : ∑ i ∈ ν.image Prod.snd, (rowSize (τ ν) i : ℝ) ≤ ν.card := by
                rw [← card_tr ν]; exact_mod_cast sum_rowSize_card (τ ν) _
              gcongr
        _ = _ := by ring
    have h1 : ∀ p ∈ ν, (hk ν p : ℝ) ^ 2 ≤ ((rowSize ν p.1 - 1 - p.2 : ℕ) : ℝ) ^ 2 +
        ((rowSize (τ ν) p.2 - 1 - p.1 : ℕ) : ℝ) ^ 2 + (2 * ((rowSize ν p.1 : ℝ) * rowSize (τ ν) p.2) +
          5 * ν.card) := fun p hp => by
      have h3 := hν.lt_card hp
      have h4 : rowSize ν p.1 ≤ ν.card := card_le_card (filter_subset _ _)
      have h5 : rowSize (τ ν) p.2 ≤ ν.card := by
        rw [← card_tr ν]; exact card_le_card (filter_subset _ _)
      have h6 : ((rowSize ν p.1 - 1 - p.2 : ℕ) : ℝ) ≤ rowSize ν p.1 := by exact_mod_cast by omega
      have h7 : ((rowSize (τ ν) p.2 - 1 - p.1 : ℕ) : ℝ) ≤ rowSize (τ ν) p.2 := by
        exact_mod_cast by omega
      have h8 : (rowSize ν p.1 : ℝ) ≤ ν.card := by exact_mod_cast h4
      have h9 : (rowSize (τ ν) p.2 : ℝ) ≤ ν.card := by exact_mod_cast h5
      have h10 : (1 : ℝ) ≤ ν.card := by
        exact_mod_cast card_pos.2 ⟨p, hp⟩
      rw [e3 p hp]
      have h11 : (0 : ℝ) ≤ (rowSize ν p.1 - 1 - p.2 : ℕ) := Nat.cast_nonneg _
      have h12 : (0 : ℝ) ≤ (rowSize (τ ν) p.2 - 1 - p.1 : ℕ) := Nat.cast_nonneg _
      have h13 := mul_le_mul h6 h7 h12 (Nat.cast_nonneg _)
      nlinarith
    refine (sum_le_sum h1).trans ?_
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    nlinarith

theorem straight.Sq_eq (hν : straight ν) (K : ℕ) :
    Sq ν = ∑ i ∈ range K, ∑ j ∈ range (rowSize ν i), (j : ℝ) ^ 2 +
      ∑ p ∈ ν.filter (fun p => ¬ p.1 < K), (p.2 : ℝ) ^ 2 := by
  rw [Sq, ← sum_filter_add_sum_filter_not ν fun p => p.1 < K]
  congr 1
  rw [sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.1, p.2⟩) (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ h
    obtain ⟨h1, h2⟩ := mem_filter.1 h
    exact mem_sigma.2 ⟨mem_range.2 h2, mem_range.2 (hν.mem_iff.1 h1)⟩
  · rintro ⟨i, j⟩ h
    obtain ⟨h1, h2⟩ := mem_sigma.1 h
    exact mem_filter.2 ⟨hν.mem_iff.2 (mem_range.1 h2), mem_range.1 h1⟩
  all_goals simp

theorem straight.tail_le (hν : straight ν) (K : ℕ) :
    ∑ p ∈ ν.filter (fun p => ¬ p.1 < K), (p.2 : ℝ) ^ 2 ≤ (ν.card : ℝ) ^ 3 / (K + 1) ^ 2 := by
  have h1 : ∀ p ∈ ν.filter (fun p => ¬ p.1 < K), (p.2 : ℝ) ^ 2 ≤ (ν.card / (K + 1)) ^ 2 := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    have h3 := hν.lt_card h1
    have h4 : p.2 * (K + 1) ≤ ν.card := by nlinarith
    have h5 : (p.2 : ℝ) ≤ ν.card / (K + 1) := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast h4
    gcongr
  refine (sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [nsmul_eq_mul]
  have h2 : ((ν.filter fun p => ¬ p.1 < K).card : ℝ) ≤ ν.card := by
    exact_mod_cast card_le_card (filter_subset _ _)
  calc _ ≤ (ν.card : ℝ) * (ν.card / (K + 1)) ^ 2 := by gcongr
    _ = _ := by rw [div_pow]; ring

theorem sq_range_sub {n : ℕ} : ∀ {x y : ℕ}, x ≤ n → y ≤ n →
    |∑ j ∈ range x, (j : ℝ) ^ 2 - ∑ j ∈ range y, (j : ℝ) ^ 2| ≤ (n : ℝ) ^ 2 * |(x : ℝ) - y| := by
  have key : ∀ {x y : ℕ}, x ≤ y → y ≤ n →
      |∑ j ∈ range y, (j : ℝ) ^ 2 - ∑ j ∈ range x, (j : ℝ) ^ 2| ≤ (n : ℝ) ^ 2 * |(y : ℝ) - x| := by
    intro x y hxy hy
    rw [← sum_Ico_eq_sub _ hxy, abs_of_nonneg (sum_nonneg fun _ _ => by positivity),
      ← Nat.cast_sub hxy, abs_of_nonneg (Nat.cast_nonneg _)]
    refine (sum_le_card_nsmul _ _ ((n : ℝ) ^ 2) fun j hj => ?_).trans ?_
    · have : (j : ℝ) ≤ n := by exact_mod_cast (mem_Ico.1 hj).2.le.trans hy
      gcongr
    · rw [nsmul_eq_mul, Nat.card_Ico, mul_comm]
  intro x y hx hy
  rcases le_total x y with h | h
  · rw [abs_sub_comm, abs_sub_comm (x : ℝ)]; exact key h hy
  · exact key h hx

/-- Two shapes whose longest rows are close have close sums of squared column indices. -/
theorem Sq_sub {κ : Diagram} (hν : straight ν) (hκ : straight κ) (hc : κ.card = ν.card) {K : ℕ}
    {ε : ℝ} (h : ∀ k ≤ K, |(topSum ν k : ℝ) - topSum κ k| ≤ ε * ν.card) :
    |Sq ν - Sq κ| ≤ (2 * K * ε + 1 / (K + 1) ^ 2) * (ν.card : ℝ) ^ 3 := by
  rw [hν.Sq_eq K, hκ.Sq_eq K]
  have t1 := hν.tail_le K
  have t2 := hκ.tail_le K
  rw [hc] at t2
  have t3 : (0 : ℝ) ≤ ∑ p ∈ ν.filter (fun p => ¬ p.1 < K), (p.2 : ℝ) ^ 2 :=
    sum_nonneg fun _ _ => by positivity
  have t4 : (0 : ℝ) ≤ ∑ p ∈ κ.filter (fun p => ¬ p.1 < K), (p.2 : ℝ) ^ 2 :=
    sum_nonneg fun _ _ => by positivity
  have h1 : |∑ i ∈ range K, ∑ j ∈ range (rowSize ν i), (j : ℝ) ^ 2 -
      ∑ i ∈ range K, ∑ j ∈ range (rowSize κ i), (j : ℝ) ^ 2| ≤ 2 * K * ε * (ν.card : ℝ) ^ 3 := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ _ (2 * ε * (ν.card : ℝ) ^ 3) fun i hi => ?_).trans ?_
    · have h2 : rowSize ν i ≤ ν.card := card_le_card (filter_subset _ _)
      have h3 : rowSize κ i ≤ ν.card := hc ▸ card_le_card (filter_subset _ _)
      refine (sq_range_sub h2 h3).trans ?_
      have e : ∀ μ : Diagram, (rowSize μ i : ℝ) = topSum μ (i + 1) - topSum μ i := fun μ => by
        rw [topSum, sum_range_succ, ← topSum]; push_cast; ring
      have h4 := h (i + 1) (mem_range.1 hi)
      have h5 := h i (mem_range.1 hi).le
      have h6 : |(rowSize ν i : ℝ) - rowSize κ i| ≤ 2 * ε * ν.card := by
        rw [e ν, e κ]; rw [abs_le] at *; constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
      calc _ ≤ (ν.card : ℝ) ^ 2 * (2 * ε * ν.card) := by gcongr
        _ = _ := by ring
    · rw [card_range, nsmul_eq_mul]; exact le_of_eq (by ring)
  have e : (2 * K * ε + 1 / ((K : ℝ) + 1) ^ 2) * (ν.card : ℝ) ^ 3 =
      2 * K * ε * (ν.card : ℝ) ^ 3 + (ν.card : ℝ) ^ 3 / (K + 1) ^ 2 := by ring
  rw [e]
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2]

theorem D12_sub {κ : Diagram} (hν : straight ν) (hκ : straight κ) (hc : κ.card = ν.card) {K : ℕ}
    {ε : ℝ} (h : ∀ k ≤ K, |(topSum ν k : ℝ) - topSum κ k| ≤ ε * ν.card)
    (h' : ∀ k ≤ K, |(topSum (τ ν) k : ℝ) - topSum (τ κ) k| ≤ ε * ν.card) :
    |D12 ν - D12 κ| ≤ (4 * K * ε + 2 / (K + 1) ^ 2) * (ν.card : ℝ) ^ 3 + 7 * (ν.card : ℝ) ^ 2 := by
  have h1 := Sq_sub hν hκ hc h
  have h2 := Sq_sub hν.tr hκ.tr (by rw [card_tr, card_tr, hc]) (by rwa [card_tr])
  rw [card_tr] at h2
  have h3 := hν.sum_hk_sq
  have h4 := hκ.sum_hk_sq
  rw [hc] at h4
  have e : (4 * K * ε + 2 / ((K : ℝ) + 1) ^ 2) * (ν.card : ℝ) ^ 3 =
      2 * ((2 * K * ε + 1 / (K + 1) ^ 2) * (ν.card : ℝ) ^ 3) := by ring
  rw [e, D12, D12, hc]
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-! ## A dominant row -/

theorem straight.D12_row (hν : straight ν) {b : ℕ} (hb : rowSize ν 0 + b = ν.card) :
    D12 ν ≤ b * (ν.card : ℝ) ^ 2 ∧
      b * (ν.card : ℝ) ^ 2 - 3 * ν.card * (b : ℝ) ^ 2 - 2 * ν.card * b ≤ D12 ν := by
  set L := rowSize ν 0 with hL
  have hbn : (b : ℝ) ≤ ν.card := by exact_mod_cast (show b ≤ ν.card by omega)
  have hn0 : (0 : ℝ) ≤ ν.card := Nat.cast_nonneg _
  -- the cells below the first row
  have hrow : (ν.filter fun p => p.1 = 0) = (range L).image fun j => (0, j) := by
    ext ⟨i, j⟩
    simp only [mem_filter, mem_image, mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, rfl⟩; exact ⟨j, hν.mem_iff.1 h1, rfl, rfl⟩
    · rintro ⟨j, hj, rfl, rfl⟩; exact ⟨hν.mem_iff.2 hj, rfl⟩
  have hsplit : ∀ g : ℕ × ℕ → ℝ, ∑ p ∈ ν, g p = ∑ j ∈ range L, g (0, j) + ∑ p ∈ nu ν, g p := by
    intro g
    rw [← sum_filter_add_sum_filter_not ν fun p => p.1 = 0, hrow,
      sum_image fun _ _ _ _ h => (Prod.mk.inj h).2, nu]
  have hnu : (nu ν).card = b := by
    have := card_filter_add_card_filter_not (s := ν) fun p => p.1 = 0
    change L + (nu ν).card = _ at this
    omega
  have h1 : ∑ p ∈ nu ν, (hk ν p : ℝ) ^ 2 ≤ b * (b : ℝ) ^ 2 := by
    have := sum_le_card_nsmul (nu ν) (fun p => (hk ν p : ℝ) ^ 2) ((b : ℝ) ^ 2) fun p hp => by
      have : (hk ν p : ℝ) ≤ b := by exact_mod_cast hnu ▸ nu_le ν hp
      gcongr
    rwa [hnu, nsmul_eq_mul] at this
  have h1' : 0 ≤ ∑ p ∈ nu ν, (hk ν p : ℝ) ^ 2 := sum_nonneg fun _ _ => by positivity
  -- the legs of the first row
  have hleg : ∑ j ∈ range L, ((rowSize (τ ν) j - 1 : ℕ) : ℝ) ≤ b := by
    have h2 : ∑ j ∈ range L, rowSize (τ ν) j ≤ ν.card := by
      rw [← card_tr ν]; exact sum_rowSize_card _ _
    have h3 : ∑ j ∈ range L, (rowSize (τ ν) j - 1) + L = ∑ j ∈ range L, rowSize (τ ν) j := by
      calc _ = ∑ j ∈ range L, (rowSize (τ ν) j - 1 + 1) := by rw [sum_add_distrib]; simp
        _ = _ := ?_
      refine sum_congr rfl fun j hj => ?_
      have : 0 < rowSize (τ ν) j := hν.mem_iff'.1 (hν.mem_iff.2 (mem_range.1 hj))
      omega
    exact_mod_cast (show ∑ j ∈ range L, (rowSize (τ ν) j - 1) ≤ b by omega)
  have hk0 : ∀ j ∈ range L, (hk ν (0, j) : ℝ) = ((L - 1 - j : ℕ) + 1 : ℝ) +
      (rowSize (τ ν) j - 1 : ℕ) := fun j hj => by
    rw [hν.hk_eq (hν.mem_iff.2 (mem_range.1 hj)), Nat.sub_zero]; push_cast; ring
  have hkn : ∀ j ∈ range L, (hk ν (0, j) : ℝ) ≤ ν.card := fun j hj => by
    have h2 : (rowSize (τ ν) j - 1 : ℕ) ≤ b := by
      have h3 := single_le_sum (f := fun j => ((rowSize (τ ν) j - 1 : ℕ) : ℝ))
        (fun _ _ => Nat.cast_nonneg _) hj
      exact_mod_cast h3.trans hleg
    have h4 := mem_range.1 hj
    rw [hk0 j hj]
    exact_mod_cast (show L - 1 - j + 1 + (rowSize (τ ν) j - 1) ≤ ν.card by omega)
  have hrefl : ∑ j ∈ range L, ((L - 1 - j : ℕ) + 1 : ℝ) ^ 2 = ∑ j ∈ range L, ((j : ℝ) + 1) ^ 2 :=
    sum_range_reflect (fun j => ((j : ℝ) + 1) ^ 2) L
  have h2 : ∑ j ∈ range L, ((j : ℝ) + 1) ^ 2 ≤ ∑ j ∈ range L, (hk ν (0, j) : ℝ) ^ 2 := by
    rw [← hrefl]
    refine sum_le_sum fun j hj => ?_
    rw [hk0 j hj]
    have : (0 : ℝ) ≤ (rowSize (τ ν) j - 1 : ℕ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ (L - 1 - j : ℕ) := Nat.cast_nonneg _
    nlinarith
  have h3 : ∑ j ∈ range L, (hk ν (0, j) : ℝ) ^ 2 ≤ ∑ j ∈ range L, ((j : ℝ) + 1) ^ 2 +
      2 * ν.card * b := by
    rw [← hrefl]
    calc _ ≤ ∑ j ∈ range L, (((L - 1 - j : ℕ) + 1 : ℝ) ^ 2 +
          2 * ν.card * (rowSize (τ ν) j - 1 : ℕ)) := sum_le_sum fun j hj => by
            have h4 := hkn j hj
            rw [hk0 j hj] at h4 ⊢
            have h5 : (0 : ℝ) ≤ (rowSize (τ ν) j - 1 : ℕ) := Nat.cast_nonneg _
            have h6 : (0 : ℝ) ≤ (L - 1 - j : ℕ) := Nat.cast_nonneg _
            nlinarith
      _ ≤ _ := by rw [sum_add_distrib, ← mul_sum]; gcongr
  have h4 : ∑ j ∈ range ν.card, ((j : ℝ) + 1) ^ 2 = ∑ j ∈ range L, ((j : ℝ) + 1) ^ 2 +
      ∑ j ∈ range b, (((L + j : ℕ) : ℝ) + 1) ^ 2 := by
    rw [← hb, sum_range_add]
  have h5 : ∑ j ∈ range b, (((L + j : ℕ) : ℝ) + 1) ^ 2 ≤ b * (ν.card : ℝ) ^ 2 := by
    have := sum_le_card_nsmul (range b) (fun j => (((L + j : ℕ) : ℝ) + 1) ^ 2) ((ν.card : ℝ) ^ 2)
      fun j hj => by
        have h6 := mem_range.1 hj
        have : ((L + j : ℕ) : ℝ) + 1 ≤ ν.card := by
          exact_mod_cast (show L + j + 1 ≤ ν.card by omega)
        gcongr
    rwa [card_range, nsmul_eq_mul] at this
  have h6 : b * (L : ℝ) ^ 2 ≤ ∑ j ∈ range b, (((L + j : ℕ) : ℝ) + 1) ^ 2 := by
    have := card_nsmul_le_sum (range b) (fun j => (((L + j : ℕ) : ℝ) + 1) ^ 2) ((L : ℝ) ^ 2)
      fun j hj => by
        have : (L : ℝ) ≤ ((L + j : ℕ) : ℝ) + 1 := by push_cast; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
        gcongr
    rwa [card_range, nsmul_eq_mul] at this
  rw [D12, hsplit, h4]
  refine ⟨by linarith, ?_⟩
  have h7 : (L : ℝ) = ν.card - b := by rw [← hb]; push_cast; ring
  have h8 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have h9 : b * (b : ℝ) ^ 2 ≤ ν.card * (b : ℝ) ^ 2 := by gcongr
  rw [h7] at h6
  have h10 : (0 : ℝ) ≤ b * (b : ℝ) ^ 2 := by positivity
  nlinarith

end BksSkewNormality
