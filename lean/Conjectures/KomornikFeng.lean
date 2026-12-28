import Conjectures.KomornikSquarePisot
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Upper gaps of `X_m(q)` for `q ≤ √(m + 1)`, without published inputs

`KomornikSquarePisot.gaps_tendsto_zero_iff_of_feng` takes Feng's Theorem 1.4 (J. Eur. Math.
Soc. 18 (2016)) as an explicit hypothesis, `KomornikSquarePisot.FengInput`. This module proves
it, so that the equivalence holds unconditionally: for `m ≥ 1` and `1 < q ≤ √(m + 1)` the gaps of
`X_m(q)` tend to zero if and only if `q` is not a Pisot number.

The proof follows the literature.

* `finite_of_separated` (Feng, Theorems 1.6 and 1.11): for `1 < q ≤ m + 1`, if `0` is an
  isolated point of `Y_m(q) = X_m(q) - X_m(q)`, then `Y_m(q)` has finitely many points in
  `[-m / (q - 1), m / (q - 1)]`.
* `isPisot_of_finite` (Akiyama and Komornik, J. Number Theory 133 (2013), Theorem 1.1, after
  Erdős and Komornik): for `1 < q ≤ m + 1`, if that set is finite, then `q` is a Pisot number.
* `gaps_tendsto_zero_of_accumulation` (Akiyama and Komornik, Lemma 2.5, for squares): if
  `1 < q`, `q² ≤ m + 1` and `0` is not isolated in `Y_m(q²)`, then the gaps of `X_m(q)` tend to
  zero.

The results are `fengInput`, `gaps_tendsto_zero_iff`, `consecutive_gaps_tendsto_zero_iff` and
`exists_enumeration_of_not_pisot`.

Written proof: `results/komornik-upper-gaps/square-pisot.md`, which cites Feng's theorem.
-/

namespace KomornikFeng

open Filter Topology Set Polynomial
open KomornikSquarePisot

/-! ## Words and differences -/

/-- `Y_m(q)`, as differences of two digit words of the same length. -/
def diffSums (m : ℕ) (q : ℝ) : Set ℝ :=
  {z | ∃ n, ∃ x ∈ lowSums m q n, ∃ y ∈ lowSums m q n, z = y - x}

/-- `0` is an isolated point of `Y_m(q)`. -/
def Separated (m : ℕ) (q : ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∀ z ∈ diffSums m q, z ≠ 0 → c ≤ |z|

lemma append_mem {m n k : ℕ} {q x z : ℝ} (hx : x ∈ lowSums m q n) (hz : z ∈ lowSums m q k) :
    q ^ k * x + z ∈ lowSums m q (k + n) := by
  obtain ⟨d, hd, rfl⟩ := hx
  obtain ⟨e, he, rfl⟩ := hz
  refine ⟨fun i => if i < k then e i else d (i - k), fun i => ?_, ?_⟩
  · dsimp only; split
    exacts [he _, hd _]
  rw [Finset.sum_range_add, add_comm, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.1 hi]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Nat.not_lt.2 (Nat.le_add_right k i), ite_false, Nat.add_sub_cancel_left, pow_add]
    ring

lemma zero_mem_lowSums (m : ℕ) (q : ℝ) (k : ℕ) : (0 : ℝ) ∈ lowSums m q k :=
  ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp⟩

lemma lowSums_mono {m k l : ℕ} {q x : ℝ} (h : k ≤ l) (hx : x ∈ lowSums m q k) :
    x ∈ lowSums m q l := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa using append_mem (zero_mem_lowSums m q j) hx

lemma exists_digit {m n : ℕ} {q x : ℝ} (hx : x ∈ lowSums m q (n + 1)) :
    ∃ x' ∈ lowSums m q n, ∃ i : ℕ, i ≤ m ∧ x = q * x' + i := by
  obtain ⟨d, hd, rfl⟩ := hx
  refine ⟨_, ⟨fun i => d (i + 1), fun i => hd _, rfl⟩, d 0, hd 0, ?_⟩
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, mul_one]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

lemma lowSums_nonneg {m n : ℕ} {q x : ℝ} (hq : 0 ≤ q) (hx : x ∈ lowSums m q n) : 0 ≤ x :=
  digitSums_nonneg hq (lowSums_subset m q n hx)

lemma sum_top {m : ℕ} {q : ℝ} (hq : 1 < q) (n : ℕ) :
    ∑ i ∈ Finset.range n, (m : ℝ) * q ^ i = m / (q - 1) * (q ^ n - 1) := by
  have h : q - 1 ≠ 0 := by linarith
  rw [← Finset.mul_sum, geom_sum_eq (by linarith : q ≠ 1)]
  field_simp

lemma top_mem {m : ℕ} {q : ℝ} (hq : 1 < q) (n : ℕ) :
    m / (q - 1) * (q ^ n - 1) ∈ lowSums m q n :=
  ⟨fun _ => m, fun _ => le_rfl, (sum_top hq n).symm⟩

lemma le_wordTop {m n : ℕ} {q x : ℝ} (hq : 1 < q) (hx : x ∈ lowSums m q n) :
    x ≤ m / (q - 1) * (q ^ n - 1) := by
  obtain ⟨d, hd, rfl⟩ := hx
  rw [← sum_top hq n]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd i) (pow_nonneg (by linarith) _)

/-! ## Feng: an isolated zero gives finitely many small differences -/

section Feng

variable {m : ℕ} {q : ℝ}

/-- The words of length `n + k` starting with `y` cover `[qᵏ y, qᵏ (y + κ)]`. -/
lemma exists_cover (hq : 1 < q) (hqm : q ≤ m + 1) {y c : ℝ} (k : ℕ) (h1 : q ^ k * y ≤ c)
    (h2 : c + m / (q - 1) ≤ q ^ k * (y + m / (q - 1))) :
    ∃ v ∈ lowSums m q k, c ≤ q ^ k * y + v ∧ q ^ k * y + v ≤ c + m / (q - 1) := by
  set κ : ℝ := m / (q - 1) with hκ
  have hκ1 : 1 ≤ κ := by rw [hκ, le_div_iff₀ (by linarith)]; linarith
  have ht : c - q ^ k * y ≤ κ * (q ^ k - 1) := by nlinarith
  by_cases h : c - q ^ k * y + 1 ≤ κ * (q ^ k - 1)
  · obtain ⟨p, hp, hp1, hp2⟩ := lowSums_gap hq hqm k (c - q ^ k * y + 1) (by linarith) h
    exact ⟨p, hp, by linarith, by linarith⟩
  · exact ⟨_, top_mem hq k, by rw [← hκ]; linarith, by rw [← hκ]; linarith⟩

/-- The words of length `k` with value in `[t, t + κ]`. -/
noncomputable def window (m : ℕ) (q : ℝ) (k : ℕ) (t : ℝ) : Finset ℝ :=
  (lowSums_finite m q k).toFinset.filter fun z => t ≤ z ∧ z ≤ t + m / (q - 1)

lemma mem_window {k : ℕ} {t z : ℝ} :
    z ∈ window m q k t ↔ z ∈ lowSums m q k ∧ t ≤ z ∧ z ≤ t + m / (q - 1) := by
  simp [window]

lemma card_window_le {c : ℝ} (hc : 0 < c) (hsep : ∀ z ∈ diffSums m q, z ≠ 0 → c ≤ |z|)
    (k : ℕ) (t : ℝ) : (window m q k t).card ≤ ⌊m / (q - 1) / c⌋₊ + 1 := by
  rw [← Finset.card_range (⌊m / (q - 1) / c⌋₊ + 1)]
  refine Finset.card_le_card_of_injOn (fun z => ⌊(z - t) / c⌋₊) (fun z hz => ?_)
    (fun a ha b hb hab => ?_)
  · have h := mem_window.1 hz
    refine Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_floor ?_)))
    exact div_le_div_of_nonneg_right (by linarith [h.2.2]) hc.le
  · have h1 := mem_window.1 ha
    have h2 := mem_window.1 hb
    by_contra hne
    have h3 := hsep (a - b) ⟨k, b, h2.1, a, h1.1, rfl⟩ (sub_ne_zero.2 hne)
    have ha0 : 0 ≤ (a - t) / c := div_nonneg (by linarith [h1.2.1]) hc.le
    have hb0 : 0 ≤ (b - t) / c := div_nonneg (by linarith [h2.2.1]) hc.le
    have e : ⌊(a - t) / c⌋₊ = ⌊(b - t) / c⌋₊ := hab
    have h4 : |(a - t) / c - (b - t) / c| < 1 := by
      rw [abs_sub_lt_iff]
      have := Nat.floor_le ha0
      have := Nat.floor_le hb0
      have := Nat.lt_floor_add_one ((a - t) / c)
      have := Nat.lt_floor_add_one ((b - t) / c)
      rw [e] at *
      constructor <;> linarith
    rw [show (a - t) / c - (b - t) / c = (a - b) / c by ring, abs_div, abs_of_pos hc,
      div_lt_one hc] at h4
    linarith

/-- A window with the largest possible number of words, inside the range of its length. -/
lemma exists_max_window (hq : 1 < q) (hsep : Separated m q) :
    ∃ k : ℕ, ∃ t : ℝ, 0 ≤ t ∧ t + m / (q - 1) ≤ m / (q - 1) * q ^ k ∧
      ∀ k' t', (window m q k' t').card ≤ (window m q k t).card := by
  obtain ⟨c, hc, hsep⟩ := hsep
  set S : Set ℕ := range fun p : ℕ × ℝ => (window m q p.1 p.2).card with hS
  have hbdd : BddAbove S :=
    ⟨_, by rintro _ ⟨p, rfl⟩; exact card_window_le hc hsep p.1 p.2⟩
  obtain ⟨⟨k, t⟩, hkt⟩ := Nat.sSup_mem (s := S) ⟨_, ⟨(0, 0), rfl⟩⟩ hbdd
  have hmax : ∀ k' t', (window m q k' t').card ≤ (window m q k t).card := fun k' t' => by
    have h := le_csSup hbdd (show (window m q k' t').card ∈ S from ⟨(k', t'), rfl⟩)
    exact h.trans_eq hkt.symm
  have hne : (window m q k t).Nonempty := by
    have h0 : (0 : ℝ) ∈ window m q 0 0 := by
      refine mem_window.2 ⟨zero_mem_lowSums _ _ _, le_rfl, ?_⟩
      have : (0 : ℝ) ≤ m / (q - 1) := div_nonneg (Nat.cast_nonneg _) (by linarith)
      linarith
    exact Finset.card_pos.1 (lt_of_lt_of_le (Finset.card_pos.2 ⟨0, h0⟩) (hmax 0 0))
  set t' := (window m q k t).min' hne with ht'
  have ht'm := mem_window.1 ((window m q k t).min'_mem hne)
  rw [← ht'] at ht'm
  have hsub : window m q k t ⊆ window m q k t' := by
    intro z hz
    have h := mem_window.1 hz
    have h' : t' ≤ z := (window m q k t).min'_le z hz
    exact mem_window.2 ⟨h.1, h', by linarith [h.2.2, ht'm.2.1]⟩
  refine ⟨k, t', lowSums_nonneg (by linarith) ht'm.1, ?_,
    fun k' s => (hmax k' s).trans (Finset.card_le_card hsub)⟩
  have h := le_wordTop hq ht'm.1
  linarith

/-- Feng, step 1: differences below `(1 - δ) κ` take finitely many values. -/
lemma finite_step (hq : 1 < q) (hqm : q ≤ m + 1) (hsep : Separated m q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Set ℝ, F.Finite ∧ ∀ n, ∀ x ∈ lowSums m q n, ∀ y ∈ lowSums m q n,
      x ≤ y → y - x ≤ (1 - δ) * (m / (q - 1)) → y - x ∈ F := by
  obtain ⟨k, t, ht0, ht, hmax⟩ := exists_max_window hq hsep
  obtain ⟨k₁, hk₁⟩ := pow_unbounded_of_one_lt δ⁻¹ hq
  set κ : ℝ := m / (q - 1) with hκ
  have hκ0 : 0 ≤ κ := div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hq0 : 0 < q := by linarith
  have hk₁' : 1 ≤ q ^ k₁ * δ := by
    have h := mul_le_mul_of_nonneg_right hk₁.le hδ.le
    rwa [inv_mul_cancel₀ hδ.ne'] at h
  set z : ℝ := κ * (q ^ k₁ - 1) with hz
  have hzm : z ∈ lowSums m q k₁ := top_mem hq k₁
  refine ⟨(fun p : ℝ × ℝ => (q ^ k * z + p.1 - p.2) / q ^ (k₁ + k)) ''
    (lowSums m q k ×ˢ lowSums m q (k₁ + k)),
    ((lowSums_finite m q k).prod (lowSums_finite m q (k₁ + k))).image _, ?_⟩
  intro n x hx y hy hxy hd
  set x₁ : ℝ := q ^ k * (q ^ k₁ * x + z) + t with hx₁
  have hbase : q ^ k₁ * x + z ∈ lowSums m q (k₁ + n) := append_mem hx hzm
  set I := (window m q k t).image fun w => q ^ k * (q ^ k₁ * x + z) + w with hI
  have hsub : I ⊆ window m q (k + (k₁ + n)) x₁ := by
    intro a ha
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 ha
    have h := mem_window.1 hw
    rw [← hκ] at h
    refine mem_window.2 ⟨append_mem hbase h.1, ?_, ?_⟩
    · rw [hx₁]; linarith [h.2.1]
    · rw [hx₁, ← hκ]; linarith [h.2.2]
  have heq : I = window m q (k + (k₁ + n)) x₁ := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [hI, Finset.card_image_of_injective _ (fun a b h => add_left_cancel h)]
    exact hmax _ _
  have hpow : q ^ (k₁ + k) = q ^ k * q ^ k₁ := by rw [pow_add, mul_comm]
  have hqk : 0 < q ^ k := pow_pos hq0 _
  have hQ : q ^ k * κ ≤ q ^ k * q ^ k₁ * δ * κ := by
    have h := mul_le_mul_of_nonneg_left hk₁' (mul_nonneg hqk.le hκ0)
    linarith
  obtain ⟨v, hv, hv1, hv2⟩ := exists_cover hq hqm (y := y) (c := x₁) (k₁ + k) (by
      have h := mul_le_mul_of_nonneg_left hd (mul_nonneg hqk.le (pow_nonneg hq0.le k₁))
      rw [hpow, hx₁]
      nlinarith) (by
      rw [hpow, hx₁, ← hκ, hz]
      have h := mul_le_mul_of_nonneg_left hxy (mul_nonneg hqk.le (pow_nonneg hq0.le k₁))
      nlinarith)
  have hmem : q ^ (k₁ + k) * y + v ∈ I := by
    rw [heq]
    refine mem_window.2 ⟨?_, hv1, hv2⟩
    have h := append_mem hy hv
    rwa [show k + (k₁ + n) = k₁ + k + n by omega]
  obtain ⟨w, hw, he⟩ := Finset.mem_image.1 hmem
  refine ⟨(w, v), ⟨(mem_window.1 hw).1, hv⟩, ?_⟩
  change (q ^ k * z + w - v) / q ^ (k₁ + k) = y - x
  rw [div_eq_iff (pow_pos hq0 _).ne', hpow]
  rw [hpow] at he
  linear_combination he

/-- **Feng.** If `0` is isolated in `Y_m(q)` and `q ≤ m + 1`, then `Y_m(q)` has finitely many
points in `[-κ, κ]`, `κ = m / (q - 1)`. -/
theorem finite_of_separated (hq : 1 < q) (hqm : q ≤ m + 1) (hsep : Separated m q) :
    {z ∈ diffSums m q | |z| ≤ m / (q - 1)}.Finite := by
  set κ : ℝ := m / (q - 1) with hκ
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hκ1 : 1 ≤ κ := by rw [hκ, le_div_iff₀ hq1]; linarith
  have hκm : κ * (q - 1) = m := by rw [hκ]; field_simp
  have hκ0 : 0 < κ := by linarith
  obtain ⟨F, hF, hFm⟩ := finite_step hq hqm hsep (δ := 1 / (q * κ)) (by positivity)
  set G : Set ℝ := (fun p : ℝ × ℤ => q * p.1 + p.2) '' ((F ∪ Neg.neg '' F) ×ˢ
    Set.Icc (-(m : ℤ)) m) with hG
  have hGf : G.Finite := ((hF.union (hF.image _)).prod (Set.finite_Icc _ _)).image _
  obtain ⟨η, hη, hηmax⟩ := Set.exists_max_image (insert (0 : ℝ) (G ∩ Iio κ)) id
    ((hGf.inter_of_left _).insert _) ⟨0, mem_insert _ _⟩
  have hη0 : 0 ≤ η := hηmax 0 (mem_insert _ _)
  have hηκ : η < κ := by
    rcases hη with h | h
    · rw [h]; exact hκ0
    · exact h.2
  have hgap : ∀ n, ∀ x ∈ lowSums m q n, ∀ y ∈ lowSums m q n, y - x < κ → y - x ≤ η := by
    intro n
    induction n with
    | zero =>
      rintro x ⟨d, _, rfl⟩ y ⟨e, _, rfl⟩ _
      simpa using hη0
    | succ n ih =>
      intro x hx y hy hlt
      by_contra hgt
      rw [not_le] at hgt
      obtain ⟨x', hx', i, hi, rfl⟩ := exists_digit hx
      obtain ⟨y', hy', j, hj, rfl⟩ := exists_digit hy
      have hi' : (i : ℝ) ≤ m := by exact_mod_cast hi
      have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      set d := q * y' + j - (q * x' + i) with hd
      have he : q * (y' - x') = d + i - j := by rw [hd]; ring
      have hd0 : 0 < d := lt_of_le_of_lt hη0 hgt
      by_cases hcase : i = m ∧ j = 0
      · obtain ⟨rfl, rfl⟩ := hcase
        simp only [Nat.cast_zero, sub_zero] at he
        have h1 : d < y' - x' := by
          refine lt_of_mul_lt_mul_left ?_ hq0.le
          nlinarith
        have h2 : y' - x' < κ := by
          refine lt_of_mul_lt_mul_left ?_ hq0.le
          nlinarith
        linarith [ih x' hx' y' hy' h2]
      · have hij : (i : ℝ) - j ≤ m - 1 := by
          have : (i : ℤ) - j ≤ m - 1 := by omega
          exact_mod_cast this
        have h1 : y' - x' ≤ (1 - 1 / (q * κ)) * κ := by
          have e : (1 - 1 / (q * κ)) * κ = κ - 1 / q := by field_simp
          refine le_of_mul_le_mul_left ?_ hq0
          rw [e, mul_sub q κ, mul_one_div_cancel hq0.ne']
          nlinarith
        have h2 : x' - y' ≤ (1 - 1 / (q * κ)) * κ := by
          have e : (1 - 1 / (q * κ)) * κ = κ - 1 / q := by field_simp
          refine le_of_mul_le_mul_left ?_ hq0
          rw [e, mul_sub q κ, mul_one_div_cancel hq0.ne']
          nlinarith
        have hmemF : y' - x' ∈ F ∪ Neg.neg '' F := by
          rcases le_total x' y' with h | h
          · exact Or.inl (hFm n x' hx' y' hy' h h1)
          · exact Or.inr ⟨x' - y', hFm n y' hy' x' hx' h h2, by ring⟩
        have hdG : d ∈ G := by
          refine ⟨(y' - x', (j : ℤ) - i), ⟨hmemF, ?_⟩, ?_⟩
          · exact ⟨by omega, by omega⟩
          · change q * (y' - x') + (((j : ℤ) - i : ℤ) : ℝ) = d
            rw [he]; push_cast; ring
        exact absurd (hηmax d (mem_insert_of_mem _ ⟨hdG, hlt⟩)) (not_le.2 hgt)
  obtain ⟨F', hF', hF'm⟩ := finite_step hq hqm hsep (δ := 1 - η / κ)
    (by rw [sub_pos, div_lt_one hκ0]; exact hηκ)
  refine (((hF'.union (hF'.image Neg.neg)).insert (-κ)).insert κ).subset ?_
  rintro w ⟨⟨n, x, hx, y, hy, rfl⟩, hw⟩
  rcases hw.eq_or_lt with h | h
  · rcases abs_cases (y - x) with ⟨h', -⟩ | ⟨h', -⟩
    · exact Or.inl (h' ▸ h)
    · exact Or.inr (Or.inl (by linarith))
  refine Or.inr (Or.inr ?_)
  rw [abs_lt] at h
  have e : (1 - (1 - η / κ)) * κ = η := by field_simp; ring
  rcases le_total x y with hxy | hxy
  · refine Or.inl (hF'm n x hx y hy hxy ?_)
    rw [← hκ, e]
    exact hgap n x hx y hy h.2
  · refine Or.inr ⟨x - y, hF'm n y hy x hx hxy ?_, by ring⟩
    rw [← hκ, e]
    exact hgap n y hy x hx (by linarith [h.1])

end Feng

/-! ## Akiyama–Komornik: finitely many small differences force a Pisot number -/

/-- The Horner values `Pₙ(x) = ∑_{i ≤ n} sᵢ x^{n - i}`. -/
def horner {R : Type*} [CommRing R] (s : ℕ → ℤ) (x : R) : ℕ → R
  | 0 => s 0
  | n + 1 => x * horner s x n + s (n + 1)

lemma horner_eq_sum {R : Type*} [CommRing R] (s : ℕ → ℤ) (x : R) (n : ℕ) :
    horner s x n = ∑ i ∈ Finset.range (n + 1), (s i : R) * x ^ (n - i) := by
  induction n with
  | zero => simp [horner]
  | succ n ih =>
    rw [horner, ih, Finset.sum_range_succ _ (n + 1), Nat.sub_self, pow_zero, mul_one,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Nat.succ_sub (Finset.mem_range_succ_iff.1 hi), pow_succ]
    ring

lemma aeval_horner {S : Type*} [CommRing S] (s : ℕ → ℤ) (x : S) (n : ℕ) :
    aeval x (horner s (X : ℤ[X]) n) = horner s x n := by
  induction n with
  | zero => simp [horner]
  | succ n ih => simp [horner, ih]

lemma natDegree_horner_le (s : ℕ → ℤ) (n : ℕ) : (horner s (X : ℤ[X]) n).natDegree ≤ n := by
  rw [horner_eq_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  rw [← eq_intCast (C : ℤ →+* ℤ[X])]
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le n i)

lemma coeff_horner (s : ℕ → ℤ) (n : ℕ) : (horner s (X : ℤ[X]) n).coeff n = s 0 := by
  induction n with
  | zero => simp [horner]
  | succ n ih =>
    rw [horner, coeff_add, coeff_X_mul, ih, ← eq_intCast (C : ℤ →+* ℤ[X]), coeff_C_succ,
      add_zero]

/-- A difference of two words with digits `eᵢ ∈ [-m, m]` lies in `Y_m(q)`. -/
lemma sum_mem_diffSums {m n : ℕ} {q : ℝ} {e : ℕ → ℤ} (he : ∀ i, |e i| ≤ m) :
    ∑ i ∈ Finset.range n, (e i : ℝ) * q ^ i ∈ diffSums m q := by
  refine ⟨n, _, ⟨fun i => (-e i).toNat, fun i => ?_, rfl⟩,
    _, ⟨fun i => (e i).toNat, fun i => ?_, rfl⟩, ?_⟩
  · have := abs_le.1 (he i); change (-e i).toNat ≤ m; omega
  · have := abs_le.1 (he i); change (e i).toNat ≤ m; omega
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (((e i).toNat : ℤ) - ((-e i).toNat : ℤ)) = e i := by omega
  have h' : (((e i).toNat : ℝ) - ((-e i).toNat : ℝ)) = (e i : ℝ) := by exact_mod_cast h
  rw [← sub_mul, h']

lemma horner_mem_diffSums {m n : ℕ} {q : ℝ} {s : ℕ → ℤ} (hs : ∀ i, |s i| ≤ m) :
    horner s q n ∈ diffSums m q := by
  rw [horner_eq_sum, ← Finset.sum_range_reflect]
  have h := sum_mem_diffSums (m := m) (n := n + 1) (q := q) (e := fun j => s (n - j))
    (fun j => hs _)
  convert h using 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_range.1 hj
  rw [show n + 1 - 1 - j = n - j by omega, show n - (n - j) = j by omega]

/-- The sum `∑ m q^{-(i+1)}` is `m / (q - 1)`. -/
lemma hasSum_top {m : ℕ} {q : ℝ} (hq : 1 < q) :
    HasSum (fun i : ℕ => (m : ℝ) * (q ^ (i + 1))⁻¹) (m / (q - 1)) := by
  have hq0 : 0 < q := by linarith
  have h := (hasSum_geometric_of_lt_one (inv_nonneg.2 hq0.le) (inv_lt_one_of_one_lt₀ hq)).mul_left
    ((m : ℝ) * q⁻¹)
  have e : (m : ℝ) * q⁻¹ * (1 - q⁻¹)⁻¹ = m / (q - 1) := by
    have : q - 1 ≠ 0 := by linarith
    field_simp
  rw [e] at h
  refine h.congr_fun fun i => ?_
  rw [pow_succ, mul_inv, inv_pow]; ring

/-- Greedy expansions with digits `0, …, m`. -/
lemma exists_expansion {m : ℕ} {q x : ℝ} (hq : 1 < q) (hqm : q ≤ m + 1) (hx0 : 0 ≤ x)
    (hx : x ≤ m / (q - 1)) :
    ∃ e : ℕ → ℕ, (∀ i, e i ≤ m) ∧ HasSum (fun i => (e i : ℝ) * (q ^ (i + 1))⁻¹) x := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  set κ : ℝ := m / (q - 1) with hκ
  have hκ1 : 1 ≤ κ := by rw [hκ, le_div_iff₀ hq1]; linarith
  have hκm : κ * q - m = κ := by rw [hκ]; field_simp; ring
  let d : ℝ → ℕ := fun y => min m ⌊q * y⌋₊
  let T : ℕ → ℝ := fun n => Nat.rec x (fun _ y => q * y - d y) n
  have hT : ∀ n, 0 ≤ T n ∧ T n ≤ κ := by
    intro n
    induction n with
    | zero => exact ⟨hx0, hx⟩
    | succ n ih =>
      change 0 ≤ q * T n - d (T n) ∧ q * T n - d (T n) ≤ κ
      have h0 : 0 ≤ q * T n := mul_nonneg hq0.le ih.1
      have h1 := Nat.floor_le h0
      have h2 := Nat.lt_floor_add_one (q * T n)
      rcases le_or_gt m ⌊q * T n⌋₊ with h | h
      · have hd : d (T n) = m := min_eq_left h
        have h' : (m : ℝ) ≤ ⌊q * T n⌋₊ := by exact_mod_cast h
        rw [hd]
        have := mul_le_mul_of_nonneg_left ih.2 hq0.le
        exact ⟨by linarith, by linarith⟩
      · have hd : d (T n) = ⌊q * T n⌋₊ := min_eq_right h.le
        rw [hd]
        exact ⟨by linarith, by linarith⟩
  refine ⟨fun n => d (T n), fun n => min_le_left _ _, ?_⟩
  have hsum : ∀ n, ∑ i ∈ Finset.range n, (d (T i) : ℝ) * (q ^ (i + 1))⁻¹
      = x - T n * (q ^ n)⁻¹ := by
    intro n
    induction n with
    | zero => simp [T]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, show T (n + 1) = q * T n - d (T n) from rfl, pow_succ]
      field_simp
      ring
  rw [hasSum_iff_tendsto_nat_of_nonneg fun i => by positivity]
  have h0 : Tendsto (fun n => T n * (q ^ n)⁻¹) atTop (𝓝 0) := by
    have hg := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 hq0.le)
      (inv_lt_one_of_one_lt₀ hq)).const_mul κ
    rw [mul_zero] at hg
    refine squeeze_zero (fun n => mul_nonneg (hT n).1 (by positivity)) (fun n => ?_) hg
    rw [inv_pow]
    exact mul_le_mul_of_nonneg_right (hT n).2 (by positivity)
  have := h0.const_sub x
  rw [sub_zero] at this
  exact this.congr fun n => (hsum n).symm

/-- If `∑ sᵢ q^{-i} = 0` with `|sᵢ| ≤ m`, every `Pₙ(q)` is at most `m / (q - 1)`. -/
lemma abs_horner_le {m : ℕ} {q : ℝ} (hq : 1 < q) {s : ℕ → ℤ} (hs : ∀ i, |s i| ≤ m)
    (h0 : HasSum (fun i => (s i : ℝ) * (q ^ i)⁻¹) 0) (n : ℕ) : |horner s q n| ≤ m / (q - 1) := by
  have hq0 : 0 < q := by linarith
  have htail := (hasSum_nat_add_iff' (n + 1)).2 h0
  rw [zero_sub] at htail
  have h1 := htail.mul_left (q ^ n)
  have e : q ^ n * -∑ i ∈ Finset.range (n + 1), (s i : ℝ) * (q ^ i)⁻¹ = -horner s q n := by
    rw [horner_eq_sum, mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [pow_sub₀ q hq0.ne' (Finset.mem_range_succ_iff.1 hi)]
    ring
  rw [e] at h1
  have h2 : HasSum (fun j => (s (j + (n + 1)) : ℝ) * (q ^ (j + 1))⁻¹) (-horner s q n) := by
    refine h1.congr_fun fun j => ?_
    rw [show j + (n + 1) = (j + 1) + n by ring, pow_add q (j + 1) n]
    field_simp
  have hb : ∀ j, |(s (j + (n + 1)) : ℝ) * (q ^ (j + 1))⁻¹| ≤ (m : ℝ) * (q ^ (j + 1))⁻¹ := by
    intro j
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q ^ (j + 1))⁻¹)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs _) (by positivity)
  rw [← abs_neg]
  have h3 := tsum_of_norm_bounded (hasSum_top (m := m) hq)
    (f := fun j => (s (j + (n + 1)) : ℝ) * (q ^ (j + 1))⁻¹) hb
  rwa [h2.tsum_eq] at h3

/-- For `p ∉ [1, ∞)` on or outside the unit circle there is a direction `w` with `Re w > 0` in
which all partial sums of `p⁻ⁱ`, `i ≥ 1`, are nonpositive. -/
lemma exists_direction {p : ℂ} (hp : 1 ≤ ‖p‖) (hp1 : p ≠ 1) (hreal : p.im = 0 → p.re ≤ 1) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ 0 < w.re ∧
      ∀ k, ∑ i ∈ Finset.range k, (w * p⁻¹ ^ (i + 1)).re ≤ 0 := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    norm_num at hp
  have normalise : ∀ w : ℂ, 0 < w.re →
      (∀ k, ∑ i ∈ Finset.range k, (w * p⁻¹ ^ (i + 1)).re ≤ 0) →
      ∃ w : ℂ, ‖w‖ = 1 ∧ 0 < w.re ∧
        ∀ k, ∑ i ∈ Finset.range k, (w * p⁻¹ ^ (i + 1)).re ≤ 0 := by
    intro w hw hs
    have hw0 : 0 < ‖w‖ := norm_pos_iff.2 fun h => by simp [h] at hw
    have e : ∀ z : ℂ, (w / (‖w‖ : ℂ) * z).re = (w * z).re / ‖w‖ := fun z => by
      rw [div_mul_eq_mul_div, Complex.div_ofReal_re]
    refine ⟨w / (‖w‖ : ℂ), ?_, ?_, fun k => ?_⟩
    · rw [norm_div, Complex.norm_of_nonneg hw0.le, div_self hw0.ne']
    · rw [Complex.div_ofReal_re]; positivity
    · simp only [e, ← Finset.sum_div]
      exact div_nonpos_of_nonpos_of_nonneg (hs k) hw0.le
  by_cases h1 : p.re < 1
  · refine normalise (1 - p) (by simpa using h1) fun k => ?_
    have htel : ∑ i ∈ Finset.range k, (1 - p) * p⁻¹ ^ (i + 1) = p⁻¹ ^ k - 1 := by
      have e : ∀ i, (1 - p) * p⁻¹ ^ (i + 1) = p⁻¹ ^ (i + 1) - p⁻¹ ^ i := fun i => by
        rw [pow_succ]; field_simp
      simp only [e]
      rw [Finset.sum_range_sub fun i => p⁻¹ ^ i, pow_zero]
    rw [← Complex.re_sum, htel]
    have : ‖p⁻¹ ^ k‖ ≤ 1 := by
      rw [norm_pow, norm_inv]
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hp)
    have := Complex.re_le_norm (p⁻¹ ^ k)
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  rw [not_lt] at h1
  have him : p.im ≠ 0 := fun h => by
    have hre : p.re = 1 := le_antisymm (hreal h) h1
    exact hp1 (Complex.ext (by simpa using hre) (by simpa using h))
  have hgt : 1 < ‖p‖ := hp.lt_of_ne fun h => by
    have h2 : p.re * p.re + p.im * p.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, ← h, one_pow]
    have h3 : 0 < p.im * p.im := mul_self_pos.2 him
    nlinarith
  have hr1 : ‖p⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hgt
  have hp10 : p - 1 ≠ 0 := sub_ne_zero.2 hp1
  -- a `z` with `Re z > 0` whose full series has real part zero
  obtain ⟨z, hz0, hz⟩ : ∃ z : ℂ, 0 < z.re ∧ (z * (1 - p⁻¹)⁻¹).re = 0 := by
    have key : ∀ t : ℝ, ((t : ℂ) * Complex.I * (1 - p⁻¹) * (1 - p⁻¹)⁻¹).re = 0 := by
      intro t
      have h : (1 : ℂ) - p⁻¹ ≠ 0 := by
        intro h
        apply hp1
        have : p⁻¹ = 1 := by linear_combination -h
        exact inv_eq_one.1 this
      rw [mul_inv_cancel_right₀ h]
      simp
    have hre : ∀ t : ℝ, ((t : ℂ) * Complex.I * (1 - p⁻¹)).re
        = t * (-p.im / Complex.normSq p) := by
      intro t
      simp [Complex.mul_re, Complex.mul_im, Complex.inv_im, Complex.inv_re]
    have hn : 0 < Complex.normSq p := Complex.normSq_pos.2 hp0
    refine ⟨(((-p.im : ℝ)) : ℂ) * Complex.I * (1 - p⁻¹), ?_, key _⟩
    rw [hre, mul_div_assoc']
    exact div_pos (mul_self_pos.2 (neg_ne_zero.2 him)) hn
  set T : ℕ → ℝ := fun n => ∑ i ∈ Finset.range (n + 1), (z * p⁻¹ ^ i).re with hT
  have hTlim : Tendsto T atTop (𝓝 0) := by
    have h := Complex.hasSum_re ((hasSum_geometric_of_norm_lt_one hr1).mul_left z)
    rw [hz] at h
    exact h.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hT0 : T 0 = z.re := by simp [hT]
  -- the first maximal partial sum
  have hmax : ∃ n, ∀ k, T k ≤ T n := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hTlim.eventually (gt_mem_nhds (hT0 ▸ hz0)))
    obtain ⟨n, -, hn⟩ := Finset.exists_max_image (Finset.range (N + 1)) T
      ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
    refine ⟨n, fun k => ?_⟩
    rcases le_or_gt k N with h | h
    · exact hn k (Finset.mem_range.2 (Nat.lt_succ_of_le h))
    · exact (hN k h.le).le.trans (hn 0 (Finset.mem_range.2 (Nat.succ_pos _)))
  classical
  set n := Nat.find hmax with hn
  have hnmax : ∀ k, T k ≤ T n := Nat.find_spec hmax
  have hpos : 0 < (z * p⁻¹ ^ n).re := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h]; simpa using hz0
    have hlt := Nat.find_min hmax (show n - 1 < Nat.find hmax by omega)
    have hlt' : T (n - 1) < T n := by
      by_contra hle
      exact hlt fun k => (hnmax k).trans (not_lt.1 hle)
    have e : T n = T (n - 1) + (z * p⁻¹ ^ n).re := by
      simp only [hT]
      rw [Finset.sum_range_succ, show n - 1 + 1 = n by omega]
    linarith
  refine normalise (z * p⁻¹ ^ n) hpos fun k => ?_
  have e : T (n + k) = T n + ∑ i ∈ Finset.range k, (z * p⁻¹ ^ n * p⁻¹ ^ (i + 1)).re := by
    simp only [hT]
    rw [show n + k + 1 = n + 1 + k by ring, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ← pow_add, show n + 1 + i = n + (i + 1) by ring]
  linarith [hnmax (n + k)]

/-- The "lazy" expansion of Erdős and Komornik: digits `sᵢ`, `i ≥ 1`, whose signs are opposite
to those of `aᵢ`, apart from an initial segment. -/
lemma exists_lazy {m : ℕ} {q : ℝ} (hq : 1 < q) (hmq : (m : ℝ) < q) (hqm : q < m + 1)
    {a : ℕ → ℝ} (ha : ∀ k, ∑ i ∈ Finset.range k, a (i + 1) ≤ 0) :
    ∃ s : ℕ → ℤ, s 0 = -1 ∧ (∀ i, |s i| ≤ m) ∧
      HasSum (fun i => (s i : ℝ) * (q ^ i)⁻¹) 0 ∧
      ∃ k : ℕ, ∑ i ∈ Finset.range k, (s (i + 1) : ℝ) * a (i + 1) ≤ 0 ∧
        ∀ i, k < i → (s i : ℝ) * a i ≤ 0 := by
  classical
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  set κ : ℝ := m / (q - 1) with hκ
  have hκ1 : 1 < κ := by rw [hκ, one_lt_div hq1]; linarith
  set c : ℕ → ℝ := fun i => (m : ℝ) * (q ^ (i + 1))⁻¹ with hc
  have hc0 : ∀ i, 0 ≤ c i := fun i => by positivity
  have htop : HasSum c κ := hasSum_top hq
  set P : ℕ → ℕ → Prop := fun k i => i + 1 ≤ k ∨ a (i + 1) ≤ 0 with hP
  set f : ℕ → ℕ → ℝ := fun k i => if P k i then c i else 0 with hf
  have hf0 : ∀ k i, 0 ≤ f k i := fun k i => by
    simp only [hf]; split
    exacts [hc0 i, le_rfl]
  have hfc : ∀ k i, f k i ≤ c i := fun k i => by
    simp only [hf]; split
    exacts [le_rfl, hc0 i]
  have hfs : ∀ k, Summable (f k) := fun k =>
    Summable.of_nonneg_of_le (hf0 k) (hfc k) htop.summable
  have hex : ∃ k, 1 ≤ ∑' i, f k i := by
    obtain ⟨k, hk⟩ := (htop.tendsto_sum_nat.eventually (lt_mem_nhds hκ1)).exists
    refine ⟨k, hk.le.trans ?_⟩
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
      ((hfs k).sum_le_tsum (Finset.range k) fun i _ => hf0 k i)
    have : P k i := Or.inl (Finset.mem_range.1 hi)
    simp [hf, this]
  set k := Nat.find hex with hk
  set M : ℝ := ∑' i, f k i with hM
  have hM1 : 1 ≤ M := Nat.find_spec hex
  have hMκ : M ≤ κ := hasSum_le (hfc k) (hfs k).hasSum htop
  obtain ⟨e, he, hesum⟩ := exists_expansion hq hqm.le (x := 1 + (κ - M)) (by linarith)
    (by rw [← hκ]; linarith)
  set t : ℕ → ℤ := fun i => if P k i then (e i : ℤ) else (e i : ℤ) - m with ht
  have htm : ∀ i, |t i| ≤ m := fun i => by
    have := he i
    rw [abs_le]; simp only [ht]; split <;> omega
  have htsum : HasSum (fun i => (t i : ℝ) * (q ^ (i + 1))⁻¹) 1 := by
    have h := hesum.sub (htop.sub (hfs k).hasSum)
    rw [← hM, show 1 + (κ - M) - (κ - M) = 1 by ring] at h
    refine h.congr_fun fun i => ?_
    by_cases hPi : P k i
    · simp [ht, hf, hPi]
    · simp [ht, hf, hc, hPi]; ring
  set s : ℕ → ℤ := fun i => Nat.casesOn i (-1) t with hs
  refine ⟨s, rfl, fun i => ?_, ?_, ?_⟩
  · cases i with
    | zero => simpa [hs] using hm1
    | succ i => exact htm i
  · rw [← hasSum_nat_add_iff' 1]
    simpa [hs] using htsum
  refine ⟨k, ?_, fun i hi => ?_⟩
  swap
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    change (t j : ℝ) * a (j + 1) ≤ 0
    by_cases hPj : P k j
    · have haj : a (j + 1) ≤ 0 := hPj.resolve_left (by omega)
      have h0 : (0 : ℝ) ≤ t j := by
        have : (0 : ℤ) ≤ t j := by simp [ht, hPj]
        exact_mod_cast this
      exact mul_nonpos_of_nonneg_of_nonpos h0 haj
    · have haj : 0 ≤ a (j + 1) := le_of_not_ge fun h => hPj (Or.inr h)
      have h0 : (t j : ℝ) ≤ 0 := by
        have : t j ≤ 0 := by
          have := he j
          simp only [ht, hPj, ite_false]; omega
        exact_mod_cast this
      exact mul_nonpos_of_nonpos_of_nonneg h0 haj
  · change ∑ i ∈ Finset.range k, (t i : ℝ) * a (i + 1) ≤ 0
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · simp [hk0]
    obtain ⟨l, hl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    have hMl : ∑' i, f l i < 1 := not_le.1 (Nat.find_min hex (show l < Nat.find hex by omega))
    have hsame : ∀ i, i ≠ l → f k i = f l i := by
      intro i hi
      have : P k i ↔ P l i := by
        simp only [hP, hl]
        constructor <;> rintro (h | h)
        exacts [Or.inl (by omega), Or.inr h, Or.inl (by omega), Or.inr h]
      simp [hf, this]
    have hkl : f k l = c l := by
      have : P k l := Or.inl (by omega)
      simp [hf, this]
    have hal : 0 < a (l + 1) := by
      by_contra h
      rw [not_lt] at h
      have : f k = f l := funext fun i => by
        by_cases hi : i = l
        · have : P l i := Or.inr (hi ▸ h)
          rw [hi] at this ⊢
          rw [hkl]; simp [hf, this]
        · exact hsame i hi
      rw [hM, this] at hM1
      exact absurd hM1 (not_le.2 hMl)
    have hMstep : M ≤ (∑' i, f l i) + c l := by
      have h := ((hfs l).hasSum.add (hasSum_ite_eq l (c l)))
      refine hasSum_le (fun i => ?_) (hfs k).hasSum h
      by_cases hi : i = l
      · rw [hi, hkl]; simp only [ite_true]; linarith [hf0 l l]
      · rw [hsame i hi]; simp [hi]
    -- a digit below the maximum inside the initial segment is impossible
    have hdef : ∀ j, j < k → ∀ d : ℝ, (t j : ℝ) ≤ m - d → 1 ≤ M - d * (q ^ (j + 1))⁻¹ := by
      intro j hj d hd
      have h := (hfs k).hasSum.sub (hasSum_ite_eq j (d * (q ^ (j + 1))⁻¹))
      refine hasSum_le (fun i => ?_) htsum h
      have hti : (t i : ℝ) * (q ^ (i + 1))⁻¹ ≤ f k i := by
        by_cases hPi : P k i
        · have : (t i : ℝ) ≤ m := by exact_mod_cast (abs_le.1 (htm i)).2
          have h' := mul_le_mul_of_nonneg_right this
            (by positivity : (0 : ℝ) ≤ (q ^ (i + 1))⁻¹)
          simpa [hf, hPi, hc] using h'
        · have : (t i : ℝ) ≤ 0 := by
            have : t i ≤ 0 := by
              have := he i
              simp only [ht, hPi, ite_false]; omega
            exact_mod_cast this
          simpa [hf, hPi] using mul_nonpos_of_nonpos_of_nonneg this
            (by positivity : (0 : ℝ) ≤ (q ^ (i + 1))⁻¹)
      by_cases hi : i = j
      · subst hi
        have : f k i = c i := by
          have : P k i := Or.inl (by omega)
          simp [hf, this]
        simp only [ite_true, this, hc]
        have h' := mul_le_mul_of_nonneg_right hd
          (by positivity : (0 : ℝ) ≤ (q ^ (i + 1))⁻¹)
        linarith
      · simpa [hi] using hti
    have hfull : ∀ j, j < l → t j = m := by
      intro j hj
      by_contra hne
      have h1 : (t j : ℝ) ≤ m - 1 := by
        have : t j ≤ m - 1 := by
          have := (abs_le.1 (htm j)).2
          omega
        exact_mod_cast this
      have h2 := hdef j (by omega) 1 h1
      have h3 : c l ≤ (q ^ (j + 1))⁻¹ := by
        have h4 : (m : ℝ) * q ^ (j + 1) ≤ q ^ (l + 1) := by
          have h5 : q ^ (j + 2) ≤ q ^ (l + 1) := pow_le_pow_right₀ hq.le (by omega)
          have h6 := mul_le_mul_of_nonneg_right hmq.le (pow_nonneg hq0.le (j + 1))
          rw [← pow_succ'] at h6
          linarith
        simp only [hc]
        rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hq0 _), inv_mul_eq_div,
          le_div_iff₀ (pow_pos hq0 _)]
        exact h4
      linarith
    have hlast : 1 ≤ t l := by
      by_contra hne
      have h1 : (t l : ℝ) ≤ m - m := by
        have : t l ≤ 0 := by omega
        rw [sub_self]; exact_mod_cast this
      have h2 := hdef l (by omega) m h1
      simp only [hc] at hMstep
      linarith
    have hsum := ha k
    rw [hl, Finset.sum_range_succ] at hsum ⊢
    have h1 : ∑ i ∈ Finset.range l, (t i : ℝ) * a (i + 1)
        = m * ∑ i ∈ Finset.range l, a (i + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hfull i (Finset.mem_range.1 hi)]
      norm_cast
    have h2 : (t l : ℝ) * a (l + 1) ≤ m * a (l + 1) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (abs_le.1 (htm l)).2) hal.le
    have h3 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) m) hsum
    rw [mul_add] at h3
    linarith

/-- Used for conjugates on the unit circle. Let `‖uᵢ‖ = 1` with at most one `uᵢ` purely
imaginary, and let infinitely many of the integers `sᵢ` be nonzero. If `sᵢ Re uᵢ ≤ 0` for `i > k`
and the partial sum of `sᵢ uᵢ` up to `k` has negative real part, then the partial sums cannot lie
on finitely many circles about the origin. -/
lemma not_finitely_many_circles {k : ℕ} {s : ℕ → ℤ} {u : ℕ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hu : ∀ i, ‖u i‖ = 1) (hzero : {i | (u i).re = 0}.Subsingleton)
    (hsign : ∀ i, k < i → (s i : ℝ) * (u i).re ≤ 0)
    (hk : (∑ i ∈ Finset.range (k + 1), (s i : ℂ) * u i).re ≤ -ρ)
    (hfin : (range fun n => ‖∑ i ∈ Finset.range (n + 1), (s i : ℂ) * u i‖).Finite)
    (hinf : ∀ N, ∃ i > N, s i ≠ 0) : False := by
  set V : ℕ → ℂ := fun n => ∑ i ∈ Finset.range (n + 1), (s i : ℂ) * u i with hV
  set S : ℕ → ℝ := fun n => (V n).re with hS
  set T : ℕ → ℝ := fun n => (V n).im with hT
  have hSsucc : ∀ n, S (n + 1) = S n + (s (n + 1) : ℝ) * (u (n + 1)).re := by
    intro n
    simp only [hS, hV]
    rw [Finset.sum_range_succ _ (n + 1), Complex.add_re]
    simp [Complex.mul_re]
  have hTsucc : ∀ n, T (n + 1) = T n + (s (n + 1) : ℝ) * (u (n + 1)).im := by
    intro n
    simp only [hT, hV]
    rw [Finset.sum_range_succ _ (n + 1), Complex.add_im]
    simp [Complex.mul_im]
  have hanti : ∀ a b, k ≤ a → a ≤ b → S b ≤ S a := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih => linarith [hSsucc b, hsign (b + 1) (by omega)]
  have hSneg : ∀ n, k ≤ n → S n ≤ -ρ := fun n hn => (hanti k n le_rfl hn).trans hk
  obtain ⟨C, hC⟩ := hfin.bddAbove
  have hVC : ∀ n, ‖V n‖ ≤ C := fun n => hC ⟨n, rfl⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hVC 0)
  have hSC : ∀ n, |S n| ≤ C := fun n => (Complex.abs_re_le_norm _).trans (hVC n)
  have hTC : ∀ n, |T n| ≤ C := fun n => (Complex.abs_im_le_norm _).trans (hVC n)
  -- the real parts converge
  obtain ⟨α, hα, hαle⟩ : ∃ α : ℝ, Tendsto S atTop (𝓝 α) ∧ ∀ n, k ≤ n → α ≤ S n := by
    have hmono : Antitone fun j => S (j + k) := fun a b hab =>
      hanti _ _ (Nat.le_add_left _ _) (Nat.add_le_add_right hab k)
    have hbdd : BddBelow (range fun j => S (j + k)) :=
      ⟨-C, by rintro _ ⟨j, rfl⟩; exact (abs_le.1 (hSC _)).1⟩
    refine ⟨_, (tendsto_add_atTop_iff_nat k).1 (tendsto_atTop_ciInf hmono hbdd), fun n hn => ?_⟩
    have := ciInf_le hbdd (n - k)
    rwa [Nat.sub_add_cancel hn] at this
  -- a subsequence on one circle with convergent imaginary parts
  obtain ⟨r, hr⟩ : ∃ r : ℝ, {n | ‖V n‖ = r}.Infinite := by
    by_contra h
    have h' : ∀ r : ℝ, {n | ‖V n‖ = r}.Finite := fun r => Set.not_infinite.1 fun hi => h ⟨r, hi⟩
    exact Set.infinite_univ ((hfin.biUnion fun r _ => h' r).subset fun n _ =>
      mem_biUnion (x := ‖V n‖) ⟨n, rfl⟩ rfl)
  obtain ⟨β, -, ψ, hψ, hβ⟩ := tendsto_subseq_of_bounded
    (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := C))
    (x := fun j => T (Nat.nth (fun n => ‖V n‖ = r) j))
    (fun j => by simpa using hTC _)
  set φ : ℕ → ℕ := fun j => Nat.nth (fun n => ‖V n‖ = r) (ψ j) with hφ
  have hφr : ∀ j, ‖V (φ j)‖ = r := fun j => Nat.nth_mem_of_infinite hr _
  have hφt : Tendsto φ atTop atTop :=
    ((Nat.nth_strictMono hr).comp hψ).tendsto_atTop
  have hTφ : Tendsto (fun j => T (φ j)) atTop (𝓝 β) := hβ
  -- the increments become almost purely imaginary integers
  set ε : ℝ := ρ / (C + 1) with hε
  have hε0 : 0 < ε := div_pos hρ (by linarith)
  have hεC : ε * C < ρ := by
    rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  have hstep0 : Tendsto (fun n => S (n + 1) - S n) atTop (𝓝 0) := by
    have := (hα.comp (tendsto_add_atTop_nat 1)).sub hα
    rwa [sub_self] at this
  obtain ⟨I₀, hI₀⟩ := Metric.tendsto_atTop.1 hstep0 ε hε0
  set I := max I₀ k with hI
  have happrox : ∀ n, I ≤ n → ∃ N : ℤ,
      |(s (n + 1) : ℝ) * (u (n + 1)).im - N| ≤ ε * (S n - S (n + 1)) := by
    intro n hn
    set a := (u (n + 1)).re with ha
    set b := (u (n + 1)).im with hb
    have hab : a * a + b * b = 1 := by
      rw [ha, hb, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hu, one_pow]
    have ht : (s (n + 1) : ℝ) * a ≤ 0 := hsign _ (by omega)
    have hdiff : S n - S (n + 1) = -((s (n + 1) : ℝ) * a) := by rw [hSsucc, ← ha]; ring
    by_cases h0 : s (n + 1) = 0
    · exact ⟨0, by rw [hdiff, h0]; simp⟩
    have hs1 : (1 : ℝ) ≤ |(s (n + 1) : ℝ)| := by
      exact_mod_cast Int.one_le_abs h0
    have hsmall : |a| ≤ ε := by
      have h := hI₀ n (le_trans (le_max_left _ _) hn)
      rw [Real.dist_eq, sub_zero, abs_sub_comm, hdiff, abs_neg, abs_mul] at h
      exact (le_mul_of_one_le_left (abs_nonneg a) hs1).trans h.le
    obtain ⟨σ, hσ⟩ : ∃ σ : ℤ, b - σ = 0 ∨ |b - σ| = 1 - |b| ∧ |b| ≤ 1 := by
      have hb1 : |b| ≤ 1 := by
        rw [abs_le]; constructor <;> nlinarith [mul_self_nonneg a]
      have hb2 := abs_le.1 hb1
      rcases le_total 0 b with h | h
      · refine ⟨1, Or.inr ⟨?_, hb1⟩⟩
        rw [Int.cast_one, abs_of_nonneg h, abs_of_nonpos (by linarith [hb2.2])]; ring
      · refine ⟨-1, Or.inr ⟨?_, hb1⟩⟩
        rw [Int.cast_neg, Int.cast_one, abs_of_nonpos h, abs_of_nonneg (by linarith [hb2.1])]
        ring
    have hbσ : |b - σ| ≤ a * a := by
      rcases hσ with h | ⟨h, hb1⟩
      · rw [h, abs_zero]; exact mul_self_nonneg a
      · rw [h]
        have h2 : |b| * |b| = b * b := abs_mul_abs_self b
        nlinarith [abs_nonneg b]
    refine ⟨s (n + 1) * σ, ?_⟩
    rw [Int.cast_mul, ← mul_sub, abs_mul, hdiff, ← abs_of_nonpos ht, abs_mul]
    calc |(s (n + 1) : ℝ)| * |b - σ| ≤ |(s (n + 1) : ℝ)| * (|a| * |a|) := by
          rw [abs_mul_abs_self]
          exact mul_le_mul_of_nonneg_left hbσ (abs_nonneg _)
      _ ≤ |(s (n + 1) : ℝ)| * (ε * |a|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsmall (abs_nonneg _))
            (abs_nonneg _)
      _ = ε * (|(s (n + 1) : ℝ)| * |a|) := by ring
  have hblock : ∀ a b, I ≤ a → a ≤ b → ∃ N : ℤ, |T b - T a - N| ≤ ε * (S a - S b) := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => exact ⟨0, by simp⟩
    | succ b hab ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨N', hN'⟩ := happrox b (ha.trans hab)
      refine ⟨N + N', ?_⟩
      have e : T (b + 1) - T a - ((N + N' : ℤ) : ℝ)
          = (T b - T a - N) + ((s (b + 1) : ℝ) * (u (b + 1)).im - N') := by
        rw [hTsucc, Int.cast_add]; ring
      rw [e]
      refine (abs_add_le _ _).trans ((add_le_add hN hN').trans_eq ?_)
      ring
  -- two far apart points of the subsequence
  have hev : ∀ᶠ j in atTop, I ≤ φ j ∧ |T (φ j) - β| < 1 / 4 ∧ ε * (S (φ j) - α) < 1 / 2 := by
    refine (hφt.eventually_ge_atTop I).and ((Metric.tendsto_nhds.1 hTφ _ (by norm_num)).and ?_)
    have h := ((hα.comp hφt).sub_const α).const_mul ε
    rw [sub_self, mul_zero] at h
    exact h.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 hev
  obtain ⟨haI, haT, haS⟩ := hj₀ j₀ le_rfl
  set a := φ j₀ with ha
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, ∀ i, i₀ < i → (u i).re ≠ 0 := by
    by_cases h : ∃ i, (u i).re = 0
    · obtain ⟨i₀, h₀⟩ := h
      exact ⟨i₀, fun i hi h1 => hi.ne (hzero h₀ h1)⟩
    · exact ⟨0, fun i _ h1 => h ⟨i, h1⟩⟩
  obtain ⟨i, hi, hsi⟩ := hinf (max a i₀)
  obtain ⟨j, hj, hij⟩ := ((eventually_ge_atTop j₀).and (hφt.eventually_ge_atTop i)).exists
  obtain ⟨-, hbT, -⟩ := hj₀ j hj
  set b := φ j with hb
  have hai : a < i := lt_of_le_of_lt (le_max_left _ _) hi
  have hab : a ≤ b := hai.le.trans hij
  have hka : k ≤ a := (le_max_right _ _).trans haI
  have hstrict : S b < S a := by
    obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
    have h1 := hanti (l + 1) b (by omega) hij
    have h2 := hanti a l hka (by omega)
    have h3 : (s (l + 1) : ℝ) * (u (l + 1)).re < 0 := by
      refine (hsign _ (by omega)).lt_of_ne (mul_ne_zero (by exact_mod_cast hsi) ?_)
      exact hi₀ _ (lt_of_le_of_lt (le_max_right _ _) hi)
    linarith [hSsucc l]
  obtain ⟨N, hN⟩ := hblock a b haI hab
  have hsmall : ε * (S a - S b) < 1 / 2 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hε0.le) haS
    linarith [hαle b (hka.trans hab)]
  have hN0 : N = 0 := by
    have h1 : |T b - T a| < 1 / 2 := by
      have := abs_sub_lt_iff.1 haT
      have := abs_sub_lt_iff.1 hbT
      rw [abs_sub_lt_iff]; constructor <;> linarith
    have h2 : |(N : ℝ)| < 1 := by
      have h3 := abs_lt.1 h1
      have h4 := abs_le.1 hN
      rw [abs_lt]; constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
    have h5 : |N| < 1 := by exact_mod_cast h2
    exact Int.abs_lt_one_iff.1 h5
  rw [hN0, Int.cast_zero, sub_zero] at hN
  have hcirc : ∀ n, ‖V n‖ = r → S n * S n + T n * T n = r ^ 2 := fun n hn => by
    rw [← hn, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have heq : (S a - S b) * -(S a + S b) = (T a - T b) * (T a + T b) := by
    have h1 := hcirc a (hφr j₀)
    have h2 := hcirc b (hφr j)
    linear_combination h2 - h1
  have h1 : (S a - S b) * (2 * ρ) ≤ (S a - S b) * -(S a + S b) :=
    mul_le_mul_of_nonneg_left (by linarith [hSneg a hka, hSneg b (hka.trans hab)])
      (by linarith)
  have h2 : (T a - T b) * (T a + T b) ≤ ε * (S a - S b) * (2 * C) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul (abs_sub_comm (T a) (T b) ▸ hN) ?_ (abs_nonneg _) (mul_nonneg hε0.le (by linarith))
    refine (abs_add_le _ _).trans ?_
    linarith [hTC a, hTC b]
  have h3 : 0 < (S a - S b) * (ρ - ε * C) := mul_pos (by linarith) (by linarith)
  nlinarith

/-- The case `m < q < m + 1` of `isPisot_of_finite`. -/
lemma isPisot_of_finite_of_lt {m : ℕ} {q : ℝ} (hq : 1 < q) (hmq : (m : ℝ) < q) (hqm : q < m + 1)
    (hfin : {z ∈ diffSums m q | |z| ≤ m / (q - 1)}.Finite) : IsPisot q := by
  have hq0 : 0 < q := by linarith
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  set D : Set ℝ := {z ∈ diffSums m q | |z| ≤ m / (q - 1)} with hD
  have hstate : ∀ s : ℕ → ℤ, (∀ i, |s i| ≤ m) → HasSum (fun i => (s i : ℝ) * (q ^ i)⁻¹) 0 →
      ∀ n, horner s q n ∈ D := fun s hs h0 n =>
    ⟨horner_mem_diffSums hs, abs_horner_le hq hs h0 n⟩
  obtain ⟨e, he, hesum⟩ := exists_expansion hq hqm.le (x := 1) zero_le_one
    (by rw [one_le_div (by linarith)]; linarith)
  -- `q` is an algebraic integer
  have hint : IsIntegral ℤ q := by
    set s : ℕ → ℤ := fun i => Nat.casesOn i (-1) (fun j => (e j : ℤ)) with hs
    have hsm : ∀ i, |s i| ≤ m := fun i => by
      cases i with
      | zero => simpa [hs] using hm1
      | succ i => simpa [hs] using he i
    have h0 : HasSum (fun i => (s i : ℝ) * (q ^ i)⁻¹) 0 := by
      rw [← hasSum_nat_add_iff' 1]
      simpa [hs] using hesum
    obtain ⟨a, b, hab, heq⟩ : ∃ a b : ℕ, a < b ∧ horner s q a = horner s q b := by
      obtain ⟨a, b, hne, he⟩ := hfin.exists_lt_map_eq_of_forall_mem (hstate s hsm h0)
      exact ⟨a, b, hne, he⟩
    set Pb : ℤ[X] := -horner s (X : ℤ[X]) b with hPb
    have hmonic : Pb.Monic := by
      refine monic_of_natDegree_le_of_coeff_eq_one b ?_ ?_
      · rw [hPb, natDegree_neg]; exact natDegree_horner_le s b
      · rw [hPb, coeff_neg, coeff_horner]; simp [hs]
    have hdeg : Pb.natDegree = b := by
      refine le_antisymm (by rw [hPb, natDegree_neg]; exact natDegree_horner_le s b) ?_
      refine le_natDegree_of_ne_zero ?_
      rw [hPb, coeff_neg, coeff_horner]; simp [hs]
    have hmonic' : (Pb + horner s (X : ℤ[X]) a).Monic := by
      refine hmonic.add_of_left (degree_lt_degree ?_)
      rw [hdeg]
      exact lt_of_le_of_lt (natDegree_horner_le s a) hab
    refine ⟨_, hmonic', ?_⟩
    rw [← aeval_def, map_add, hPb, map_neg, aeval_horner, aeval_horner, heq]
    ring
  refine ⟨hint, hq, fun p hp hpq => ?_⟩
  by_contra hnorm
  rw [not_lt] at hnorm
  have hintQ : IsIntegral ℚ q := hint.tower_top
  -- integer relations at `q` hold at `p`
  have htransfer : ∀ Q : ℤ[X], aeval q Q = 0 → aeval p Q = 0 := by
    intro Q hQ
    have h1 : aeval q (Q.map (algebraMap ℤ ℚ)) = 0 := by rwa [aeval_map_algebraMap]
    have h2 := aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ q h1) hp
    rwa [aeval_map_algebraMap] at h2
  have hrel : ∀ (s : ℕ → ℤ) (a b : ℕ), horner s q a = horner s q b →
      horner s p a = horner s p b := by
    intro s a b h
    have h' := htransfer (horner s X a - horner s X b)
      (by rw [map_sub, aeval_horner, aeval_horner, h, sub_self])
    rwa [map_sub, aeval_horner, aeval_horner, sub_eq_zero] at h'
  have hzero : ∀ (s : ℕ → ℤ) (a : ℕ), horner s q a = 0 → horner s p a = 0 := by
    intro s a h
    have h' := htransfer (horner s X a) (by rw [aeval_horner, h])
    rwa [aeval_horner] at h'
  have hfinp : ∀ s : ℕ → ℤ, (∀ n, horner s q n ∈ D) → (range (horner s p)).Finite := by
    intro s hs
    have : ∀ z : ℝ, ∃ w : ℂ, ∀ n, horner s q n = z → horner s p n = w := by
      intro z
      by_cases h : ∃ n, horner s q n = z
      · obtain ⟨k, hk⟩ := h
        exact ⟨horner s p k, fun n hn => hrel s n k (hn.trans hk.symm)⟩
      · exact ⟨0, fun n hn => absurd ⟨n, hn⟩ h⟩
    choose σ hσ using this
    exact (hfin.image σ).subset (range_subset_iff.2 fun n => ⟨_, hs n, (hσ _ n rfl).symm⟩)
  have hp0 : p ≠ 0 := by
    rintro rfl
    norm_num at hnorm
  have hpart : ∀ (s : ℕ → ℤ) (n : ℕ),
      ∑ i ∈ Finset.range (n + 1), (s i : ℂ) * p⁻¹ ^ i = p⁻¹ ^ n * horner s p n := by
    intro s n
    rw [horner_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inv_pow, inv_pow, pow_sub₀ p hp0 (Finset.mem_range_succ_iff.1 hi)]
    field_simp
  -- if `‖p‖ > 1`, the partial sums at `p` tend to zero
  have hbig : 1 < ‖p‖ → ∀ s : ℕ → ℤ, (∀ n, horner s q n ∈ D) →
      Tendsto (fun n => ∑ i ∈ Finset.range (n + 1), (s i : ℂ) * p⁻¹ ^ i) atTop (𝓝 0) := by
    intro h s hs
    obtain ⟨C, hC⟩ := (hfinp s hs).isBounded.exists_norm_le
    have h1 : ‖p⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg p⁻¹) h1).mul_const C
    rw [zero_mul] at h2
    refine squeeze_zero_norm (fun n => ?_) h2
    rw [hpart, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (hC _ ⟨n, rfl⟩) (by positivity)
  have hroot : ∀ n : ℕ, 0 < n → p ^ n ≠ 1 := by
    intro n hn h
    have hmin : minpoly ℚ q = minpoly ℚ p :=
      minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hintQ) hp (minpoly.monic hintQ)
    have h1 : aeval p (X ^ n - 1 : ℚ[X]) = 0 := by simp [h]
    have h2 := aeval_eq_zero_of_dvd_aeval_eq_zero (hmin ▸ minpoly.dvd ℚ p h1) (minpoly.aeval ℚ q)
    simp only [map_sub, map_pow, aeval_X, map_one, sub_eq_zero] at h2
    exact (one_lt_pow₀ hq hn.ne').ne' h2
  have hp1 : p ≠ 1 := by simpa using hroot 1 one_pos
  by_cases hreal : p.im = 0 ∧ 1 < p.re
  · -- a real conjugate larger than one: compare the two expansions of `1`
    set x := p.re with hx
    have hpx : p = (x : ℂ) := Complex.ext (by simp [hx]) (by simp [hreal.1])
    have hxq : x ≠ q := fun h => hpq (by rw [hpx, h])
    have hx0 : 0 < x := by linarith [hreal.2]
    set s : ℕ → ℤ := fun i => Nat.casesOn i (-1) (fun j => (e j : ℤ)) with hs
    have hsm : ∀ i, |s i| ≤ m := fun i => by
      cases i with
      | zero => simpa [hs] using hm1
      | succ i => simpa [hs] using he i
    have h0 : HasSum (fun i => (s i : ℝ) * (q ^ i)⁻¹) 0 := by
      rw [← hasSum_nat_add_iff' 1]
      simpa [hs] using hesum
    have hxb : 1 < ‖p‖ := by
      rw [hpx, Complex.norm_of_nonneg hx0.le]; exact hreal.2
    have hlim := (Complex.continuous_re.tendsto _).comp (hbig hxb s (hstate s hsm h0))
    have hlim' : Tendsto (fun n => ∑ i ∈ Finset.range n, (e i : ℝ) * (x ^ (i + 1))⁻¹) atTop
        (𝓝 1) := by
      have h := hlim.add_const 1
      rw [Complex.zero_re, zero_add] at h
      refine h.congr fun n => ?_
      have hc : ∑ i ∈ Finset.range (n + 1), (s i : ℂ) * p⁻¹ ^ i
          = ((∑ i ∈ Finset.range (n + 1), (s i : ℝ) * (x ^ i)⁻¹ : ℝ) : ℂ) := by
        push_cast
        simp only [hpx, inv_pow]
      simp only [Function.comp_apply]
      rw [hc, Complex.ofReal_re, Finset.sum_range_succ']
      simp [hs]
    have hxsum : HasSum (fun i => (e i : ℝ) * (x ^ (i + 1))⁻¹) 1 :=
      (hasSum_iff_tendsto_nat_of_nonneg (fun i => by positivity) _).2 hlim'
    -- each term at the larger base is at most the ratio times the term at the smaller one
    have hcomp : ∀ y z : ℝ, 0 < y → y ≤ z → ∀ i : ℕ,
        (e i : ℝ) * (z ^ (i + 1))⁻¹ ≤ y / z * ((e i : ℝ) * (y ^ (i + 1))⁻¹) := by
      intro y z hy hyz i
      have hz : 0 < z := hy.trans_le hyz
      have h1 : (z ^ (i + 1))⁻¹ ≤ y / z * (y ^ (i + 1))⁻¹ := by
        have e1 : y / z * (y ^ (i + 1))⁻¹ = (z * y ^ i)⁻¹ := by
          rw [pow_succ]; field_simp
        rw [e1, pow_succ']
        exact inv_anti₀ (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.le hyz i) hz.le)
      calc (e i : ℝ) * (z ^ (i + 1))⁻¹ ≤ (e i : ℝ) * (y / z * (y ^ (i + 1))⁻¹) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ = y / z * ((e i : ℝ) * (y ^ (i + 1))⁻¹) := by ring
    rcases lt_or_gt_of_ne hxq with h | h
    · have h1 := hasSum_le (hcomp x q hx0 h.le) hesum (hxsum.mul_left (x / q))
      rw [mul_one, one_le_div hq0] at h1
      linarith
    · have h1 := hasSum_le (hcomp q x hq0 h.le) hxsum (hesum.mul_left (q / x))
      rw [mul_one, one_le_div hx0] at h1
      linarith
  -- otherwise a lazy expansion separates `q` from `p`
  obtain ⟨w, hw, hwre, hwsum⟩ := exists_direction hnorm hp1
    (fun h => not_lt.1 fun h' => hreal ⟨h, h'⟩)
  set u : ℕ → ℂ := fun i => w * p⁻¹ ^ i with hu
  obtain ⟨s, hs0, hsm, h0, k, hk, hsign⟩ := exists_lazy hq hmq hqm (a := fun i => (u i).re) hwsum
  have hD' := hstate s hsm h0
  set V : ℕ → ℂ := fun n => ∑ i ∈ Finset.range (n + 1), (s i : ℂ) * u i with hV
  have hVeq : ∀ n, V n = w * (p⁻¹ ^ n * horner s p n) := by
    intro n
    rw [← hpart, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [hu]; ring
  have hVre : ∀ n, (V n).re = ∑ i ∈ Finset.range (n + 1), (s i : ℝ) * (u i).re := by
    intro n
    simp only [hV, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [Complex.mul_re]
  have hVk : (V k).re ≤ -w.re := by
    rw [hVre, Finset.sum_range_succ', hs0]
    simp only [hu, pow_zero, mul_one] at hk ⊢
    push_cast
    linarith
  have hVneg : ∀ n, k ≤ n → (V n).re ≤ -w.re := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hVk
    | succ n hn ih =>
      rw [hVre, Finset.sum_range_succ, ← hVre]
      have := hsign (n + 1) (by omega)
      linarith
  rcases hnorm.lt_or_eq with hbig1 | hone
  · have h1 := (Complex.continuous_re.tendsto _).comp ((hbig hbig1 s hD').const_mul w)
    rw [mul_zero, Complex.zero_re] at h1
    have h2 : (0 : ℝ) ≤ -w.re := by
      refine le_of_tendsto h1 (eventually_atTop.2 ⟨k, fun n hn => ?_⟩)
      have e1 : ∑ i ∈ Finset.range (n + 1), (s i : ℂ) * p⁻¹ ^ i = p⁻¹ ^ n * horner s p n :=
        hpart s n
      simp only [Function.comp_apply, e1, ← hVeq]
      exact hVneg n hn
    linarith
  have hpn : ∀ i : ℕ, ‖p⁻¹ ^ i‖ = 1 := fun i => by
    rw [norm_pow, norm_inv, ← hone, inv_one, one_pow]
  have hun : ∀ i, ‖u i‖ = 1 := fun i => by
    simp only [hu]; rw [norm_mul, hw, hpn, one_mul]
  refine not_finitely_many_circles (k := k) hwre hun ?_
    (fun i hi => hsign i hi) hVk ?_ ?_
  · -- at most one direction is purely imaginary, as `p` is not a root of unity
    have hsq : ∀ i, (u i).re = 0 → u i ^ 2 = -1 := by
      intro i hi
      have h1 : (u i).im * (u i).im = 1 := by
        have h := Complex.normSq_apply (u i)
        rw [Complex.normSq_eq_norm_sq, hun, hi] at h
        linear_combination -h
      have h2 : ((u i).im : ℂ) * ((u i).im : ℂ) = 1 := by exact_mod_cast h1
      have h3 : u i = ((u i).im : ℂ) * Complex.I := Complex.ext (by simp [hi]) (by simp)
      rw [h3, mul_pow, Complex.I_sq, pow_two, h2, one_mul]
    have hlt : ∀ i j, i < j → (u i).re = 0 → (u j).re = 0 → False := by
      intro i j hij hi hj
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
      have h := (hsq _ hj).trans (hsq _ hi).symm
      have e1 : u (i + d + 1) = u i * p⁻¹ ^ (d + 1) := by
        simp only [hu]; rw [show i + d + 1 = i + (d + 1) by ring, pow_add, mul_assoc]
      rw [e1, mul_pow, hsq i hi, ← pow_mul] at h
      have h1 : p⁻¹ ^ ((d + 1) * 2) = 1 := by linear_combination -h
      rw [inv_pow, inv_eq_one] at h1
      exact hroot _ (by omega) h1
    intro i hi j hj
    rcases lt_trichotomy i j with h | h | h
    exacts [(hlt i j h hi hj).elim, h, (hlt j i h hj hi).elim]
  · refine ((hfinp s hD').image fun z => ‖z‖).subset ?_
    rintro _ ⟨n, rfl⟩
    refine ⟨horner s p n, ⟨n, rfl⟩, ?_⟩
    change ‖horner s p n‖ = ‖V n‖
    rw [hVeq, norm_mul, norm_mul, hw, hpn, one_mul, one_mul]
  · intro N
    by_contra h
    have hz : ∀ i, N < i → s i = 0 := fun i hi => by
      by_contra h'
      exact h ⟨i, hi, h'⟩
    have hgrow : ∀ {R : Type} [CommRing R] (x : R) (j : ℕ),
        horner s x (N + j) = x ^ j * horner s x N := by
      intro R _ x j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [← add_assoc, horner, ih, hz _ (by omega), Int.cast_zero, add_zero, pow_succ']
        ring
    have hN : horner s q N = 0 := by
      by_contra hne
      obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (m / (q - 1) / |horner s q N|) hq
      have h1 := abs_horner_le hq hsm h0 (N + j)
      rw [hgrow, abs_mul, abs_of_pos (pow_pos hq0 _)] at h1
      rw [div_lt_iff₀ (abs_pos.2 hne)] at hj
      linarith
    have h1 := hVneg (N + k) (Nat.le_add_left _ _)
    rw [hVeq, hgrow, hzero s N hN] at h1
    simp only [mul_zero, Complex.zero_re] at h1
    linarith

/-- **Akiyama and Komornik**, after Erdős and Komornik. If `1 < q ≤ m + 1` and `Y_m(q)` has
finitely many points in `[-κ, κ]`, `κ = m / (q - 1)`, then `q` is a Pisot number. -/
theorem isPisot_of_finite {m : ℕ} {q : ℝ} (hq : 1 < q) (hqm : q ≤ m + 1)
    (hfin : {z ∈ diffSums m q | |z| ≤ m / (q - 1)}.Finite) : IsPisot q := by
  have hq0 : 0 < q := by linarith
  set l := ⌈q⌉₊ - 1 with hl
  have hc1 : 1 < ⌈q⌉₊ := Nat.lt_ceil.2 (by simpa using hq)
  have hl1 : l + 1 = ⌈q⌉₊ := by omega
  have hlr : ((l : ℝ) + 1) = ⌈q⌉₊ := by exact_mod_cast hl1
  have hlq : (l : ℝ) < q := by
    have := Nat.ceil_lt_add_one hq0.le
    linarith
  have hql : q ≤ l + 1 := hlr ▸ Nat.le_ceil q
  have hlm : l ≤ m := by
    have : ⌈q⌉₊ ≤ m + 1 := Nat.ceil_le.2 (by exact_mod_cast hqm)
    omega
  rcases hql.eq_or_lt with h | h
  · have e : q = ((l + 1 : ℕ) : ℝ) := by rw [h]; push_cast; rfl
    rw [e]
    exact isPisot_natCast (by omega)
  refine isPisot_of_finite_of_lt hq hlq h (hfin.subset ?_)
  rintro z ⟨⟨n, x, ⟨d, hd, hx⟩, y, ⟨d', hd', hy⟩, hz⟩, hzl⟩
  refine ⟨⟨n, x, ⟨d, fun i => (hd i).trans hlm, hx⟩, y, ⟨d', fun i => (hd' i).trans hlm, hy⟩, hz⟩,
    hzl.trans ?_⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast hlm) (by linarith)

/-! ## The gaps of `X_m(q)` from the differences at `q²` -/

/-- If `0` is not isolated in `Y_m(r)`, then `X_m(r)` is `δ`-dense on arbitrarily long
intervals. -/
lemma exists_dense_interval {m : ℕ} {r δ : ℝ} (hr : 1 < r) (hsep : ¬ Separated m r)
    (hδ : 0 < δ) (L : ℕ) :
    ∃ K : ℕ, ∃ A ∈ lowSums m r K, ∃ B ∈ lowSums m r K, (L : ℝ) * (δ / r) ≤ B - A ∧
      ∀ x, A ≤ x → x ≤ B → ∃ c ∈ lowSums m r K, |c - x| < δ := by
  have hr0 : 0 < r := by linarith
  -- arbitrarily small positive differences
  have hsmall : ∀ η > (0 : ℝ), ∃ n, ∃ a ∈ lowSums m r n, ∃ b ∈ lowSums m r n,
      0 < a - b ∧ a - b < η := by
    intro η hη
    by_contra h
    refine hsep ⟨η, hη, fun z hz hz0 => ?_⟩
    obtain ⟨n, x, hx, y, hy, rfl⟩ := hz
    rcases lt_or_gt_of_ne hz0 with h0 | h0
    · rw [abs_of_neg h0]
      by_contra h'
      exact h ⟨n, x, hx, y, hy, by linarith, by linarith⟩
    · rw [abs_of_pos h0]
      by_contra h'
      exact h ⟨n, y, hy, x, hx, h0, not_le.1 h'⟩
  induction L with
  | zero =>
    refine ⟨0, 0, zero_mem_lowSums _ _ _, 0, zero_mem_lowSums _ _ _, by simp, fun x h1 h2 => ?_⟩
    exact ⟨0, zero_mem_lowSums _ _ _, by rw [le_antisymm h2 h1]; simpa using hδ⟩
  | succ L ih =>
    obtain ⟨K, A, hA, B, hB, hlen, hdense⟩ := ih
    obtain ⟨n, a, ha, b, hb, h0, hlt⟩ := hsmall (δ / r / r ^ K) (by positivity)
    set y := a - b with hy
    -- the first power of `r` that brings `y` above `δ / r`
    have hex : ∃ j, δ / r ≤ r ^ j * y := by
      obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (δ / r / y) hr
      exact ⟨j, ((div_lt_iff₀ h0).1 hj).le⟩
    classical
    set j := Nat.find hex with hj
    have hjge : δ / r ≤ r ^ j * y := Nat.find_spec hex
    have hKy : r ^ K * y < δ / r := by
      rw [mul_comm]; exact (lt_div_iff₀ (pow_pos hr0 _)).1 hlt
    have hKj : K < j := by
      by_contra h
      have h1 : r ^ j * y ≤ r ^ K * y :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr.le (not_lt.1 h)) h0.le
      linarith
    have hjlt : r ^ j * y < δ := by
      have h1 := Nat.find_min hex (show j - 1 < Nat.find hex by omega)
      have e : r ^ j = r * r ^ (j - 1) := by rw [← pow_succ']; congr 1; omega
      rw [not_le, lt_div_iff₀ hr0] at h1
      rw [e]; linarith
    have happ : ∀ w ∈ lowSums m r n, ∀ c ∈ lowSums m r K,
        r ^ j * w + c ∈ lowSums m r (j + n) := fun w hw c hc =>
      append_mem hw (lowSums_mono hKj.le hc)
    have hup : ∀ c ∈ lowSums m r K, c ∈ lowSums m r (j + n) := fun c hc =>
      lowSums_mono (by omega) hc
    have e : r ^ j * a = r ^ j * b + r ^ j * y := by rw [hy]; ring
    refine ⟨j + n, r ^ j * b + A, happ b hb A hA, r ^ j * a + B, happ a ha B hB, ?_,
      fun x h1 h2 => ?_⟩
    · push_cast; linarith
    rcases le_or_gt x (r ^ j * b + B) with h | h
    · obtain ⟨c, hc, habs⟩ := hdense (x - r ^ j * b) (by linarith) (by linarith)
      refine ⟨_, happ b hb c hc, ?_⟩
      rwa [show r ^ j * b + c - x = c - (x - r ^ j * b) by ring]
    rcases le_or_gt x (r ^ j * b + B + r ^ j * y / 2) with h' | h'
    · refine ⟨_, happ b hb B hB, ?_⟩
      rw [abs_lt]; constructor <;> linarith
    · refine ⟨_, happ a ha B hB, ?_⟩
      rw [abs_lt]; constructor <;> linarith

/-- **Akiyama and Komornik**, Lemma 2.5, for squares: if `q² ≤ m + 1` and `0` is not isolated in
`Y_m(q²)`, then the gaps of `X_m(q)` tend to zero. -/
theorem gaps_tendsto_zero_of_accumulation {m : ℕ} {q : ℝ} (hq : 1 < q) (hqm : q ^ 2 ≤ m + 1)
    (hsep : ¬ Separated m (q ^ 2)) : GapsTendToZero (digitSums m q) := by
  intro ε hε
  set r := q ^ 2 with hr
  have hq0 : 0 < q := by linarith
  have hr1 : 1 < r := one_lt_pow₀ hq two_ne_zero
  have hr0 : 0 < r := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  obtain ⟨L, hL⟩ := exists_nat_ge ((q + 1) / (ε / r))
  obtain ⟨K, A, hA, B, hB, hlen, hdense⟩ := exists_dense_interval hr1 hsep hε L
  have hBA : q + 1 ≤ B - A := by
    refine le_trans ?_ hlen
    rwa [div_le_iff₀ (div_pos hε hr0)] at hL
  refine ⟨B, fun y hy => ?_⟩
  set t : ℝ := (y - B) / q + 1 with ht
  have ht0 : 0 ≤ t := by
    have : 0 ≤ (y - B) / q := div_nonneg (by linarith) hq0.le
    linarith
  obtain ⟨k, hk⟩ : ∃ k, t ≤ m / (r - 1) * (r ^ k - 1) := by
    have hκ : 0 < (m : ℝ) / (r - 1) := div_pos hm0 (by linarith)
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (t / (m / (r - 1)) + 1) hr1
    refine ⟨k, ?_⟩
    have h := (div_lt_iff₀ hκ).1 (lt_sub_iff_add_lt.2 hk)
    linarith
  obtain ⟨p, hp, hp1, hp2⟩ := lowSums_gap hr1 hqm k t ht0 hk
  have hqt : q * t = y - B + q := by rw [ht]; field_simp
  have h1 := mul_le_mul_of_nonneg_left hp1 hq0.le
  have h2 := mul_le_mul_of_nonneg_left hp2 hq0.le
  obtain ⟨c, hc, habs⟩ := hdense (y - q * p) (by linarith) (by linarith)
  refine ⟨c + q * p, ?_, ?_⟩
  · rw [digitSums_eq_sumSpectrum_sq]
    exact ⟨c, lowSums_subset _ _ _ hc, p, lowSums_subset _ _ _ hp, rfl⟩
  · rwa [show c + q * p - y = c - (y - q * p) by ring]

/-! ## Feng's Theorem 1.4 and the equivalence -/

/-- **Feng's Theorem 1.4**, the input assumed in `KomornikSquarePisot`: if `1 < q < √(m + 1)`
and `q²` is not a Pisot number, then the gaps of `X_m(q)` tend to zero. -/
theorem fengInput (m : ℕ) : FengInput m := by
  intro q hq hqm h2
  have hsq : q ^ 2 < m + 1 := (Real.lt_sqrt (by linarith)).1 hqm
  have hr1 : 1 < q ^ 2 := one_lt_pow₀ hq two_ne_zero
  refine gaps_tendsto_zero_of_accumulation hq hsq.le fun hsep => h2 ?_
  exact isPisot_of_finite hr1 hsq.le (finite_of_separated hr1 hsq.le hsep)

/-- For `m ≥ 1` and `1 < q ≤ √(m + 1)` the gaps of `X_m(q)` tend to zero if and only if `q` is
not a Pisot number. -/
theorem gaps_tendsto_zero_iff {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : 1 < q)
    (hqm : q ≤ Real.sqrt (m + 1)) : GapsTendToZero (digitSums m q) ↔ ¬ IsPisot q :=
  gaps_tendsto_zero_iff_of_feng hm (fengInput m) hq hqm

/-- The same equivalence for the increasing enumeration `0 = x₀ < x₁ < ⋯` of the distinct points
of `X_m(q)`: the differences `x_{n+1} - x_n` tend to zero if and only if `q` is not Pisot. -/
theorem consecutive_gaps_tendsto_zero_iff {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : 1 < q)
    (hqm : q ≤ Real.sqrt (m + 1)) {x : ℕ → ℝ} (hx : StrictMono x)
    (hrange : range x = digitSums m q) :
    Tendsto (fun n => x (n + 1) - x n) atTop (𝓝 0) ↔ ¬ IsPisot q := by
  rw [← gaps_tendsto_zero_iff hm hq hqm]
  have hmem : ∀ n, x n ∈ digitSums m q := fun n => hrange ▸ ⟨n, rfl⟩
  have htop : Tendsto x atTop atTop := by
    refine tendsto_atTop_atTop_of_monotone hx.monotone fun T => ?_
    obtain ⟨y, hy, hTy⟩ := exists_digitSums_gt hm hq T
    obtain ⟨n, hn⟩ := hrange.symm ▸ hy
    exact ⟨n, hn ▸ hTy.le⟩
  have h0 : x 0 = 0 := by
    obtain ⟨n, hn⟩ := hrange.symm ▸ zero_mem_digitSums m q
    refine le_antisymm (hn ▸ hx.monotone (Nat.zero_le n)) ?_
    exact digitSums_nonneg (by linarith) (hmem 0)
  constructor
  · intro h ε hε
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 h ε hε
    refine ⟨x M + 1, fun y hy => ?_⟩
    classical
    have hex : ∃ n, y < x n := (htop.eventually_gt_atTop y).exists
    have hlt : M < Nat.find hex := by
      by_contra h'
      have h1 := hx.monotone (not_lt.1 h')
      linarith [Nat.find_spec hex]
    obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := ⟨Nat.find hex - 1, by omega⟩
    have h1 : x n ≤ y := not_lt.1 (Nat.find_min hex (by omega))
    have h2 : y < x (n + 1) := hn ▸ Nat.find_spec hex
    have h3 := hM n (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.2 (hx (Nat.lt_succ_self n)))] at h3
    refine ⟨x n, hmem n, ?_⟩
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1)]
    linarith
  · intro h
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := h (ε / 2) (by linarith)
    obtain ⟨n₀, hn₀⟩ := tendsto_atTop_atTop.1 htop N
    refine ⟨n₀, fun n hn => ?_⟩
    obtain ⟨y, hy, habs⟩ := hN (x n + ε / 2) (by linarith [hn₀ n hn])
    obtain ⟨j, hj⟩ := hrange.symm ▸ hy
    rw [abs_lt] at habs
    have h1 : n < j := hx.lt_iff_lt.1 (by rw [hj]; linarith)
    have h2 : x (n + 1) ≤ y := hj ▸ hx.monotone h1
    have h3 := hx (Nat.lt_succ_self n)
    rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.2 h3)]
    linarith

/-- If `q` is not a Pisot number, the increasing enumeration of the distinct points of `X_m(q)`
exists and its consecutive differences tend to zero. -/
theorem exists_enumeration_of_not_pisot {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : 1 < q)
    (hqm : q ≤ Real.sqrt (m + 1)) (hnot : ¬ IsPisot q) :
    ∃ x : ℕ → ℝ, StrictMono x ∧ range x = digitSums m q ∧
      Tendsto (fun n => x (n + 1) - x n) atTop (𝓝 0) :=
  exists_enumeration (zero_mem_digitSums _ _) (fun _ h => digitSums_nonneg (by linarith) h)
    (finite_digitSums_le hq) (exists_digitSums_gt hm hq)
    ((gaps_tendsto_zero_iff hm hq hqm).2 hnot)

/-! ### The increasing enumeration at every base -/

section Further

open Set
open KomornikSquarePisot

theorem exists_enumeration_digitSums {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : 1 < q) :
    ∃ x : ℕ → ℝ, StrictMono x ∧ range x = digitSums m q := by
  classical
  have hfin := finite_digitSums_le (m := m) hq
  have hunb : ¬ (digitSums m q).Finite := fun h => by
    obtain ⟨T, hT⟩ := h.bddAbove
    obtain ⟨y, hy, hTy⟩ := exists_digitSums_gt hm hq T
    exact (hT hy).not_gt hTy
  have : Infinite (digitSums m q) := Set.infinite_coe_iff.2 hunb
  have hIic : ∀ a : digitSums m q, (Iic a).Finite := fun a =>
    ((hfin a.1).preimage Subtype.val_injective.injOn).subset fun b hb => ⟨b.2, hb⟩
  let : LocallyFiniteOrder (digitSums m q) :=
    LocallyFiniteOrder.ofFiniteIcc fun a b => (hIic b).subset fun _ h => h.2
  let : OrderBot (digitSums m q) :=
    { bot := ⟨0, zero_mem_digitSums m q⟩
      bot_le := fun a => digitSums_nonneg (by linarith : (0 : ℝ) ≤ q) a.2 }
  let : SuccOrder (digitSums m q) := LinearLocallyFiniteOrder.succOrder _
  let : PredOrder (digitSums m q) := LinearLocallyFiniteOrder.predOrder _
  have : NoMaxOrder (digitSums m q) := ⟨fun a => by
    obtain ⟨y, hy, h⟩ := exists_digitSums_gt hm hq a.1
    exact ⟨⟨y, hy⟩, h⟩⟩
  let e := orderIsoNatOfLinearSuccPredArch (ι := digitSums m q)
  refine ⟨fun n => (e.symm n).1, fun a b h => e.symm.strictMono h, ?_⟩
  ext y
  constructor
  · rintro ⟨n, rfl⟩
    exact (e.symm n).2
  · intro hy
    exact ⟨e ⟨y, hy⟩, by simp⟩

end Further

end KomornikFeng
