import Conjectures.NormalizedNordhausGaddum.Sparse

/-!
# Auxiliary lemmas for the dense regime
-/

namespace NormalizedNordhausGaddum

open Matrix Finset
open scoped BigOperators
open Classical


variable {V : Type*} [Fintype V]

/-- Every row has small projection error once the graph has positive density. -/
lemma all_rows {F : SimpleGraph V} {c iN : ℝ} (h : Hyp F c iN)
    (hs : (Fintype.card V : ℝ) ^ 2 / 10 ^ 7 ≤ sdeg F) (i : V) :
    Pr (gvec F) (rowv F i) ⬝ᵥ Pr (gvec F) (rowv F i) ≤
      dg F i * (6 * c ^ 2 + 2 * 10 ^ 7 * (iN + c ^ 2)) := by
  apply h.row_eps (10 ^ 7) (by norm_num) i
  have hn := h.hn
  have h1 := dg_le F i
  have h2 : dg F i * (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) * (Fintype.card V : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hn.le
  have h3 : (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ≤ 10 ^ 7 * sdeg F := by
    have := mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 10 ^ 7)
    have e : (10:ℝ) ^ 7 * ((Fintype.card V : ℝ) ^ 2 / 10 ^ 7) =
        (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := by ring
    linarith
  linarith

lemma pair_bound2 (g : V → ℝ) (hg : g ⬝ᵥ 1 = 0) (hn : (0:ℝ) < Fintype.card V)
    (F H : SimpleGraph V) (i j : V) (η : ℝ) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (h1 : Pr g (cv F i) ⬝ᵥ Pr g (cv F i) ≤ η * (cv F i ⬝ᵥ cv F i))
    (h2 : Pr g (cv H j) ⬝ᵥ Pr g (cv H j) ≤ η * (cv H j ⬝ᵥ cv H j))
    (X Y : ℝ) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hX : X ≤ cv F i ⬝ᵥ cv F i)
    (hY : Y ≤ cv H j ⬝ᵥ cv H j) :
    (1 - 2 * η) ^ 2 * (X * Y) ≤
      (rowv F i ⬝ᵥ rowv H j - dg F i * dg H j / (Fintype.card V : ℝ)) ^ 2 := by
  have hnp := near_parallel g hg hn (cv F i) (cv H j) (cv_dot_one F hn i) (cv_dot_one H hn j)
    η hη0 hη h1 h2
  rw [cv_dot F H hn] at hnp
  have hxy : X * Y ≤ (cv F i ⬝ᵥ cv F i) * (cv H j ⬝ᵥ cv H j) :=
    mul_le_mul hX hY hY0 (le_trans hX0 hX)
  have := mul_le_mul_of_nonneg_left hxy (sq_nonneg (1 - 2 * η))
  linarith

lemma abs_row_le (F H : SimpleGraph V) (i j : V) (hn : (0:ℝ) < Fintype.card V) :
    (rowv F i ⬝ᵥ rowv H j - dg F i * dg H j / (Fintype.card V : ℝ)) ^ 2 ≤ dg F i ^ 2 := by
  have h1 := rowv_dot_nonneg F H i j
  have h2 := rowv_dot_le_left F H i j
  have hd := dg_nonneg F i
  have hd' := dg_nonneg H j
  have hB0 : 0 ≤ dg F i * dg H j / (Fintype.card V : ℝ) := by positivity
  have hB1 : dg F i * dg H j / (Fintype.card V : ℝ) ≤ dg F i := by
    rw [div_le_iff₀ hn]
    have := dg_le H j
    have : dg F i * dg H j ≤ dg F i * (Fintype.card V : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) hd
    linarith
  set m := rowv F i ⬝ᵥ rowv H j
  set B := dg F i * dg H j / (Fintype.card V : ℝ)
  nlinarith

/-- Degrees bounded below: a vertex of tiny degree cannot have a row nearly parallel to that of
an intermediate vertex. -/
theorem deg_lower (F : SimpleGraph V) (g : V → ℝ) (hg : g ⬝ᵥ 1 = 0)
    (hn : (0:ℝ) < Fintype.card V) (eps : ℝ) (heps0 : 0 ≤ eps) (heps : eps ≤ 1 / 10 ^ 50)
    (hrow : ∀ i, Pr g (rowv F i) ⬝ᵥ Pr g (rowv F i) ≤ dg F i * eps)
    (hdeg : ∀ i, 1 ≤ dg F i) (i0 : V)
    (h0a : (Fintype.card V : ℝ) / 10 ^ 15 ≤ dg F i0)
    (h0b : (Fintype.card V : ℝ) / 10 ^ 15 ≤ (Fintype.card V : ℝ) - dg F i0) (i : V) :
    (Fintype.card V : ℝ) / 10 ^ 16 ≤ dg F i := by
  set n : ℝ := (Fintype.card V : ℝ)
  by_contra hlt
  push Not at hlt
  set η := 10 ^ 16 * eps with hη_def
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 / 10 ^ 34 := by simp only [hη_def]; linarith
  have hrel0 : Pr g (cv F i0) ⬝ᵥ Pr g (cv F i0) ≤ η * (cv F i0 ⬝ᵥ cv F i0) :=
    rel_err g hg hn F i0 eps η (1 / 10 ^ 15) (by norm_num) hη0 (hrow i0)
      (by linarith) (by simp only [hη_def]; linarith)
  have hreli : Pr g (cv F i) ⬝ᵥ Pr g (cv F i) ≤ η * (cv F i ⬝ᵥ cv F i) :=
    rel_err g hg hn F i eps η (1 / 2) (by norm_num) hη0 (hrow i)
      (by linarith) (by simp only [hη_def]; linarith)
  set d := dg F i
  set d0 := dg F i0
  have hd1 : 1 ≤ d := hdeg i
  have hX : d / 2 ≤ cv F i ⬝ᵥ cv F i := by
    rw [cv_dot_self F hn, le_div_iff₀ hn]
    have : d * (n / 2) ≤ d * (n - d) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hY : n / (2 * 10 ^ 15) ≤ cv F i0 ⬝ᵥ cv F i0 := by
    rw [cv_dot_self F hn, le_div_iff₀ hn]
    have : (d0 - n / 10 ^ 15) * ((n - d0) - n / 10 ^ 15) ≥ 0 :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hb := pair_bound2 g hg hn F F i i0 η hη0 (by linarith) hreli hrel0 (d / 2)
    (n / (2 * 10 ^ 15)) (by positivity) (by positivity) hX hY
  have hab := abs_row_le F F i i0 hn
  have hκ : (99 / 100 : ℝ) ≤ (1 - 2 * η) ^ 2 := by nlinarith
  have h1 : (99 / 100) * ((d / 2) * (n / (2 * 10 ^ 15))) ≤ d ^ 2 := by
    have := mul_le_mul_of_nonneg_right hκ
      (by positivity : (0:ℝ) ≤ (d / 2) * (n / (2 * 10 ^ 15)))
    linarith
  have h2 : d * ((99 / 100) * (n / (4 * 10 ^ 15))) ≤ d * d := by
    have e : (99 / 100) * ((d / 2) * (n / (2 * 10 ^ 15))) =
        d * ((99 / 100) * (n / (4 * 10 ^ 15))) := by ring
    rw [← e]; nlinarith
  have h3 := le_of_mul_le_mul_left h2 (by linarith)
  have : n / 10 ^ 16 < (99 / 100) * (n / (4 * 10 ^ 15)) := by
    have : 0 < n := hn
    rw [div_lt_iff₀ (by norm_num)]
    nlinarith
  linarith

/-- The core Hamming inequality. -/
lemma ham_aux {P Q t K : ℝ} (hP : 0 < P) (hPQ : P ≤ Q) (htP : t ≤ P) (ht0 : 0 ≤ t)
    (hK0 : 0 ≤ K) (h : K * (P * Q) ≤ t ^ 2) : K * Q ≤ t := by
  have h1 : t ^ 2 ≤ P ^ 2 := by nlinarith
  have h2 : P * (K * Q) ≤ P * P := by nlinarith
  have h3 : K * Q ≤ P := le_of_mul_le_mul_left h2 hP
  have h4 : (K * Q) ^ 2 ≤ t ^ 2 := by
    have : (K * Q) * (K * Q) ≤ (K * Q) * P :=
      mul_le_mul_of_nonneg_left h3 (mul_nonneg hK0 (by linarith))
    nlinarith
  by_contra hc
  push Not at hc
  nlinarith

lemma ham_core {n a b m K : ℝ} (ha0 : 0 < a) (ha1 : a < n) (hb0 : 0 < b) (hb1 : b < n)
    (_hm0 : 0 ≤ m) (hma : m ≤ a) (hmb : m ≤ b) (hK0 : 0 ≤ K) (hK1 : K ≤ 1)
    (ht : 0 ≤ n * m - a * b)
    (h : K * ((a * (n - b)) * (b * (n - a))) ≤ (n * m - a * b) ^ 2) :
    n * (a + b - 2 * m) ≤ 2 * (1 - K) * n ^ 2 := by
  set P := a * (n - b)
  set Q := b * (n - a)
  set t := n * m - a * b
  have hn : 0 < n := by linarith
  have hP : 0 < P := mul_pos ha0 (by linarith)
  have hQ : 0 < Q := mul_pos hb0 (by linarith)
  have htP : t ≤ P := by
    have : P - t = n * (a - m) := by simp only [P, t]; ring
    have : 0 ≤ n * (a - m) := mul_nonneg hn.le (by linarith)
    linarith
  have htQ : t ≤ Q := by
    have : Q - t = n * (b - m) := by simp only [Q, t]; ring
    have : 0 ≤ n * (b - m) := mul_nonneg hn.le (by linarith)
    linarith
  have hsum : n * (a + b - 2 * m) = P + Q - 2 * t := by simp only [P, Q, t]; ring
  have hPn : P ≤ n ^ 2 := by
    have : a * (n - b) ≤ n * n := mul_le_mul ha1.le (by linarith) (by linarith) hn.le
    simp only [P]; nlinarith
  have hQn : Q ≤ n ^ 2 := by
    have : b * (n - a) ≤ n * n := mul_le_mul hb1.le (by linarith) (by linarith) hn.le
    simp only [Q]; nlinarith
  rw [hsum]
  rcases le_total P Q with hPQ | hQP
  · have := ham_aux hP hPQ htP ht hK0 h
    have : (1 - K) * Q ≤ (1 - K) * n ^ 2 := mul_le_mul_of_nonneg_left hQn (by linarith)
    nlinarith
  · have h' : K * (Q * P) ≤ t ^ 2 := by rw [mul_comm Q P]; exact h
    have := ham_aux hQ hQP htQ ht hK0 h'
    have : (1 - K) * P ≤ (1 - K) * n ^ 2 := mul_le_mul_of_nonneg_left hPn (by linarith)
    nlinarith

lemma rowv_dot_compl_le (F H : SimpleGraph V) (i j : V) :
    dg F i - rowv F i ⬝ᵥ rowv H j ≤ (Fintype.card V : ℝ) - dg H j := by
  rw [← sum_rowv F i, ← sum_rowv H j]
  have : (Fintype.card V : ℝ) = ∑ _k : V, (1:ℝ) := by simp
  rw [this]
  simp only [dotProduct, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum; intro k _
  have := rowv_le_one F i k
  have := rowv_nonneg F i k
  have := rowv_le_one H j k
  nlinarith

/-- Hamming estimate for one vertex against the intermediate vertex `i0`. -/
theorem vertex_ham (g : V → ℝ) (hg : g ⬝ᵥ 1 = 0) (hn : (0:ℝ) < Fintype.card V)
    (G : SimpleGraph V) (i i0 : V) (η : ℝ) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (hreli : Pr g (cv G i) ⬝ᵥ Pr g (cv G i) ≤ η * (cv G i ⬝ᵥ cv G i))
    (hrel0 : Pr g (cv G i0) ⬝ᵥ Pr g (cv G i0) ≤ η * (cv G i0 ⬝ᵥ cv G i0))
    (ha0 : 0 < dg G i0) (ha1 : dg G i0 < (Fintype.card V : ℝ))
    (hb0 : 0 < dg G i) (hb1 : dg G i < (Fintype.card V : ℝ)) :
    (0 ≤ (Fintype.card V : ℝ) * (rowv G i ⬝ᵥ rowv G i0) - dg G i0 * dg G i →
      dg G i0 + dg G i - 2 * (rowv G i ⬝ᵥ rowv G i0) ≤ 8 * η * (Fintype.card V : ℝ)) ∧
    ((Fintype.card V : ℝ) * (rowv G i ⬝ᵥ rowv G i0) - dg G i0 * dg G i < 0 →
      ((Fintype.card V : ℝ) - dg G i0) - dg G i + 2 * (rowv G i ⬝ᵥ rowv G i0) ≤
        8 * η * (Fintype.card V : ℝ)) := by
  set n : ℝ := (Fintype.card V : ℝ)
  set a := dg G i0
  set b := dg G i
  set m := rowv G i ⬝ᵥ rowv G i0
  set K := (1 - 2 * η) ^ 2 with hK_def
  have hnp := near_parallel g hg hn (cv G i) (cv G i0) (cv_dot_one G hn i) (cv_dot_one G hn i0)
    η hη0 hη hreli hrel0
  rw [cv_dot_self G hn, cv_dot_self G hn, cv_dot G G hn] at hnp
  have key : K * ((a * (n - b)) * (b * (n - a))) ≤ (n * m - a * b) ^ 2 := by
    have e1 : (m - b * a / n) ^ 2 = (n * m - a * b) ^ 2 / n ^ 2 := by
      field_simp
    have e2 : b * (n - b) / n * (a * (n - a) / n) = (a * (n - b)) * (b * (n - a)) / n ^ 2 := by
      field_simp
    rw [e1, e2, mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)] at hnp
    exact hnp
  have hK0 : 0 ≤ K := sq_nonneg _
  have hK1 : K ≤ 1 := by simp only [hK_def]; nlinarith
  have hKη : 2 * (1 - K) * n ^ 2 ≤ n * (8 * η * n) := by
    have : 1 - K ≤ 4 * η := by simp only [hK_def]; nlinarith
    nlinarith
  have hm0 : 0 ≤ m := rowv_dot_nonneg G G i i0
  have hma : m ≤ a := rowv_dot_le_right G G i i0
  have hmb : m ≤ b := rowv_dot_le_left G G i i0
  constructor
  · intro ht
    have := ham_core ha0 ha1 hb0 hb1 hm0 hma hmb hK0 hK1 ht key
    have h2 : n * (a + b - 2 * m) ≤ n * (8 * η * n) := le_trans this hKη
    exact le_of_mul_le_mul_left h2 hn
  · intro ht
    have hc := rowv_dot_compl_le G G i i0
    have key' : K * (((n - a) * (n - b)) * (b * (n - (n - a)))) ≤
        (n * (b - m) - (n - a) * b) ^ 2 := by
      have e1 : ((n - a) * (n - b)) * (b * (n - (n - a))) = (a * (n - b)) * (b * (n - a)) := by
        ring
      have e2 : (n * (b - m) - (n - a) * b) ^ 2 = (n * m - a * b) ^ 2 := by ring
      rw [e1, e2]; exact key
    have := ham_core (a := n - a) (b := b) (m := b - m) (n := n) (by linarith) (by linarith)
      hb0 hb1 (by linarith) (by linarith) (by linarith) hK0 hK1 (by nlinarith) key'
    have h2 : n * ((n - a) + b - 2 * (b - m)) ≤ n * (8 * η * n) := le_trans this hKη
    have := le_of_mul_le_mul_left h2 hn
    linarith

lemma ham_eq1 (F H : SimpleGraph V) (i k : V) :
    ∑ j, (rowv F i j - rowv H k j) ^ 2 = dg F i - 2 * (rowv F i ⬝ᵥ rowv H k) + dg H k := by
  have : ∀ j, (rowv F i j - rowv H k j) ^ 2 =
      rowv F i j - 2 * (rowv F i j * rowv H k j) + rowv H k j := by
    intro j
    have h1 := rowv_sq F i j
    have h2 := rowv_sq H k j
    nlinarith
  simp_rw [this]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_rowv, sum_rowv]
  rfl

lemma ham_eq2 (F H : SimpleGraph V) (i k : V) :
    ∑ j, (rowv F i j - (1 - rowv H k j)) ^ 2 =
      (Fintype.card V : ℝ) - dg F i - dg H k + 2 * (rowv F i ⬝ᵥ rowv H k) := by
  have : ∀ j, (rowv F i j - (1 - rowv H k j)) ^ 2 =
      1 - rowv F i j - rowv H k j + 2 * (rowv F i j * rowv H k j) := by
    intro j
    have h1 := rowv_sq F i j
    have h2 := rowv_sq H k j
    nlinarith
  simp_rw [this]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_rowv, sum_rowv]
  simp [dotProduct]

/-- The cut test with volume lower bounds. -/
lemma lambda2_le_cut' (F : SimpleGraph V) (h2 : 2 ≤ Fintype.card V) (S : Finset V) (L C : ℝ)
    (hL : 0 < L) (hv1 : L ≤ vol F S) (hv2 : L ≤ vol F Sᶜ) (hC : cut F S ≤ C) :
    lambda2 F ≤ 2 * C / L := by
  have hlam := lambda2_le_cut F h2 S (by linarith) (by linarith)
  have h1 : 1 / vol F S ≤ 1 / L := one_div_le_one_div_of_le hL hv1
  have h2' : 1 / vol F Sᶜ ≤ 1 / L := one_div_le_one_div_of_le hL hv2
  have hc0 := cut_nonneg F S
  have h3 : cut F S * (1 / vol F S + 1 / vol F Sᶜ) ≤ cut F S * (2 / L) := by
    apply mul_le_mul_of_nonneg_left _ hc0
    have : 2 / L = 1 / L + 1 / L := by ring
    linarith
  have h4 : cut F S * (2 / L) ≤ C * (2 / L) :=
    mul_le_mul_of_nonneg_right hC (by positivity)
  have e : C * (2 / L) = 2 * C / L := by ring
  linarith

end NormalizedNordhausGaddum
