import Conjectures.OneCrossSetPairs.Scales
import Conjectures.OneCrossSetPairs.TwoScales

/-!
# From set pair systems to matrices

We define 1-cross intersecting set pair systems, attach the decreasing sequence of zero-one
matrices to a system, and prove the logarithmic form of the bound.
-/

namespace OneCrossSetPairs

open Matrix Finset

/-- A 1-cross intersecting set pair system with set sizes at most `a` and `b`. -/
structure OneCross {ι α : Type*} [DecidableEq α] (a b : ℕ) (A B : ι → Finset α) : Prop where
  card_left : ∀ i, (A i).card ≤ a
  card_right : ∀ i, (B i).card ≤ b
  self : ∀ i, (A i ∩ B i).card = 0
  cross : ∀ i j, i ≠ j → (A i ∩ B j).card = 1

/-- The points of a nonempty finite set in the order of nonincreasing weight. -/
lemma exists_order {α : Type*} [Nonempty α] (f : α → ℝ) (n : ℕ) (S : Finset α)
    (hS : S.card = n) :
    ∃ x : ℕ → α, (∀ F : α → ℝ, ∑ l ∈ range n, F (x l) = ∑ y ∈ S, F y) ∧
      (∀ l < n, x l ∈ S) ∧ ∀ l, l + 1 < n → f (x (l + 1)) ≤ f (x l) := by
  classical
  induction n generalizing S with
  | zero =>
    rw [Finset.card_eq_zero] at hS
    subst hS
    exact ⟨fun _ => Classical.arbitrary α, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨y, hy, hmax⟩ := S.exists_max_image f (Finset.card_pos.1 (by omega))
    obtain ⟨x, h1, h2, h3⟩ := ih (S.erase y) (by rw [Finset.card_erase_of_mem hy, hS]; rfl)
    refine ⟨fun l => Nat.casesOn l y x, ?_, ?_, ?_⟩
    · intro F
      rw [Finset.sum_range_succ']
      change ∑ l ∈ range n, F (x l) + F y = _
      rw [h1, Finset.sum_erase_add _ _ hy]
    · rintro (_ | l) hl
      · exact hy
      · exact Finset.mem_of_mem_erase (h2 l (by omega))
    · rintro (_ | l) hl
      · exact hmax _ (Finset.mem_of_mem_erase (h2 0 (by omega)))
      · exact h3 l (by omega)

section Matrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The incidence data of a system. The point with number `l` lies in the first set of the pair
`i` when `u l i = 1` and in the second set of the pair `j` when `v l j = 1`. -/
structure Incidence (N : ℕ) (u v : ℕ → ι → ℝ) : Prop where
  left : ∀ l i, u l i = 0 ∨ u l i = 1
  right : ∀ l j, v l j = 0 ∨ v l j = 1
  total : ∀ i j, ∑ l ∈ range N, u l i * v l j = if i = j then 0 else 1

/-- The matrix that is left after the first `k` points. -/
def rest (u v : ℕ → ι → ℝ) (k : ℕ) : Matrix ι ι ℝ :=
  fun i j => 1 - ∑ l ∈ range k, u l i * v l j

/-- The number of ones that the point `l` contributes. -/
def weight (u v : ℕ → ι → ℝ) (l : ℕ) : ℝ := (∑ i, u l i) * ∑ j, v l j

variable {N : ℕ} {u v : ℕ → ι → ℝ}

omit [Fintype ι] in
lemma Incidence.entry (h : Incidence N u v) (l : ℕ) (i j : ι) :
    u l i * v l j = 0 ∨ u l i * v l j = 1 := by
  rcases h.left l i with a | a <;> rcases h.right l j with b | b <;> simp [a, b]

omit [Fintype ι] in
lemma Incidence.nonneg (h : Incidence N u v) (l : ℕ) (i j : ι) : 0 ≤ u l i * v l j := by
  rcases h.entry l i j with a | a <;> simp [a]

omit [Fintype ι] in
lemma Incidence.rest_anti (h : Incidence N u v) {k k' : ℕ} (hk : k ≤ k') (i j : ι) :
    rest u v k' i j ≤ rest u v k i j := by
  unfold rest
  have : ∑ l ∈ range k, u l i * v l j ≤ ∑ l ∈ range k', u l i * v l j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun l _ _ => h.nonneg l i j
  linarith

omit [Fintype ι] in
lemma Incidence.rest_last (h : Incidence N u v) (i j : ι) :
    rest u v N i j = if i = j then 1 else 0 := by
  unfold rest
  rw [h.total]
  split_ifs <;> simp

omit [Fintype ι] in
lemma Incidence.zeroOne (h : Incidence N u v) {k : ℕ} (hk : k ≤ N) : ZeroOne (rest u v k) := by
  constructor
  · intro i j
    induction k with
    | zero => right; simp [rest]
    | succ k ih =>
      have h1 : rest u v (k + 1) i j = rest u v k i j - u k i * v k j := by
        unfold rest
        rw [Finset.sum_range_succ]
        ring
      have h2 := h.rest_anti hk i j
      have h3 : 0 ≤ rest u v N i j := by rw [h.rest_last]; split_ifs <;> norm_num
      rw [h1] at h2 ⊢
      rcases ih (by omega) with a | a <;> rcases h.entry k i j with b | b <;> rw [a, b] at h2 ⊢
      · left; norm_num
      · exfalso; linarith
      · right; norm_num
      · left; norm_num
  · intro i
    apply le_antisymm
    · have := h.rest_anti (Nat.zero_le k) i i
      simpa [rest] using this
    · have := h.rest_anti hk i i
      rwa [h.rest_last, ite_eq_left rfl] at this

omit [DecidableEq ι] in
lemma rank_add_le_add (A B : Matrix ι ι ℝ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

omit [DecidableEq ι] in
lemma rank_rest_le (u v : ℕ → ι → ℝ) (k : ℕ) : (rest u v k).rank ≤ k + 1 := by
  induction k with
  | zero =>
    have : rest u v 0 = vecMulVec (fun _ => 1) (fun _ => 1) := by
      ext i j; simp [rest, vecMulVec_apply]
    rw [this]
    exact rank_vecMulVec_le _ _
  | succ k ih =>
    have : rest u v (k + 1) = rest u v k + vecMulVec (-u k) (v k) := by
      ext i j
      simp only [rest, Matrix.add_apply, vecMulVec_apply, Finset.sum_range_succ, Pi.neg_apply]
      ring
    rw [this]
    exact (rank_add_le_add _ _).trans (add_le_add ih (rank_vecMulVec_le _ _))

omit [DecidableEq ι] in
lemma sum_mul_weight (u v : ℕ → ι → ℝ) (l : ℕ) :
    ∑ i, ∑ j, u l i * v l j = weight u v l := by
  rw [weight, Finset.sum_mul_sum]

lemma Incidence.ones_rest (h : Incidence N u v) {k : ℕ} (hk : k ≤ N) :
    ones (rest u v k) = Fintype.card ι + ∑ l ∈ Ico k N, weight u v l := by
  have h1 : ∀ i j, rest u v k i j = (if i = j then 1 else 0) +
      ∑ l ∈ Ico k N, u l i * v l j := by
    intro i j
    rw [← h.rest_last i j, Finset.sum_Ico_eq_sub _ hk]
    unfold rest
    ring
  simp only [ones, h1, Finset.sum_add_distrib]
  congr 1
  · simp
  · simp only [← sum_mul_weight]
    rw [Finset.sum_comm (s := Ico k N)]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_comm

/-- The logarithmic bound for the sum of the square roots of the weights. -/
theorem sum_sqrt_weight : ∃ c > 0, ∃ K : ℝ, 0 ≤ K ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (N : ℕ) (u v : ℕ → ι → ℝ), Incidence N u v → (∀ l < N, 0 < weight u v l) →
    (∀ l, l + 1 < N → weight u v (l + 1) ≤ weight u v l) →
    Fintype.card ι * ((1 + c) * Real.log (Fintype.card ι) - K) ≤
      ∑ l ∈ range N, √(weight u v l) := by
  obtain ⟨c, hc, K, hK⟩ := sum_sqrt_lower (1 / 5000 ^ 2) (by positivity)
  refine ⟨c, hc, max K 0, le_max_right _ _, ?_⟩
  intro ι _ _ _ N u v h hpos hanti
  obtain ⟨m, hmdef⟩ : ∃ m, m = Fintype.card ι := ⟨_, rfl⟩
  have hm : 0 < m := hmdef ▸ Fintype.card_pos
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hcard : (Fintype.card ι : ℝ) = m := by rw [hmdef]
  rw [hcard]
  -- the rank bound
  have hrank : ∀ k ≤ N, (m : ℝ) * (m / (k + 1)) ≤ ones (rest u v k) := by
    intro k hk
    rw [← hcard]
    refine le_ones (r := k + 1) (h.zeroOne hk) ?_ (by positivity) ?_
    · exact_mod_cast rank_rest_le u v k
    · field_simp
  have hmN : m ≤ N + 1 := by
    have h1 := hrank N le_rfl
    rw [h.ones_rest le_rfl, hcard] at h1
    simp only [Finset.Ico_self, Finset.sum_empty, add_zero] at h1
    have h2 : (m : ℝ) / (N + 1) ≤ 1 := by
      by_contra hcon
      push Not at hcon
      nlinarith
    rw [div_le_one (by positivity)] at h2
    exact_mod_cast h2
  have hnorm : ∀ k ≤ N, ∑ l ∈ Ico k N, weight u v l / (m : ℝ) ^ 2 + 1 / m =
      ones (rest u v k) / (m : ℝ) ^ 2 := by
    intro k hk
    rw [h.ones_rest hk, hcard, ← Finset.sum_div]
    field_simp
    ring
  have hmain := hK N m (fun l => weight u v l / (m : ℝ) ^ 2) hm hmN
    (fun l hl => div_pos (hpos l hl) (by positivity))
    (fun l hl => div_le_div_of_nonneg_right (hanti l hl) (by positivity))
    (fun k hk => by
      rw [hnorm k (by omega), le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) (hrank k (by omega))
      field_simp)
    (fun q hq hqm => by
      rw [hnorm _ (by omega), hnorm _ (by omega)]
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
      by_contra hcon
      push Not at hcon
      obtain ⟨c1, c2⟩ := hcon
      rw [div_lt_iff₀ (by positivity)] at c1 c2
      push_cast at c1 c2
      refine two_scales (q := (q : ℝ)) (s := (m : ℝ) / (3 * q))
        (h.zeroOne (by omega : 3 * q - 1 ≤ N)) (h.zeroOne (by omega : 4 * q - 1 ≤ N))
        (h.rest_anti (by omega)) ?_ ?_ (by positivity) ?_ ?_ ?_
      · have := rank_rest_le u v (3 * q - 1)
        rw [Nat.sub_add_cancel (by omega)] at this
        exact_mod_cast this
      · have := rank_rest_le u v (4 * q - 1)
        rw [Nat.sub_add_cancel (by omega)] at this
        exact_mod_cast this
      · rw [hcard]; field_simp
      · rw [hcard]
        refine c1.le.trans (le_of_eq ?_)
        field_simp
      · rw [hcard]
        refine c2.le.trans (le_of_eq ?_)
        field_simp)
  have hsq : ∀ l, √(weight u v l / (m : ℝ) ^ 2) = √(weight u v l) / m := by
    intro l
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hm0.le]
  simp only [hsq] at hmain
  rw [← Finset.sum_div, le_div_iff₀ hm0] at hmain
  have : (m : ℝ) * ((1 + c) * Real.log m - max K 0) ≤ ((1 + c) * Real.log m - K) * m := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [le_max_left K 0]) hm0.le
  exact this.trans hmain

end Matrices

/-- The indicator of membership as a real number. -/
def ind {α : Type*} [DecidableEq α] (S : Finset α) (x : α) : ℝ := if x ∈ S then 1 else 0

lemma ind_zero_or_one {α : Type*} [DecidableEq α] (S : Finset α) (x : α) :
    ind S x = 0 ∨ ind S x = 1 := by
  unfold ind
  split_ifs <;> simp

lemma sum_ind_le {α : Type*} [DecidableEq α] (S T : Finset α) :
    ∑ x ∈ T, ind S x ≤ S.card := by
  simp only [ind, Finset.sum_boole]
  exact_mod_cast Finset.card_le_card fun x hx => (Finset.mem_filter.1 hx).2

/-- The logarithmic form of the bound for systems with at least one pair. -/
theorem log_bound : ∃ c > 0, ∃ K : ℝ, 0 ≤ K ∧ ∀ (ι α : Type) [Fintype ι] [DecidableEq ι]
    [DecidableEq α] [Nonempty ι] (a b : ℕ) (A B : ι → Finset α), OneCross a b A B →
    (1 + c) * Real.log (Fintype.card ι) - K ≤ √((a : ℝ) * b) := by
  obtain ⟨c, hc, K, hK0, hK⟩ := sum_sqrt_weight
  refine ⟨c, hc, K, hK0, ?_⟩
  intro ι α _ _ _ _ a b A B h
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rcases subsingleton_or_nontrivial ι with hι | hι
  · have h1 : Fintype.card ι = 1 :=
      le_antisymm (Fintype.card_le_one_iff_subsingleton.2 hι) Fintype.card_pos
    rw [h1, Nat.cast_one, Real.log_one, mul_zero]
    linarith [Real.sqrt_nonneg ((a : ℝ) * b)]
  obtain ⟨i₀, j₀, hij⟩ := exists_pair_ne ι
  obtain ⟨x₀, -⟩ : (A i₀ ∩ B j₀).Nonempty := Finset.card_pos.1 (by rw [h.cross _ _ hij]; norm_num)
  have : Nonempty α := ⟨x₀⟩
  -- the points that lie in a first set and in a second set
  let S : Finset α := univ.biUnion A ∩ univ.biUnion B
  let W : α → ℝ := fun x => (∑ i, ind (A i) x) * ∑ j, ind (B j) x
  obtain ⟨x, hsum, hmem, hanti⟩ := exists_order W S.card S rfl
  let u : ℕ → ι → ℝ := fun l i => ind (A i) (x l)
  let v : ℕ → ι → ℝ := fun l j => ind (B j) (x l)
  have hinc : Incidence S.card u v := by
    refine ⟨fun l i => ind_zero_or_one _ _, fun l i => ind_zero_or_one _ _, fun i j => ?_⟩
    rw [hsum fun y => ind (A i) y * ind (B j) y]
    have h1 : ∑ y ∈ S, ind (A i) y * ind (B j) y = (A i ∩ B j).card := by
      have h2 : ∀ y, ind (A i) y * ind (B j) y = if y ∈ A i ∩ B j then 1 else 0 := by
        intro y
        by_cases h1 : y ∈ A i <;> by_cases h2 : y ∈ B j <;> simp [ind, h1, h2]
      simp only [h2, Finset.sum_boole]
      congr 2
      ext y
      simp only [mem_filter, S, mem_inter, mem_biUnion, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨⟨⟨i, h.1⟩, ⟨j, h.2⟩⟩, h⟩⟩
    rw [h1]
    split_ifs with hh
    · subst hh
      rw [h.self, Nat.cast_zero]
    · rw [h.cross i j hh, Nat.cast_one]
  have hone : ∀ (T : ι → Finset α) (y : α), (∃ i, y ∈ T i) → 0 < ∑ i, ind (T i) y := by
    rintro T y ⟨i, hi⟩
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i, mem_univ _, by simp [ind, hi]⟩
    rcases ind_zero_or_one (T j) y with h | h <;> simp [h]
  have hnn : ∀ (T : ι → Finset α) (y : α), 0 ≤ ∑ i, ind (T i) y := fun T y =>
    Finset.sum_nonneg fun j _ => by rcases ind_zero_or_one (T j) y with h | h <;> simp [h]
  have hpos : ∀ l < S.card, 0 < weight u v l := by
    intro l hl
    have h1 := hmem l hl
    simp only [S, mem_inter, mem_biUnion, mem_univ, true_and] at h1
    exact mul_pos (hone A _ h1.1) (hone B _ h1.2)
  have hmain := hK ι S.card u v hinc hpos hanti
  -- the Cauchy–Schwarz inequality
  have hcs : ∑ l ∈ range S.card, √(weight u v l) ≤
      √(∑ l ∈ range S.card, ∑ i, u l i) * √(∑ l ∈ range S.card, ∑ j, v l j) := by
    simp only [weight]
    rw [Finset.sum_congr rfl fun l _ => Real.sqrt_mul (hnn A (x l)) _]
    exact Real.sum_sqrt_mul_sqrt_le _ (fun l => hnn A (x l)) (fun l => hnn B (x l))
  have htot : ∀ (T : ι → Finset α) (t : ℕ), (∀ i, (T i).card ≤ t) →
      ∑ l ∈ range S.card, ∑ i, ind (T i) (x l) ≤ Fintype.card ι * t := by
    intro T t ht
    rw [Finset.sum_comm]
    calc _ ≤ ∑ _i : ι, (t : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hsum fun y => ind (T i) y]
          exact (sum_ind_le _ _).trans (by exact_mod_cast ht i)
      _ = Fintype.card ι * t := by simp
  have h1 := Real.sqrt_le_sqrt (htot A a h.card_left)
  have h2 := Real.sqrt_le_sqrt (htot B b h.card_right)
  have h3 : √((Fintype.card ι : ℝ) * a) * √((Fintype.card ι : ℝ) * b) =
      Fintype.card ι * √((a : ℝ) * b) := by
    rw [← Real.sqrt_mul (by positivity),
      show (Fintype.card ι : ℝ) * a * (Fintype.card ι * b) =
        (Fintype.card ι : ℝ) ^ 2 * (a * b) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcard.le]
  have h4 := hmain.trans (hcs.trans (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  rw [h3] at h4
  exact le_of_mul_le_mul_left h4 hcard

end OneCrossSetPairs
