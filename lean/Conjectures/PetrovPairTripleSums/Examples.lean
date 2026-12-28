/-
Sets for which `W (k+1) / W k` is close to `1 + 2 / (3^k - 1)`.
-/
import Conjectures.PetrovPairTripleSums.Asymptotic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Order.LiminfLimsup

namespace PetrovPairTripleSums

open Finset Filter

/-- `b i = (3^i - 1) / 2`. -/
def bb : ℕ → ℕ
  | 0 => 0
  | i + 1 => 3 * bb i + 1

lemma two_mul_bb (i : ℕ) : 2 * bb i + 1 = 3 ^ i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [bb, pow_succ]; omega

lemma le_bb (i : ℕ) : i ≤ bb i := by
  induction i with
  | zero => simp
  | succ i ih => simp only [bb]; omega

/-- The sum `b 0 + ... + b (i - 1)`. -/
def ss : ℕ → ℕ
  | 0 => 0
  | i + 1 => ss i + bb i

lemma two_mul_ss (i : ℕ) : 2 * ss i + i = bb i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [bb, ss]; omega

/-- The outliers adjoined in the first `j` steps. -/
def outliers (N : ℕ) : ℕ → Finset ℤ
  | 0 => ∅
  | j + 1 => insert (-((bb (j + 1) : ℤ) * N))
      (insert (((bb (j + 1) : ℤ) + 1) * N) (outliers N j))

/-- The set `A_{j+1}`: the interval `[0, N]` with `j` pairs of outliers. -/
def blocks (N j : ℕ) : Finset ℤ := Icc (0 : ℤ) N ∪ outliers N j

lemma outliers_bounds {N : ℕ} (hN : 1 ≤ N) (j : ℕ) :
    ∀ v ∈ outliers N j, -((bb j : ℤ) * N) ≤ v ∧ v ≤ ((bb j : ℤ) + 1) * N ∧ (v < 0 ∨ (N : ℤ) < v) := by
  induction j with
  | zero => simp [outliers]
  | succ j ih =>
    intro v hv
    have hN0 : (0 : ℤ) < N := by exact_mod_cast hN
    have hb : (bb j : ℤ) ≤ bb (j + 1) := by
      exact_mod_cast (show bb j ≤ bb (j + 1) by simp only [bb]; omega)
    have hb1 : (1 : ℤ) ≤ bb (j + 1) := by
      exact_mod_cast (show 1 ≤ bb (j + 1) by simp only [bb]; omega)
    have h1 := mul_le_mul_of_nonneg_right hb hN0.le
    have h2 := mul_le_mul_of_nonneg_right hb1 hN0.le
    have h3 : (0 : ℤ) ≤ (bb (j + 1) : ℤ) * N := by positivity
    simp only [outliers, mem_insert] at hv
    rw [add_one_mul]
    rcases hv with rfl | rfl | hv
    · exact ⟨le_rfl, by omega, Or.inl (by omega)⟩
    · rw [add_one_mul]
      exact ⟨by omega, le_rfl, Or.inr (by omega)⟩
    · have := ih v hv
      rw [add_one_mul] at this
      exact ⟨by omega, by omega, this.2.2⟩

lemma outliers_new {N : ℕ} (hN : 1 ≤ N) (j : ℕ) :
    -((bb (j + 1) : ℤ) * N) ∉ insert (((bb (j + 1) : ℤ) + 1) * N) (outliers N j) ∧
      (((bb (j + 1) : ℤ) + 1) * N) ∉ outliers N j := by
  have hN0 : (0 : ℤ) < N := by exact_mod_cast hN
  have hb : (bb j : ℤ) < bb (j + 1) := by
    exact_mod_cast (show bb j < bb (j + 1) by simp only [bb]; omega)
  have h1 := mul_lt_mul_of_pos_right hb hN0
  have h3 : (0 : ℤ) ≤ (bb j : ℤ) * N := by positivity
  refine ⟨?_, fun h => ?_⟩
  · rw [mem_insert, not_or]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [add_one_mul] at h; omega
    · have := (outliers_bounds hN j _ h).1; omega
  · have := (outliers_bounds hN j _ h).2.1
    rw [add_one_mul, add_one_mul] at this
    omega

lemma card_outliers {N : ℕ} (hN : 1 ≤ N) (j : ℕ) : (outliers N j).card = 2 * j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h := outliers_new hN j
    rw [outliers, card_insert_of_notMem h.1, card_insert_of_notMem h.2, ih]
    omega

lemma disjoint_outliers {N : ℕ} (hN : 1 ≤ N) (j : ℕ) : Disjoint (Icc (0 : ℤ) N) (outliers N j) := by
  rw [disjoint_right]
  intro v hv h
  rw [mem_Icc] at h
  have := (outliers_bounds hN j v hv).2.2
  omega

lemma card_blocks {N : ℕ} (hN : 1 ≤ N) (j : ℕ) : (blocks N j).card = N + 1 + 2 * j := by
  rw [blocks, card_union_of_disjoint (disjoint_outliers hN j), card_outliers hN, Int.card_Icc]
  omega

/-- The distances of the outliers above `N` and below `0` both add up to `s_{j+1} N`. -/
lemma sum_excess {N : ℕ} (hN : 1 ≤ N) (j : ℕ) :
    ∑ v ∈ blocks N j, min v 0 = -((ss (j + 1) : ℤ) * N) ∧
      ∑ v ∈ blocks N j, max (v - N) 0 = (ss (j + 1) : ℤ) * N := by
  have h1 : ∑ v ∈ Icc (0 : ℤ) N, min v 0 = 0 := sum_eq_zero fun v hv => by
    rw [mem_Icc] at hv; omega
  have h2 : ∑ v ∈ Icc (0 : ℤ) N, max (v - N) 0 = 0 := sum_eq_zero fun v hv => by
    rw [mem_Icc] at hv; omega
  have h3 : ∀ m, ∑ v ∈ outliers N m, min v 0 = -((ss (m + 1) : ℤ) * N) ∧
      ∑ v ∈ outliers N m, max (v - N) 0 = (ss (m + 1) : ℤ) * N := by
    intro m
    induction m with
    | zero => simp [outliers, ss, bb]
    | succ m ih =>
      have h := outliers_new hN m
      have hp : (0 : ℤ) ≤ (bb (m + 1) : ℤ) * N := by positivity
      have e : ((ss (m + 1 + 1) : ℤ) * N) = (ss (m + 1) : ℤ) * N + (bb (m + 1) : ℤ) * N := by
        rw [show ss (m + 1 + 1) = ss (m + 1) + bb (m + 1) from rfl]; push_cast; ring
      have e' : ((bb (m + 1) : ℤ) + 1) * N = (bb (m + 1) : ℤ) * N + N := by ring
      have i1 := ih.1
      have i2 := ih.2
      constructor <;> rw [outliers, sum_insert h.1, sum_insert h.2, e, e'] <;> omega
  unfold blocks
  rw [sum_union (disjoint_outliers hN j), sum_union (disjoint_outliers hN j), h1, h2,
    (h3 j).1, (h3 j).2, zero_add, zero_add]
  exact ⟨rfl, rfl⟩

/-- The extreme sums of `j + 1 + c` elements of `A_{j+1}`, for `c ∈ {0, 1}`. -/
lemma S_blocks_subset {N : ℕ} (hN : 1 ≤ N) (j c : ℕ) :
    S (j + 1 + c) (blocks N j) ⊆
      Icc (-((ss (j + 1) : ℤ) * N)) (-((ss (j + 1) : ℤ) * N) + ((bb (j + 1) : ℤ) + c) * N) := by
  intro s hs
  obtain ⟨T, hT, hTc, rfl⟩ := mem_S.1 hs
  have h := sum_excess hN j
  have h1 : ∑ v ∈ blocks N j, min v 0 ≤ ∑ v ∈ T, v := by
    have a : ∑ v ∈ blocks N j, min v 0 ≤ ∑ v ∈ T, min v 0 := by
      have e := sum_sdiff (f := fun v : ℤ => min v 0) hT
      have : ∑ v ∈ blocks N j \ T, min v 0 ≤ 0 := sum_nonpos fun v _ => min_le_right _ _
      omega
    exact a.trans (sum_le_sum fun v _ => min_le_left _ _)
  have h2 : ∑ v ∈ T, v ≤ (∑ v ∈ blocks N j, max (v - N) 0) + (j + 1 + c : ℕ) * (N : ℤ) := by
    have a : ∑ v ∈ T, v ≤ ∑ v ∈ T, (max (v - N) 0 + N) := sum_le_sum fun v _ => by omega
    rw [sum_add_distrib, sum_const, hTc, nsmul_eq_mul] at a
    have b : ∑ v ∈ T, max (v - N) 0 ≤ ∑ v ∈ blocks N j, max (v - N) 0 :=
      sum_le_sum_of_subset_of_nonneg hT fun v _ _ => le_max_right _ _
    omega
  have e : (bb (j + 1) : ℤ) = 2 * ss (j + 1) + (j + 1 : ℕ) := by
    exact_mod_cast (two_mul_ss (j + 1)).symm
  rw [h.1] at h1
  rw [h.2] at h2
  rw [mem_Icc, e]
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  push_cast
  ring

/-- The intervals `z + [0, r N]` cover the range of the extreme sums. -/
lemma covering {N : ℕ} (hN : 1 ≤ N) (j : ℕ) (x : ℤ) (h1 : -((ss (j + 1) : ℤ) * N) ≤ x)
    (h2 : x ≤ -((ss (j + 1) : ℤ) * N) + (bb (j + 1) : ℤ) * N) :
    ∃ Z ⊆ outliers N j, ∃ r : ℕ, 1 ≤ r ∧ Z.card + r = j + 1 ∧
      ∑ v ∈ Z, v ≤ x ∧ x ≤ (∑ v ∈ Z, v) + r * N := by
  induction j generalizing x with
  | zero =>
    have e1 : ss (0 + 1) = 0 := rfl
    have e2 : bb (0 + 1) = 1 := rfl
    rw [e1] at h1
    rw [e1, e2] at h2
    exact ⟨∅, empty_subset _, 1, le_rfl, rfl, by simpa using h1, by simpa using h2⟩
  | succ j ih =>
    have hs : (ss (j + 1 + 1) : ℤ) * N = (ss (j + 1) : ℤ) * N + (bb (j + 1) : ℤ) * N := by
      rw [show ss (j + 1 + 1) = ss (j + 1) + bb (j + 1) from rfl]; push_cast; ring
    have hb : (bb (j + 1 + 1) : ℤ) * N = 3 * ((bb (j + 1) : ℤ) * N) + N := by
      rw [show bb (j + 1 + 1) = 3 * bb (j + 1) + 1 from rfl]; push_cast; ring
    have hsub : outliers N j ⊆ outliers N (j + 1) := by
      rw [outliers]
      exact (subset_insert _ _).trans (subset_insert _ _)
    have h := outliers_new hN j
    have hlen : (0 : ℤ) ≤ (bb (j + 1) : ℤ) * N := by positivity
    -- adjoining one new outlier
    have add : ∀ w ∈ outliers N (j + 1), w ∉ outliers N j →
        -((ss (j + 1) : ℤ) * N) ≤ x - w →
        x - w ≤ -((ss (j + 1) : ℤ) * N) + (bb (j + 1) : ℤ) * N →
        ∃ Z ⊆ outliers N (j + 1), ∃ r : ℕ, 1 ≤ r ∧ Z.card + r = j + 1 + 1 ∧
          ∑ v ∈ Z, v ≤ x ∧ x ≤ (∑ v ∈ Z, v) + r * N := by
      intro w hw hwn a b
      obtain ⟨Z, hZ, r, hr, hc, c, d⟩ := ih (x - w) a b
      have hwZ : w ∉ Z := fun h => hwn (hZ h)
      refine ⟨insert w Z, insert_subset hw (hZ.trans hsub), r, hr,
        by rw [card_insert_of_notMem hwZ]; omega, ?_, ?_⟩
      · rw [sum_insert hwZ]; omega
      · rw [sum_insert hwZ]; omega
    have e' : ((bb (j + 1) : ℤ) + 1) * N = (bb (j + 1) : ℤ) * N + N := by ring
    by_cases c1 : x ≤ -((ss (j + 1) : ℤ) * N)
    · refine add (-((bb (j + 1) : ℤ) * N)) (by rw [outliers]; exact mem_insert_self _ _)
        (fun w => h.1 (mem_insert_of_mem w)) (by omega) (by omega)
    by_cases c2 : x ≤ -((ss (j + 1) : ℤ) * N) + (bb (j + 1) : ℤ) * N + N
    · obtain ⟨y, w, hy1, hy2, hw, hxy⟩ : ∃ y w : ℤ, -((ss (j + 1) : ℤ) * N) ≤ y ∧
          y ≤ -((ss (j + 1) : ℤ) * N) + (bb (j + 1) : ℤ) * N ∧ (0 ≤ w ∧ w ≤ (N : ℤ)) ∧ x = y + w := by
        refine ⟨min x (-((ss (j + 1) : ℤ) * N) + (bb (j + 1) : ℤ) * N),
          x - min x (-((ss (j + 1) : ℤ) * N) + (bb (j + 1) : ℤ) * N),
          by omega, by omega, by omega, by ring⟩
      obtain ⟨Z, hZ, r, hr, hc, c, d⟩ := ih y hy1 hy2
      refine ⟨Z, hZ.trans hsub, r + 1, by omega, by omega, by omega, ?_⟩
      have : ((r + 1 : ℕ) : ℤ) * N = r * N + N := by push_cast; ring
      omega
    · refine add (((bb (j + 1) : ℤ) + 1) * N)
        (by rw [outliers]; exact mem_insert_of_mem (mem_insert_self _ _)) h.2 (by omega) (by omega)

/-- Sums of distinct elements of `[0, N]` fill an interval. -/
lemma Icc_subset_S (N r : ℕ) (h : r ≤ N + 1) :
    Icc ((r.choose 2 : ℕ) : ℤ) ((r : ℤ) * N - (r.choose 2 : ℕ)) ⊆ S r (Icc (0 : ℤ) N) := by
  induction N generalizing r with
  | zero =>
    intro x hx
    obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    · simp at hx
      simp [hx, S_zero]
    · simp at hx
      simp [hx, S_one]
  | succ N ih =>
    intro x hx
    rcases r with _ | r
    · simp at hx
      simp [hx, S_zero]
    have hins : Icc (0 : ℤ) (N + 1 : ℕ) = insert ((N : ℤ) + 1) (Icc (0 : ℤ) N) := by
      ext v
      simp only [mem_insert, mem_Icc, Nat.cast_add, Nat.cast_one]
      omega
    have hn : (N : ℤ) + 1 ∉ Icc (0 : ℤ) N := by simp
    have hc : (r + 1).choose 2 = r.choose 2 + r := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
    have h2c : 2 * r.choose 2 + r = r * r := by
      clear hx h hc
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [Nat.choose_succ_succ', Nat.choose_one_right]
        have : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by ring
        simp only [Nat.reduceAdd]
        omega
    rw [hins, S_succ_insert r hn, mem_union, mem_image]
    rw [mem_Icc, hc] at hx
    have e1 : ((r + 1 : ℕ) : ℤ) * (N + 1 : ℕ) = (r : ℤ) * N + r + N + 1 := by push_cast; ring
    have e2 : ((r + 1 : ℕ) : ℤ) * N = (r : ℤ) * N + N := by push_cast; ring
    simp only [Nat.cast_add (R := ℤ) (r.choose 2)] at hx
    rw [e1] at hx
    have top : x - ((N : ℤ) + 1) ∈ Icc ((r.choose 2 : ℕ) : ℤ) ((r : ℤ) * N - (r.choose 2 : ℕ)) →
        ∃ a ∈ S r (Icc (0 : ℤ) N), (N : ℤ) + 1 + a = x := fun hm =>
      ⟨_, ih r (by omega) hm, by ring⟩
    by_cases hsmall : r + 1 ≤ N + 1
    · by_cases hlow : x ≤ ((r + 1 : ℕ) : ℤ) * N - ((r + 1).choose 2 : ℕ)
      · left
        refine ih (r + 1) hsmall (mem_Icc.2 ⟨?_, hlow⟩)
        rw [hc]; push_cast; omega
      · right
        refine top (mem_Icc.2 ⟨?_, by omega⟩)
        rw [e2, hc, Nat.cast_add] at hlow
        have h4 : 2 * r.choose 2 + r ≤ r * N := h2c ▸ Nat.mul_le_mul_left _ (by omega)
        have h5 : ((2 * r.choose 2 + r : ℕ) : ℤ) ≤ (r : ℤ) * N := by exact_mod_cast h4
        push_cast at h5
        omega
    · right
      obtain rfl : r = N + 1 := by omega
      refine top (mem_Icc.2 ?_)
      have h5 : ((2 * (N + 1).choose 2 + (N + 1) : ℕ) : ℤ) = ((N : ℤ) + 1) * (N + 1) := by
        rw [h2c]; push_cast; ring
      push_cast at h5 hx ⊢
      have e3 : ((N : ℤ) + 1) * (N + 1) = (N : ℤ) * N + 2 * N + 1 := by ring
      have e4 : ((N : ℤ) + 1) * N = (N : ℤ) * N + N := by ring
      omega

/-- At most `K` integers of the range are not sums of `j + 1 + c` elements of `A_{j+1}`. -/
lemma card_missing {N : ℕ} (j c : ℕ) (hc : c ≤ 1) (hN : j + 2 ≤ N) :
    (Icc (-((ss (j + 1) : ℤ) * N)) (-((ss (j + 1) : ℤ) * N) + ((bb (j + 1) : ℤ) + c) * N)
      \ S (j + 1 + c) (blocks N j)).card ≤ 4 ^ j * (2 * (j + 2) ^ 2) := by
  have hN1 : 1 ≤ N := by omega
  set lo := -((ss (j + 1) : ℤ) * N) with hlo
  set F : Finset ℤ → Finset ℤ := fun Z =>
    (Ico (0 : ℤ) ((j + 2) ^ 2 : ℕ)).image (fun d => (∑ v ∈ Z, v) + d) ∪
    (Ico (0 : ℤ) ((j + 2) ^ 2 : ℕ)).image (fun d =>
      (∑ v ∈ Z, v) + ((j + 1 + c - Z.card : ℕ) : ℤ) * N - d) with hF
  have hsub : Icc lo (lo + ((bb (j + 1) : ℤ) + c) * N) \ S (j + 1 + c) (blocks N j)
      ⊆ (outliers N j).powerset.biUnion F := by
    intro x hx
    rw [Finset.mem_sdiff, mem_Icc] at hx
    obtain ⟨⟨hx1, hx2⟩, hxS⟩ := hx
    -- cover `x` by some `z + [0, (r + c) N]`
    have hcov : ∃ Z ⊆ outliers N j, Z.card < j + 1 ∧ ∑ v ∈ Z, v ≤ x ∧
        x ≤ (∑ v ∈ Z, v) + ((j + 1 + c - Z.card : ℕ) : ℤ) * N := by
      have hlen : (0 : ℤ) ≤ (bb (j + 1) : ℤ) * N := by positivity
      obtain ⟨y, w, hy1, hy2, hw1, hw2, rfl⟩ : ∃ y w : ℤ, lo ≤ y ∧
          y ≤ lo + (bb (j + 1) : ℤ) * N ∧ 0 ≤ w ∧ w ≤ (c : ℤ) * N ∧ x = y + w := by
        have e : ((bb (j + 1) : ℤ) + c) * N = (bb (j + 1) : ℤ) * N + (c : ℤ) * N := by ring
        have : (0 : ℤ) ≤ (c : ℤ) * N := by positivity
        exact ⟨min x (lo + (bb (j + 1) : ℤ) * N), x - min x (lo + (bb (j + 1) : ℤ) * N),
          by omega, by omega, by omega, by omega, by ring⟩
      obtain ⟨Z, hZ, r, hr, hZc, a, b⟩ := covering hN1 j y hy1 hy2
      refine ⟨Z, hZ, by omega, by omega, ?_⟩
      have e : ((j + 1 + c - Z.card : ℕ) : ℤ) * N = (r : ℤ) * N + (c : ℤ) * N := by
        rw [show j + 1 + c - Z.card = r + c by omega]; push_cast; ring
      omega
    obtain ⟨Z, hZ, hZc, a, b⟩ := hcov
    refine mem_biUnion.2 ⟨Z, mem_powerset.2 hZ, ?_⟩
    set m := j + 1 + c - Z.card with hm
    have hmj : m ≤ j + 2 := by omega
    have hchoose : m.choose 2 ≤ (j + 2) ^ 2 :=
      (Nat.choose_le_pow m 2).trans (Nat.pow_le_pow_left hmj 2)
    have hout : ¬(((∑ v ∈ Z, v) + (m.choose 2 : ℕ)) ≤ x ∧
        x ≤ (∑ v ∈ Z, v) + ((m : ℤ) * N - (m.choose 2 : ℕ))) := by
      rintro ⟨u, w⟩
      apply hxS
      have hmem := Icc_subset_S N m (by omega)
        (mem_Icc.2 (show ((m.choose 2 : ℕ) : ℤ) ≤ x - ∑ v ∈ Z, v ∧
          x - ∑ v ∈ Z, v ≤ (m : ℤ) * N - (m.choose 2 : ℕ) by omega))
      obtain ⟨T, hT, hTc, hTs⟩ := mem_S.1 hmem
      have hd : Disjoint Z T := (disjoint_outliers hN1 j).symm.mono hZ hT
      refine mem_S.2 ⟨Z ∪ T, union_subset (hZ.trans subset_union_right)
        (hT.trans subset_union_left), ?_, ?_⟩
      · rw [card_union_of_disjoint hd]; omega
      · rw [sum_union hd, hTs]; ring
    simp only [hF, mem_union, mem_image, mem_Ico, ← hm]
    rcases lt_or_ge x ((∑ v ∈ Z, v) + (m.choose 2 : ℕ)) with h | h
    · exact Or.inl ⟨x - ∑ v ∈ Z, v, ⟨by omega, by omega⟩, by ring⟩
    · have : (∑ v ∈ Z, v) + ((m : ℤ) * N - (m.choose 2 : ℕ)) < x := by
        by_contra hcon
        exact hout ⟨h, by omega⟩
      exact Or.inr ⟨(∑ v ∈ Z, v) + (m : ℤ) * N - x, ⟨by omega, by omega⟩, by ring⟩
  have hFc : ∀ Z ∈ (outliers N j).powerset, (F Z).card ≤ 2 * (j + 2) ^ 2 := by
    intro Z _
    have h1 : ∀ f : ℤ → ℤ, ((Ico (0 : ℤ) ((j + 2) ^ 2 : ℕ)).image f).card ≤ (j + 2) ^ 2 :=
      fun f => card_image_le.trans (by rw [Int.card_Ico]; omega)
    exact (card_union_le _ _).trans (by rw [two_mul]; exact Nat.add_le_add (h1 _) (h1 _))
  refine (card_le_card hsub).trans (card_biUnion_le.trans
    ((sum_le_card_nsmul _ _ _ hFc).trans_eq ?_))
  rw [card_powerset, card_outliers hN1, smul_eq_mul, pow_mul]
  rfl

/-- **Formula (4).** With `i = j + 1`: `|i ∧ A_i| = b_i N + O_i(1)` and
`|(i+1) ∧ A_i| = (b_i + 1) N + O_i(1)`. -/
theorem block_order_counts (j c : ℕ) (hc : c ≤ 1) {N : ℕ} (hN : j + 2 ≤ N) :
    W (j + 1 + c) (blocks N j) ≤ (bb (j + 1) + c) * N + 1 ∧
      (bb (j + 1) + c) * N + 1 ≤ W (j + 1 + c) (blocks N j) + 4 ^ j * (2 * (j + 2) ^ 2) := by
  have hN1 : 1 ≤ N := by omega
  have h1 := S_blocks_subset hN1 j c
  have h2 := card_missing (N := N) j c hc hN
  have hI : (Icc (-((ss (j + 1) : ℤ) * N))
      (-((ss (j + 1) : ℤ) * N) + ((bb (j + 1) : ℤ) + c) * N)).card
      = (bb (j + 1) + c) * N + 1 := by
    rw [Int.card_Icc]
    have : -((ss (j + 1) : ℤ) * N) + ((bb (j + 1) : ℤ) + c) * N + 1 - -((ss (j + 1) : ℤ) * N)
        = (((bb (j + 1) + c) * N + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have h3 := card_sdiff_add_card_eq_card h1
  rw [hI] at h3
  unfold W
  exact ⟨by omega, by omega⟩

/-- **Examples with small growth.** `limsup` of the minimal ratio `W (k+1) / W k` is at most
`1 + 2 / (3^k - 1)`. -/
theorem limsup_min_ratio_le (k : ℕ) (hk : 1 ≤ k) :
    limsup (fun n => minRatio k n) atTop ≤ 1 + 2 / ((3 : ℝ) ^ k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  set b := bb (j + 1) with hb
  set K := 4 ^ j * (2 * (j + 2) ^ 2) with hK
  have hb1 : 1 ≤ b := le_trans (by omega) (le_bb (j + 1))
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hb0 : (0 : ℝ) < b := by linarith
  have e : 1 + 2 / ((3 : ℝ) ^ (j + 1) - 1) = (b + 1) / b := by
    have h : (3 : ℝ) ^ (j + 1) - 1 = 2 * b := by
      have h1 : ((2 * b + 1 : ℕ) : ℝ) = ((3 ^ (j + 1) : ℕ) : ℝ) :=
        congrArg _ (two_mul_bb (j + 1))
      push_cast at h1
      linarith
    rw [h]
    field_simp
  rw [e]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set c : ℝ := (b + 1) / b + ε with hc
  have hc0 : 0 ≤ c := by positivity
  refine limsup_le_of_le (isCoboundedUnder_le_of_le atTop (fun n => minRatio_nonneg _ n)) ?_
  obtain ⟨M, hM⟩ := exists_nat_gt ((1 + c * K) / (ε * b))
  filter_upwards [eventually_ge_atTop (M + K + j + 2 + 1 + 2 * j)] with n hn
  set N := n - 1 - 2 * j with hN
  have hNj : j + 2 ≤ N := by omega
  have hn' : (blocks N j).card = n := by rw [card_blocks (by omega)]; omega
  have h1 := (block_order_counts j 0 (by omega) hNj).2
  have h2 := (block_order_counts j 1 le_rfl hNj).1
  rw [add_zero, add_zero, ← hb, ← hK] at h1
  rw [← hb] at h2
  have h3 := minRatio_le (j + 1) (blocks N j)
  rw [hn'] at h3
  refine h3.trans ?_
  have hKN : K + 1 ≤ b * N := by
    have h4 : K + 1 ≤ N := by omega
    exact le_trans h4 (Nat.le_mul_of_pos_left _ hb1)
  have r1 : (b : ℝ) * N + 1 - K ≤ W (j + 1) (blocks N j) := by
    have : (b : ℝ) * N + 1 ≤ W (j + 1) (blocks N j) + K := by exact_mod_cast h1
    linarith
  have r2 : (W (j + 1 + 1) (blocks N j) : ℝ) ≤ (b + 1) * N + 1 := by exact_mod_cast h2
  have rK : (K : ℝ) + 1 ≤ b * N := by exact_mod_cast hKN
  have hpos : (0 : ℝ) < W (j + 1) (blocks N j) := by linarith
  have rN : 1 + c * K ≤ ε * b * N := by
    have h4 : (1 + c * K) / (ε * b) < N := lt_of_lt_of_le hM (by exact_mod_cast (show M ≤ N by omega))
    rw [div_lt_iff₀ (by positivity)] at h4
    linarith
  rw [div_le_iff₀ hpos]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left r1 hc0)
  have e2 : c * ((b : ℝ) * N + 1 - K) = (b + 1) * N + ε * b * N + c - c * K := by
    rw [hc]; field_simp
  linarith

end PetrovPairTripleSums
