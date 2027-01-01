import Conjectures.ErdosReddyRational.Lemma3
import Mathlib.Data.Nat.Dist

/-!
# Lemma 3: assembly

The dyadic differences of the interpolants are expanded in the nodal basis, each term is
replaced by the rational function of `exists_weighted`, and the degrees are summed.
-/

open Polynomial Set Real Finset MeasureTheory

open scoped Topology

namespace ErdosReddyRational

lemma sum_range_pow_dist_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (m N : ℕ) :
    ∑ l ∈ range N, x ^ Nat.dist l m ≤ 2 / (1 - x) := by
  have hs : Summable fun n : ℕ => x ^ n := summable_geometric_of_lt_one h0 h1
  have key : ∀ (s : Finset ℕ), ∑ n ∈ s, x ^ n ≤ (1 - x)⁻¹ := fun s => by
    rw [← tsum_geometric_of_lt_one h0 h1]
    exact hs.sum_le_tsum s fun _ _ => pow_nonneg h0 _
  have hsplit := sum_filter_add_sum_filter_not (range N) (fun l => l ≤ m)
    (fun l => x ^ Nat.dist l m)
  have h2 : ∑ l ∈ range N with l ≤ m, x ^ Nat.dist l m ≤ (1 - x)⁻¹ := by
    have hinj : Set.InjOn (fun l => m - l) ((range N).filter fun l => l ≤ m) := by
      intro a ha b hb hab
      simp only [coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb hab
      omega
    refine le_trans (le_of_eq ?_) (key (((range N).filter fun l => l ≤ m).image fun l => m - l))
    rw [sum_image hinj]
    refine sum_congr rfl fun l hl => ?_
    rw [Nat.dist_eq_sub_of_le (mem_filter.1 hl).2]
  have h3 : ∑ l ∈ range N with ¬l ≤ m, x ^ Nat.dist l m ≤ (1 - x)⁻¹ := by
    have hinj : Set.InjOn (fun l => l - m) ((range N).filter fun l => ¬l ≤ m) := by
      intro a ha b hb hab
      simp only [coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb hab
      omega
    refine le_trans (le_of_eq ?_) (key (((range N).filter fun l => ¬l ≤ m).image fun l => l - m))
    rw [sum_image hinj]
    refine sum_congr rfl fun l hl => ?_
    rw [Nat.dist_eq_sub_of_le_right (le_of_lt (not_le.1 (mem_filter.1 hl).2))]
  rw [← hsplit, div_eq_mul_inv, two_mul]
  exact add_le_add h2 h3

/-- A two sided geometric series centred at a real point. -/
lemma sum_range_rpow_abs_le {γ : ℝ} (hγ : 0 < γ) {L : ℝ} (hL : 0 ≤ L) (N : ℕ) :
    ∑ l ∈ range N, (2 : ℝ) ^ (-(γ * |(l : ℝ) - L|))
      ≤ 2 ^ γ * (2 / (1 - 2 ^ (-γ))) := by
  have hx0 : (0 : ℝ) ≤ 2 ^ (-γ) := by positivity
  have hx1 : (2 : ℝ) ^ (-γ) < 1 := rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hγ)
  set m := ⌊L⌋₊ with hm
  have h1 : ∀ l ∈ range N, (2 : ℝ) ^ (-(γ * |(l : ℝ) - L|))
      ≤ 2 ^ γ * (2 ^ (-γ)) ^ Nat.dist l m := by
    intro l _
    rw [← rpow_natCast, ← rpow_mul two_pos.le, ← rpow_add two_pos]
    refine rpow_le_rpow_of_exponent_le one_le_two ?_
    have hm1 : (m : ℝ) ≤ L := Nat.floor_le hL
    have hm2 : L < m + 1 := Nat.lt_floor_add_one L
    have h2 : (Nat.dist l m : ℝ) - 1 ≤ |(l : ℝ) - L| := by
      rcases le_total l m with h | h
      · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h]
        exact le_trans (by linarith) (neg_le_abs _)
      · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h]
        exact le_trans (by linarith) (le_abs_self _)
    nlinarith
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_range_pow_dist_le hx0 hx1 m N) (by positivity)

/-- The inverse square weights at the nodes have a uniformly bounded sum. -/
lemma exists_weight_bound {k : ℕ} (hk : k ≠ 0) : ∃ Sw : ℝ, 0 < Sw ∧ ∀ (y : ℝ) (s : Finset ℤ),
    ∑ n ∈ s, ((1 + |y - n / k|) ^ 2)⁻¹ ≤ Sw := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hsum : Summable fun m : ℤ => (1 + (m : ℝ) ^ 2)⁻¹ := by
    have h2 : Summable fun m : ℤ => (1 : ℝ) / (m : ℝ) ^ 2 :=
      Real.summable_one_div_int_pow.2 one_lt_two
    refine (h2.add (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable).of_nonneg_of_le
      (fun m => by positivity) fun m => ?_
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have : (0 : ℝ) < (m : ℝ) ^ 2 := by
        have : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 hm
        positivity
      rw [ite_eq_right hm, add_zero, one_div]
      exact inv_anti₀ this (by linarith)
  set T := ∑' m : ℤ, (1 + (m : ℝ) ^ 2)⁻¹ with hT
  have hT0 : 0 < T := hsum.tsum_pos (fun m => by positivity) 0 (by norm_num)
  refine ⟨2 * (k : ℝ) ^ 2 * T, by positivity, fun y s => ?_⟩
  set j := ⌊y * k⌋ with hj
  have h1 : ∀ n ∈ s, ((1 + |y - n / k|) ^ 2)⁻¹
      ≤ 2 * (k : ℝ) ^ 2 * (1 + ((n - j : ℤ) : ℝ) ^ 2)⁻¹ := by
    intro n _
    set a := |y - n / k| with ha
    have ha0 : 0 ≤ a := abs_nonneg _
    set d : ℝ := ((n - j : ℤ) : ℝ) with hd
    have hka : |y * k - n| = k * a := by
      rw [ha, ← abs_of_pos hk0, ← abs_mul, abs_of_pos hk0]
      congr 1
      field_simp
    have hdle : |d| ≤ k * a + 1 := by
      have h2 : (j : ℝ) ≤ y * k := Int.floor_le _
      have h3 : y * k < j + 1 := Int.lt_floor_add_one _
      obtain ⟨u1, u2⟩ := abs_le.1 hka.le
      rw [hd]; push_cast
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h4 : |d| ≤ k * (1 + a) := by
      refine hdle.trans ?_
      nlinarith
    have h5 : d ^ 2 ≤ k ^ 2 * (1 + a) ^ 2 := by
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h4 2
    have h6 : 1 ≤ (k : ℝ) ^ 2 * (1 + a) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk1) (one_le_pow₀ (by linarith))
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_eq_div,
      div_le_iff₀ (by positivity)]
    nlinarith
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hinj : Set.InjOn (fun n : ℤ => n - j) s := fun a _ b _ h => by simpa using h
  rw [← sum_image (f := fun m : ℤ => (1 + (m : ℝ) ^ 2)⁻¹) (g := fun n => n - j) hinj]
  exact hsum.sum_le_tsum _ fun _ _ => by positivity

/-- A sum over consecutive blocks of length `b`. -/
lemma sum_Ico_blocks {b : ℕ} (hb : b ≠ 0) (f : ℤ → ℝ) (M N : ℤ) :
    ∑ n ∈ Finset.Ico (M * b) (N * b), f n
      = ∑ J ∈ Finset.Ico M N, ∑ m ∈ range b, f (J * b + m) := by
  have hbz : (0 : ℤ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb
  rw [← sum_product']
  refine sum_nbij' (fun n => (n / b, (n % b).toNat)) (fun q => q.1 * b + q.2) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_Ico] at hn
    have h0 := Int.emod_nonneg n hbz.ne'
    have h1 := Int.emod_lt_of_pos n hbz
    simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_range]
    refine ⟨⟨(Int.le_ediv_iff_mul_le hbz).2 hn.1, (Int.ediv_lt_iff_lt_mul hbz).2 hn.2⟩, ?_⟩
    omega
  · rintro ⟨J, m⟩ h
    simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h3' : (m : ℤ) < b := by exact_mod_cast h3
    rw [Finset.mem_Ico]
    dsimp only
    constructor
    · have := mul_le_mul_of_nonneg_right h1 hbz.le
      omega
    · have := mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt h2) hbz.le
      rw [add_mul, one_mul] at this
      omega
  · intro n _
    have h0 := Int.emod_nonneg n hbz.ne'
    simp only [Int.toNat_of_nonneg h0]
    exact Int.ediv_mul_add_emod n b
  · rintro ⟨J, m⟩ h
    simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at h
    have h3' : (m : ℤ) < b := by exact_mod_cast h.2
    have hm0 : (0 : ℤ) ≤ m := Int.natCast_nonneg m
    have e1 : (J * b + m) / (b : ℤ) = J := by
      rw [add_comm, Int.add_mul_ediv_right _ _ hbz.ne', Int.ediv_eq_zero_of_lt hm0 h3', zero_add]
    have e2 : (J * b + m) % (b : ℤ) = m := by
      rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hm0 h3']
    simp [e1, e2]
  · intro n _
    have h0 := Int.emod_nonneg n hbz.ne'
    simp only [Int.toNat_of_nonneg h0, Int.ediv_mul_add_emod]

/-- The function whose interpolant is the `l`-th dyadic difference. -/
noncomputable def levelFun (k : ℕ) (g : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => g
  | l + 1 => fun x => g x - interp k ((1 / 2) ^ l) g x

lemma levelFun_eq_zero {k : ℕ} (hk : k ≠ 0) {g : ℝ → ℝ} (hg : ∀ x, 2 ≤ |x| → g x = 0) (l : ℕ)
    {x : ℝ} (hx : 2 ≤ |x|) : levelFun k g l x = 0 := by
  cases l with
  | zero => exact hg x hx
  | succ l =>
    show g x - interp k ((1 / 2) ^ l) g x = 0
    rw [hg x hx, interp_eq_zero hk hg l hx, sub_zero]

/-- Interpolating a coarse interpolant on the next finer mesh changes nothing. -/
lemma interp_interp {k : ℕ} (hk : k ≠ 0) (g : ℝ → ℝ) (l : ℕ) (x : ℝ) :
    interp k ((1 / 2) ^ (l + 1)) (interp k ((1 / 2) ^ l) g) x
      = interp k ((1 / 2) ^ l) g x := by
  set H : ℝ := (1 / 2) ^ l with hH
  have hH0 : 0 < H := by positivity
  have hh : (1 / 2 : ℝ) ^ (l + 1) = H / 2 := by rw [pow_succ, hH]; ring
  rw [hh]
  have hh0 : 0 < H / 2 := by positivity
  set j := ⌊x / (H / 2)⌋ with hj
  have h1 : (j : ℝ) * (H / 2) ≤ x := (le_div_iff₀ hh0).1 (Int.floor_le _)
  have h2 : x < (j + 1) * (H / 2) := (div_lt_iff₀ hh0).1 (Int.lt_floor_add_one _)
  set J := j / 2 with hJ
  have hJ1 : (J : ℝ) * H ≤ j * (H / 2) := by
    have : J * 2 ≤ j := by omega
    have : (J : ℝ) * 2 ≤ j := by exact_mod_cast this
    nlinarith
  have hJ2 : ((j : ℝ) + 1) * (H / 2) ≤ (J + 1) * H := by
    have : j + 1 ≤ (J + 1) * 2 := by omega
    have : (j : ℝ) + 1 ≤ (J + 1) * 2 := by exact_mod_cast this
    nlinarith
  set P : ℝ[X] := ∑ i ∈ range (k + 1), C (g ((J + cellNode k i) * H))
    * (cellBasis k i).comp (C H⁻¹ * X - C (J : ℝ)) with hP
  have hPe : ∀ y : ℝ, P.eval y = ∑ i ∈ range (k + 1), g ((J + cellNode k i) * H)
      * (cellBasis k i).eval (y / H - J) := by
    intro y
    rw [hP, eval_finsetSum]
    refine sum_congr rfl fun i _ => ?_
    simp [eval_comp, div_eq_inv_mul]
  have hPd : P.natDegree ≤ k := by
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
    have h3 : (cellBasis k i).natDegree = k := by
      have := Lagrange.natDegree_basis (cellNode_injOn hk
          ((Finset.range (k + 1) : Finset ℕ) : Set ℕ)) hi
      rw [card_range] at this
      simpa [cellBasis] using this
    have h4 : (C H⁻¹ * X - C (J : ℝ)).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
      exact (natDegree_C_mul_le _ _).trans natDegree_X_le
    calc _ ≤ k * 1 := Nat.mul_le_mul h3.le h4
      _ = k := mul_one k
  have hIP : ∀ y : ℝ, J * H ≤ y → y ≤ (J + 1) * H → interp k H g y = P.eval y :=
    fun y a b => by rw [hPe, interp_eq_cell hk hH0 g J a b]
  rw [hIP x (hJ1.trans h1) (h2.le.trans hJ2),
    interp_eq_cell hk hh0 (interp k H g) j h1 h2.le]
  have hnode : ∀ i ∈ range (k + 1), interp k H g ((j + cellNode k i) * (H / 2))
      = (P.comp (C (H / 2) * (X + C (j : ℝ)))).eval (cellNode k i) := by
    intro i hi
    obtain ⟨c0, c1⟩ := cellNode_mem (k := k) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    rw [hIP]
    · simp [eval_comp, add_comm]
      ring_nf
    · exact hJ1.trans (mul_le_mul_of_nonneg_right (by linarith) hh0.le)
    · exact (mul_le_mul_of_nonneg_right (by linarith) hh0.le).trans hJ2
  rw [sum_congr rfl fun i hi => by rw [hnode i hi]]
  rw [sum_cellBasis_reproduce hk]
  · simp only [eval_comp, eval_mul, eval_C, eval_add, eval_X]
    congr 1
    field_simp
    ring
  · refine natDegree_comp_le.trans ?_
    have h4 : (C (H / 2) * (X + C (j : ℝ))).natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans (natDegree_X_add_C _).le
    calc _ ≤ k * 1 := Nat.mul_le_mul hPd h4
      _ = k := mul_one k

lemma sum_interp_levelFun {k : ℕ} (hk : k ≠ 0) (g : ℝ → ℝ) (L : ℕ) (x : ℝ) :
    ∑ l ∈ range (L + 1), interp k ((1 / 2) ^ l) (levelFun k g l) x
      = interp k ((1 / 2) ^ L) g x := by
  induction L with
  | zero => simp [levelFun]
  | succ L ih =>
    rw [sum_range_succ, ih]
    show _ + interp k ((1 / 2) ^ (L + 1))
      (fun y => g y - interp k ((1 / 2) ^ L) g y) x = _
    rw [interp_sub, interp_interp hk]
    ring

/-- The bound (12) on the coefficients of one level. -/
lemma exists_coeff_bound {k : ℕ} (hk : k ≠ 0) : ∃ CB : ℝ, 0 < CB ∧
    ∀ (g : ℝ → ℝ) (V W : ℝ), ContDiff ℝ (k + 1 : ℕ) g → (∀ x, 2 ≤ |x| → g x = 0) →
      (∀ x, |g x| ≤ V) → Integrable (iteratedDeriv k g) →
      Integrable (iteratedDeriv (k + 1) g) → ∫ t, |iteratedDeriv k g t| ≤ V →
      ∫ t, |iteratedDeriv (k + 1) g t| ≤ W * V → 1 ≤ W → ∀ l : ℕ,
      ∑ n ∈ Finset.Icc (-(2 * k * 2 ^ l : ℤ)) (2 * k * 2 ^ l),
          |levelFun k g l (n * (1 / 2) ^ l / k)|
        ≤ CB * V * ((2 : ℝ) ^ l)⁻¹ ^ (k - 1) * min 1 (W / 2 ^ l) := by
  obtain ⟨Λ, hΛ0, hΛ⟩ := exists_lebesgue k
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
  set CB : ℝ := (4 * k + 1) + 2 * k * (1 + Λ) * 2 ^ k with hCB
  refine ⟨CB, by positivity, fun g V W hg hsupp hgV hik hik1 hV hWV hW l => ?_⟩
  have hV0 : 0 ≤ V := (abs_nonneg _).trans (hgV 0)
  cases l with
  | zero =>
    simp only [pow_zero, mul_one, levelFun, inv_one, one_pow, div_one, min_eq_left hW]
    refine (sum_le_sum fun n _ => hgV _).trans ?_
    rw [sum_const, Int.card_Icc, nsmul_eq_mul]
    have e : (2 * (k : ℤ) + 1 - -(2 * k)).toNat = 4 * k + 1 := by omega
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ hV0
    push_cast
    rw [hCB]
    exact le_add_of_nonneg_right (by positivity)
  | succ l =>
    set H : ℝ := (1 / 2) ^ l with hH
    have hH0 : 0 < H := by positivity
    have hh : (1 / 2 : ℝ) ^ (l + 1) = H / 2 := by rw [pow_succ, hH]; ring
    set f : ℤ → ℝ := fun n => |levelFun k g (l + 1) (n * (1 / 2) ^ (l + 1) / k)| with hf
    set M : ℤ := 2 ^ (l + 1) with hM
    have hb : (2 * k : ℕ) ≠ 0 := by omega
    have hMb : M * ((2 * k : ℕ) : ℤ) = 2 * k * 2 ^ (l + 1) := by rw [hM]; push_cast; ring
    have hMH : (M : ℝ) * H = 2 := by
      rw [hM, hH, pow_succ]
      push_cast
      rw [mul_right_comm, ← mul_pow]
      norm_num
    have hlast : f (2 * k * 2 ^ (l + 1)) = 0 := by
      have : ((2 * k * 2 ^ (l + 1) : ℤ) : ℝ) * (1 / 2) ^ (l + 1) / k = 2 := by
        push_cast
        rw [mul_assoc (2 * (k : ℝ)), ← mul_pow]
        norm_num
        field_simp
      simp only [hf]
      rw [this, levelFun_eq_zero hk hsupp (l + 1) (by norm_num), abs_zero]
    have hsum : ∑ n ∈ Finset.Icc (-(2 * k * 2 ^ (l + 1) : ℤ)) (2 * k * 2 ^ (l + 1)), f n
        = ∑ J ∈ Finset.Ico (-M) M, ∑ m ∈ range (2 * k), f (J * (2 * k : ℕ) + m) := by
      rw [← sum_Ico_blocks hb, neg_mul, hMb, ← Finset.Ico_insert_right (by
        have : (0 : ℤ) ≤ 2 * k * 2 ^ (l + 1) := by positivity
        omega), sum_insert Finset.right_notMem_Ico, hlast, zero_add]
    have main : ∀ r : ℕ, 1 ≤ r → r ≤ k + 1 → ContDiff ℝ r g → Integrable (iteratedDeriv r g) →
        ∑ J ∈ Finset.Ico (-M) M, ∑ m ∈ range (2 * k), f (J * (2 * k : ℕ) + m)
          ≤ 2 * k * (1 + Λ) * H ^ (r - 1) * ∫ t, |iteratedDeriv r g t| := by
      intro r hr hrk hgr hir
      set I : ℤ → ℝ := fun J => ∫ t in (J * H)..((J + 1) * H), |iteratedDeriv r g t| with hI
      have h1 : ∀ J ∈ Finset.Ico (-M) M, ∑ m ∈ range (2 * k), f (J * (2 * k : ℕ) + m)
          ≤ 2 * k * (1 + Λ) * H ^ (r - 1) * I J := by
        intro J _
        have h2 : ∀ m ∈ range (2 * k), f (J * (2 * k : ℕ) + m)
            ≤ (1 + Λ) * (H ^ (r - 1) * I J) := by
          intro m hm
          have hm' : (m : ℝ) ≤ 2 * k := by
            exact_mod_cast (Finset.mem_range.1 hm).le
          have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
          set y : ℝ := ((J * (2 * k : ℕ) + m : ℤ) : ℝ) * (1 / 2) ^ (l + 1) / k with hy
          have hye : y = J * H + m / (2 * k) * H := by
            rw [hy, hh]; push_cast; field_simp
          have hfr : (m : ℝ) / (2 * k) ≤ 1 := (div_le_one (by positivity)).2 hm'
          have hfr0 : (0 : ℝ) ≤ m / (2 * k) := by positivity
          have hy1 : J * H ≤ y := by
            rw [hye]
            exact le_add_of_nonneg_right (mul_nonneg hfr0 hH0.le)
          have hy2 : y ≤ (J + 1) * H := by
            rw [hye, add_mul, one_mul]
            exact add_le_add le_rfl (mul_le_of_le_one_left hH0.le hfr)
          exact abs_sub_interp_le hk hΛ hr hrk hgr hH0 J hy1 hy2
        refine (sum_le_sum h2).trans (le_of_eq ?_)
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring
      refine (sum_le_sum h1).trans ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hint : ∀ a b : ℝ, IntervalIntegrable (fun t => |iteratedDeriv r g t|) volume a b :=
        fun a b => hir.abs.intervalIntegrable
      have htel : ∀ n : ℕ, ∑ J ∈ Finset.Ico (-M) (-M + n), I J
          = ∫ t in (((-M : ℤ) : ℝ) * H)..(((-M + n : ℤ) : ℝ) * H), |iteratedDeriv r g t| := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have e : Finset.Ico (-M) (-M + (n + 1 : ℕ)) =
              insert (-M + n) (Finset.Ico (-M) (-M + n)) := by
            ext z
            simp only [Finset.mem_insert, Finset.mem_Ico]
            omega
          rw [e, sum_insert (by simp), ih, add_comm]
          have e2 : ((((-M + (n + 1 : ℕ)) : ℤ)) : ℝ) * H = (((-M + n : ℤ) : ℝ) + 1) * H := by
            push_cast; ring
          rw [e2]
          exact intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)
      have hM0 : 0 ≤ M := by positivity
      have h3 := htel (2 * M).toNat
      rw [Int.toNat_of_nonneg (by omega), show -M + 2 * M = M by ring] at h3
      rw [h3, intervalIntegral.integral_of_le (by
        push_cast
        have : (0 : ℝ) ≤ M := by exact_mod_cast hM0
        nlinarith)]
      exact setIntegral_le_integral hir.abs (ae_of_all _ fun _ => abs_nonneg _)
    have hcd : ∀ r ≤ k + 1, ContDiff ℝ r g := fun r hr => hg.of_le (by exact_mod_cast hr)
    have m1 := main k hk1 (Nat.le_succ k) (hcd k (Nat.le_succ k)) hik
    have m2 := main (k + 1) (by omega) le_rfl hg hik1
    rw [add_tsub_cancel_right] at m2
    rw [show (∑ n ∈ Finset.Icc (-(2 * k * 2 ^ (l + 1) : ℤ)) (2 * k * 2 ^ (l + 1)),
        |levelFun k g (l + 1) (n * (1 / 2) ^ (l + 1) / k)|)
      = ∑ n ∈ Finset.Icc (-(2 * k * 2 ^ (l + 1) : ℤ)) (2 * k * 2 ^ (l + 1)), f n from rfl, hsum]
    set S := ∑ J ∈ Finset.Ico (-M) M, ∑ m ∈ range (2 * k), f (J * (2 * k : ℕ) + m) with hS
    set h : ℝ := ((2 : ℝ) ^ (l + 1))⁻¹ with hhdef
    have hh0 : 0 < h := by positivity
    have hHh : H = 2 * h := by
      rw [hH, hhdef, pow_succ, div_pow, one_pow]
      field_simp
    have hA : 2 * k * (1 + Λ) * 2 ^ k ≤ CB := by
      rw [hCB]
      exact le_add_of_nonneg_left (by positivity)
    have e1 : H ^ (k - 1) ≤ 2 ^ k * h ^ (k - 1) := by
      rw [hHh, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) (by positivity)
    have b1 : S ≤ CB * V * h ^ (k - 1) * 1 := by
      rw [mul_one]
      calc S ≤ 2 * k * (1 + Λ) * H ^ (k - 1) * V :=
            m1.trans (mul_le_mul_of_nonneg_left hV (by positivity))
        _ ≤ 2 * k * (1 + Λ) * (2 ^ k * h ^ (k - 1)) * V := by gcongr
        _ = 2 * k * (1 + Λ) * 2 ^ k * V * h ^ (k - 1) := by ring
        _ ≤ CB * V * h ^ (k - 1) := by gcongr
    have b2 : S ≤ CB * V * h ^ (k - 1) * (W / 2 ^ (l + 1)) := by
      have e2 : H ^ k = 2 ^ k * h ^ (k - 1) * h := by
        rw [hHh, mul_pow, mul_assoc, ← pow_succ, Nat.sub_add_cancel hk1]
      calc S ≤ 2 * k * (1 + Λ) * H ^ k * (W * V) :=
            m2.trans (mul_le_mul_of_nonneg_left hWV (by positivity))
        _ = 2 * k * (1 + Λ) * 2 ^ k * V * h ^ (k - 1) * (W * h) := by rw [e2]; ring
        _ ≤ CB * V * h ^ (k - 1) * (W * h) := by
          have : 0 ≤ W * h := mul_nonneg (by linarith) hh0.le
          gcongr
        _ = _ := by rw [div_eq_mul_inv, hhdef]
    rcases min_cases (1 : ℝ) (W / 2 ^ (l + 1)) with ⟨e, _⟩ | ⟨e, _⟩
    · rw [e]; exact b1
    · rw [e]; exact b2

lemma integrable_iteratedDeriv_of_support {g : ℝ → ℝ} {m j : ℕ} (hj : j ≤ m)
    (hg : ContDiff ℝ m g) (hsupp : ∀ x, 2 ≤ |x| → g x = 0) : Integrable (iteratedDeriv j g) := by
  refine (hg.continuous_iteratedDeriv j (by exact_mod_cast hj)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
      fun x hx => ?_)
  by_contra hx2
  have h2 : 2 < |x| := by
    by_contra h
    exact hx2 (abs_le.1 (not_lt.1 h))
  have he : g =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds h2)] with y hy
    exact hsupp y hy.le
  refine hx ?_
  rw [he.iteratedDeriv_eq j]
  simp

set_option maxHeartbeats 1000000 in
-- the assembly of Lemma 3 is one long proof
/-- **Lemma 3.** For `k ≥ 1` and `1 / (k + 1) < p < 1 / k` there is a constant `Ckp` such that every
`C ^ (k + 1)` function `g` supported in `[-2, 2]` with `|g| ≤ V`, `‖g ^ (k)‖₁ ≤ V` and
`‖g ^ (k + 1)‖₁ ≤ W V`, `W ≥ 1`, is for every `e > 0` within `e` on the whole line of a rational
function without real poles of degree at most `Ckp W ^ (1 - k p) (V / e) ^ p`. -/
theorem lemma3 {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp1 : 1 / ((k : ℝ) + 1) < p) (hp2 : p < 1 / k) :
    ∃ Ckp : ℝ, 0 < Ckp ∧ ∀ (g : ℝ → ℝ) (V W e : ℝ), ContDiff ℝ (k + 1 : ℕ) g →
      (∀ x, 2 ≤ |x| → g x = 0) → (∀ x, |g x| ≤ V) → ∫ t, |iteratedDeriv k g t| ≤ V →
      ∫ t, |iteratedDeriv (k + 1) g t| ≤ W * V → 1 ≤ W → 0 < e →
      ∃ (n : ℕ) (r : ℝ → ℝ), IsRat univ n r ∧ (n : ℝ) ≤ Ckp * W ^ (1 - k * p) * (V / e) ^ p ∧
        ∀ x, |g x - r x| ≤ e := by
  have hk0 : k ≠ 0 := by omega
  have hkr : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hp0 : 0 < p := lt_trans (by positivity) hp1
  have hkp : (k : ℝ) * p < 1 := by
    rw [lt_div_iff₀ hkr] at hp2
    linarith
  have hkp1 : 1 < ((k : ℝ) + 1) * p := by
    rw [div_lt_iff₀ (by positivity)] at hp1
    linarith
  have hp1' : p ≤ 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  set γ := min (1 - k * p) (((k : ℝ) + 1) * p - 1) / 2 with hγ
  have hγ0 : 0 < γ := by
    rw [hγ]
    exact div_pos (lt_min (by linarith) (by linarith)) two_pos
  have hγ1 : 2 * γ ≤ 1 - k * p := by
    have := min_le_left (1 - (k : ℝ) * p) (((k : ℝ) + 1) * p - 1)
    linarith
  have hγ2 : 2 * γ ≤ ((k : ℝ) + 1) * p - 1 := by
    have := min_le_right (1 - (k : ℝ) * p) (((k : ℝ) + 1) * p - 1)
    linarith
  set δ := γ / p with hδ
  have hδ0 : 0 < δ := div_pos hγ0 hp0
  have hδp : δ * p = γ := div_mul_cancel₀ _ hp0.ne'
  -- the rational approximants of the nodal functions
  have hR : ∀ i : ℕ, ∃ Ci : ℝ, 0 < Ci ∧ (i < k → ∀ d : ℝ, 0 < d → d ≤ 1 →
      ∃ (n : ℕ) (r : ℝ → ℝ), IsRat univ n r ∧ (n : ℝ) ≤ Ci * (1 + Real.log (1 / d)) ^ 2 ∧
        ∀ u : ℝ, |nodal k i u - r u| ≤ d / (1 + |u|) ^ 2) := by
    intro i
    by_cases hi : i < k
    · obtain ⟨Ci, h1, h2⟩ := exists_weighted one_le_two (isSpline_nodal hk0 hi)
      exact ⟨Ci, h1, fun _ => h2⟩
    · exact ⟨1, one_pos, fun h => absurd h hi⟩
  choose Ci hCi0 hCi using hR
  set CΦ := ∑ i ∈ range k, Ci i with hCΦ
  have hCΦ0 : 0 ≤ CΦ := sum_nonneg fun i _ => (hCi0 i).le
  have hbdd : ∀ i : ℕ, ∃ M : ℝ, 0 ≤ M ∧ (i < k → ∀ t : ℝ, |nodal k i t| ≤ M) := by
    intro i
    by_cases hi : i < k
    · obtain ⟨n, r, hr, _, happ⟩ := hCi i hi 1 one_pos le_rfl
      obtain ⟨P, Q, _, _, hPQ⟩ := hr
      have hrc : Continuous r := by
        have : r = fun x => P.eval x / Q.eval x := funext fun x => (hPQ x (mem_univ x)).2
        rw [this]
        exact P.continuous.div Q.continuous fun x => (hPQ x (mem_univ x)).1
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
        hrc.continuousOn
      refine ⟨max M 0 + 1, by positivity, fun _ t => ?_⟩
      rcases le_or_gt |t| 1 with ht | ht
      · have h1 := hM t (abs_le.1 ht)
        rw [Real.norm_eq_abs] at h1
        have h2 : |nodal k i t - r t| ≤ 1 :=
          (happ t).trans (div_le_one_of_le₀ (one_le_pow₀ (by linarith [abs_nonneg t]))
            (by positivity))
        have h3 := abs_sub_abs_le_abs_sub (nodal k i t) (r t)
        linarith [le_max_left M 0]
      · rw [nodal_eq_zero hi ht, abs_zero]
        positivity
    · exact ⟨0, le_rfl, fun h => absurd h hi⟩
  choose Mi hMi0 hMi using hbdd
  set CE := 1 + 4 * ∑ i ∈ range k, Mi i with hCE
  have hCE1 : 1 ≤ CE := by
    have := sum_nonneg fun i (_ : i ∈ range k) => hMi0 i
    rw [hCE]; linarith
  have hCE0 : 0 < CE := by linarith
  obtain ⟨Sw, hSw0, hSw⟩ := exists_weight_bound hk0
  obtain ⟨CB, hCB0, hCB⟩ := exists_coeff_bound hk0
  set Gs : ℝ → ℝ := fun γ => 2 ^ γ * (2 / (1 - 2 ^ (-γ))) with hGs
  have hGs0 : ∀ γ : ℝ, 0 < γ → 0 < Gs γ := by
    intro γ hγ
    have : (2 : ℝ) ^ (-γ) < 1 := rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hγ)
    have : 0 < 1 - (2 : ℝ) ^ (-γ) := by linarith
    simp only [hGs]; positivity
  set c0 : ℝ := (2 * CE * Sw * Gs δ)⁻¹ with hc0
  have hc00 : 0 < c0 := by
    have := hGs0 δ hδ0
    rw [hc0]; positivity
  set Cv : ℝ := (1 + 2 / p) ^ 2 with hCv
  have hCv0 : 0 < Cv := by positivity
  set Kc : ℝ := (4 * k + 1) ^ (1 - p) * (CB / c0) ^ p with hKc
  have hKc0 : 0 < Kc := by
    have : (0 : ℝ) < 4 * k + 1 := by positivity
    rw [hKc]; positivity
  set Ckp : ℝ := CΦ * Cv * Kc * Gs γ + 1 with hCkp
  have hGsγ := hGs0 γ hγ0
  refine ⟨Ckp, by positivity, fun g V W e hg hsupp hgV hV hWV hW he => ?_⟩
  have hik := integrable_iteratedDeriv_of_support (Nat.le_succ k) hg hsupp
  have hik1 := integrable_iteratedDeriv_of_support le_rfl hg hsupp
  have hV0 : 0 ≤ V := (abs_nonneg _).trans (hgV 0)
  have hW0 : 0 < W := by linarith
  set L := Real.logb 2 W with hL
  have hL0 : 0 ≤ L := Real.logb_nonneg one_lt_two hW
  have hWL : W = 2 ^ L := (Real.rpow_logb two_pos (by norm_num) hW0).symm
  set el : ℕ → ℝ := fun l => c0 * e * 2 ^ (-(δ * |(l : ℝ) - L|)) with hel
  have hel0 : ∀ l, 0 < el l := fun l => by
    simp only [hel]; positivity
  set b : ℕ → ℤ → ℝ := fun l n => levelFun k g l (n * (1 / 2) ^ l / k) with hb
  set ι : ℤ → ℕ := fun n => (n % (k : ℤ)).toNat with hι
  have hιk : ∀ n, ι n < k := by
    intro n
    have h1 := Int.emod_lt_of_pos n (show (0 : ℤ) < k by exact_mod_cast Nat.pos_of_ne_zero hk0)
    have h2 := Int.emod_nonneg n (show (k : ℤ) ≠ 0 by exact_mod_cast hk0)
    simp only [hι]; omega
  set T : ℕ → Finset ℤ := fun l => Finset.Icc (-(2 * k * 2 ^ l : ℤ)) (2 * k * 2 ^ l) with hT
  -- one term
  have hterm : ∀ (l : ℕ) (n : ℤ), ∃ (d : ℕ) (r : ℝ → ℝ), IsRat univ d r ∧
      (d : ℝ) ≤ (if el l < |b l n| then CΦ * Cv * (|b l n| / el l) ^ p else 0) ∧
      ∀ x : ℝ, |b l n * nodal k (ι n) (x * 2 ^ l - n / k) - r x|
        ≤ CE * el l * ((1 + |x * 2 ^ l - n / k|) ^ 2)⁻¹ := by
    intro l n
    have hi := hιk n
    have he' := hel0 l
    by_cases hbig : el l < |b l n|
    · have hb0 : 0 < |b l n| := he'.trans hbig
      set v := |b l n| / el l with hv
      have hv1 : 1 ≤ v := (one_le_div he').2 hbig.le
      obtain ⟨d, r, hr, hd, happ⟩ := hCi (ι n) hi (el l / |b l n|) (div_pos he' hb0)
        ((div_le_one hb0).2 hbig.le)
      refine ⟨d, fun x => b l n * r (2 ^ l * x + -(n / k)), ?_, ?_, fun x => ?_⟩
      · exact (hr.comp_affine _ _ fun _ _ => mem_univ _).const_mul _
      · rw [ite_eq_left hbig]
        have e1 : 1 / (el l / |b l n|) = v := by rw [one_div_div]
        rw [e1] at hd
        have hlog : (1 + Real.log v) ^ 2 ≤ Cv * v ^ p := by
          have h1 := Real.log_le_rpow_div (show (0 : ℝ) ≤ v by linarith) (half_pos hp0)
          have h2 : 1 ≤ v ^ (p / 2) := Real.one_le_rpow hv1 (half_pos hp0).le
          have h3 : 1 + Real.log v ≤ (1 + 2 / p) * v ^ (p / 2) := by
            have e2 : v ^ (p / 2) / (p / 2) = 2 / p * v ^ (p / 2) := by field_simp
            rw [e2] at h1
            linarith
          have h4 : 0 ≤ 1 + Real.log v := by linarith [Real.log_nonneg hv1]
          refine (pow_le_pow_left₀ h4 h3 2).trans (le_of_eq ?_)
          rw [mul_pow, ← hCv, ← Real.rpow_natCast (v ^ (p / 2)), ← Real.rpow_mul (by linarith)]
          norm_num
        refine hd.trans ?_
        have hCle : Ci (ι n) ≤ CΦ :=
          single_le_sum (fun i _ => (hCi0 i).le) (Finset.mem_range.2 hi)
        calc Ci (ι n) * (1 + Real.log v) ^ 2 ≤ CΦ * (Cv * v ^ p) :=
              mul_le_mul hCle hlog (sq_nonneg _) hCΦ0
          _ = CΦ * Cv * v ^ p := by ring
      · have harg : 2 ^ l * x + -((n : ℝ) / k) = x * 2 ^ l - n / k := by ring
        simp only [harg]
        set u := x * 2 ^ l - n / k with hu
        rw [← mul_sub, abs_mul]
        refine (mul_le_mul_of_nonneg_left (happ u) (abs_nonneg _)).trans ?_
        have e2 : |b l n| * (el l / |b l n| / (1 + |u|) ^ 2) = el l * ((1 + |u|) ^ 2)⁻¹ := by
          field_simp
        rw [e2]
        have h0 : 0 ≤ el l * ((1 + |u|) ^ 2)⁻¹ := mul_nonneg he'.le (by positivity)
        nlinarith [mul_nonneg (sub_nonneg.2 hCE1) h0]
    · refine ⟨0, fun _ => 0, IsRat.const 0, by rw [ite_eq_right hbig]; simp, fun x => ?_⟩
      set u := x * 2 ^ l - n / k with hu
      rw [sub_zero, abs_mul]
      have h1u : (0 : ℝ) < (1 + |u|) ^ 2 := by positivity
      rw [← div_eq_mul_inv, le_div_iff₀ h1u]
      rcases le_or_gt |u| 1 with h1 | h1
      · have h2 : (1 + |u|) ^ 2 ≤ 4 := by nlinarith [abs_nonneg u]
        have h3 : |nodal k (ι n) u| ≤ ∑ i ∈ range k, Mi i :=
          (hMi _ hi u).trans (single_le_sum (fun i _ => hMi0 i) (Finset.mem_range.2 hi))
        have h4 : |b l n| * |nodal k (ι n) u| * (1 + |u|) ^ 2
            ≤ el l * (∑ i ∈ range k, Mi i) * 4 :=
          mul_le_mul (mul_le_mul (le_of_not_gt hbig) h3 (abs_nonneg _) he'.le) h2 h1u.le
            (mul_nonneg he'.le (sum_nonneg fun i _ => hMi0 i))
        refine h4.trans ?_
        rw [hCE]
        nlinarith
      · rw [nodal_eq_zero hi h1, abs_zero, mul_zero, zero_mul]
        positivity
  choose dg rg hrg hdg herr using hterm
  obtain ⟨L0, hL0'⟩ := exists_modulus_bound hk0 hg.continuous hsupp (half_pos he)
  -- the degree
  have hlevel : ∀ l : ℕ, ∑ n ∈ T l, (dg l n : ℝ)
      ≤ CΦ * Cv * Kc * (V / e) ^ p * W ^ (1 - k * p) * 2 ^ (-(γ * |(l : ℝ) - L|)) := by
    intro l
    have he' := hel0 l
    have h1 : ∀ n ∈ T l, (dg l n : ℝ) ≤ CΦ * Cv * (|b l n| / el l) ^ p := by
      intro n _
      refine (hdg l n).trans ?_
      split_ifs
      · exact le_rfl
      · have := hel0 l
        positivity
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum]
    have hcard : ((T l).card : ℝ) ≤ (4 * k + 1) * 2 ^ l := by
      have e1 : (T l).card = 4 * k * 2 ^ l + 1 := by
        have h2 : (2 * k * 2 ^ l + 1 - -(2 * k * 2 ^ l : ℤ)) = ((4 * k * 2 ^ l + 1 : ℕ) : ℤ) := by
          push_cast; ring
        simp only [hT, Int.card_Icc]
        rw [h2, Int.toNat_natCast]
      rw [e1]
      push_cast
      have : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ one_le_two
      nlinarith
    have hholder : ∑ n ∈ T l, (|b l n| / el l) ^ p
        ≤ ((T l).card : ℝ) ^ (1 - p) * (∑ n ∈ T l, |b l n| / el l) ^ p := by
      have hq : 1 ≤ 1 / p := by rw [le_div_iff₀ hp0]; linarith
      have hnn : ∀ n, 0 ≤ |b l n| / el l := fun n => div_nonneg (abs_nonneg _) he'.le
      have hnnp : ∀ n, 0 ≤ (|b l n| / el l) ^ p := fun n => Real.rpow_nonneg (hnn n) _
      have h2 := rpow_sum_le_const_mul_sum_rpow_of_nonneg (T l)
        (f := fun n => (|b l n| / el l) ^ p) hq fun n _ => hnnp n
      have h3 : ∀ n ∈ T l, ((|b l n| / el l) ^ p) ^ (1 / p) = |b l n| / el l := by
        intro n _
        rw [← Real.rpow_mul (hnn n), mul_one_div_cancel hp0.ne', Real.rpow_one]
      rw [sum_congr rfl h3] at h2
      have hs1 : 0 ≤ ∑ n ∈ T l, (|b l n| / el l) ^ p := sum_nonneg fun n _ => hnnp n
      have hs2 : 0 ≤ ∑ n ∈ T l, |b l n| / el l := sum_nonneg fun n _ => hnn n
      have h4 := Real.rpow_le_rpow (Real.rpow_nonneg hs1 _) h2 hp0.le
      rw [← Real.rpow_mul hs1, one_div_mul_cancel hp0.ne', Real.rpow_one,
        Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hs2,
        ← Real.rpow_mul (Nat.cast_nonneg _)] at h4
      have e2 : (1 / p - 1) * p = 1 - p := by field_simp
      rwa [e2] at h4
    set m : ℝ := min 1 (W / 2 ^ l) with hm
    have hm0 : 0 < m := lt_min one_pos (div_pos hW0 (by positivity))
    have hB : ∑ n ∈ T l, |b l n| / el l
        ≤ CB * V * ((2 : ℝ) ^ l)⁻¹ ^ (k - 1) * m / el l := by
      rw [← sum_div]
      exact div_le_div_of_nonneg_right
        (hCB g V W hg hsupp hgV hik hik1 hV hWV hW l) he'.le
    have h5 : ∑ n ∈ T l, (|b l n| / el l) ^ p
        ≤ ((4 * k + 1) * 2 ^ l) ^ (1 - p)
          * (CB * V * ((2 : ℝ) ^ l)⁻¹ ^ (k - 1) * m / el l) ^ p :=
      hholder.trans (mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) hcard (by linarith))
        (Real.rpow_le_rpow (sum_nonneg fun n _ => by positivity) hB hp0.le)
        (Real.rpow_nonneg (sum_nonneg fun n _ => by positivity) _) (by positivity))
    have hkey : ((4 * k + 1) * 2 ^ l) ^ (1 - p)
          * (CB * V * ((2 : ℝ) ^ l)⁻¹ ^ (k - 1) * m / el l) ^ p
        ≤ Kc * (V / e) ^ p * W ^ (1 - k * p) * 2 ^ (-(γ * |(l : ℝ) - L|)) := by
      set s : ℝ := (l : ℝ) - L with hs
      have hl2 : (2 : ℝ) ^ l = 2 ^ (l : ℝ) := (Real.rpow_natCast 2 l).symm
      have e1 : CB * V * ((2 : ℝ) ^ l)⁻¹ ^ (k - 1) * m / el l
          = (CB / c0) * (V / e) * (2 ^ (-((l : ℝ) * (k - 1))) * m * 2 ^ (δ * |s|)) := by
        have e2 : ((2 : ℝ) ^ l)⁻¹ ^ (k - 1) = 2 ^ (-((l : ℝ) * (k - 1))) := by
          rw [inv_pow, ← pow_mul, Real.rpow_neg two_pos.le,
            ← Real.rpow_natCast 2 (l * (k - 1))]
          push_cast [Nat.cast_sub hk]
          ring_nf
        have e3 : el l = c0 * e * (2 ^ (δ * |s|))⁻¹ := by
          simp only [hel]
          rw [Real.rpow_neg two_pos.le]
        rw [e2, e3]
        have : (0 : ℝ) < 2 ^ (δ * |s|) := by positivity
        field_simp
      have e4 : ((4 * (k : ℝ) + 1) * 2 ^ l) ^ (1 - p)
          = (4 * k + 1) ^ (1 - p) * 2 ^ ((l : ℝ) * (1 - p)) := by
        rw [Real.mul_rpow (by positivity) (by positivity), hl2, ← Real.rpow_mul two_pos.le]
      have e5 : (2 ^ (-((l : ℝ) * (k - 1))) * m * 2 ^ (δ * |s|)) ^ p
          = 2 ^ (-((l : ℝ) * (k - 1)) * p) * m ^ p * 2 ^ (γ * |s|) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) hm0.le, ← Real.rpow_mul two_pos.le,
          ← Real.rpow_mul two_pos.le]
        congr 2
        rw [mul_right_comm, hδp]
      have e6 : 2 ^ ((l : ℝ) * (1 - p)) * 2 ^ (-((l : ℝ) * (k - 1)) * p)
          = (2 : ℝ) ^ ((l : ℝ) * (1 - k * p)) := by
        rw [← Real.rpow_add two_pos]
        congr 1
        ring
      have hmain : 2 ^ ((l : ℝ) * (1 - k * p)) * m ^ p * 2 ^ (γ * |s|)
          ≤ W ^ (1 - k * p) * 2 ^ (-(γ * |s|)) := by
        have hmp : m ^ p ≤ 2 ^ (-(max s 0 * p)) := by
          rcases le_total s 0 with h | h
          · rw [max_eq_right h, zero_mul, neg_zero, Real.rpow_zero]
            exact Real.rpow_le_one hm0.le (min_le_left _ _) hp0.le
          · rw [max_eq_left h]
            have h2 : m ≤ 2 ^ (-s) := by
              refine (min_le_right _ _).trans (le_of_eq ?_)
              rw [hWL, hl2, ← Real.rpow_sub two_pos, hs, neg_sub]
            refine (Real.rpow_le_rpow hm0.le h2 hp0.le).trans (le_of_eq ?_)
            rw [← Real.rpow_mul two_pos.le, neg_mul]
        refine le_trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmp (by positivity)) (by positivity)) ?_
        rw [hWL, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos,
          ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have hls : (l : ℝ) = L + s := by rw [hs]; ring
        rw [hls]
        rcases le_total s 0 with h | h
        · rw [max_eq_right h, abs_of_nonpos h]
          nlinarith [mul_le_mul_of_nonneg_right hγ1 (neg_nonneg.2 h)]
        · rw [max_eq_left h, abs_of_nonneg h]
          nlinarith [mul_le_mul_of_nonneg_right hγ2 h]
      rw [e1, e4, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), e5]
      calc (4 * k + 1) ^ (1 - p) * 2 ^ ((l : ℝ) * (1 - p)) * ((CB / c0) ^ p * (V / e) ^ p
              * (2 ^ (-((l : ℝ) * (k - 1)) * p) * m ^ p * 2 ^ (γ * |s|)))
          = Kc * (V / e) ^ p * (2 ^ ((l : ℝ) * (1 - k * p)) * m ^ p * 2 ^ (γ * |s|)) := by
            rw [← e6, hKc]; ring
        _ ≤ Kc * (V / e) ^ p * (W ^ (1 - k * p) * 2 ^ (-(γ * |s|))) :=
            mul_le_mul_of_nonneg_left hmain (mul_nonneg hKc0.le (by positivity))
        _ = _ := by ring
    refine (mul_le_mul_of_nonneg_left (h5.trans hkey) (mul_nonneg hCΦ0 hCv0.le)).trans
      (le_of_eq (by ring))
  refine ⟨∑ l ∈ range (L0 + 1), ∑ n ∈ T l, dg l n,
    fun x => ∑ l ∈ range (L0 + 1), ∑ n ∈ T l, rg l n x,
    IsRat.sum _ fun l _ => IsRat.sum _ fun n _ => hrg l n, ?_, fun x => ?_⟩
  · push_cast
    refine (sum_le_sum fun l _ => hlevel l).trans ?_
    rw [← mul_sum]
    have h1 := sum_range_rpow_abs_le hγ0 hL0 (L0 + 1)
    have h2 : 0 ≤ CΦ * Cv * Kc * (V / e) ^ p * W ^ (1 - k * p) := by
      have := hKc0.le
      positivity
    refine (mul_le_mul_of_nonneg_left h1 h2).trans ?_
    have h3 : 0 ≤ W ^ (1 - k * p) * (V / e) ^ p := by positivity
    have e1 : CΦ * Cv * Kc * (V / e) ^ p * W ^ (1 - k * p) * (2 ^ γ * (2 / (1 - 2 ^ (-γ))))
        = (CΦ * Cv * Kc * Gs γ) * (W ^ (1 - k * p) * (V / e) ^ p) := by
      simp only [hGs]; ring
    rw [e1, hCkp, mul_assoc (_ + 1)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) h3
  · have hI : ∀ l : ℕ, interp k ((1 / 2) ^ l) (levelFun k g l) x
        = ∑ n ∈ T l, b l n * nodal k (ι n) (x * 2 ^ l - n / k) := by
      intro l
      have hh0 : (0 : ℝ) < (1 / 2) ^ l := by positivity
      rw [interp_eq_sum hk0 hh0 (2 * k * 2 ^ l : ℤ) (fun n hn => ?_)]
      · refine sum_congr rfl fun n _ => ?_
        have : x / (1 / 2) ^ l = x * 2 ^ l := by
          rw [div_pow, one_pow, div_div_eq_mul_div, div_one]
        rw [this]
      · refine levelFun_eq_zero hk0 hsupp l ?_
        have e1 : |(n : ℝ) * (1 / 2) ^ l / k| = |(n : ℝ)| / (k * 2 ^ l) := by
          rw [abs_div, abs_mul, abs_of_pos hh0, abs_of_pos hkr, div_pow, one_pow]
          field_simp
        rw [e1, le_div_iff₀ (by positivity)]
        rw [Finset.mem_Icc, ← abs_le, not_le] at hn
        have : (2 * k * 2 ^ l : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast hn.le
        linarith
    have h1 := hL0' L0 le_rfl x
    have h2 : |interp k ((1 / 2) ^ L0) g x - ∑ l ∈ range (L0 + 1), ∑ n ∈ T l, rg l n x|
        ≤ e / 2 := by
      rw [← sum_interp_levelFun hk0 g L0 x, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have h3 : ∀ l ∈ range (L0 + 1),
          |interp k ((1 / 2) ^ l) (levelFun k g l) x - ∑ n ∈ T l, rg l n x|
            ≤ CE * Sw * (c0 * e) * 2 ^ (-(δ * |(l : ℝ) - L|)) := by
        intro l _
        rw [hI, ← sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun n _ => herr l n x).trans ?_)
        rw [← mul_sum]
        refine (mul_le_mul_of_nonneg_left (hSw (x * 2 ^ l) (T l))
          (mul_nonneg hCE0.le (hel0 l).le)).trans (le_of_eq ?_)
        simp only [hel]; ring
      refine (sum_le_sum h3).trans ?_
      rw [← mul_sum]
      have h4 := sum_range_rpow_abs_le hδ0 hL0 (L0 + 1)
      have h5 : 0 ≤ CE * Sw * (c0 * e) := by positivity
      refine (mul_le_mul_of_nonneg_left h4 h5).trans (le_of_eq ?_)
      have hG := (hGs0 δ hδ0).ne'
      have e1 : (2 : ℝ) ^ δ * (2 / (1 - 2 ^ (-δ))) = Gs δ := rfl
      rw [e1, hc0]
      field_simp
    have e1 : g x - ∑ l ∈ range (L0 + 1), ∑ n ∈ T l, rg l n x
        = (g x - interp k ((1 / 2) ^ L0) g x)
          + (interp k ((1 / 2) ^ L0) g x - ∑ l ∈ range (L0 + 1), ∑ n ∈ T l, rg l n x) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    linarith

end ErdosReddyRational
