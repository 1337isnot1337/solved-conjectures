import Conjectures.PartialCubeProfiles.Dil
import Conjectures.PartialCubeProfiles.Thm
import Mathlib.Data.Pi.Interval
import Mathlib.Order.Interval.Finset.Nat

/-! # Cubes covered to a fraction `p` -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ}

/-- The lattice points `x` with `|x_k - z_k| ≤ l` for all `k`. -/
noncomputable def cube (z : Site d) (l : ℕ) : Finset (Site d) := Finset.Icc (fun k => z k - l) fun k => z k + l

lemma mem_cube {z x : Site d} {l : ℕ} : x ∈ cube z l ↔ ∀ k, |x k - z k| ≤ l := by
  simp only [cube, Finset.mem_Icc, Pi.le_def, ← forall_and, abs_le]
  exact forall_congr' fun k => by constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma cube_card (z : Site d) (l : ℕ) : (cube z l).card = (2 * l + 1) ^ d := by
  rw [cube, Pi.card_Icc]
  have : ∀ k : Fin d, (Finset.Icc (z k - l) (z k + l)).card = 2 * l + 1 := fun k => by rw [Int.card_Icc]; omega
  simp [this]

/-- The sites visited at the times `i, …, j`. -/
noncomputable def sites (ω : Steps d) (i j : ℕ) : Finset (Site d) := by classical exact (Finset.Icc i j).image (pos ω)

/-- **Witnesses.** At least the fraction `p` of the cube of centre `z` and radius `l` is visited at the times `i, …, j`. These times lie in
`{1, …, n}` and their number is at most `b R_n^d`, where `R_n = (log n)^(1/(d-2))`. -/
structure Qual (ω : Steps d) (p : ℝ) (b : ℝ≥0∞) (n l : ℕ) (z : Site d) (i j : ℕ) : Prop where
  one_le : 1 ≤ i
  le : i ≤ j
  le_n : j ≤ n
  len : ((j + 1 - i : ℕ) : ℝ≥0∞) ≤ b * ENNReal.ofReal (rad d n ^ d)
  cov : p * (cube z l).card ≤ ((cube z l ∩ sites ω i j).card : ℝ)

/-- **The largest radius `D_n(p,b)`** of a cube with a witness. It is `0` if there are no witnesses. -/
noncomputable def Dn (ω : Steps d) (p : ℝ) (b : ℝ≥0∞) (n : ℕ) : ℕ := sSup {l | ∃ z i j, Qual ω p b n l z i j}

lemma Qual.le_time {ω : Steps d} {p : ℝ} {b : ℝ≥0∞} {n l : ℕ} {z : Site d} {i j : ℕ} (h : Qual ω p b n l z i j) : p * (2 * l + 1) ^ d ≤ n := by
  have h1 := h.cov
  rw [cube_card] at h1; push_cast at h1
  refine h1.trans ?_
  have : (cube z l ∩ sites ω i j).card ≤ n := by
    refine (Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_image_le.trans ?_)
    rw [Nat.card_Icc]; have := h.one_le; have := h.le_n; omega
  exact_mod_cast this

lemma Dn_bdd (hd : 1 ≤ d) (ω : Steps d) {p : ℝ} (hp : 0 < p) (b : ℝ≥0∞) (n : ℕ) : BddAbove {l | ∃ z i j, Qual ω p b n l z i j} := by
  refine ⟨⌈n / p⌉₊, ?_⟩
  rintro l ⟨z, i, j, h⟩
  have h1 := h.le_time
  have h2 : (2 * (l : ℝ) + 1) ^ 1 ≤ (2 * (l : ℝ) + 1) ^ d := pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]) hd
  have h3 := mul_le_mul_of_nonneg_left h2 hp.le
  have h4 : (l : ℝ) ≤ n / p := by rw [le_div_iff₀ hp]; nlinarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  exact_mod_cast h4.trans (Nat.le_ceil _)

lemma Qual.le_Dn (hd : 1 ≤ d) {ω : Steps d} {p : ℝ} (hp : 0 < p) {b : ℝ≥0∞} {n l : ℕ} {z : Site d} {i j : ℕ} (h : Qual ω p b n l z i j) : l ≤ Dn ω p b n :=
  le_csSup (Dn_bdd hd ω hp b n) ⟨z, i, j, h⟩

/-- The maximum is attained once there is a witness. -/
lemma Dn_mem (hd : 1 ≤ d) {ω : Steps d} {p : ℝ} (hp : 0 < p) {b : ℝ≥0∞} {n : ℕ} (h : ∃ l z i j, Qual ω p b n l z i j) : ∃ z i j, Qual ω p b n (Dn ω p b n) z i j :=
  Nat.sSup_mem h (Dn_bdd hd ω hp b n)

lemma Ioc_Icc {i N : ℕ} (hi : 1 ≤ i) : Finset.Ioc (i - 1) (i - 1 + N) = Finset.Icc i (i - 1 + N) := by ext; simp; omega

/-- The statistics of the singleton pattern count the distinct sites. -/
lemma gam_star (r : ℝ) (z : Site d) (ω : Steps d) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j + 1) (φ : Tst d) :
    gam r z ω (i - 1) (j + 1 - i) (some (star d), φ) = (∑ x ∈ sites ω i j, φ.1 (r⁻¹ • emb (x - z))) / r ^ d := by
  classical
  have e : gam r z ω (i - 1) (j + 1 - i) (some (star d), φ) = (∑' y : Site d, φ.1 (r⁻¹ • emb y) *
    (1 - ∏ k ∈ Finset.Ioc (i - 1) (i - 1 + (j + 1 - i)), wt (star d) (pos ω k - z - y))) / r ^ d := rfl
  rw [e, Ioc_Icc hi, show i - 1 + (j + 1 - i) = j by omega]
  congr 1
  have e1 : ∀ y, (1 - ∏ k ∈ Finset.Icc i j, wt (star d) (pos ω k - z - y)) = if y ∈ (sites ω i j).image (fun x => x - z) then 1 else 0 := fun y => by
    have e2 : ∀ k, wt (star d) (pos ω k - z - y) = if pos ω k - z = y then 0 else 1 := fun k => by
      rw [wt, star, Finsupp.single_apply]
      by_cases h : pos ω k - z = y
      · rw [ite_eq_left h, h, sub_self, ite_eq_left rfl]; rfl
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (sub_eq_zero.1 h'.symm))]; exact ex_zero
    simp only [e2]
    split_ifs with h
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
      simp only [sites, Finset.mem_image] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      have e3 : ∏ k' ∈ Finset.Icc i j, (if pos ω k' - z = pos ω k - z then (0 : ℝ) else 1) = 0 := Finset.prod_eq_zero hk (ite_eq_left rfl)
      rw [e3, sub_zero]
    · rw [Finset.prod_eq_one fun k hk => ite_eq_right fun h' => h ?_, sub_self]
      refine Finset.mem_image.2 ⟨pos ω k, ?_, h'⟩
      simp only [sites, Finset.mem_image]; exact ⟨k, hk, rfl⟩
  simp only [e1]
  rw [tsum_eq_sum (s := (sites ω i j).image fun x => x - z) fun y hy => by rw [ite_eq_right hy, mul_zero],
    Finset.sum_congr rfl fun y hy => by rw [ite_eq_left hy, mul_one], Finset.sum_image fun x _ y _ h => sub_left_injective h]

/-- Counting the visited sites of a cube by a cutoff from above. -/
lemma count_le {r a : ℝ} (hr : 0 < r) {z : Site d} {ω : Steps d} {i j l : ℕ} (hi : 1 ≤ i) (hij : i ≤ j + 1) {φ : Tst d}
    (h1 : ∀ x, 0 ≤ φ.1 x ∧ φ.1 x ≤ 1) (h2 : ∀ x ∈ Qb d a, φ.1 x = 1) (hl : l / r ≤ a) :
    ((cube z l ∩ sites ω i j).card : ℝ) / r ^ d ≤ gam r z ω (i - 1) (j + 1 - i) (some (star d), φ) := by
  rw [gam_star r z ω hi hij]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc ((cube z l ∩ sites ω i j).card : ℝ) = ∑ x ∈ cube z l ∩ sites ω i j, (1 : ℝ) := by simp
    _ = ∑ x ∈ cube z l ∩ sites ω i j, φ.1 (r⁻¹ • emb (x - z)) := by
        refine Finset.sum_congr rfl fun x hx => (h2 _ fun k => ?_).symm
        have h3 := mem_cube.1 (Finset.mem_inter.1 hx).1 k
        have h4 : |((x k - z k : ℤ) : ℝ)| ≤ l := by exact_mod_cast h3
        have h5 : (r⁻¹ • emb (x - z)) k = r⁻¹ * ((x k - z k : ℤ) : ℝ) := by simp [emb]
        rw [h5, abs_mul, abs_of_pos (inv_pos.2 hr)]
        refine le_trans ?_ hl
        rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left h4 (by positivity)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun x _ _ => (h1 _).1

/-- Counting the visited sites of a cube by a cutoff from below. -/
lemma le_count {r a : ℝ} (hr : 0 < r) {z : Site d} {ω : Steps d} {i j l : ℕ} (hi : 1 ≤ i) (hij : i ≤ j + 1) {φ : Tst d}
    (h1 : ∀ x, 0 ≤ φ.1 x ∧ φ.1 x ≤ 1) (h2 : ∀ x ∉ Qb d a, φ.1 x = 0) (hl : r * a < l + 1) :
    gam r z ω (i - 1) (j + 1 - i) (some (star d), φ) ≤ ((cube z l ∩ sites ω i j).card : ℝ) / r ^ d := by
  rw [gam_star r z ω hi hij]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc ∑ x ∈ sites ω i j, φ.1 (r⁻¹ • emb (x - z)) = ∑ x ∈ cube z l ∩ sites ω i j, φ.1 (r⁻¹ • emb (x - z)) := by
        refine (Finset.sum_subset Finset.inter_subset_right fun x hx hx' => h2 _ fun hQ => hx' (Finset.mem_inter.2 ⟨mem_cube.2 fun k => ?_, hx⟩)).symm
        have h3 := hQ k
        have h5 : (r⁻¹ • emb (x - z)) k = r⁻¹ * ((x k - z k : ℤ) : ℝ) := by simp [emb]
        rw [h5, abs_mul, abs_of_pos (inv_pos.2 hr), inv_mul_le_iff₀ hr] at h3
        have h4 : ((|x k - z k| : ℤ) : ℝ) < ((l : ℤ) + 1 : ℤ) := by push_cast; push_cast at h3; linarith
        have h6 : |x k - z k| < (l : ℤ) + 1 := by exact_mod_cast h4
        omega
    _ ≤ ∑ x ∈ cube z l ∩ sites ω i j, (1 : ℝ) := Finset.sum_le_sum fun x _ => (h1 _).2
    _ = _ := by simp

/-- A cube covered to a fraction `p` contains a part of a smaller cube covered to the fraction `p / 4^d`. -/
lemma sub_cube {ω : Steps d} {p : ℝ} {l m : ℕ} {z : Site d} {i j : ℕ} (h : p * (cube z l).card ≤ ((cube z l ∩ sites ω i j).card : ℝ)) (hp : 0 ≤ p) (hlm : 3 * (2 * m + 1) ≤ 2 * l + 1) :
    ∃ z', p / 4 ^ d * (cube z' m).card ≤ ((cube z' m ∩ sites ω i j).card : ℝ) := by
  classical
  set U := l / (2 * m + 1) + 1 with hU
  have hM : (0 : ℤ) < 2 * m + 1 := by positivity
  let f : Site d → Site d := fun x k => (x k - z k + m) / (2 * m + 1)
  have hf : ∀ x ∈ cube z l ∩ sites ω i j, f x ∈ cube (0 : Site d) U := fun x hx => by
    refine mem_cube.2 fun k => ?_
    have h1 := abs_le.1 (mem_cube.1 (Finset.mem_inter.1 hx).1 k)
    have h2 : (l : ℤ) < (2 * m + 1) * U := by
      have := Nat.lt_mul_div_succ l (show 0 < 2 * m + 1 by omega)
      rw [hU]; exact_mod_cast this
    have h3 : (0 : ℤ) ≤ U := by positivity
    simp only [f, Pi.zero_apply, sub_zero]
    rw [abs_le]
    constructor
    · rw [Int.le_ediv_iff_mul_le hM]; nlinarith
    · refine Int.lt_add_one_iff.1 ?_
      rw [Int.ediv_lt_iff_lt_mul hM]; nlinarith
  have hU2 : (((2 * U + 1) ^ d : ℕ) : ℝ) * (2 * m + 1) ^ d ≤ 4 ^ d * (2 * l + 1) ^ d := by
    push_cast
    rw [← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    have h4 : U * (2 * m + 1) ≤ l + (2 * m + 1) := by rw [hU, add_mul, one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    have h5 : (U : ℝ) * (2 * m + 1) ≤ l + (2 * m + 1) := by exact_mod_cast h4
    have h6 : 3 * (2 * (m : ℝ) + 1) ≤ 2 * l + 1 := by exact_mod_cast hlm
    nlinarith
  by_contra hcon
  push Not at hcon
  have h7 : ((cube z l ∩ sites ω i j).card : ℝ) < ((cube (0 : Site d) U).card : ℝ) * (p / 4 ^ d * (2 * m + 1) ^ d) := by
    rw [Finset.card_eq_sum_card_fiberwise hf]
    push_cast
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_lt_sum_of_nonempty ⟨0, mem_cube.2 fun k => by simp⟩ fun u _ => ?_
    have h8 := hcon fun k => z k + (2 * m + 1) * u k
    rw [cube_card] at h8; push_cast at h8
    refine lt_of_le_of_lt ?_ h8
    exact_mod_cast Finset.card_le_card fun x hx => by
      obtain ⟨h9, h10⟩ := Finset.mem_filter.1 hx
      refine Finset.mem_inter.2 ⟨mem_cube.2 fun k => ?_, (Finset.mem_inter.1 h9).2⟩
      have h11 : (x k - z k + m) / (2 * m + 1) = u k := congrFun h10 k
      have h12 := Int.emod_add_mul_ediv (x k - z k + m) (2 * m + 1)
      have h13 := Int.emod_nonneg (x k - z k + m) hM.ne'
      have h14 := Int.emod_lt_of_pos (x k - z k + m) hM
      rw [h11] at h12
      push_cast
      rw [abs_le]; constructor <;> linarith
  rw [cube_card] at h h7; push_cast at h h7 hU2
  have h15 : (2 * (U : ℝ) + 1) ^ d * (p / 4 ^ d * (2 * m + 1) ^ d) ≤ p * (2 * l + 1) ^ d := by
    have := mul_le_mul_of_nonneg_left hU2 (show 0 ≤ p / 4 ^ d by positivity)
    calc _ = p / 4 ^ d * ((2 * (U : ℝ) + 1) ^ d * (2 * m + 1) ^ d) := by ring
      _ ≤ _ := this
      _ = _ := by field_simp
  linarith

end PartialCubeProfiles
