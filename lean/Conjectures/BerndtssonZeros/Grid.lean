import Conjectures.BerndtssonZeros.Zeros
import Conjectures.BerndtssonZeros.Lelong

/-!
# The choice of the constants, and a grid of zeros
-/

open MeasureTheory Set Filter Topology

namespace BerndtssonZeros

/-- **The constants exist.** -/
theorem exists_par {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 4) {κ : ℕ → ℝ} (hκ : ∀ j, 0 < κ j)
    (hκη : ∀ j, κ j ≤ η) (hs : Summable fun j => κ j ^ 2) (C : ℕ) (B : ℕ → ℝ) :
    ∃ q : Par, q.η = η ∧ q.κ = κ ∧ (∀ j, B j ≤ q.R j) ∧ ∀ j, C * q.R j ≤ q.R (j + 1) := by
  set d : ℕ → ℝ := fun j => ∑' i, κ (i + (j + 1)) ^ 2 with hd
  have sd : ∀ j, Summable fun i => κ (i + j) ^ 2 := fun j => (summable_nat_add_iff j).2 hs
  have hd0 : ∀ j, 0 ≤ d j := fun j => tsum_nonneg fun _ => sq_nonneg _
  have hd1 : ∀ j, d j = κ (j + 1) ^ 2 + d (j + 1) := fun j => by
    change ∑' i, κ (i + (j + 1)) ^ 2 = _
    rw [(sd (j + 1)).tsum_eq_zero_add, zero_add]
    congr 1
    refine tsum_congr fun i => ?_
    congr 2; ring
  have hanti : Antitone d := antitone_nat_of_succ_le fun j => by
    rw [hd1 j]; linarith [sq_nonneg (κ (j + 1))]
  set r : ℕ → ℝ → ℝ := fun j N => |B j| + 4 / 3 * ((N + j + 7) / κ j ^ 2) + 8 * Real.pi / η / κ j with hr
  let st : ℕ → ℝ → ℕ → ℕ := fun j N p => ⌈r j N⌉₊ + C * p
  let p : ℕ → ℝ × ℕ := fun j => Nat.rec (0, 0) (fun j x =>
    (x.1 + κ j ^ 2 * (st j x.1 x.2 : ℝ) + 2 * d j * (st j x.1 x.2 : ℝ) + (j + 1) + 7,
      st j x.1 x.2)) j
  set N : ℕ → ℝ := fun j => (p j).1 with hN
  set R : ℕ → ℕ := fun j => (p (j + 1)).2 with hR
  have hR' : ∀ j, R j = ⌈r j (N j)⌉₊ + C * (p j).2 := fun j => rfl
  have hRs : ∀ j, C * R j ≤ R (j + 1) := fun j => by rw [hR' (j + 1)]; exact Nat.le_add_left _ _
  have hNs : ∀ j, N (j + 1) = N j + κ j ^ 2 * R j + 2 * d j * R j + (j + 1) + 7 := fun j => rfl
  have pos1 : ∀ j, 0 ≤ κ j ^ 2 * R j + 2 * d j * R j := fun j => by
    have := hd0 j; positivity
  have hN0 : ∀ j, 0 ≤ N j := fun j => by
    induction j with
    | zero => exact le_rfl
    | succ j ih => rw [hNs]; have := pos1 j; positivity
  have hrR : ∀ j, r j (N j) ≤ R j := fun j => by
    rw [hR', Nat.cast_add]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hpi := Real.pi_pos
  have hmono : Monotone N := monotone_nat_of_le_succ fun j => by
    rw [hNs]; have := pos1 j; have : (0:ℝ) ≤ j := Nat.cast_nonneg j; linarith
  refine ⟨⟨η, κ, d, R, N, hη, hη1, hκ, hκη, hd0, hN0, ?_, ?_, ?_, ?_⟩,
    rfl, rfl, fun j => ?_, fun j => by exact_mod_cast hRs j⟩
  · intro i j hij
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have := hanti (by omega : i ≤ k)
    rw [hd1 k] at this; linarith
  · intro j
    have h1 : 4 / 3 * ((N j + j + 7) / κ j ^ 2) ≤ R j := by
      refine le_trans ?_ (hrR j)
      have : 0 ≤ 8 * Real.pi / η / κ j := by have := hκ j; positivity
      have := abs_nonneg (B j); simp only [hr]; linarith
    have hk := pow_pos (hκ j) 2
    have h2 := mul_le_mul_of_nonneg_left h1 hk.le
    have e : κ j ^ 2 * (4 / 3 * ((N j + j + 7) / κ j ^ 2)) = 4 / 3 * (N j + j + 7) := by
      have := hk.ne'
      rw [mul_left_comm, mul_div_cancel₀ _ this]
    linarith
  · intro i j hij
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have h1 : N j + κ j ^ 2 * R j + 2 * d j * R j ≤ N k + κ k ^ 2 * R k + 2 * d k * R k := by
      rcases (by omega : j ≤ k).eq_or_lt with h | h
      · rw [h]
      · have a1 := hmono (by omega : j + 1 ≤ k)
        rw [hNs] at a1
        have := pos1 k; have : (0:ℝ) ≤ j := Nat.cast_nonneg j; linarith
    rw [hNs]; push_cast; linarith
  · intro j
    have h1 : 8 * Real.pi / η / κ j ≤ R j := by
      refine le_trans ?_ (hrR j)
      have : 0 ≤ 4 / 3 * ((N j + j + 7) / κ j ^ 2) := by have := hN0 j; positivity
      have := abs_nonneg (B j); simp only [hr]; linarith
    rw [div_le_iff₀ (hκ j)] at h1; linarith
  · refine le_trans ?_ (hrR j)
    have : 0 ≤ 4 / 3 * ((N j + j + 7) / κ j ^ 2) := by have := hN0 j; positivity
    have : 0 ≤ 8 * Real.pi / η / κ j := by have := hκ j; positivity
    have := le_abs_self (B j); simp only [hr]; linarith

/-- The zeros of the cosine near `1`. -/
noncomputable def v0 (q : Par) (j m : ℕ) : ℝ :=
  (⌈(1 - q.η / 2) * q.ξ j / Real.pi⌉ + m + 1 / 2) * (Real.pi / q.ξ j)

lemma v0_props (q : Par) (j : ℕ) {m M : ℕ} (hm : m < M)
    (hM : (M + 1 / 2) * Real.pi ≤ q.η * q.ξ j) :
    |v0 q j m - 1| ≤ q.η / 2 ∧ Real.cos (q.ξ j * v0 q j m) = 0 := by
  have hx : 0 < q.ξ j := by have := q.ξ_ge j; linarith
  have hpi := Real.pi_pos
  set a := (1 - q.η / 2) * q.ξ j / Real.pi with ha
  have hp : 0 < Real.pi / q.ξ j := by positivity
  have e1 : a * (Real.pi / q.ξ j) = 1 - q.η / 2 := by rw [ha]; field_simp
  have hm' : (m : ℝ) + 1 ≤ M := by exact_mod_cast hm
  have e2 : (M + 1 / 2) * (Real.pi / q.ξ j) ≤ q.η := by
    rw [mul_div_assoc', div_le_iff₀ hx]; exact hM
  have c1 := Int.le_ceil a; have c2 := Int.ceil_lt_add_one a
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have l1 : 1 - q.η / 2 ≤ v0 q j m := by
    rw [← e1, v0]; refine mul_le_mul_of_nonneg_right ?_ hp.le; linarith
  have l2 : v0 q j m ≤ 1 + q.η / 2 := by
    have : v0 q j m ≤ (a + (M + 1 / 2)) * (Real.pi / q.ξ j) := by
      rw [v0]; refine mul_le_mul_of_nonneg_right ?_ hp.le; linarith
    rw [add_mul, e1] at this; linarith
  refine ⟨by rw [abs_le]; constructor <;> linarith, ?_⟩
  rw [Real.cos_eq_zero_iff]
  refine ⟨⌈a⌉ + m, ?_⟩
  rw [v0, ← ha]; push_cast
  generalize (⌈a⌉ : ℝ) = b
  field_simp

lemma v0_sep (q : Par) (j : ℕ) {m m' : ℕ} (h : m ≠ m') :
    Real.pi / q.ξ j ≤ |v0 q j m - v0 q j m'| := by
  have hx : 0 < q.ξ j := by have := q.ξ_ge j; linarith
  have hp : 0 < Real.pi / q.ξ j := div_pos Real.pi_pos hx
  have e : v0 q j m - v0 q j m' = ((m : ℝ) - m') * (Real.pi / q.ξ j) := by rw [v0, v0]; ring
  rw [e, abs_mul, abs_of_pos hp]
  refine le_mul_of_one_le_left hp.le ?_
  have : (1 : ℤ) ≤ |(m : ℤ) - m'| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast h))
  exact_mod_cast this

/-- The index set of the grid. -/
def idx {n : ℕ} (i₁ : Fin n) (P Q M : ℕ) : Finset (Fin n → ℕ × ℕ) :=
  Fintype.piFinset fun i => if i = i₁ then Finset.range M ×ˢ {0} else Finset.range P ×ˢ Finset.range Q

lemma card_idx {n : ℕ} (i₁ : Fin n) (P Q M : ℕ) : (idx i₁ P Q M).card = M * (P * Q) ^ (n - 1) := by
  rw [idx, Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₁),
    ite_eq_left rfl, Finset.prod_congr rfl (g := fun _ => P * Q) fun i hi => by
      rw [ite_eq_right (Finset.ne_of_mem_erase hi)]; simp]
  simp

/-- The properties of a grid point `w` in block `j`. -/
structure GridPt (q : Par) (j : ℕ) {n : ℕ} (i₀ i₁ : Fin n) (g e : ℝ) (Q : ℕ) (w : Fin n → ℂ) :
    Prop where
  zero : q.G (w i₀) (w i₁) = 0
  re : ∀ i, |(w i).re - q.R j| ≤ 3 * q.η * q.R j
  re₀ : q.R j ≤ (w i₀).re ∧ (w i₀).re ≤ (1 + q.η) * q.R j
  im : ∀ i, |(w i).im| ≤ 3 * e
  real : Q = 1 → ∀ i, (w i).im = 0
  int : ∀ i, i ≠ i₁ → ∃ a : ℕ, (w i).re = q.R j + g * a

/-- **The grid of zeros.** -/
theorem grid (q : Par) (j : ℕ) {n : ℕ} {i₀ i₁ : Fin n} (h01 : i₀ ≠ i₁) {g e : ℝ} {P Q M : ℕ}
    (hg : 0 < g) (hgκ : g ≤ 1 / q.κ j) (he0 : 0 ≤ e) (he : e ≤ q.R j)
    (hP : ∀ p < P, g * p ≤ q.η * q.R j) (hQ : ∀ p < Q, g * p ≤ e)
    (hQ1 : Q = 1 ∨ 1 / q.κ j ≤ e) (hM : (M + 1 / 2) * Real.pi ≤ q.η * q.ξ j) :
    ∃ W : (Fin n → ℕ × ℕ) → Fin n → ℂ, (∀ t ∈ idx i₁ P Q M, GridPt q j i₀ i₁ g e Q (W t)) ∧
      ∀ t ∈ idx i₁ P Q M, ∀ t' ∈ idx i₁ P Q M, t ≠ t' → g ^ 2 ≤ sq (W t - W t') := by
  have hκ := q.κ_pos j; have hR := q.R_pos j; have hη := q.η_pos; have hη1 := q.η_le
  have hx := q.ξ_ge j
  have hx0 : 0 < q.ξ j := by linarith
  have ex : ∀ (z : ℂ) (m : ℕ), q.PosZ j z → m < M → ∃ v : ℂ, ‖v - v0 q j m‖ ≤ q.dl j ∧
      (z.im = 0 → v.im = 0) ∧ q.G z (z * v) = 0 := by
    intro z m hz hm
    obtain ⟨h1, h2⟩ := v0_props q j hm hM
    by_cases hi : z.im = 0
    · have e1 : z = (z.re : ℂ) := Complex.ext rfl (by simp [hi])
      rw [e1] at hz
      obtain ⟨v, a1, a2⟩ := Par.exists_real_zero hz h1 h2
      refine ⟨v, by rwa [← Complex.ofReal_sub, Complex.norm_real], fun _ => by simp, ?_⟩
      rwa [e1]
    · obtain ⟨v, a1, a2⟩ := Par.exists_zero hz h1 h2
      exact ⟨v, a1, fun h => absurd h hi, a2⟩
  choose! vv hv using ex
  let Z : ℕ × ℕ → ℂ := fun p => ⟨q.R j + g * p.1, g * p.2⟩
  let W : (Fin n → ℕ × ℕ) → Fin n → ℂ := fun t i =>
    if i = i₁ then Z (t i₀) * vv (Z (t i₀)) (t i₁).1 else Z (t i)
  have mem : ∀ t ∈ idx i₁ P Q M, (t i₁).1 < M ∧ (t i₁).2 = 0 ∧
      ∀ i, i ≠ i₁ → (t i).1 < P ∧ (t i).2 < Q := fun t ht => by
    rw [idx, Fintype.mem_piFinset] at ht
    have h1 := ht i₁
    rw [ite_eq_left rfl] at h1
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_singleton] at h1
    refine ⟨h1.1, h1.2, fun i hi => ?_⟩
    have h2 := ht i
    rw [ite_eq_right hi] at h2
    simpa using h2
  have pz : ∀ t ∈ idx i₁ P Q M, q.PosZ j (Z (t i₀)) := fun t ht => by
    obtain ⟨b1, b2⟩ := (mem t ht).2.2 i₀ h01
    have c1 := hP _ b1; have c2 := hQ _ b2
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Z]
    · have : 0 ≤ g * ((t i₀).1 : ℝ) := by positivity
      linarith
    · nlinarith
    · rw [abs_of_nonneg (by positivity)]; linarith
  refine ⟨W, fun t ht => ?_, fun t ht t' ht' hne => ?_⟩
  · obtain ⟨m1, m2, m3⟩ := mem t ht
    obtain ⟨b1, b2⟩ := m3 i₀ h01
    obtain ⟨v1, v2, v3⟩ := hv _ _ (pz t ht) m1
    have hp := (pz t ht).pos (v0_props q j m1 hM).1 v1
    set v := vv (Z (t i₀)) (t i₁).1 with hvdef
    have w0 : W t i₀ = Z (t i₀) := ite_eq_right h01
    have w1 : W t i₁ = Z (t i₀) * v := ite_eq_left rfl
    have wi : ∀ i, i ≠ i₁ → W t i = Z (t i) := fun i hi => ite_eq_right hi
    have c1 := hP _ b1; have c2 := hQ _ b2
    have c3 : 0 ≤ g * ((t i₀).1 : ℝ) := by positivity
    have c4 : 0 ≤ g * ((t i₀).2 : ℝ) := by positivity
    have d1 := Par.dl_le (q := q) j
    have vi : |v.im| ≤ q.dl j := hp.v_im
    have vr := abs_le.1 hp.v_re
    refine ⟨by rw [w0, w1]; exact v3, fun i => ?_, ?_, fun i => ?_, fun h1 i => ?_, fun i hi => ?_⟩
    · by_cases hi : i = i₁
      · rw [hi, w1, Complex.mul_re]
        simp only [Z]
        have f1 : |g * ((t i₀).2 : ℝ) * v.im| ≤ q.R j * (q.η / 2) := by
          rw [abs_mul, abs_of_nonneg c4]
          exact mul_le_mul (c2.trans he) (vi.trans d1) (abs_nonneg _) hR.le
        have f2 := abs_le.1 f1
        have f3 : (q.R j + g * ((t i₀).1 : ℝ)) * v.re ≤ ((1 + q.η) * q.R j) * (1 + q.η) := by
          refine mul_le_mul (by linarith) (by linarith [vr.2]) (by linarith [vr.1]) (by positivity)
        have f4 : q.R j * (1 - q.η) ≤ (q.R j + g * ((t i₀).1 : ℝ)) * v.re :=
          mul_le_mul (by linarith) (by linarith [vr.1]) (by linarith) (by positivity)
        have f5 : q.η ^ 2 * q.R j ≤ 1 / 4 * q.η * q.R j := by rw [pow_two]; gcongr
        have f6 : 0 < q.η * q.R j := by positivity
        rw [abs_le]; constructor <;> nlinarith [f2.1, f2.2]
      · rw [wi i hi]
        have a1 := hP _ (m3 i hi).1
        have a2 : 0 ≤ g * ((t i).1 : ℝ) := by positivity
        simp only [Z]
        have f6 : 0 < q.η * q.R j := by positivity
        rw [add_sub_cancel_left, abs_of_nonneg a2]; linarith
    · rw [w0]; simp only [Z]; constructor <;> linarith
    · by_cases hi : i = i₁
      · rw [hi, w1, Complex.mul_im]
        simp only [Z]
        by_cases h0 : (t i₀).2 = 0
        · have : v.im = 0 := v2 (by simp [Z, h0])
          rw [this, h0]; simp; exact he0
        · have hκe : 1 / q.κ j ≤ e := hQ1.resolve_left fun h => by omega
          have f1 : |(q.R j + g * ((t i₀).1 : ℝ)) * v.im| ≤ 1 / q.κ j := by
            rw [abs_mul, abs_of_nonneg (by positivity)]
            calc _ ≤ (2 * q.R j) * q.dl j := by gcongr; nlinarith
              _ = _ := by rw [Par.dl, Par.ξ]; field_simp
          have f2 : |g * ((t i₀).2 : ℝ) * v.re| ≤ e * 2 := by
            rw [abs_mul, abs_of_nonneg c4]
            gcongr
            rw [abs_le]; constructor <;> linarith [vr.1, vr.2]
          exact (abs_add_le _ _).trans (by linarith)
      · rw [wi i hi]
        have a1 := hQ _ (m3 i hi).2
        have a2 : 0 ≤ g * ((t i).2 : ℝ) := by positivity
        simp only [Z]
        rw [abs_of_nonneg a2]; linarith
    · by_cases hi : i = i₁
      · have h0 : (t i₀).2 = 0 := by omega
        have : v.im = 0 := v2 (by simp [Z, h0])
        rw [hi, w1, Complex.mul_im, this]; simp [Z, h0]
      · have h0 : (t i).2 = 0 := by have := (m3 i hi).2; omega
        rw [wi i hi]; simp [Z, h0]
    · exact ⟨(t i).1, by rw [wi i hi]⟩
  · have single : ∀ i, g ≤ ‖W t i - W t' i‖ → g ^ 2 ≤ sq (W t - W t') := fun i h => by
      refine (pow_le_pow_left₀ hg.le h 2).trans ?_
      exact Finset.single_le_sum (f := fun i => ‖(W t - W t') i‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
    obtain ⟨m1, m2, m3⟩ := mem t ht
    obtain ⟨m1', m2', m3'⟩ := mem t' ht'
    by_cases hex : ∃ i, i ≠ i₁ ∧ t i ≠ t' i
    · obtain ⟨i, hi, hti⟩ := hex
      refine single i ?_
      have e1 : W t i = Z (t i) := ite_eq_right hi
      have e2 : W t' i = Z (t' i) := ite_eq_right hi
      rw [e1, e2]
      have nat : ∀ a b : ℕ, a ≠ b → g ≤ |g * (a:ℝ) - g * b| := fun a b h => by
        rw [← mul_sub, abs_mul, abs_of_pos hg]
        refine le_mul_of_one_le_right hg.le ?_
        have : (1 : ℤ) ≤ |(a : ℤ) - b| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast h))
        exact_mod_cast this
      by_cases h1 : (t i).1 = (t' i).1
      · have h2 : (t i).2 ≠ (t' i).2 := fun h2 => hti (Prod.ext h1 h2)
        exact (nat _ _ h2).trans (Complex.abs_im_le_norm (Z (t i) - Z (t' i)))
      · refine (nat _ _ h1).trans (le_trans (le_of_eq ?_)
          (Complex.abs_re_le_norm (Z (t i) - Z (t' i))))
        simp [Z]
    · push Not at hex
      have h1 : (t i₁).1 ≠ (t' i₁).1 := fun h => hne (funext fun i => by
        by_cases hi : i = i₁
        · rw [hi]; exact Prod.ext h (m2.trans m2'.symm)
        · exact hex i hi)
      refine single i₁ ?_
      have h0 := hex i₀ h01
      obtain ⟨v1, -, -⟩ := hv _ _ (pz t ht) m1
      obtain ⟨v1', -, -⟩ := hv _ _ (pz t' ht') m1'
      have e1 : W t i₁ = Z (t i₀) * vv (Z (t i₀)) (t i₁).1 := ite_eq_left rfl
      have e2 : W t' i₁ = Z (t' i₀) * vv (Z (t' i₀)) (t' i₁).1 := ite_eq_left rfl
      rw [e1, e2, ← h0]; rw [← h0] at v1'
      set v := vv (Z (t i₀)) (t i₁).1
      set v' := vv (Z (t i₀)) (t' i₁).1
      have s1 := v0_sep q j h1
      have s2 : |v0 q j (t i₁).1 - v0 q j (t' i₁).1| ≤ ‖v - v'‖ + 2 * q.dl j := by
        rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]
        have : (v0 q j (t i₁).1 : ℂ) - v0 q j (t' i₁).1 =
            (v - v') - (v - v0 q j (t i₁).1) + (v' - v0 q j (t' i₁).1) := by ring
        rw [this]
        refine (norm_add_le _ _).trans ?_
        have := norm_sub_le (v - v') (v - v0 q j (t i₁).1)
        linarith
      have s3 : 1 / q.ξ j ≤ ‖v - v'‖ := by
        have a1 : 2 * q.dl j = 1 / q.ξ j := by rw [Par.dl]; field_simp
        have a2 : 3 / q.ξ j ≤ Real.pi / q.ξ j := by gcongr; exact Real.pi_gt_three.le
        have a3 : 3 / q.ξ j = 3 * (1 / q.ξ j) := by ring
        have : 0 < 1 / q.ξ j := by positivity
        linarith
      have s4 : (q.R j : ℝ) ≤ ‖Z (t i₀)‖ :=
        (pz t ht).re_ge.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      rw [← mul_sub, norm_mul]
      calc g ≤ 1 / q.κ j := hgκ
        _ = q.R j * (1 / q.ξ j) := by rw [Par.ξ]; field_simp
        _ ≤ _ := by gcongr

end BerndtssonZeros
