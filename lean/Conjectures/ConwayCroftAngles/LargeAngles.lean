import Conjectures.ConwayCroftAngles.Basic
import Conjectures.ConwayCroftAngles.Covering

/-!
# Angles close to a straight angle

Direction sectors, the binary labelling which bounds sets without large angles,
and the construction by repeated translation.
-/

open Filter Finset
open scoped Classical Topology Real

namespace ConwayCroftAngles

/-! ## Direction sectors -/

/-- The argument of `z`, measured from `θ₀`, in `[0, 2π)`. -/
noncomputable def dir (θ₀ : ℝ) (z : ℂ) : ℝ := toIcoMod Real.two_pi_pos 0 (z.arg - θ₀)

/-- The index in `{0, …, 2k-1}` of the sector of width `π/k` containing the ray of `z`. -/
noncomputable def sec (k : ℕ) (θ₀ : ℝ) (z : ℂ) : ℕ := ⌊dir θ₀ z / (π / k)⌋₊

lemma dir_mem (θ₀ : ℝ) (z : ℂ) : 0 ≤ dir θ₀ z ∧ dir θ₀ z < 2 * π := by
  have := toIcoMod_mem_Ico Real.two_pi_pos 0 (z.arg - θ₀)
  rw [zero_add] at this
  exact this

lemma polar (θ₀ : ℝ) (z : ℂ) :
    z = (‖z‖ : ℂ) * Complex.exp (((θ₀ + dir θ₀ z : ℝ) : ℂ) * Complex.I) := by
  have h : θ₀ + dir θ₀ z =
      z.arg - (toIcoDiv Real.two_pi_pos 0 (z.arg - θ₀) : ℝ) * (2 * π) := by
    unfold dir
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
    ring
  have h2 : Complex.exp (((θ₀ + dir θ₀ z : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((z.arg : ℂ) * Complex.I) := by
    rw [h]
    have := Complex.exp_mul_I_periodic.sub_int_mul_eq (x := (z.arg : ℂ))
      (toIcoDiv Real.two_pi_pos 0 (z.arg - θ₀))
    push_cast
    exact this
  rw [h2, Complex.norm_mul_exp_arg_mul_I]

lemma angle_polar {r s x y : ℝ} (hr : 0 < r) (hs : 0 < s) (h : |x - y| < π) :
    InnerProductGeometry.angle ((r : ℂ) * Complex.exp ((x : ℂ) * Complex.I))
      ((s : ℂ) * Complex.exp ((y : ℂ) * Complex.I)) = |x - y| := by
  rw [← Complex.real_smul (x := r), ← Complex.real_smul (x := s), InnerProductGeometry.angle_smul_left_of_pos _ _ hr,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hs, Complex.angle_exp_exp]
  rw [abs_lt] at h
  rw [(toIocMod_eq_self Real.two_pi_pos).2 ⟨h.1, by linarith [h.2]⟩]

lemma sec_bounds {k : ℕ} (hk : 0 < k) (θ₀ : ℝ) (z : ℂ) :
    (sec k θ₀ z : ℝ) * (π / k) ≤ dir θ₀ z ∧ dir θ₀ z < ((sec k θ₀ z : ℝ) + 1) * (π / k) := by
  have hp : (0 : ℝ) < π / k := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  have h0 : 0 ≤ dir θ₀ z / (π / k) := div_nonneg (dir_mem _ _).1 hp.le
  constructor
  · rw [← le_div_iff₀ hp]
    exact Nat.floor_le h0
  · rw [← div_lt_iff₀ hp]
    exact Nat.lt_floor_add_one _

lemma sec_lt {k : ℕ} (hk : 0 < k) (θ₀ : ℝ) (z : ℂ) : sec k θ₀ z < 2 * k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hp : (0 : ℝ) < π / k := by positivity
  have h := (sec_bounds hk θ₀ z).1.trans_lt (dir_mem θ₀ z).2
  have e1 : 2 * π = ((2 * k : ℕ) : ℝ) * (π / k) := by
    push_cast; field_simp
  rw [e1] at h
  exact_mod_cast lt_of_mul_lt_mul_right h hp.le

/-- Two rays in the same sector form an angle below `π/k`. -/
lemma angle_lt_of_sec {k : ℕ} (hk : 0 < k) (θ₀ : ℝ) {z u : ℂ} (hz : z ≠ 0) (hu : u ≠ 0)
    (h : sec k θ₀ z = sec k θ₀ u) : InnerProductGeometry.angle z u < π / k := by
  have h1 := sec_bounds hk θ₀ z
  have h2 := sec_bounds hk θ₀ u
  rw [h] at h1
  have hd : |dir θ₀ z - dir θ₀ u| < π / k := by
    rw [abs_lt]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hk1 : π / k ≤ π := div_le_self Real.pi_pos.le (by exact_mod_cast hk)
  have hd' : |(θ₀ + dir θ₀ z) - (θ₀ + dir θ₀ u)| = |dir θ₀ z - dir θ₀ u| := by
    rw [add_sub_add_left_eq_sub]
  have key := angle_polar (norm_pos_iff.2 hz) (norm_pos_iff.2 hu)
    (x := θ₀ + dir θ₀ z) (y := θ₀ + dir θ₀ u) (by rw [hd']; linarith)
  rw [← polar, ← polar, hd'] at key
  rw [key]
  exact hd

/-- Reversing a segment moves its sector by `k`, modulo `2k`. -/
lemma sec_neg {k : ℕ} (hk : 0 < k) (θ₀ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    (sec k θ₀ (-z) : ZMod (2 * k)) = (sec k θ₀ z : ZMod (2 * k)) + k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hp : (0 : ℝ) < π / k := by positivity
  have hkp : (k : ℝ) * (π / k) = π := by field_simp
  have hmod : ∃ m : ℤ, dir θ₀ (-z) = dir θ₀ z + π + m * (2 * π) := by
    have h1 := Complex.arg_neg_coe_angle hz
    rw [← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h1
    obtain ⟨n, hn⟩ := h1
    refine ⟨n + toIcoDiv Real.two_pi_pos 0 (z.arg - θ₀)
      - toIcoDiv Real.two_pi_pos 0 ((-z).arg - θ₀), ?_⟩
    have e1 : ∀ x : ℂ, dir θ₀ x =
        x.arg - θ₀ - (toIcoDiv Real.two_pi_pos 0 (x.arg - θ₀) : ℝ) * (2 * π) := by
      intro x
      unfold dir
      rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
    rw [e1 z, e1 (-z)]
    push_cast
    linarith
  obtain ⟨m, hm⟩ := hmod
  have hfl : (⌊dir θ₀ (-z) / (π / k)⌋ : ℤ) = ⌊dir θ₀ z / (π / k)⌋ + (k + m * (2 * k) : ℤ) := by
    have : dir θ₀ (-z) / (π / k) = dir θ₀ z / (π / k) + ((k + m * (2 * k) : ℤ) : ℝ) := by
      rw [hm]
      push_cast
      field_simp
      ring
    rw [this, Int.floor_add_intCast]
  have hn : ∀ x : ℂ, (sec k θ₀ x : ℤ) = ⌊dir θ₀ x / (π / k)⌋ := fun x =>
    Int.natCast_floor_eq_floor (div_nonneg (dir_mem _ _).1 hp.le)
  rw [← hn, ← hn] at hfl
  have := congrArg (fun t : ℤ => (t : ZMod (2 * k))) hfl
  push_cast at this
  rw [this]
  have h0 : (2 : ZMod (2 * k)) * (k : ZMod (2 * k)) = 0 := by
    exact_mod_cast ZMod.natCast_self (2 * k)
  rw [h0, mul_zero, add_zero]

lemma zmod_k_ne_zero {k : ℕ} (hk : 0 < k) : (k : ZMod (2 * k)) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd hk h
  omega

/-! ### Good sets have at most `2^k` points -/

/-- If no triple of `S` has an angle above `π - ε` then `|S| ≤ 2^k`, for `π/k ≤ ε`. -/
lemma card_le_two_pow {k : ℕ} (hk : 0 < k) {ε : ℝ} (hkε : π / k ≤ ε) (S : Finset ℂ)
    (hS : ∀ T ⊆ S, T.card = 3 → w (fun θ => π - ε < θ) T = 0) : S.card ≤ 2 ^ k := by
  -- there is no path `x → a → b` inside one direction class
  have nopath : ∀ x ∈ S, ∀ a ∈ S, ∀ b ∈ S, x ≠ a → a ≠ b → ∀ j < k,
      sec k 0 (a - x) = j → sec k 0 (b - a) = j → False := by
    intro x hx a ha b hb hxa hab j hj h1 h2
    have hxa' : a - x ≠ 0 := sub_ne_zero.2 hxa.symm
    have hab' : b - a ≠ 0 := sub_ne_zero.2 hab.symm
    have hxb : x ≠ b := by
      rintro rfl
      have h3 := sec_neg hk 0 hxa'
      rw [neg_sub, h2, h1] at h3
      exact zmod_k_ne_zero hk (left_eq_add.1 h3)
    have hang := angle_lt_of_sec hk 0 hxa' hab' (h1.trans h2.symm)
    have hbig : π - ε < EuclideanGeometry.angle x a b := by
      rw [angle_def, show x - a = -(a - x) by ring, InnerProductGeometry.angle_neg_left]
      linarith
    have hT : ({x, a, b} : Finset ℂ) ⊆ S :=
      insert_subset hx (insert_subset ha (singleton_subset_iff.2 hb))
    have hc : ({x, a, b} : Finset ℂ).card = 3 :=
      card_eq_three.2 ⟨x, a, b, hxa, hxb, hab, rfl⟩
    have h0 := hS _ hT hc
    rw [w_triple _ hxa hxb hab, ite_eq_left hbig] at h0
    omega
  let label : ℂ → Finset ℕ := fun a =>
    (range k).filter (fun j => ∃ x ∈ S, x ≠ a ∧ sec k 0 (a - x) = j)
  have hmaps : ∀ a ∈ S, label a ∈ (range k).powerset := fun a _ =>
    mem_powerset.2 (filter_subset _ _)
  have dist : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → sec k 0 (b - a) < k → label a ≠ label b := by
    intro a ha b hb hab hlt h
    have hb' : sec k 0 (b - a) ∈ label b :=
      mem_filter.2 ⟨mem_range.2 hlt, a, ha, hab, rfl⟩
    rw [← h] at hb'
    obtain ⟨-, x, hx, hxa, hsec⟩ := mem_filter.1 hb'
    exact nopath x hx a ha b hb hxa hab _ hlt hsec rfl
  have inj : Set.InjOn label S := by
    intro a ha b hb h
    by_contra hab
    have hab' : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
    by_cases hlt : sec k 0 (b - a) < k
    · exact dist a ha b hb hab hlt h
    · have h3 := sec_neg hk 0 hab'
      rw [neg_sub] at h3
      have h4 : sec k 0 (a - b) < k := by
        have h5 := sec_lt hk 0 (b - a)
        have h6 := sec_lt hk 0 (a - b)
        have h7 : (sec k 0 (a - b) : ZMod (2 * k)) = ((sec k 0 (b - a) - k : ℕ) : ZMod (2 * k)) := by
          rw [h3, Nat.cast_sub (by omega)]
          have h0 : (k : ZMod (2 * k)) + k = 0 := by
            exact_mod_cast (show ((k + k : ℕ) : ZMod (2 * k)) = 0 by
              rw [← two_mul]; exact ZMod.natCast_self _)
          rw [sub_eq_add_neg (sec k 0 (b - a) : ZMod (2 * k)), neg_eq_of_add_eq_zero_left h0]
        rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt h6,
          Nat.mod_eq_of_lt (by omega)] at h7
        omega
      exact dist b hb a ha (Ne.symm hab) h4 h.symm
  have := card_le_card_of_injOn label hmaps inj
  simpa using this

/-! ### The lower bound -/

lemma two_le_two_pow {k : ℕ} (hk : 0 < k) : 2 ≤ 2 ^ k := by
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk

theorem F_lower {k : ℕ} (hk : 0 < k) {ε : ℝ} (hkε : π / k ≤ ε) :
    1 / (3 * ((2 ^ k).choose 2 : ℝ)) ≤ F (π - ε) := by
  set M := 2 ^ k with hM
  have hM2 : 2 ≤ M := two_le_two_pow hk
  have hC : (0 : ℝ) < (M.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hM2
  set p : ℝ → Prop := fun θ => π - ε < θ with hp
  have key : ∀ n : ℕ, M < n →
      (1 / (3 * (M.choose 2 : ℝ))) * (((n : ℝ) - M) / ((n : ℝ) - 2)) ≤ frac p n := by
    intro n hn
    obtain ⟨P, hP, -, hc⟩ := (minCount_isLeast p n).1
    set B := (P.powersetCard 3).filter (fun T => w p T ≠ 0) with hB
    have h1 := deCaen P B M hM2 (by rw [hP]; exact hn)
      (fun T hT => by
        have := mem_powersetCard.1 (mem_filter.1 hT).1
        exact ⟨this.2, this.1⟩)
      (fun S hS hg => by
        refine card_le_two_pow hk hkε S fun T hT h3 => ?_
        by_contra h
        exact hg T (mem_filter.2 ⟨mem_powersetCard.2 ⟨hT.trans hS, h3⟩, h⟩) hT)
    have h2 : B.card ≤ cnt p P := by
      rw [card_eq_sum_ones]
      refine (sum_le_sum fun T hT => ?_).trans
        (sum_le_sum_of_subset (s := B) (filter_subset _ _))
      exact Nat.one_le_iff_ne_zero.2 (mem_filter.1 hT).2
    have hn3 : (0 : ℝ) < (n.choose 3 : ℝ) := by
      exact_mod_cast Nat.choose_pos (show 3 ≤ n by
        rcases Nat.lt_or_ge M 2 with h | h
        · omega
        · omega)
    rw [hP] at h1
    have h3 : (B.card : ℝ) ≤ (minCount p n : ℝ) := by
      rw [← hc]; exact_mod_cast h2
    have h4 := h1.trans (div_le_div_of_nonneg_right h3 hn3.le)
    calc (1 / (3 * (M.choose 2 : ℝ))) * (((n : ℝ) - M) / ((n : ℝ) - 2))
        = (((n : ℝ) - M) / ((n : ℝ) - 2) / (M.choose 2 : ℝ)) / 3 := by
          field_simp
      _ ≤ ((minCount p n : ℝ) / (n.choose 3 : ℝ)) / 3 := by
          exact div_le_div_of_nonneg_right h4 (by norm_num)
      _ = frac p n := by
          unfold frac
          rw [div_div, mul_comm]
  have hlim := (tendsto_natDiv (M : ℝ) 2).const_mul (1 / (3 * (M.choose 2 : ℝ)))
  rw [mul_one] at hlim
  refine le_of_tendsto_of_tendsto hlim (tendsto_frac p) ?_
  filter_upwards [eventually_gt_atTop M] with n hn using key n hn

/-! ## The upper bound for `F`: translations -/

/-- The unit vector of the `r`-th of `s` equally spaced line directions. -/
noncomputable def uvec (s r : ℕ) : ℂ := Complex.exp (((r * π / s : ℝ) : ℂ) * Complex.I)

/-- `z` lies within `η` of the `r`-th line direction. -/
def Near (s : ℕ) (η : ℝ) (r : ℕ) (z : ℂ) : Prop :=
  ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ InnerProductGeometry.angle z (σ • uvec s r) < η

lemma uvec_ne (s r : ℕ) : uvec s r ≠ 0 := Complex.exp_ne_zero _

lemma Near.neg {s r : ℕ} {η : ℝ} {z : ℂ} (h : Near s η r z) : Near s η r (-z) := by
  obtain ⟨σ, hσ, h⟩ := h
  refine ⟨-σ, ?_, ?_⟩
  · rcases hσ with rfl | rfl <;> norm_num
  · rwa [neg_smul, InnerProductGeometry.angle_neg_neg]

lemma uvec_angle {s r r' : ℕ} (hr : r < s) (hr' : r' < s) (h : r ≠ r') :
    π / s ≤ InnerProductGeometry.angle (uvec s r) (uvec s r') ∧
      InnerProductGeometry.angle (uvec s r) (uvec s r') ≤ π - π / s := by
  have hs : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have key : π / s ≤ |(r * π / s : ℝ) - r' * π / s| ∧
      |(r * π / s : ℝ) - r' * π / s| ≤ π - π / s := by
    have e1 : (r * π / s : ℝ) - r' * π / s = ((r : ℝ) - r') * (π / s) := by ring
    have e2 : π - π / s = ((s : ℝ) - 1) * (π / s) := by field_simp
    have hp : 0 < π / s := by positivity
    rw [e1, abs_mul, abs_of_pos hp, e2]
    have h1 : (1 : ℝ) ≤ |(r : ℝ) - r'| := by
      rcases lt_or_gt_of_ne h with h | h
      · have : (r : ℝ) + 1 ≤ r' := by exact_mod_cast h
        rw [abs_sub_comm]
        exact le_trans (by linarith) (le_abs_self _)
      · have : (r' : ℝ) + 1 ≤ r := by exact_mod_cast h
        exact le_trans (by linarith) (le_abs_self _)
    have h2 : |(r : ℝ) - r'| ≤ (s : ℝ) - 1 := by
      have a : (r : ℝ) + 1 ≤ s := by exact_mod_cast hr
      have b : (r' : ℝ) + 1 ≤ s := by exact_mod_cast hr'
      have c : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      have d : (0 : ℝ) ≤ r' := Nat.cast_nonneg _
      rw [abs_le]
      constructor <;> linarith
    exact ⟨le_mul_of_one_le_left hp.le h1, mul_le_mul_of_nonneg_right h2 hp.le⟩
  have hlt : |(r * π / s : ℝ) - r' * π / s| < π := by
    have : 0 < π / s := by positivity
    linarith [key.2]
  have := angle_polar (r := 1) (s := 1) one_pos one_pos hlt
  simp only [Complex.ofReal_one, one_mul] at this
  unfold uvec
  rw [this]
  exact key

lemma Near.sep {s r r' : ℕ} {η ε : ℝ} {z u : ℂ} (hr : r < s) (hr' : r' < s) (h : r ≠ r')
    (hη : 2 * η < π / s - ε) (hz : Near s η r z) (hu : Near s η r' u) :
    ε < InnerProductGeometry.angle z u := by
  obtain ⟨σ, hσ, hz⟩ := hz
  obtain ⟨τ, hτ, hu⟩ := hu
  have hb := uvec_angle hr hr' h
  have h1 : π / s ≤ InnerProductGeometry.angle (σ • uvec s r) (τ • uvec s r') := by
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;>
      simp only [one_smul, neg_one_smul,
        InnerProductGeometry.angle_neg_left, InnerProductGeometry.angle_neg_right] <;>
      linarith [hb.1, hb.2]
  have t1 := InnerProductGeometry.angle_le_angle_add_angle (σ • uvec s r) z (τ • uvec s r')
  have t2 := InnerProductGeometry.angle_le_angle_add_angle z u (τ • uvec s r')
  rw [InnerProductGeometry.angle_comm (σ • uvec s r) z] at t1
  linarith

lemma cross_facts {s r t : ℕ} {η ε : ℝ} (hr : r < s) (ht : t < s) (hrt : r ≠ t)
    (hε : 0 < ε) (hη : 2 * η < π / s - ε) {a b c : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : Near s η r (b - a)) (h2 : Near s η t (c - a)) (h3 : Near s η t (c - b)) :
    w (fun θ => π - ε < θ) {a, b, c} = 0 ∧ cr (b - a) (c - a) ≠ 0 := by
  have both : ∀ {z u : ℂ}, Near s η r z → Near s η t u →
      ε < InnerProductGeometry.angle z u ∧ InnerProductGeometry.angle z u < π - ε := by
    intro z u hz hu
    refine ⟨Near.sep hr ht hrt hη hz hu, ?_⟩
    have := Near.sep hr ht hrt hη hz hu.neg
    rw [InnerProductGeometry.angle_neg_right] at this
    linarith
  have A := both h1 h2
  have B := both (by simpa using h1.neg : Near s η r (a - b)) h3
  have hA : ε < EuclideanGeometry.angle b a c ∧ EuclideanGeometry.angle b a c < π - ε := A
  have hB : ε < EuclideanGeometry.angle a b c ∧ EuclideanGeometry.angle a b c < π - ε := B
  have hsum := angle_sum (a := a) (b := b) (c := c) hab.symm
  rw [EuclideanGeometry.angle_comm b c a, EuclideanGeometry.angle_comm c a b] at hsum
  have hC : EuclideanGeometry.angle a c b ≤ π - ε := by linarith [hA.1, hB.1]
  refine ⟨?_, ?_⟩
  · rw [w_triple _ hab hac hbc, ite_eq_right (not_lt.2 hA.2.le), ite_eq_right (not_lt.2 hB.2.le),
      ite_eq_right (not_lt.2 hC)]
  · exact cr_ne_of_angle (sub_ne_zero.2 hab.symm) (sub_ne_zero.2 hac.symm)
      (hε.trans A.1) (A.2.trans (by linarith))

/-- Two copies joined in a new direction: no large crossing angle and no crossing line. -/
lemma double_step {s r t : ℕ} {η ε : ℝ} (hε : 0 < ε) (hη : 2 * η < π / s - ε) (ht : t < s)
    (hrt : r < t) (Q : Finset ℂ) (v : ℂ) (hNC : NC Q)
    (hnear : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ∃ r' ≤ r, Near s η r' (b - a))
    (hcross : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y + v ∧ Near s η t (y + v - x)) :
    let R := Q ∪ Q.image (· + v)
    R.card = 2 * Q.card ∧ NC R ∧ (∀ a ∈ R, ∀ b ∈ R, a ≠ b → ∃ r' ≤ t, Near s η r' (b - a)) ∧
      cnt (fun θ => π - ε < θ) R = 2 * cnt (fun θ => π - ε < θ) Q := by
  intro R
  set Qv := Q.image (· + v) with hQv
  have hdisj : Disjoint Q Qv := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx'
    exact (hcross _ hx y hy).1 rfl
  have hNCv : NC Qv := NC_image_add hNC v
  have hnearv : ∀ a ∈ Qv, ∀ b ∈ Qv, a ≠ b → ∃ r' ≤ r, Near s η r' (b - a) := by
    intro a ha b hb hab
    obtain ⟨a, ha', rfl⟩ := mem_image.1 ha
    obtain ⟨b, hb', rfl⟩ := mem_image.1 hb
    rw [add_sub_add_right_eq_sub]
    exact hnear a ha' b hb' (by simpa using hab)
  have hc1 : ∀ x ∈ Q, ∀ y ∈ Qv, x ≠ y ∧ Near s η t (y - x) := by
    intro x hx y hy
    obtain ⟨y, hy', rfl⟩ := mem_image.1 hy
    exact hcross x hx y hy'
  -- two points in one copy `A`, one in the other copy `C`
  have mixed : ∀ (A C : Finset ℂ),
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∃ r' ≤ r, Near s η r' (b - a)) →
      (∀ x ∈ A, ∀ y ∈ C, x ≠ y ∧ Near s η t (y - x)) →
      ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ C, a ≠ b →
        w (fun θ => π - ε < θ) {a, b, c} = 0 ∧ cr (b - a) (c - a) ≠ 0 := by
    intro A C hA hAC a ha b hb c hc hab
    obtain ⟨r', hr', h1⟩ := hA a ha b hb hab
    exact cross_facts (by omega) ht (by omega) hε hη hab (hAC a ha c hc).1 (hAC b hb c hc).1
      h1 (hAC a ha c hc).2 (hAC b hb c hc).2
  have hc2 : ∀ x ∈ Qv, ∀ y ∈ Q, x ≠ y ∧ Near s η t (y - x) := by
    intro x hx y hy
    refine ⟨(hc1 y hy x hx).1.symm, ?_⟩
    simpa using (hc1 y hy x hx).2.neg
  have crossing : ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, a ≠ b → a ≠ c → b ≠ c →
      (a ∈ Q ∧ b ∈ Q ∧ c ∈ Q) ∨ (a ∈ Qv ∧ b ∈ Qv ∧ c ∈ Qv) ∨
        (w (fun θ => π - ε < θ) {a, b, c} = 0 ∧ cr (b - a) (c - a) ≠ 0) := by
    intro a ha b hb c hc hab hac hbc
    have perm1 : ({a, c, b} : Finset ℂ) = {a, b, c} := by rw [pair_comm]
    have perm2 : ({b, c, a} : Finset ℂ) = {a, b, c} := by
      rw [pair_comm c a, insert_comm]
    have cr1 : cr (c - a) (b - a) ≠ 0 → cr (b - a) (c - a) ≠ 0 := by
      intro h h'
      apply h
      unfold cr at h' ⊢
      linarith
    have cr2 : cr (c - b) (a - b) ≠ 0 → cr (b - a) (c - a) ≠ 0 := by
      intro h h'
      apply h
      unfold cr at h' ⊢
      simp only [Complex.sub_re, Complex.sub_im] at h' ⊢
      linear_combination h'
    rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb <;>
      rcases mem_union.1 hc with hc | hc
    · exact Or.inl ⟨ha, hb, hc⟩
    · exact Or.inr (Or.inr (mixed Q Qv hnear hc1 a ha b hb c hc hab))
    · have h := mixed Q Qv hnear hc1 a ha c hc b hb hac
      rw [perm1] at h
      exact Or.inr (Or.inr ⟨h.1, cr1 h.2⟩)
    · have h := mixed Qv Q hnearv hc2 b hb c hc a ha hbc
      rw [perm2] at h
      exact Or.inr (Or.inr ⟨h.1, cr2 h.2⟩)
    · have h := mixed Q Qv hnear hc1 b hb c hc a ha hbc
      rw [perm2] at h
      exact Or.inr (Or.inr ⟨h.1, cr2 h.2⟩)
    · have h := mixed Qv Q hnearv hc2 a ha c hc b hb hac
      rw [perm1] at h
      exact Or.inr (Or.inr ⟨h.1, cr1 h.2⟩)
    · exact Or.inr (Or.inr (mixed Qv Q hnearv hc2 a ha b hb c hc hab))
    · exact Or.inr (Or.inl ⟨ha, hb, hc⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint hdisj, hQv, card_image_of_injective _ (add_left_injective v),
      two_mul]
  · intro a ha b hb c hc hab hac hbc
    rcases crossing a ha b hb c hc hab hac hbc with h | h | h
    · exact hNC a h.1 b h.2.1 c h.2.2 hab hac hbc
    · exact hNCv a h.1 b h.2.1 c h.2.2 hab hac hbc
    · exact h.2
  · intro a ha b hb hab
    rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
    · obtain ⟨r', h1, h2⟩ := hnear a ha b hb hab
      exact ⟨r', by omega, h2⟩
    · exact ⟨t, le_rfl, (hc1 a ha b hb).2⟩
    · exact ⟨t, le_rfl, (hc2 a ha b hb).2⟩
    · obtain ⟨r', h1, h2⟩ := hnearv a ha b hb hab
      exact ⟨r', by omega, h2⟩
  · have hsub : Q.powersetCard 3 ∪ Qv.powersetCard 3 ⊆ R.powersetCard 3 :=
      union_subset (powersetCard_mono subset_union_left) (powersetCard_mono subset_union_right)
    have hd2 : Disjoint (Q.powersetCard 3) (Qv.powersetCard 3) := by
      rw [disjoint_left]
      intro T hT hT'
      rw [mem_powersetCard] at hT hT'
      obtain ⟨x, hx⟩ := card_pos.1 (show 0 < T.card by omega)
      exact disjoint_left.1 hdisj (hT.1 hx) (hT'.1 hx)
    have h2 : cnt (fun θ => π - ε < θ) Qv = cnt (fun θ => π - ε < θ) Q := cnt_image_add _ Q v
    rw [two_mul]
    conv_rhs => arg 2; rw [← h2]
    unfold cnt
    rw [← sum_union hd2]
    symm
    refine sum_subset hsub fun T hT hTn => ?_
    obtain ⟨hTR, h3⟩ := mem_powersetCard.1 hT
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 h3
    rcases crossing a (hTR (by simp)) b (hTR (by simp)) c (hTR (by simp)) hab hac hbc with
      h | h | h
    · refine absurd (mem_union_left _ (mem_powersetCard.2 ⟨?_, h3⟩)) hTn
      exact insert_subset h.1 (insert_subset h.2.1 (singleton_subset_iff.2 h.2.2))
    · refine absurd (mem_union_right _ (mem_powersetCard.2 ⟨?_, h3⟩)) hTn
      exact insert_subset h.1 (insert_subset h.2.1 (singleton_subset_iff.2 h.2.2))
    · exact h.1

/-- A far enough translate in direction `u` sees only directions near `u`. -/
lemma exists_shift (Q : Finset ℂ) {u : ℂ} (hu : u ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∃ v : ℂ, ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y + v ∧ InnerProductGeometry.angle (y + v - x) u < η := by
  have ev : ∀ d : ℂ, ∀ᶠ R : ℝ in atTop,
      (R : ℂ) * u + d ≠ 0 ∧ InnerProductGeometry.angle ((R : ℂ) * u + d) u < η := by
    intro d
    have h1 : Tendsto (fun R : ℝ => u + ((R⁻¹ : ℝ) : ℂ) * d) atTop (𝓝 u) := by
      have h0 : Tendsto (fun R : ℝ => ((R⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero
      have := (h0.mul_const d).const_add u
      simpa using this
    have h2 : Tendsto (fun R : ℝ => InnerProductGeometry.angle (u + ((R⁻¹ : ℝ) : ℂ) * d) u)
        atTop (𝓝 0) := by
      have hc := InnerProductGeometry.continuousAt_angle (x := (u, u)) hu hu
      have := hc.tendsto.comp (h1.prodMk_nhds (tendsto_const_nhds (x := u)))
      rwa [InnerProductGeometry.angle_self hu] at this
    filter_upwards [h2.eventually_lt_const hη, h1.eventually_ne hu, eventually_gt_atTop 0]
      with R h3 h4 hR
    have e1 : (R : ℂ) * u + d = R • (u + ((R⁻¹ : ℝ) : ℂ) * d) := by
      have : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
      rw [Complex.real_smul]
      push_cast
      field_simp
    rw [e1]
    exact ⟨smul_ne_zero hR.ne' h4, by rwa [InnerProductGeometry.angle_smul_left_of_pos _ _ hR]⟩
  have : ∀ᶠ R : ℝ in atTop, ∀ x ∈ Q, ∀ y ∈ Q,
      (R : ℂ) * u + (y - x) ≠ 0 ∧ InnerProductGeometry.angle ((R : ℂ) * u + (y - x)) u < η := by
    rw [eventually_all_finset]
    intro x _
    rw [eventually_all_finset]
    intro y _
    exact ev _
  obtain ⟨R, hR⟩ := this.exists
  refine ⟨(R : ℂ) * u, fun x hx y hy => ?_⟩
  have e1 : y + (R : ℂ) * u - x = (R : ℂ) * u + (y - x) := by ring
  refine ⟨fun h => (hR x hx y hy).1 ?_, by rw [e1]; exact (hR x hx y hy).2⟩
  rw [← e1, ← h, sub_self]

/-- The initial set on a shallow parabola. -/
lemma parabola_start {s : ℕ} {η : ℝ} (hη : 0 < η) (hη' : η < π / 2) (m : ℕ) :
    ∃ Q : Finset ℂ, Q.card = m ∧ NC Q ∧
      ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → Near s η 0 (b - a) := by
  set l := Real.tan η / 3 with hl
  have htan : 0 < Real.tan η := Real.tan_pos_of_pos_of_lt_pi_div_two hη hη'
  have hlpos : 0 < l := by positivity
  set S := (range m).image (fun i : ℕ => ((i : ℝ) + 1) / (m + 1)) with hS
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hSmem : ∀ x ∈ S, 0 < x ∧ x < 1 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one hm1]
    have : (i : ℝ) < m := by exact_mod_cast mem_range.1 hi
    linarith
  refine ⟨S.image (fun x : ℝ => (⟨x, l * x ^ 2⟩ : ℂ)), ?_, parabola_NC l hlpos.ne' _, ?_⟩
  · rw [card_image_of_injective, hS, card_image_of_injective, card_range]
    · intro i j h
      have := (div_left_inj' hm1.ne').1 h
      exact_mod_cast (add_left_injective (1 : ℝ) this)
    · intro x y h
      exact congrArg Complex.re h
  · intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
    have hxy : y - x ≠ 0 := sub_ne_zero.2 (by rintro rfl; exact hab rfl)
    set μ := l * (x + y) with hμ
    have hμ0 : 0 ≤ μ := by
      have := (hSmem x hx).1
      have := (hSmem y hy).1
      positivity
    have hμ1 : μ < Real.tan η := by
      have h1 := (hSmem x hx).2
      have h2 := (hSmem y hy).2
      have h3 : μ < l * 2 := mul_lt_mul_of_pos_left (by linarith) hlpos
      have h4 : l * 2 = Real.tan η * (2 / 3) := by rw [hl]; ring
      linarith
    have e1 : (⟨y, l * y ^ 2⟩ : ℂ) - ⟨x, l * x ^ 2⟩ = (y - x) • (⟨1, μ⟩ : ℂ) := by
      apply Complex.ext
      · simp
      · simp [hμ]; ring
    have h1ne : (⟨1, μ⟩ : ℂ) ≠ 0 := by
      intro h
      exact one_ne_zero (congrArg Complex.re h)
    have hang : InnerProductGeometry.angle (⟨1, μ⟩ : ℂ) 1 < η := by
      rw [Complex.angle_one_right h1ne]
      have harg : Complex.arg ⟨1, μ⟩ = Real.arctan μ := by
        rw [← Real.arctan_tan (Complex.neg_pi_div_two_lt_arg_iff.2 (Or.inl one_pos))
          (Complex.arg_lt_pi_div_two_iff.2 (Or.inl one_pos)), Complex.tan_arg]
        simp
      rw [harg, abs_of_nonneg (by simpa using Real.arctan_strictMono.monotone hμ0)]
      have := Real.arctan_strictMono hμ1
      rwa [Real.arctan_tan (by linarith [Real.pi_pos]) hη'] at this
    have hu0 : uvec s 0 = 1 := by simp [uvec]
    rw [e1]
    rcases lt_or_gt_of_ne hxy with h | h
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have e2 : (y - x) • (⟨1, μ⟩ : ℂ) = -((x - y) • (⟨1, μ⟩ : ℂ)) := by
        rw [← neg_smul, neg_sub]
      rw [hu0, neg_one_smul, e2, InnerProductGeometry.angle_neg_neg,
        InnerProductGeometry.angle_smul_left_of_pos _ _ (by linarith)]
      exact hang
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [hu0, one_smul, InnerProductGeometry.angle_smul_left_of_pos _ _ h]
      exact hang

/-- Each triple has at most one angle above `π - ε`, for `ε < π/2`. -/
lemma w_large_le_one {ε : ℝ} (hε : ε ≤ π / 2) (T : Finset ℂ) (hT : T.card = 3) :
    w (fun θ => π - ε < θ) T ≤ 1 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 hT
  have hsum := angle_sum (a := a) (b := b) (c := c) hab.symm
  rw [EuclideanGeometry.angle_comm b c a, EuclideanGeometry.angle_comm c a b] at hsum
  have h1 := EuclideanGeometry.angle_nonneg b a c
  have h2 := EuclideanGeometry.angle_nonneg a b c
  have h3 := EuclideanGeometry.angle_nonneg a c b
  rw [w_triple _ hab hac hbc]
  split_ifs <;> first | omega | exact absurd hsum (by intro; linarith)

/-- The translation construction: `2^t m` points with at most `2^t C(m,3)` large angles. -/
lemma construction {s : ℕ} (hs : 2 ≤ s) {ε : ℝ} (hε : 0 < ε) (hεs : ε < π / s) (m : ℕ) :
    ∃ Q : Finset ℂ, Q.card = 2 ^ (s - 1) * m ∧ NC Q ∧
      cnt (fun θ => π - ε < θ) Q ≤ 2 ^ (s - 1) * m.choose 3 := by
  set η := (π / s - ε) / 4 with hηdef
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hps : π / s ≤ π / 2 := div_le_div_of_nonneg_left Real.pi_pos.le two_pos hs'
  have hη : 0 < η := by rw [hηdef]; linarith
  have hη' : η < π / 2 := by rw [hηdef]; linarith [Real.pi_pos]
  have h2η : 2 * η < π / s - ε := by rw [hηdef]; linarith
  have main : ∀ t < s, ∃ Q : Finset ℂ, Q.card = 2 ^ t * m ∧ NC Q ∧
      (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ∃ r ≤ t, Near s η r (b - a)) ∧
      cnt (fun θ => π - ε < θ) Q ≤ 2 ^ t * m.choose 3 := by
    intro t
    induction t with
    | zero =>
      intro _
      obtain ⟨Q, h1, h2, h3⟩ := parabola_start (s := s) hη hη' m
      refine ⟨Q, by simpa using h1, h2, fun a ha b hb hab => ⟨0, le_rfl, h3 a ha b hb hab⟩, ?_⟩
      rw [pow_zero, one_mul]
      calc cnt (fun θ => π - ε < θ) Q ≤ ∑ _T ∈ Q.powersetCard 3, 1 :=
            sum_le_sum fun T hT => w_large_le_one (by linarith) T (mem_powersetCard.1 hT).2
        _ = m.choose 3 := by simp [h1]
    | succ t ih =>
      intro ht
      obtain ⟨Q, h1, h2, h3, h4⟩ := ih (by omega)
      obtain ⟨v, hv⟩ := exists_shift Q (uvec_ne s (t + 1)) hη
      have := double_step (r := t) (t := t + 1) hε h2η ht (by omega) Q v h2 h3
        (fun x hx y hy => ⟨(hv x hx y hy).1, 1, Or.inl rfl, by
          rw [one_smul]; exact (hv x hx y hy).2⟩)
      obtain ⟨c1, c2, c3, c4⟩ := this
      refine ⟨_, ?_, c2, c3, ?_⟩
      · rw [c1, h1, pow_succ]; ring
      · rw [c4, pow_succ, mul_comm (2 ^ t) 2, mul_assoc]
        exact Nat.mul_le_mul_left _ h4
  obtain ⟨Q, h1, h2, -, h4⟩ := main (s - 1) (by omega)
  exact ⟨Q, h1, h2, h4⟩

/-- `F(π - ε) ≤ 1/(3 q²)` with `q = 2^(s-1)`, whenever `ε < π/s` and `s ≥ 2`. -/
theorem F_upper_of_lt {s : ℕ} (hs : 2 ≤ s) {ε : ℝ} (hε : 0 < ε) (hεs : ε < π / s) :
    F (π - ε) ≤ 1 / (3 * ((2 : ℝ) ^ (s - 1)) ^ 2) := by
  set q := 2 ^ (s - 1) with hq
  have hq0 : 0 < q := by positivity
  have hqR : ((2 : ℝ) ^ (s - 1)) = (q : ℝ) := by rw [hq]; push_cast; rfl
  have hqR0 : (0 : ℝ) < q := by exact_mod_cast hq0
  rw [hqR]
  have hlim : Tendsto (fun m : ℕ => (1 / (3 * (q : ℝ) ^ 2)) *
      (((m : ℝ) - 1) / ((m : ℝ) - 1 / q) * (((m : ℝ) - 2) / ((m : ℝ) - 2 / q)))) atTop
      (𝓝 ((1 / (3 * (q : ℝ) ^ 2)) * (1 * 1))) :=
    ((tendsto_natDiv 1 (1 / q)).mul (tendsto_natDiv 2 (2 / q))).const_mul _
  rw [mul_one, mul_one] at hlim
  refine tendsto_of_frac_le (q := q) hq0 hlim ?_
  filter_upwards [eventually_ge_atTop 3] with m hm
  obtain ⟨Q, h1, h2, h3⟩ := construction hs hε hεs m
  rw [← hq] at h1 h3
  have h4 : frac (fun θ => π - ε < θ) (q * m) ≤
      ((q * m.choose 3 : ℕ) : ℝ) / (3 * ((q * m).choose 3 : ℝ)) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (minCount_le h1 h2).trans h3
  refine h4.trans (le_of_eq ?_)
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq0
  have hqm : (m : ℝ) ≤ q * m := le_mul_of_one_le_left (by positivity) hq1
  have a : (q : ℝ) * m - 1 ≠ 0 := by
    have : (0 : ℝ) < q * m - 1 := by linarith
    exact this.ne'
  have b : (q : ℝ) * m - 2 ≠ 0 := by
    have : (0 : ℝ) < q * m - 2 := by linarith
    exact this.ne'
  have c : (m : ℝ) - 1 / q = (q * m - 1) / q := by field_simp
  have d : (m : ℝ) - 2 / q = (q * m - 2) / q := by field_simp
  have m0 : (m : ℝ) ≠ 0 := by positivity
  have q0 : (q : ℝ) ≠ 0 := hqR0.ne'
  rw [c, d, Nat.cast_mul, choose_three_cast, choose_three_cast]
  push_cast
  field_simp

end ConwayCroftAngles
