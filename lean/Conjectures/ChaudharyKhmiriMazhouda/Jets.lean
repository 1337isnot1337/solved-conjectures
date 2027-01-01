import Conjectures.ChaudharyKhmiriMazhouda.Ball
import Conjectures.ChaudharyKhmiriMazhouda.Character
import Mathlib.Analysis.Complex.Liouville

/-!
# Enclosures of the L-function and its first two derivatives at `1 + 8i`

A jet is the triple of value, first and second derivative at `s₀ = 1 + 8i`. Ball enclosures of
jets are propagated through sums and products, which encloses the jet of the finite expression
(8). The error (9) is bounded on the closed disk of radius `1/4`, and Cauchy's estimate transfers
it to the derivatives, as in (10)–(11).
-/

namespace ChaudharyKhmiriMazhouda

open Complex Filter Topology Metric

/-- The point `1 + 8i`. -/
noncomputable def s₀ : ℂ := 1 + 8 * I

/-- `f` has value `v₀`, derivative `v₁` and second derivative `v₂` at `s₀`. -/
def HasJet (f : ℂ → ℂ) (v₀ v₁ v₂ : ℂ) : Prop :=
  ∃ f₁ : ℂ → ℂ, (∀ᶠ z in 𝓝 s₀, HasDerivAt f (f₁ z) z) ∧ HasDerivAt f₁ v₂ s₀ ∧ f s₀ = v₀ ∧ f₁ s₀ = v₁

namespace HasJet

variable {f g : ℂ → ℂ} {a b c a' b' c' : ℂ}

lemma deriv_one (h : HasJet f a b c) : deriv f s₀ = b := by
  obtain ⟨f₁, h1, -, -, h4⟩ := h
  rw [h1.self_of_nhds.deriv, h4]

lemma deriv_two (h : HasJet f a b c) : iteratedDeriv 2 f s₀ = c := by
  obtain ⟨f₁, h1, h2, -, -⟩ := h
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have : deriv f =ᶠ[𝓝 s₀] f₁ := h1.mono fun z hz => hz.deriv
  rw [this.deriv_eq, h2.deriv]

lemma value (h : HasJet f a b c) : f s₀ = a := by
  obtain ⟨_, -, -, h3, -⟩ := h; exact h3

lemma add (h : HasJet f a b c) (k : HasJet g a' b' c') :
    HasJet (fun z => f z + g z) (a + a') (b + b') (c + c') := by
  obtain ⟨f₁, h1, h2, rfl, rfl⟩ := h
  obtain ⟨g₁, k1, k2, rfl, rfl⟩ := k
  exact ⟨fun z => f₁ z + g₁ z, by filter_upwards [h1, k1] with z u v using u.add v,
    h2.add k2, rfl, rfl⟩

lemma neg (h : HasJet f a b c) : HasJet (fun z => -f z) (-a) (-b) (-c) := by
  obtain ⟨f₁, h1, h2, rfl, rfl⟩ := h
  exact ⟨fun z => -f₁ z, by filter_upwards [h1] with z u using u.neg, h2.neg, rfl, rfl⟩

lemma sub (h : HasJet f a b c) (k : HasJet g a' b' c') :
    HasJet (fun z => f z - g z) (a - a') (b - b') (c - c') := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma mul (h : HasJet f a b c) (k : HasJet g a' b' c') :
    HasJet (fun z => f z * g z) (a * a') (b * a' + a * b')
      (c * a' + (b * b' + b * b') + a * c') := by
  obtain ⟨f₁, h1, h2, rfl, rfl⟩ := h
  obtain ⟨g₁, k1, k2, rfl, rfl⟩ := k
  refine ⟨fun z => f₁ z * g z + f z * g₁ z, by filter_upwards [h1, k1] with z u v using u.mul v,
    ?_, rfl, rfl⟩
  exact ((h2.mul k1.self_of_nhds).add (h1.self_of_nhds.mul k2)).congr_deriv (by ring)

lemma of_analytic (h : AnalyticAt ℂ f s₀) :
    HasJet f (f s₀) (deriv f s₀) (iteratedDeriv 2 f s₀) := by
  refine ⟨deriv f, ?_, ?_, rfl, rfl⟩
  · filter_upwards [h.eventually_analyticAt] with z hz using hz.differentiableAt.hasDerivAt
  · rw [iteratedDeriv_succ, iteratedDeriv_one]; exact h.deriv.differentiableAt.hasDerivAt

lemma const (a : ℂ) : HasJet (fun _ => a) a 0 0 :=
  ⟨fun _ => 0, Eventually.of_forall fun z => hasDerivAt_const z a, hasDerivAt_const _ _, rfl, rfl⟩

end HasJet

/-- Three balls. -/
structure JetBall where
  b0 : Ball
  b1 : Ball
  b2 : Ball

/-- The jet of `f` lies in `J`. -/
def MemJet (f : ℂ → ℂ) (J : JetBall) : Prop :=
  ∃ a b c, HasJet f a b c ∧ Ball.Mem a J.b0 ∧ Ball.Mem b J.b1 ∧ Ball.Mem c J.b2

namespace JetBall

def add (J K : JetBall) : JetBall := ⟨J.b0.add K.b0, J.b1.add K.b1, J.b2.add K.b2⟩
def sub (J K : JetBall) : JetBall :=
  ⟨J.b0.add K.b0.neg, J.b1.add K.b1.neg, J.b2.add K.b2.neg⟩
def mul (J K : JetBall) : JetBall :=
  ⟨J.b0.mul K.b0, (J.b1.mul K.b0).add (J.b0.mul K.b1),
    ((J.b2.mul K.b0).add ((J.b1.mul K.b1).add (J.b1.mul K.b1))).add (J.b0.mul K.b2)⟩

lemma mem_add {f g : ℂ → ℂ} {J K : JetBall} (h : MemJet f J) (k : MemJet g K) :
    MemJet (fun z => f z + g z) (add J K) := by
  obtain ⟨_, _, _, h0, h1, h2, h3⟩ := h
  obtain ⟨_, _, _, k0, k1, k2, k3⟩ := k
  exact ⟨_, _, _, h0.add k0, Ball.mem_add h1 k1, Ball.mem_add h2 k2, Ball.mem_add h3 k3⟩

lemma mem_sub {f g : ℂ → ℂ} {J K : JetBall} (h : MemJet f J) (k : MemJet g K) :
    MemJet (fun z => f z - g z) (sub J K) := by
  obtain ⟨_, _, _, h0, h1, h2, h3⟩ := h
  obtain ⟨_, _, _, k0, k1, k2, k3⟩ := k
  exact ⟨_, _, _, h0.sub k0, Ball.mem_sub h1 k1, Ball.mem_sub h2 k2, Ball.mem_sub h3 k3⟩

lemma mem_mul {f g : ℂ → ℂ} {J K : JetBall} (h : MemJet f J) (k : MemJet g K) :
    MemJet (fun z => f z * g z) (mul J K) := by
  obtain ⟨_, _, _, h0, h1, h2, h3⟩ := h
  obtain ⟨_, _, _, k0, k1, k2, k3⟩ := k
  exact ⟨_, _, _, h0.mul k0, Ball.mem_mul h1 k1,
    Ball.mem_add (Ball.mem_mul h2 k1) (Ball.mem_mul h1 k2),
    Ball.mem_add (Ball.mem_add (Ball.mem_mul h3 k1)
      (Ball.mem_add (Ball.mem_mul h2 k2) (Ball.mem_mul h2 k2))) (Ball.mem_mul h1 k3)⟩

/-- The jet of `n^(-s)`. -/
def pow (n : ℕ) : JetBall :=
  let e := Ball.smulQ 1 n (Ball.cis8 (Ball.logNat n))
  let l := (Ball.logNat n).neg
  ⟨e, e.mul l, (e.mul l).mul l⟩

lemma mem_pow {n : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ 98) :
    MemJet (fun s => ((n : ℝ) : ℂ) ^ (-s)) (pow n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : ((n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn'.ne'
  have hl := Ball.mem_logNat n
  have hl0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hl8 : Real.log n ≤ 8 := by
    rw [Real.log_le_iff_le_exp hn']
    have h1 : (2 : ℝ) ^ 8 ≤ Real.exp 8 := by
      have := Real.add_one_le_exp (1 : ℝ)
      calc (2 : ℝ) ^ 8 ≤ Real.exp 1 ^ 8 := by gcongr; linarith
        _ = _ := by rw [← Real.exp_nat_mul]; norm_num
    have h2 : (n : ℝ) ≤ 98 := by exact_mod_cast hn2
    linarith
  have hE := Ball.mem_smulQ (Ball.mem_cis8 hl hl0 hl8) 1 (q := n) hn
  have e : ((n : ℝ) : ℂ) ^ (-s₀) =
      ((1 : ℤ) : ℂ) / (n : ℂ) * exp (-8 * I * (Real.log n : ℝ)) := by
    rw [s₀, neg_add, cpow_add _ _ h0, cpow_neg, cpow_one, cpow_def_of_ne_zero h0, ofReal_log hn'.le]
    push_cast
    rw [one_div]; congr 2; ring
  rw [← e] at hE
  have hd : ∀ z : ℂ, HasDerivAt (fun s => ((n : ℝ) : ℂ) ^ (-s))
      (((n : ℝ) : ℂ) ^ (-z) * -(Real.log n : ℝ)) z := by
    intro z
    refine ((hasDerivAt_neg z).const_cpow (Or.inl h0)).congr_deriv ?_
    rw [ofReal_log hn'.le]; ring
  refine ⟨_, _, _, ⟨fun z => ((n : ℝ) : ℂ) ^ (-z) * -(Real.log n : ℝ), Eventually.of_forall hd,
    (hd s₀).mul_const _, rfl, rfl⟩, hE, ?_, ?_⟩
  · exact Ball.mem_mul hE (Ball.mem_neg hl)
  · exact Ball.mem_mul (Ball.mem_mul hE (Ball.mem_neg hl)) (Ball.mem_neg hl)

/-- The jet of the rational factor of `tailTerm c`. -/
def rat (c : ℕ) : JetBall :=
  ⟨(((Ball.ofQ 0 (-c) 24).add (Ball.ofQ 1 0 2)).add (Ball.ofQ 1 8 (4 * c))).add
      (Ball.ofQ 1134 1272 (80 * c ^ 3)),
    ((Ball.ofQ c 0 192).add (Ball.ofQ 1 0 (4 * c))).add (Ball.ofQ 543 (-288) (80 * c ^ 3)),
    (Ball.ofQ 0 c 768).add (Ball.ofQ (-36) (-144) (80 * c ^ 3))⟩

lemma mem_rat {c : ℕ} (hc : 0 < c) : MemJet (fun s => ((c : ℝ) : ℂ) / (3 * (s - 1)) + 1 / 2 +
    s / (4 * ((c : ℝ) : ℂ)) - 3 * s * (s + 1) * (s + 2) / (80 * ((c : ℝ) : ℂ) ^ 3)) (rat c) := by
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hI := I_sq
  have hI0 := I_ne_zero
  have hs1 : s₀ - 1 = 8 * I := by rw [s₀]; ring
  have hne : s₀ - 1 ≠ 0 := by rw [hs1]; exact mul_ne_zero (by norm_num) hI0
  have hev : ∀ᶠ z in 𝓝 s₀, z - 1 ≠ 0 :=
    ((continuous_id.sub continuous_const).continuousAt (x := s₀)).eventually_ne hne
  refine ⟨_, _, _, ⟨fun s => -(c : ℂ) / (3 * (s - 1) ^ 2) + 1 / (4 * c) -
      3 * (3 * s ^ 2 + 6 * s + 2) / (80 * c ^ 3), ?_, (?_ : HasDerivAt _
      (2 * (c : ℂ) / (3 * (s₀ - 1) ^ 3) - 3 * (6 * s₀ + 6) / (80 * c ^ 3)) s₀), rfl, rfl⟩,
      ?_, ?_, ?_⟩
  · filter_upwards [hev] with z hz
    have h1 := (hasDerivAt_const z ((c : ℝ) : ℂ)).fun_div
      (((hasDerivAt_id z).sub_const 1).const_mul 3) (mul_ne_zero three_ne_zero hz)
    have h2 := (hasDerivAt_id z).div_const (4 * ((c : ℝ) : ℂ))
    have h3 := ((((hasDerivAt_id z).const_mul 3).fun_mul ((hasDerivAt_id z).add_const 1)).fun_mul
      ((hasDerivAt_id z).add_const 2)).div_const (80 * ((c : ℝ) : ℂ) ^ 3)
    refine (((h1.add_const (1 / 2)).add h2).sub h3).congr_deriv ?_
    simp only [id, ofReal_natCast]
    field_simp; ring
  · have h1 := (hasDerivAt_const s₀ (-(c : ℂ))).fun_div
      ((((hasDerivAt_id s₀).sub_const 1).fun_pow 2).const_mul 3)
      (mul_ne_zero three_ne_zero (pow_ne_zero 2 hne))
    have h3 := (((((hasDerivAt_id s₀).fun_pow 2).const_mul 3).add
      ((hasDerivAt_id s₀).const_mul 6)).add_const 2).const_mul 3 |>.div_const (80 * (c : ℂ) ^ 3)
    refine ((h1.add_const (1 / (4 * (c : ℂ)))).sub h3).congr_deriv ?_
    simp only [id]; push_cast
    field_simp; ring
  · refine Ball.mem_congr (Ball.mem_add (Ball.mem_add (Ball.mem_add
      (Ball.mem_ofQ 0 (-c) (q := 24) (by norm_num)) (Ball.mem_ofQ 1 0 (q := 2) (by norm_num)))
      (Ball.mem_ofQ 1 8 (q := 4 * c) (by positivity)))
      (Ball.mem_ofQ 1134 1272 (q := 80 * c ^ 3) (by positivity))) ?_
    beta_reduce
    have e3 : 3 * s₀ * (s₀ + 1) * (s₀ + 2) = -1134 - 1272 * I := by
      rw [s₀]; linear_combination (1152 + 1536 * I) * hI
    rw [hs1, e3, s₀]; push_cast
    have e : 1 / I = -I := by rw [one_div, inv_I]
    have e2 : (c : ℂ) / (3 * (8 * I)) = c / 24 * (1 / I) := by field_simp; norm_num
    rw [e2, e]
    field_simp; ring
  · refine Ball.mem_congr (Ball.mem_add (Ball.mem_add
      (Ball.mem_ofQ c 0 (q := 192) (by norm_num)) (Ball.mem_ofQ 1 0 (q := 4 * c) (by positivity)))
      (Ball.mem_ofQ 543 (-288) (q := 80 * c ^ 3) (by positivity))) ?_
    beta_reduce
    rw [hs1, s₀, mul_pow, hI]; push_cast
    have e : (1 + 8 * I) ^ 2 = -63 + 16 * I := by linear_combination 64 * hI
    rw [e]; field_simp; ring
  · refine Ball.mem_congr (Ball.mem_add
      (Ball.mem_ofQ 0 c (q := 768) (by norm_num))
      (Ball.mem_ofQ (-36) (-144) (q := 80 * c ^ 3) (by positivity))) ?_
    have e : (8 * I) ^ 3 = -512 * I := by linear_combination 512 * I * hI
    rw [hs1, e, s₀]; push_cast
    have e2 : 2 * (c : ℂ) / (3 * (-512 * I)) = -c / 768 * (1 / I) := by field_simp; norm_num
    rw [e2, one_div, inv_I]; field_simp; ring

/-- The jet of the first `M` paired terms. -/
def pairs : ℕ → JetBall
  | 0 => ⟨Ball.zero, Ball.zero, Ball.zero⟩
  | k + 1 => add (pairs k) (sub (pow (3 * k + 1)) (pow (3 * k + 2)))

lemma mem_pairs : ∀ M : ℕ, M ≤ 32 →
    MemJet (fun s => ∑ k ∈ Finset.range M, pairTerm k s) (pairs M)
  | 0, _ => ⟨0, 0, 0, by simpa using HasJet.const 0, Ball.mem_zero, Ball.mem_zero, Ball.mem_zero⟩
  | k + 1, h => by
    have h1 := mem_add (mem_pairs k (by omega)) (mem_sub (mem_pow (n := 3 * k + 1) (by omega)
      (by omega)) (mem_pow (n := 3 * k + 2) (by omega) (by omega)))
    have e : (fun s => ∑ j ∈ Finset.range (k + 1), pairTerm j s) = fun s =>
        ∑ j ∈ Finset.range k, pairTerm j s + (((3 * k + 1 : ℕ) : ℝ) ^ (-s) -
          (((3 * k + 2 : ℕ) : ℝ) : ℂ) ^ (-s)) := by
      funext s; rw [Finset.sum_range_succ, pairTerm]; push_cast; rfl
    rw [e]; exact h1

/-- The jet of the finite expression (8). -/
def em : JetBall := add (pairs 32) (sub (mul (pow 97) (rat 97)) (mul (pow 98) (rat 98)))

lemma mem_em : MemJet (emSum 32) em := by
  have h := mem_add (mem_pairs 32 le_rfl) (mem_sub
    (mem_mul (mem_pow (n := 97) (by norm_num) (by norm_num)) (mem_rat (c := 97) (by norm_num)))
    (mem_mul (mem_pow (n := 98) (by norm_num) (by norm_num)) (mem_rat (c := 98) (by norm_num))))
  have e : emSum 32 = fun s => ∑ k ∈ Finset.range 32, pairTerm k s +
      (tailTerm ((97 : ℕ) : ℝ) s - tailTerm ((98 : ℕ) : ℝ) s) := by
    funext s; rw [emSum]; norm_num
  rw [e]
  simp only [tailTerm_eq (show (0 : ℝ) < ((97 : ℕ) : ℝ) by norm_num),
    tailTerm_eq (show (0 : ℝ) < ((98 : ℕ) : ℝ) by norm_num)]
  exact h

end JetBall

/-- The finite expression `U` of (8), written out. -/
theorem emSum_eq (s : ℂ) : emSum 32 s =
    ∑ k ∈ Finset.range 32, ((3 * k + 1 : ℂ) ^ (-s) - (3 * k + 2 : ℂ) ^ (-s)) +
      ((97 : ℂ) ^ (1 - s) - (98 : ℂ) ^ (1 - s)) / (3 * (s - 1)) +
      1 / 2 * ((97 : ℂ) ^ (-s) - (98 : ℂ) ^ (-s)) +
      s / 4 * ((97 : ℂ) ^ (-s - 1) - (98 : ℂ) ^ (-s - 1)) -
      3 * s * (s + 1) * (s + 2) / 80 * ((97 : ℂ) ^ (-s - 3) - (98 : ℂ) ^ (-s - 3)) := by
  have e1 : (3 * ((32 : ℕ) : ℝ) + 1) = 97 := by norm_num
  have e2 : (3 * ((32 : ℕ) : ℝ) + 2) = 98 := by norm_num
  have e3 : ((97 : ℝ) : ℂ) = 97 := by norm_num
  have e4 : ((98 : ℝ) : ℂ) = 98 := by norm_num
  rw [emSum, e1, e2, tailTerm, tailTerm, e3, e4]
  simp only [pairTerm]; push_cast; ring

/-- The bound after (9) for one tail on the disk `|s - s₀| ≤ 1/4`. -/
lemma tailBound_lt {c : ℝ} (hc : 81 ≤ c) {s : ℂ} (hs : ‖s - s₀‖ ≤ 1 / 4) :
    tailBound c s < 22 / (5 * c ^ 3) := by
  have hc0 : 0 < c := by linarith
  have hre : 3 / 4 ≤ s.re := by
    have h1 := (abs_re_le_norm (s - s₀)).trans hs
    have h2 : (s - s₀).re = s.re - 1 := by simp [s₀]
    rw [h2, abs_le] at h1; linarith [h1.1]
  have hn : ∀ (x B : ℝ), 0 ≤ B → x ^ 2 + 64 < (B - 1 / 4) ^ 2 → 1 / 4 < B →
      ‖s + ((x - 1 : ℝ) : ℂ)‖ < B := by
    intro x B hB h1 h2
    have h3 : s + ((x - 1 : ℝ) : ℂ) = (s - s₀) + ((x : ℂ) + (8 : ℝ) * I) := by
      rw [s₀]; push_cast; ring
    rw [h3]
    have h4 : ‖(x : ℂ) + (8 : ℝ) * I‖ < B - 1 / 4 := by
      rw [norm_add_mul_I]
      rw [Real.sqrt_lt' (by linarith)]
      linarith
    linarith [norm_add_le (s - s₀) ((x : ℂ) + (8 : ℝ) * I)]
  have n0 : ‖s‖ < 9 := by simpa using hn 1 9 (by norm_num) (by norm_num) (by norm_num)
  have n1 : ‖s + 1‖ < 10 := by
    have := hn 2 10 (by norm_num) (by norm_num) (by norm_num); norm_num at this; exact this
  have n2 : ‖s + 2‖ < 11 := by
    have := hn 3 11 (by norm_num) (by norm_num) (by norm_num); norm_num at this; exact this
  have n3 : ‖s + 3‖ < 12 := by
    have := hn 4 12 (by norm_num) (by norm_num) (by norm_num); norm_num at this; exact this
  have hP : ‖s * (s + 1) * (s + 2) * (s + 3)‖ < 11880 := by
    rw [norm_mul, norm_mul, norm_mul]
    calc _ < (9 : ℝ) * 10 * 11 * 12 := by gcongr
      _ = _ := by norm_num
  have hpow : c ^ (-s.re - 3) ≤ 1 / (27 * c ^ 3) := by
    have h1 : c ^ (-s.re - 3) ≤ c ^ (-(3 / 4 : ℝ) - 3) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : (27 : ℝ) ≤ c ^ (3 / 4 : ℝ) := by
      have h3 : (81 : ℝ) ^ (3 / 4 : ℝ) = 27 := by
        rw [show (81 : ℝ) = (3 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [← h3]; gcongr
    have h4 : c ^ (-(3 / 4 : ℝ) - 3) = (c ^ (3 / 4 : ℝ) * c ^ 3)⁻¹ := by
      rw [Real.rpow_sub hc0, Real.rpow_neg hc0.le, mul_inv, div_eq_mul_inv]
      congr 2; exact_mod_cast Real.rpow_natCast c 3
    refine h1.trans ?_
    rw [h4, ← one_div]; gcongr
  have hq : c ^ (-s.re - 3) / (s.re + 3) ≤ 1 / (27 * c ^ 3) / (15 / 4) := by
    gcongr; linarith
  have hq0 : 0 < c ^ (-s.re - 3) / (s.re + 3) := by
    have : 0 < s.re + 3 := by linarith
    positivity
  unfold tailBound
  calc _ < 27 / 720 * 11880 * (c ^ (-s.re - 3) / (s.re + 3)) := by gcongr
    _ ≤ 27 / 720 * 11880 * (1 / (27 * c ^ 3) / (15 / 4)) := by gcongr
    _ = _ := by field_simp; norm_num

/-- Equation (10): the error of `U` on the closed disk of radius `1/4` about `1 + 8i`. -/
theorem norm_Lchi_sub_em_lt {s : ℂ} (hs : ‖s - s₀‖ ≤ 1 / 4) :
    ‖Lchi s - emSum 32 s‖ < 44 / (5 * 97 ^ 3) ∧ (44 / (5 * 97 ^ 3) : ℝ) < 1 / 100000 := by
  refine ⟨?_, by norm_num⟩
  have hre : 0 < s.re := by
    have h1 := (abs_re_le_norm (s - s₀)).trans hs
    have h2 : (s - s₀).re = s.re - 1 := by simp [s₀]
    rw [h2, abs_le] at h1; linarith [h1.1]
  have hs1 : s ≠ 1 := by
    rintro rfl
    have h2 : (1 : ℂ) - s₀ = -(8 * I) := by rw [s₀]; ring
    rw [h2, norm_neg] at hs; norm_num at hs
  have h1 := norm_Lchi_sub_emSum 32 hre hs1
  have e1 : (3 * ((32 : ℕ) : ℝ) + 1) = 97 := by norm_num
  have e2 : (3 * ((32 : ℕ) : ℝ) + 2) = 98 := by norm_num
  rw [e1, e2] at h1
  have h2 := tailBound_lt (c := 97) (by norm_num) hs
  have h3 := tailBound_lt (c := 98) (by norm_num) hs
  have h4 : (22 / (5 * 98 ^ 3) : ℝ) ≤ 22 / (5 * 97 ^ 3) := by norm_num
  have h5 : (44 / (5 * 97 ^ 3) : ℝ) = 22 / (5 * 97 ^ 3) + 22 / (5 * 97 ^ 3) := by norm_num
  linarith

lemma differentiableAt_emSum (M : ℕ) {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ (emSum M) s := by
  have hne : 3 * (s - 1) ≠ 0 := mul_ne_zero three_ne_zero (sub_ne_zero.2 hs)
  have hp : ∀ c : ℝ, 0 < c → ∀ g : ℂ → ℂ, Differentiable ℂ g →
      DifferentiableAt ℂ (fun s => (c : ℂ) ^ (g s)) s := fun c hc g hg =>
    (hg s).const_cpow (Or.inl (by exact_mod_cast hc.ne'))
  have ht : ∀ c : ℝ, 0 < c → DifferentiableAt ℂ (tailTerm c) s := by
    intro c hc
    have h1 := (hp c hc (fun s => 1 - s) (by fun_prop)).fun_div
      (by fun_prop : DifferentiableAt ℂ (fun s => 3 * (s - 1)) s) hne
    have h2 := (hp c hc (fun s => -s) (by fun_prop)).const_mul (1 / 2)
    have h3 := (by fun_prop : DifferentiableAt ℂ (fun s : ℂ => s / 4) s).fun_mul
      (hp c hc (fun s => -s - 1) (by fun_prop))
    have h4 := (by fun_prop :
      DifferentiableAt ℂ (fun s : ℂ => 3 * s * (s + 1) * (s + 2) / 80) s).fun_mul
      (hp c hc (fun s => -s - 3) (by fun_prop))
    exact ((h1.add h2).add h3).sub h4
  refine DifferentiableAt.add (DifferentiableAt.fun_sum fun k _ => ?_)
    ((ht _ (by positivity)).sub (ht _ (by positivity)))
  exact (hp _ (by positivity) (fun s => -s) (by fun_prop)).sub
    (hp _ (by positivity) (fun s => -s) (by fun_prop))

/-- Equation (11): Cauchy's estimate for the value and the first two derivatives. -/
theorem cauchy_errors : ‖Lchi s₀ - emSum 32 s₀‖ < 1 / 100000 ∧
    ‖deriv Lchi s₀ - deriv (emSum 32) s₀‖ < 4 / 100000 ∧
    ‖iteratedDeriv 2 Lchi s₀ - iteratedDeriv 2 (emSum 32) s₀‖ < 32 / 100000 := by
  have hne : ∀ z ∈ closedBall s₀ (1 / 4), z ≠ 1 := by
    rintro z hz rfl
    have h2 : (1 : ℂ) - s₀ = -(8 * I) := by rw [s₀]; ring
    rw [mem_closedBall, dist_eq_norm, h2, norm_neg] at hz; norm_num at hz
  have hd : DiffContOnCl ℂ (fun z => Lchi z - emSum 32 z) (ball s₀ (1 / 4)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num)]
    intro z hz
    exact ((differentiable_Lchi z).sub
      (differentiableAt_emSum 32 (hne z hz))).differentiableWithinAt
  have hb : ∀ z ∈ sphere s₀ (1 / 4), ‖Lchi z - emSum 32 z‖ ≤ 44 / (5 * 97 ^ 3) := by
    intro z hz
    rw [mem_sphere, dist_eq_norm] at hz
    exact (norm_Lchi_sub_em_lt hz.le).1.le
  have hU : AnalyticAt ℂ (emSum 32) s₀ := by
    have : DifferentiableOn ℂ (emSum 32) (ball s₀ (1 / 4)) := fun z hz =>
      (differentiableAt_emSum 32 (hne z (ball_subset_closedBall hz))).differentiableWithinAt
    exact this.analyticAt (ball_mem_nhds _ (by norm_num))
  have hj := (HasJet.of_analytic (differentiable_Lchi.analyticAt s₀)).sub (HasJet.of_analytic hU)
  refine ⟨?_, ?_, ?_⟩
  · have := norm_Lchi_sub_em_lt (s := s₀) (by simp)
    linarith [this.1, this.2]
  · have := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1 (by norm_num) hd hb
    rw [iteratedDeriv_one, hj.deriv_one] at this
    refine this.trans_lt ?_
    norm_num
  · have := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 (by norm_num) hd hb
    rw [hj.deriv_two] at this
    refine this.trans_lt ?_
    norm_num

end ChaudharyKhmiriMazhouda
