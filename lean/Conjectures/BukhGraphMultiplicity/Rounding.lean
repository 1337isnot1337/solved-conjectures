import Conjectures.BukhGraphMultiplicity.Concentration
import Conjectures.BukhGraphMultiplicity.Spectral
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Asymptotics.Defs

/-!
# Rounding the diagonal

If an integer matrix is the sum of a bounded matrix `G` and a matrix of small rank, then most
diagonal entries of `G` are close to integers.
-/

namespace BukhGraphMultiplicity

open Matrix Finset

/-- The distance from a real number to the nearest integer. -/
noncomputable def nd (a : ℝ) : ℝ := |a - round a|

theorem nd_nonneg (a : ℝ) : 0 ≤ nd a := abs_nonneg _

theorem nd_le (a : ℝ) (z : ℤ) : nd a ≤ |a - z| := round_le a z

theorem nd_sub_le (a b : ℝ) : nd (a - b) ≤ nd a + nd b := by
  refine (nd_le _ (round a - round b)).trans ?_
  rw [show a - b - ((round a - round b : ℤ) : ℝ) = (a - round a) - (b - round b) by
    push_cast; ring]
  exact abs_sub _ _

theorem nd_neg (a : ℝ) : nd (-a) = nd a := by
  have key : ∀ b, nd (-b) ≤ nd b := fun b => by
    refine (nd_le _ (-round b)).trans (le_of_eq ?_)
    rw [nd, ← abs_neg]; congr 1; push_cast; ring
  exact le_antisymm (key a) (by simpa using key (-a))

theorem sum_sq_mulVec {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq κ] {V : Matrix n κ ℝ}
    (hV : Vᵀ * V = 1) (y : κ → ℝ) : ∑ i, (V *ᵥ y) i ^ 2 = ∑ i, y i ^ 2 := by
  have : V *ᵥ y ⬝ᵥ V *ᵥ y = y ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hV, one_mulVec]
  simpa [dotProduct, pow_two] using this

/-- A binary vector as a real vector. -/
def bv {n : ℕ} (x : Fin n → Bool) : Fin n → ℝ := fun i => if x i then 1 else 0

theorem sum_sq_bv_sub {n : ℕ} (x y : Fin n → Bool) :
    ∑ i, (bv x - bv y) i ^ 2 = hammingDist x y := by
  rw [hammingDist, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [bv, Pi.sub_apply]
  cases x i <;> cases y i <;> simp

/-- **The rounding lemma**, in quantitative form. The matrix of small rank is written as `V * W`,
where `V` has orthonormal columns. -/
theorem rounding {n : ℕ} (hn : 0 < n) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {G : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin n) κ ℝ} {W : Matrix κ (Fin n) ℝ}
    {A : Matrix (Fin n) (Fin n) ℤ} (hV : Vᵀ * V = 1)
    (hA : A.map (Int.cast : ℤ → ℝ) = G + V * W) {C B : ℝ}
    (hG : ∀ y : Fin n → ℝ, ∑ i, (G *ᵥ y) i ^ 2 ≤ C ^ 2 * ∑ i, y i ^ 2)
    (hB : 0 ≤ B) (hW : ∀ x k, |(W *ᵥ bv x) k| ≤ B * √n) :
    ∃ a : ℝ, 0 ≤ a ∧ 2 * a ^ 2 ≤ n * (Fintype.card κ * Real.log (2 * n * B + 3)) ∧
      ∑ i, nd (G i i) ^ 2 ≤ 8 + 8 * C ^ 2 * a := by
  classical
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hrt : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (by positivity)
  have hrt0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hκ : (Fintype.card κ : ℝ) ≤ n := by
    have hinj : Function.Injective V.mulVecLin := fun a b hab => by
      have := congrArg (fun z => Vᵀ *ᵥ z) hab
      simpa [mulVec_mulVec, hV] using this
    have := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] at this
    exact_mod_cast this
  set c : (Fin n → Bool) → κ → ℝ := fun x => W *ᵥ bv x with hc
  set M : ℕ := ⌈(n : ℝ) * B⌉₊ with hM
  have hM1 : (n : ℝ) * B ≤ M := Nat.le_ceil _
  have hM2 : (M : ℝ) < n * B + 1 := Nat.ceil_lt_add_one (by positivity)
  let cell : (Fin n → Bool) → κ → ℤ := fun x k => ⌊√n * c x k⌋
  let T : Finset (κ → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(M : ℤ)) M
  have hT : (#T : ℝ) = (2 * M + 1 : ℝ) ^ Fintype.card κ := by
    have : #T = (2 * M + 1) ^ Fintype.card κ := by
      rw [Fintype.card_piFinset]
      simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ]
      congr 1; omega
    rw [this]; push_cast; rfl
  have hmaps : ∀ x ∈ (univ : Finset (Fin n → Bool)), cell x ∈ T := fun x _ => by
    rw [Fintype.mem_piFinset]
    intro k
    have h1 := abs_le.1 (hW x k)
    have h2 : √(n : ℝ) * (B * √n) ≤ M := by
      calc _ = √(n : ℝ) * √n * B := by ring
        _ ≤ M := by rw [hrt]; exact hM1
    rw [Finset.mem_Icc]
    constructor
    · refine Int.le_floor.2 ?_
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h1.1 hrt0.le]
    · refine Int.floor_le_iff.2 ?_
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h1.2 hrt0.le]
  have hTpos : (0 : ℝ) < #T := by rw [hT]; positivity
  obtain ⟨t, -, ht⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps
    (Finset.card_pos.1 (by exact_mod_cast hTpos)) (b := (2 : ℝ) ^ n / #T) (by
      rw [nsmul_eq_mul, mul_div_cancel₀ _ hTpos.ne']; simp)
  set F : Finset (Fin n → Bool) := univ.filter fun x => cell x = t with hF
  have hFpos : (0 : ℝ) < #F := lt_of_lt_of_le (by positivity) ht
  have hFne : F.Nonempty := Finset.card_pos.1 (by exact_mod_cast hFpos)
  obtain ⟨x₀, hx₀⟩ := hFne
  set z := (V * W) *ᵥ bv x₀ with hz
  have hclose : ∀ y ∈ F, ∑ i, ((V * W) *ᵥ bv y - z) i ^ 2 ≤ 1 := fun y hy => by
    have h1 : (V * W) *ᵥ bv y - z = V *ᵥ (c y - c x₀) := by
      rw [hz, mulVec_sub, ← mulVec_mulVec, ← mulVec_mulVec]
    rw [h1, sum_sq_mulVec hV]
    calc ∑ k, (c y - c x₀) k ^ 2 ≤ ∑ _k : κ, 1 / (n : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h3 : cell y k = cell x₀ k := by
            rw [(mem_filter.1 hy).2, (mem_filter.1 hx₀).2]
          have h4 := Int.abs_sub_lt_one_of_floor_eq_floor h3
          have h5 : (√(n : ℝ) * c y k - √n * c x₀ k) ^ 2 ≤ 1 := by
            rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h4.le
          rw [le_div_iff₀ (by positivity), Pi.sub_apply]
          calc (c y k - c x₀ k) ^ 2 * n = (c y k - c x₀ k) ^ 2 * (√(n : ℝ) * √n) := by rw [hrt]
            _ = (√(n : ℝ) * c y k - √n * c x₀ k) ^ 2 := by ring
            _ ≤ 1 := h5
      _ = Fintype.card κ / n := by simp [div_eq_mul_inv]
      _ ≤ 1 := by rw [div_le_one (by positivity)]; exact hκ
  set dist := distTo F ⟨x₀, hx₀⟩ with hdist
  set a := (∑ x, (dist x : ℝ)) / 2 ^ n with ha
  have ha2 : 2 * a ^ 2 ≤ n * Real.log #T :=
    mean_dist_sq_le hn F ⟨x₀, hx₀⟩ hTpos (by rwa [div_le_iff₀ hTpos, mul_comm] at ht)
  refine ⟨a, by positivity, ha2.trans ?_, ?_⟩
  · rw [hT, Real.log_pow]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) ?_) (by positivity)) (by positivity)
    linarith
  set v : (Fin n → Bool) → Fin n → ℝ := fun x i => (G *ᵥ bv x) i + z i with hv
  have hup : ∀ x, ∑ i, nd (v x i) ^ 2 ≤ 2 + 2 * C ^ 2 * dist x := fun x => by
    obtain ⟨y, hy, hxy⟩ := exists_distTo F ⟨x₀, hx₀⟩ x
    have h1 : ∀ i, nd (v x i) ^ 2 ≤
        2 * (G *ᵥ (bv x - bv y)) i ^ 2 + 2 * ((V * W) *ᵥ bv y - z) i ^ 2 := fun i => by
      have h2 : (((A *ᵥ fun j => if y j then 1 else 0) i : ℤ) : ℝ) =
          (G *ᵥ bv y) i + ((V * W) *ᵥ bv y) i := by
        rw [← Pi.add_apply, ← add_mulVec, ← hA]
        simp only [mulVec, dotProduct, bv, map_apply]
        push_cast; rfl
      have h3 := nd_le (v x i) ((A *ᵥ fun j => if y j then 1 else 0) i)
      rw [h2] at h3
      have h4 : v x i - ((G *ᵥ bv y) i + ((V * W) *ᵥ bv y) i) =
          (G *ᵥ (bv x - bv y)) i - ((V * W) *ᵥ bv y - z) i := by
        rw [mulVec_sub]; simp only [hv, Pi.sub_apply]; ring
      rw [h4] at h3
      have h5 := pow_le_pow_left₀ (nd_nonneg _) h3 2
      rw [sq_abs] at h5
      nlinarith [sq_nonneg ((G *ᵥ (bv x - bv y)) i + ((V * W) *ᵥ bv y - z) i)]
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h6 := hG (bv x - bv y)
    rw [sum_sq_bv_sub] at h6
    rw [hdist, hxy]
    linarith [hclose y hy]
  have hlow : ∀ i, 2 ^ n * nd (G i i) ^ 2 ≤ 4 * ∑ x, nd (v x i) ^ 2 := fun i => by
    have hinv : Function.Involutive (flip (n := n) i) := flip_flip i
    have h1 : ∑ x, nd (v (flip i x) i) ^ 2 = ∑ x, nd (v x i) ^ 2 :=
      Equiv.sum_comp hinv.toPerm fun x => nd (v x i) ^ 2
    have h2 : ∀ x, nd (G i i) ≤ nd (v (flip i x) i) + nd (v x i) := fun x => by
      have h3 : v (flip i x) i - v x i = if x i then -G i i else G i i := by
        have h4 : bv (flip i x) - bv x = Pi.single i (if x i then -1 else 1) := by
          funext j
          by_cases hj : j = i
          · subst hj
            simp only [bv, flip, Pi.sub_apply, Function.update_self, Pi.single_eq_same]
            cases x j <;> simp
          · simp only [bv, flip, Pi.sub_apply, Function.update_of_ne hj, Pi.single_eq_of_ne hj,
              sub_self]
        have h5 : v (flip i x) i - v x i = (G *ᵥ (bv (flip i x) - bv x)) i := by
          rw [mulVec_sub]; simp only [hv, Pi.sub_apply]; ring
        rw [h5, h4, mulVec_single]
        split_ifs <;> simp
      have h6 := nd_sub_le (v (flip i x) i) (v x i)
      rw [h3] at h6
      split_ifs at h6
      · rwa [nd_neg] at h6
      · exact h6
    have h3 : ∑ _x : Fin n → Bool, nd (G i i) ^ 2 ≤
        ∑ x, (2 * nd (v (flip i x) i) ^ 2 + 2 * nd (v x i) ^ 2) :=
      Finset.sum_le_sum fun x _ => by
        have := pow_le_pow_left₀ (nd_nonneg _) (h2 x) 2
        nlinarith [sq_nonneg (nd (v (flip i x) i) - nd (v x i))]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1] at h3
    simp at h3
    linarith
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  refine le_of_mul_le_mul_left ?_ h2n
  calc 2 ^ n * ∑ i, nd (G i i) ^ 2 ≤ ∑ i, 4 * ∑ x, nd (v x i) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hlow i
    _ = 4 * ∑ x, ∑ i, nd (v x i) ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 4 * ∑ x, (2 + 2 * C ^ 2 * dist x) := by gcongr with x _; exact hup x
    _ = 2 ^ n * (8 + 8 * C ^ 2 * a) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ha]
        simp; field_simp; ring

theorem sum_sq_bv_le {n : ℕ} (x : Fin n → Bool) : ∑ i, bv x i ^ 2 ≤ n := by
  calc ∑ i, bv x i ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => by simp only [bv]; split_ifs <;> simp
    _ = n := by simp

/-- A real matrix is `V * W`, where `V` has orthonormal columns, as many as the rank. -/
theorem exists_orthonormal_factor {n : Type*} [Fintype n] [DecidableEq n] (R : Matrix n n ℝ) :
    ∃ (V : Matrix n (Fin R.rank) ℝ) (W : Matrix (Fin R.rank) n ℝ), Vᵀ * V = 1 ∧ R = V * W := by
  let S : Submodule ℝ (EuclideanSpace ℝ n) := LinearMap.range (toEuclideanLin R)
  have hS : Module.finrank ℝ S = R.rank := by
    rw [Matrix.rank_eq_finrank_range_toLin R (EuclideanSpace.basisFun n ℝ).toBasis
      (EuclideanSpace.basisFun n ℝ).toBasis]
    rfl
  let b := (stdOrthonormalBasis ℝ S).reindex (finCongr hS)
  refine ⟨Matrix.of fun i k => (b k : EuclideanSpace ℝ n) i,
    Matrix.of fun k j => inner ℝ (b k) (⟨toEuclideanLin R (EuclideanSpace.single j 1), _, rfl⟩ : S),
    ?_, ?_⟩
  · ext k l
    have h := (orthonormal_iff_ite.1 b.orthonormal) k l
    rw [Submodule.coe_inner, PiLp.inner_apply] at h
    rw [Matrix.mul_apply, Matrix.one_apply, ← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_eq_re_inner, RCLike.inner_apply]
    simp only [transpose_apply, Matrix.of_apply, conj_trivial, RCLike.re_to_real]
    exact mul_comm _ _
  · ext i j
    have h := congrArg (fun z : S => (z : EuclideanSpace ℝ n) i)
      (b.sum_repr' ⟨toEuclideanLin R (EuclideanSpace.single j 1), _, rfl⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    rw [Matrix.mul_apply]
    have h2 : toEuclideanLin R (EuclideanSpace.single j 1) i = R i j := by
      change (R *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) i = R i j
      simp
    rw [← h2, ← h]
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.of_apply, PiLp.smul_apply, smul_eq_mul]
    exact mul_comm _ _

open scoped Matrix.Norms.L2Operator in
theorem sum_sq_mulVec_le {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) (y : n → ℝ) :
    ∑ i, (M *ᵥ y) i ^ 2 ≤ ‖M‖ ^ 2 * ∑ i, y i ^ 2 := by
  have h := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 y)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  simpa using h2

open scoped Matrix.Norms.L2Operator in
/-- **The rounding lemma of the deficit note.** Let `G t + R t` be integer matrices of orders
`n t → ∞`, with the Euclidean operator norms of `G t` bounded and `R t` of rank at most `s t`. If
`s log (2 + n ‖R‖) = o(n)`, then the squared distances of the diagonal entries of `G t` to the
nearest integers have sum `o(n)`. -/
theorem rounding_isLittleO {n s : ℕ → ℕ} (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    {G R : ∀ t, Matrix (Fin (n t)) (Fin (n t)) ℝ} {C : ℝ}
    (hA : ∀ t, ∃ A : Matrix (Fin (n t)) (Fin (n t)) ℤ, A.map (Int.cast : ℤ → ℝ) = G t + R t)
    (hG : ∀ t, ‖G t‖ ≤ C) (hR : ∀ t, (R t).rank ≤ s t)
    (hs : (fun t => (s t : ℝ) * Real.log (2 + n t * ‖R t‖)) =o[Filter.atTop]
      fun t => (n t : ℝ)) :
    (fun t => ∑ i, nd (G t i i) ^ 2) =o[Filter.atTop] fun t => (n t : ℝ) := by
  rw [Asymptotics.isLittleO_iff] at hs ⊢
  intro ε hε
  have hδ : 0 < (ε / (16 * (C ^ 2 + 1))) ^ 2 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (16 / ε)
  filter_upwards [hs hδ, hn.eventually_ge_atTop (N + 1)] with t ht hNt
  have hn0 : 0 < n t := by omega
  have hnR : (0 : ℝ) < n t := by exact_mod_cast hn0
  have hNn : 16 / ε ≤ n t := hN.trans (by exact_mod_cast (by omega : N ≤ n t))
  obtain ⟨A, hAt⟩ := hA t
  obtain ⟨V, W, hV, hVW⟩ := exists_orthonormal_factor (R t)
  have hlog : 0 ≤ Real.log (2 + n t * ‖R t‖) :=
    Real.log_nonneg (by nlinarith [mul_nonneg hnR.le (norm_nonneg (R t))])
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hnR.le] at ht
  obtain ⟨a, ha0, ha1, ha2⟩ := rounding hn0 hV (hAt.trans (congrArg (G t + ·) hVW)) (C := C) (B := ‖R t‖)
    (fun y => (sum_sq_mulVec_le (G t) y).trans (by
      gcongr
      · exact hG t)) (norm_nonneg _) (fun x k => by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      calc (W *ᵥ bv x) k ^ 2 ≤ ∑ l, (W *ᵥ bv x) l ^ 2 :=
            Finset.single_le_sum (f := fun l => (W *ᵥ bv x) l ^ 2) (fun _ _ => sq_nonneg _)
              (mem_univ k)
        _ = ∑ i, (R t *ᵥ bv x) i ^ 2 := by
            rw [← sum_sq_mulVec hV, mulVec_mulVec, ← hVW]
        _ ≤ ‖R t‖ ^ 2 * n t := (sum_sq_mulVec_le _ _).trans (by gcongr; exact sum_sq_bv_le x)
        _ = (‖R t‖ * √(n t : ℝ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hnR.le])
  rw [Fintype.card_fin] at ha1
  have h1 : Real.log (2 * n t * ‖R t‖ + 3) ≤ 2 * Real.log (2 + n t * ‖R t‖) := by
    have h0 : 0 ≤ n t * ‖R t‖ := mul_nonneg hnR.le (norm_nonneg _)
    have h2 : Real.log ((2 + n t * ‖R t‖) ^ 2) = 2 * Real.log (2 + n t * ‖R t‖) := by
      rw [Real.log_pow]; norm_num
    rw [← h2]
    exact Real.log_le_log (by nlinarith) (by nlinarith)
  have h2 : ((R t).rank : ℝ) * Real.log (2 * n t * ‖R t‖ + 3) ≤
      2 * ((ε / (16 * (C ^ 2 + 1))) ^ 2 * n t) := by
    calc ((R t).rank : ℝ) * Real.log (2 * n t * ‖R t‖ + 3)
        ≤ s t * (2 * Real.log (2 + n t * ‖R t‖)) := by
          have h3 : ((R t).rank : ℝ) ≤ s t := by exact_mod_cast hR t
          exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
            (mul_le_mul_of_nonneg_right h3 (by positivity))
      _ ≤ _ := by linarith
  have h3 : a ≤ ε / (16 * (C ^ 2 + 1)) * n t := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left h2 hnR.le
    rw [mul_pow]
    nlinarith
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _), Real.norm_of_nonneg hnR.le]
  refine ha2.trans ?_
  have h4 : (8 : ℝ) ≤ ε / 2 * n t := by
    rw [div_le_iff₀ hε] at hNn; linarith
  have h5 : 8 * C ^ 2 * a ≤ ε / 2 * n t := by
    calc 8 * C ^ 2 * a ≤ 8 * (C ^ 2 + 1) * (ε / (16 * (C ^ 2 + 1)) * n t) :=
          mul_le_mul (by linarith) h3 ha0 (by positivity)
      _ = ε / 2 * n t := by field_simp; ring
  linarith

end BukhGraphMultiplicity
