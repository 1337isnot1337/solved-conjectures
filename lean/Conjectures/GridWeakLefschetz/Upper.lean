import Conjectures.GridWeakLefschetz.Shift
import Conjectures.GridWeakLefschetz.Dimension
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots

/-!
# Upper bounds by restriction to the lines of the grid

The ring `K[X][Y]` consists of polynomials in the outer variable `x` with coefficients that are
polynomials in the inner variable `y`.
-/

namespace GridWeakLefschetz

open Polynomial Module
open scoped Polynomial.Bivariate

universe u

variable {K : Type u} [Field K]

/-- The value of `G` at the point `(x0 + t ξ, y0 + t)`, as a polynomial in `t` over `K[ξ]`. -/
noncomputable def germ (x0 y0 : K) : K[X][Y] →ₐ[K] K[X][Y] :=
  aevalAeval (C (C y0) + Y) (C (C x0) + C X * Y)

theorem germ_Y (x0 y0 : K) : germ x0 y0 Y = C (C x0) + C X * Y := by
  rw [germ, aevalAeval_Y]

theorem germ_CX (x0 y0 : K) : germ x0 y0 (C X) = C (C y0) + Y := by
  rw [germ, aevalAeval_X]

theorem germ_CC (x0 y0 c : K) : germ x0 y0 (C (C c)) = C (C c) := by
  simp [germ]

/-- `G` vanishes to order `n` at `(x0, y0)`. -/
def VanishAt (x0 y0 : K) (n : ℕ) (G : K[X][Y]) : Prop := (Y : K[X][Y]) ^ n ∣ germ x0 y0 G

theorem aevalAeval_X_C (c : K) (G : K[X][Y]) :
    aevalAeval (X : K[X]) (C c) G = G.eval (C c) := by
  have : (aevalAeval (X : K[X]) (C c) : K[X][Y] →ₐ[K] K[X]) =
      (Polynomial.aeval (C c) : K[X][Y] →ₐ[K[X]] K[X]).restrictScalars K := by
    ext
    · simp
    · simp
  rw [this]
  exact (coe_aeval_eq_eval (C c : K[X])).symm ▸ rfl

theorem VanishAt.eval_dvd {x0 y0 : K} {n : ℕ} {G : K[X][Y]} (h : VanishAt x0 y0 n G) :
    (X - C y0) ^ n ∣ G.eval (C x0) := by
  -- Specialize the direction to `ξ = 0` and substitute `t = y - y0`.
  have h1 := _root_.map_dvd (aevalAeval (0 : K[X]) (X - C y0)) h
  rw [map_pow, aevalAeval_Y] at h1
  convert h1 using 1
  have : ((aevalAeval (0 : K[X]) (X - C y0)).comp (germ x0 y0)) = aevalAeval (X : K[X]) (C x0) := by
    ext
    · simp [germ_CX]
    · simp [germ_Y]
  have h2 := DFunLike.congr_fun this G
  rw [AlgHom.comp_apply] at h2
  rw [h2, aevalAeval_X_C]

theorem VanishAt.of_X_sub_mul {x0 y0 : K} {n : ℕ} {G : K[X][Y]}
    (h : VanishAt x0 y0 n ((Y - C (C x0)) * G)) : VanishAt x0 y0 (n - 1) G := by
  unfold VanishAt at h ⊢
  rcases n with _ | n
  · simp
  · rw [map_mul, map_sub, germ_Y, germ_CC, add_sub_cancel_left, pow_succ,
      mul_comm (C X : K[X][Y]), mul_assoc, mul_comm _ (Y : K[X][Y]),
      mul_dvd_mul_iff_left X_ne_zero] at h
    exact (Polynomial.prime_X.pow_dvd_of_dvd_mul_left n (by
      rw [X_dvd_iff, coeff_C_zero]; exact X_ne_zero) h)

theorem VanishAt.of_mul_of_ne {x0 y0 : K} {n : ℕ} {G H : K[X][Y]}
    (h : VanishAt x0 y0 n (H * G)) (hH : (germ x0 y0 H).coeff 0 ≠ 0) : VanishAt x0 y0 n G := by
  unfold VanishAt at h ⊢
  rw [map_mul] at h
  exact Polynomial.prime_X.pow_dvd_of_dvd_mul_left n (by rwa [X_dvd_iff]) h

theorem germ_X_sub_coeff (x0 y0 x1 : K) : (germ x0 y0 (Y - C (C x1))).coeff 0 = C (x0 - x1) := by
  rw [map_sub, germ_Y, germ_CC]
  simp

theorem germ_C_X_sub_coeff (x0 y0 x1 : K) :
    (germ x0 y0 (C (X - C x1))).coeff 0 = C (y0 - x1) := by
  rw [C_sub, map_sub, germ_CX, germ_CC]
  simp

/-- Polynomials of degree less than `N` in `x` and less than `n` in `y`. -/
noncomputable def box (K : Type u) [Field K] (N n : ℕ) : Submodule K K[X][Y] where
  carrier := {G | (∀ k, G.coeff k ∈ degreeLT K n) ∧ ∀ k, N ≤ k → G.coeff k = 0}
  zero_mem' := ⟨fun k => by simp, fun k _ => by simp⟩
  add_mem' := fun ha hb => ⟨fun k => by rw [coeff_add]; exact add_mem (ha.1 k) (hb.1 k),
    fun k hk => by rw [coeff_add, ha.2 k hk, hb.2 k hk, add_zero]⟩
  smul_mem' := fun c G h => ⟨fun k => by rw [coeff_smul]; exact Submodule.smul_mem _ c (h.1 k),
    fun k hk => by rw [coeff_smul, h.2 k hk, smul_zero]⟩

theorem eval_mem_degreeLT {N n : ℕ} {G : K[X][Y]} (h : G ∈ box K N n) (c : K) :
    G.eval (C c) ∈ degreeLT K n := by
  rw [eval_eq_sum_range]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [← C_pow, mul_comm, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (h.1 k)

theorem box_of_mul {N n : ℕ} {G : K[X][Y]} {c : K} (h : (Y - C (C c)) * G ∈ box K (N + 1) n) :
    G ∈ box K N n := by
  have hz : ∀ k, N ≤ k → G.coeff k = 0 := by
    by_cases h0 : G = 0
    · simp [h0]
    have h1 : ((Y - C (C c)) * G).natDegree = 1 + G.natDegree := by
      rw [natDegree_mul (X_sub_C_ne_zero _) h0, natDegree_X_sub_C]
    have h2 : ((Y - C (C c)) * G).natDegree < N + 1 := by
      by_contra h3
      have := h.2 _ (not_lt.1 h3)
      rw [coeff_natDegree, leadingCoeff_eq_zero] at this
      exact mul_ne_zero (X_sub_C_ne_zero _) h0 this
    intro k hk
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨?_, hz⟩
  have key : ∀ m k, N ≤ k + m → G.coeff k ∈ degreeLT K n := by
    intro m
    induction m with
    | zero => intro k hk; rw [hz k hk]; exact Submodule.zero_mem _
    | succ m ih =>
      intro k hk
      have h1 := h.1 (k + 1)
      rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, ← smul_eq_C_mul] at h1
      have h2 := Submodule.add_mem _ h1 (Submodule.smul_mem _ c (ih (k + 1) (by omega)))
      rwa [sub_add_cancel] at h2
  exact fun k => key N k (by omega)

/-- Polynomials in one variable of degree less than `n` that vanish to order `μ` at the `y j`. -/
noncomputable def lineSpace {b : ℕ} (y : Fin b → K) (μ n : ℕ) : Submodule K K[X] :=
  degreeLT K n ⊓ ((Ideal.span {(∏ j, (X - C (y j))) ^ μ}).restrictScalars K)

theorem mem_lineSpace {b : ℕ} {y : Fin b → K} {μ n : ℕ} {g : K[X]} :
    g ∈ lineSpace y μ n ↔ g ∈ degreeLT K n ∧ (∏ j, (X - C (y j))) ^ μ ∣ g := by
  rw [lineSpace, Submodule.mem_inf, Submodule.restrictScalars_mem, Ideal.mem_span_singleton]

theorem natDegree_prod_pow {b : ℕ} (y : Fin b → K) (μ : ℕ) :
    ((∏ j, (X - C (y j))) ^ μ).natDegree = b * μ := by
  rw [natDegree_pow, natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _]
  simp [mul_comm]

theorem prod_pow_ne_zero {b : ℕ} (y : Fin b → K) (μ : ℕ) : (∏ j, (X - C (y j))) ^ μ ≠ 0 :=
  pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun _ _ => X_sub_C_ne_zero _)

/-- `lineSpace` consists of the multiples of the product. -/
theorem lineSpace_eq {b : ℕ} (y : Fin b → K) (μ n : ℕ) :
    lineSpace y μ n = (degreeLT K (n - b * μ)).map
      (LinearMap.mulLeft K ((∏ j, (X - C (y j))) ^ μ)) := by
  ext g
  rw [mem_lineSpace, Submodule.mem_map]
  constructor
  · rintro ⟨h1, g', rfl⟩
    refine ⟨g', ?_, rfl⟩
    by_cases h0 : g' = 0
    · rw [h0]; exact Submodule.zero_mem _
    rw [mem_degreeLT, degree_eq_natDegree h0]
    rw [mem_degreeLT, degree_eq_natDegree (mul_ne_zero (prod_pow_ne_zero y μ) h0),
      natDegree_mul (prod_pow_ne_zero y μ) h0, natDegree_prod_pow] at h1
    have := Nat.cast_lt.1 h1
    exact Nat.cast_lt.2 (by omega)
  · rintro ⟨g', h, rfl⟩
    refine ⟨?_, dvd_mul_right _ _⟩
    by_cases h0 : g' = 0
    · rw [h0, map_zero]; exact Submodule.zero_mem _
    rw [mem_degreeLT, degree_eq_natDegree h0] at h
    have := Nat.cast_lt.1 h
    rw [LinearMap.mulLeft_apply, mem_degreeLT,
      degree_eq_natDegree (mul_ne_zero (prod_pow_ne_zero y μ) h0),
      natDegree_mul (prod_pow_ne_zero y μ) h0, natDegree_prod_pow]
    exact Nat.cast_lt.2 (by omega)

theorem rank_lineSpace {b : ℕ} (y : Fin b → K) (μ n : ℕ) :
    Module.rank K (lineSpace y μ n) = ((n - b * μ : ℕ) : Cardinal) := by
  rw [lineSpace_eq, ← LinearEquiv.rank_eq (Submodule.equivMapOfInjective
    (LinearMap.mulLeft K ((∏ j, (X - C (y j))) ^ μ))
    (mul_right_injective₀ (prod_pow_ne_zero y μ)) _), rank_degreeLT]

theorem prod_pow_dvd {b : ℕ} {y : Fin b → K} (hy : Function.Injective y) {μ : ℕ} {g : K[X]}
    (h : ∀ j, (X - C (y j)) ^ μ ∣ g) : (∏ j, (X - C (y j))) ^ μ ∣ g := by
  rw [← Finset.prod_pow]
  exact Finset.prod_dvd_of_coprime
    (fun i _ j _ hij => ((pairwise_coprime_X_sub_C hy) hij).pow) fun j _ => h j

section Bounds

variable {a b : ℕ} (x : Fin a → K) (y : Fin b → K)

/-- Polynomials in a box that vanish to order `μ i` at the points `(x i, y j)`. -/
noncomputable def multSpace (μ : Fin a → ℕ) (N n : ℕ) : Submodule K K[X][Y] where
  carrier := {G | G ∈ box K N n ∧ ∀ i j, VanishAt (x i) (y j) (μ i) G}
  zero_mem' := ⟨Submodule.zero_mem _, fun i j => by simp [VanishAt]⟩
  add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, fun i j => by
    unfold VanishAt; rw [map_add]; exact dvd_add (ha.2 i j) (hb.2 i j)⟩
  smul_mem' := fun c G h => ⟨Submodule.smul_mem _ c h.1, fun i j => by
    unfold VanishAt
    rw [map_smul]
    rw [Algebra.smul_def]
    exact (h.2 i j).mul_left _⟩

/-- The symmetric members of `multSpace`. -/
noncomputable def symSpace (μ : Fin a → ℕ) (N : ℕ) : Submodule K K[X][Y] :=
  multSpace x y μ N N ⊓ LinearMap.ker
    ((Bivariate.swap (R := K)).toLinearMap - LinearMap.id)

theorem mem_symSpace {μ : Fin a → ℕ} {N : ℕ} {G : K[X][Y]} :
    G ∈ symSpace x y μ N ↔ G ∈ multSpace x y μ N N ∧ Bivariate.swap G = G := by
  rw [symSpace, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  rfl

variable {x y}

theorem multSpace_step (hx : Function.Injective x) {μ : Fin a → ℕ} (i : Fin a)
    {G : K[X][Y]} (h : ∀ i' j, VanishAt (x i') (y j) (μ i') ((Y - C (C (x i))) * G)) (i' : Fin a)
    (j : Fin b) : VanishAt (x i') (y j) (Function.update μ i (μ i - 1) i') G := by
  by_cases hi : i' = i
  · subst hi
    rw [Function.update_self]
    exact (h i' j).of_X_sub_mul
  · rw [Function.update_of_ne hi]
    refine (h i' j).of_mul_of_ne ?_
    rw [germ_X_sub_coeff, Ne, C_eq_zero, sub_eq_zero]
    exact fun h => hi (hx h)

/-- The restriction of `G` to the line `x = c`. -/
noncomputable def restrictLine (c : K) : K[X][Y] →ₗ[K] K[X] :=
  ((Polynomial.aeval (C c) : K[X][Y] →ₐ[K[X]] K[X]).restrictScalars K).toLinearMap

theorem restrictLine_apply (c : K) (G : K[X][Y]) : restrictLine c G = G.eval (C c) := by
  change Polynomial.aeval (C c) G = _
  rw [coe_aeval_eq_eval]

theorem restrictLine_mem (hy : Function.Injective y) {μ : Fin a → ℕ} {N n : ℕ} (i : Fin a)
    {G : K[X][Y]} (h : G ∈ multSpace x y μ N n) : restrictLine (x i) G ∈ lineSpace y (μ i) n := by
  rw [restrictLine_apply, mem_lineSpace]
  exact ⟨eval_mem_degreeLT h.1 _, prod_pow_dvd hy fun j => (h.2 i j).eval_dvd⟩

theorem rank_multSpace_succ (hx : Function.Injective x) (hy : Function.Injective y)
    (μ : Fin a → ℕ) (N n : ℕ) (i : Fin a) :
    Module.rank K (multSpace x y μ (N + 1) n) ≤ ((n - b * μ i : ℕ) : Cardinal) +
      Module.rank K (multSpace x y (Function.update μ i (μ i - 1)) N n) := by
  rw [← rank_lineSpace y (μ i) n]
  refine rank_le_add (restrictLine (x i)) (LinearMap.mulLeft K (Y - C (C (x i))))
    (fun G hG => restrictLine_mem hy i hG) fun G hG h0 => ?_
  rw [restrictLine_apply, ← IsRoot.def, ← dvd_iff_isRoot] at h0
  obtain ⟨G', rfl⟩ := h0
  exact ⟨G', ⟨box_of_mul hG.1, multSpace_step hx i hG.2⟩, rfl⟩

theorem rank_symSpace_succ (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j, x i ≠ y j) (μ : Fin a → ℕ) (N : ℕ) (i : Fin a) :
    Module.rank K (symSpace x y μ (N + 1)) ≤ ((N + 1 - b * μ i : ℕ) : Cardinal) +
      Module.rank K (symSpace x y (Function.update μ i (μ i - 1)) N) := by
  rw [← rank_lineSpace y (μ i) (N + 1)]
  refine rank_le_add (restrictLine (x i))
    (LinearMap.mulLeft K ((Y - C (C (x i))) * C (X - C (x i))))
    (fun G hG => restrictLine_mem hy i hG.1) fun G hG h0 => ?_
  rw [mem_symSpace] at hG
  obtain ⟨hG, hs⟩ := hG
  rw [restrictLine_apply, ← IsRoot.def, ← dvd_iff_isRoot] at h0
  obtain ⟨G1, rfl⟩ := h0
  have e1 : Bivariate.swap (Y - C (C (x i)) : K[X][Y]) = C (X - C (x i)) := by
    rw [map_sub, Bivariate.swap_Y, Bivariate.swap_C_C, C_sub]
  have e2 : Bivariate.swap (C (X - C (x i)) : K[X][Y]) = Y - C (C (x i)) := by
    rw [← e1, Bivariate.swap_swap_apply]
  have hp : Prime (Y - C (C (x i)) : K[X][Y]) := prime_X_sub_C _
  have h1 : (Y - C (C (x i)) : K[X][Y]) ∣ Bivariate.swap G1 := by
    refine (hp.dvd_or_dvd (a := C (X - C (x i))) ?_).resolve_left ?_
    · rw [← e1, ← map_mul, hs]
      exact dvd_mul_right _ _
    · rw [dvd_iff_isRoot, IsRoot.def, eval_C]
      exact X_sub_C_ne_zero _
  obtain ⟨G2, h2⟩ := h1
  have h3 : G1 = C (X - C (x i)) * Bivariate.swap G2 := by
    rw [← Bivariate.swap_swap_apply G1, h2, map_mul, e1]
  subst h3
  have h4 : Bivariate.swap (Bivariate.swap G2) = Bivariate.swap G2 := by
    rw [map_mul, map_mul, e1, e2, mul_left_comm] at hs
    exact mul_left_cancel₀ (mul_ne_zero (X_sub_C_ne_zero _) (C_ne_zero.2 (X_sub_C_ne_zero _)))
      (by rw [mul_assoc, mul_assoc]; exact hs)
  refine ⟨Bivariate.swap G2, ?_, by rw [LinearMap.mulLeft_apply, mul_assoc]⟩
  rw [mem_symSpace]
  refine ⟨⟨?_, fun i' j => ?_⟩, h4⟩
  · have h5 := box_of_mul hG.1
    refine ⟨fun k => ?_, fun k hk => ?_⟩
    · have h6 := h5.1 k
      rw [coeff_C_mul] at h6
      by_cases h0 : (Bivariate.swap G2).coeff k = 0
      · rw [h0]; exact Submodule.zero_mem _
      rw [mem_degreeLT, degree_eq_natDegree (mul_ne_zero (X_sub_C_ne_zero _) h0),
        natDegree_mul (X_sub_C_ne_zero _) h0, natDegree_X_sub_C] at h6
      have := Nat.cast_lt.1 h6
      rw [mem_degreeLT, degree_eq_natDegree h0]
      exact Nat.cast_lt.2 (by omega)
    · have h6 := h5.2 k hk
      rw [coeff_C_mul] at h6
      exact (mul_eq_zero.1 h6).resolve_left (X_sub_C_ne_zero _)
  · refine (multSpace_step hx i hG.2 i' j).of_mul_of_ne ?_
    rw [germ_C_X_sub_coeff, Ne, C_eq_zero, sub_eq_zero]
    exact fun h => hxy i j h.symm

/-- The multiplicities that remain after `k` lines have been removed in cyclic order. -/
def mult (a β k : ℕ) (i : Fin a) : ℕ := β - (k + a - 1 - i) / a

theorem mult_zero (β : ℕ) : mult a β 0 = fun _ => β := by
  funext i
  have := i.2
  rw [mult, Nat.div_eq_of_lt (by omega), Nat.sub_zero]

theorem mult_self (ha : 0 < a) (β k : ℕ) : mult a β k ⟨k % a, Nat.mod_lt _ ha⟩ = β - k / a := by
  have h1 := Nat.div_add_mod k a
  have h2 := Nat.mod_lt k ha
  have : (k + a - 1 - k % a) / a = k / a := by
    rw [show k + a - 1 - k % a = a - 1 + a * (k / a) by omega, Nat.add_mul_div_left _ _ ha,
      Nat.div_eq_of_lt (show a - 1 < a by omega), zero_add]
  rw [mult]
  simp only [this]

theorem mult_succ (ha : 0 < a) (β k : ℕ) :
    Function.update (mult a β k) ⟨k % a, Nat.mod_lt _ ha⟩
      (mult a β k ⟨k % a, Nat.mod_lt _ ha⟩ - 1) = mult a β (k + 1) := by
  have h1 := Nat.div_add_mod k a
  have h2 := Nat.mod_lt k ha
  funext i
  have h3 := i.2
  by_cases hi : i = ⟨k % a, Nat.mod_lt _ ha⟩
  · subst hi
    rw [Function.update_self, mult_self ha, mult]
    have : (k + 1 + a - 1 - k % a) / a = k / a + 1 := by
      rw [show k + 1 + a - 1 - k % a = a * (k / a + 1) by rw [mul_add]; omega,
        Nat.mul_div_cancel_left _ ha]
    simp only [this]
    omega
  · rw [Function.update_of_ne hi, mult, mult]
    have hi' : (i : ℕ) ≠ k % a := fun h => hi (Fin.ext h)
    congr 1
    rcases lt_or_gt_of_ne hi' with h | h
    · rw [show k + a - 1 - i = (k % a - 1 - i) + a * (k / a + 1) by rw [mul_add]; omega,
        show k + 1 + a - 1 - i = (k % a - i) + a * (k / a + 1) by rw [mul_add]; omega,
        Nat.add_mul_div_left _ _ ha, Nat.add_mul_div_left _ _ ha,
        Nat.div_eq_of_lt (show k % a - 1 - i < a by omega),
        Nat.div_eq_of_lt (show k % a - i < a by omega)]
    · rw [show k + a - 1 - i = (k % a + a - 1 - i) + a * (k / a) by omega,
        show k + 1 + a - 1 - i = (k % a + a - i) + a * (k / a) by omega,
        Nat.add_mul_div_left _ _ ha, Nat.add_mul_div_left _ _ ha,
        Nat.div_eq_of_lt (show k % a + a - 1 - i < a by omega),
        Nat.div_eq_of_lt (show k % a + a - i < a by omega)]

theorem box_zero (n : ℕ) : box K 0 n = ⊥ := by
  rw [eq_bot_iff]
  intro G h
  exact ext fun k => by rw [h.2 k (Nat.zero_le _), coeff_zero]

theorem rank_multSpace_mult_le (ha : 0 < a) (hx : Function.Injective x)
    (hy : Function.Injective y) (β n : ℕ) (N k : ℕ) :
    Module.rank K (multSpace x y (mult a β k) N n) ≤
      ((∑ l ∈ Finset.range N, (n - b * (β - (k + l) / a)) : ℕ) : Cardinal) := by
  induction N generalizing k with
  | zero =>
    have : multSpace x y (mult a β k) 0 n = ⊥ :=
      eq_bot_iff.2 fun G h => (box_zero (K := K) n) ▸ h.1
    rw [this]
    simp
  | succ N ih =>
    refine (rank_multSpace_succ hx hy _ N n ⟨k % a, Nat.mod_lt _ ha⟩).trans ?_
    rw [mult_succ ha, mult_self ha, Finset.sum_range_succ', add_comm (Finset.sum _ _), Nat.cast_add]
    refine add_le_add le_rfl ((ih (k + 1)).trans (le_of_eq ?_))
    simp only [add_assoc, add_comm 1]

theorem rank_symSpace_mult_le (ha : 0 < a) (hx : Function.Injective x)
    (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j) (β : ℕ) (N k : ℕ) :
    Module.rank K (symSpace x y (mult a β k) N) ≤
      ((∑ l ∈ Finset.range N, (N - l - b * (β - (k + l) / a)) : ℕ) : Cardinal) := by
  induction N generalizing k with
  | zero =>
    have : symSpace x y (mult a β k) 0 = ⊥ :=
      eq_bot_iff.2 fun G h => (box_zero (K := K) 0) ▸ h.1.1
    rw [this]
    simp
  | succ N ih =>
    refine (rank_symSpace_succ hx hy hxy _ N ⟨k % a, Nat.mod_lt _ ha⟩).trans ?_
    rw [mult_succ ha, mult_self ha, Finset.sum_range_succ', add_comm (Finset.sum _ _), Nat.cast_add]
    refine add_le_add le_rfl ((ih (k + 1)).trans (le_of_eq ?_))
    simp only [add_assoc, add_comm 1, Nat.add_sub_add_right]

/-- The dimension of the space of polynomials in an `N × n` box that vanish to order `β` on the
grid is at most this sum. -/
theorem rank_multSpace_le (ha : 0 < a) (hx : Function.Injective x)
    (hy : Function.Injective y) (β N n : ℕ) :
    Module.rank K (multSpace x y (fun _ => β) N n) ≤
      ((∑ l ∈ Finset.range N, (n - b * (β - l / a)) : ℕ) : Cardinal) := by
  have h := rank_multSpace_mult_le ha hx hy β n N 0
  rw [mult_zero] at h
  simpa only [zero_add] using h

/-- The same bound for symmetric polynomials. -/
theorem rank_symSpace_le (ha : 0 < a) (hx : Function.Injective x)
    (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j) (β N : ℕ) :
    Module.rank K (symSpace x y (fun _ => β) N) ≤
      ((∑ l ∈ Finset.range N, (N - l - b * (β - l / a)) : ℕ) : Cardinal) := by
  have h := rank_symSpace_mult_le ha hx hy hxy β N 0
  rw [mult_zero] at h
  simpa only [zero_add] using h

end Bounds

end GridWeakLefschetz
