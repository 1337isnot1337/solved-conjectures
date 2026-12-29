import Conjectures.GorensteinFourSI.Lifting
import Mathlib.Data.Multiset.Sort

/-!
# Spaces of binary forms

For a space `U` of binary forms of degree `n` the dimensions `a v` of the forms of degree `n - v`
with all multiples of degree `n` in `U` form a convex sequence. Such a sequence is the sum of the
sequences `(q - v)₊` for a multiset of positive integers `q`.
-/

namespace GorensteinFourSI

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Pol)
open ZanelloLevelFirstHalf (mul_mem_pol pol_mul_pol)

/-- A convex sequence of natural numbers that vanishes eventually is a sum of sequences
`(q - v)₊` with positive `q`. -/
theorem exists_profile {a : ℕ → ℕ} {n : ℕ} (hn : ∀ v, n < v → a v = 0)
    (hc : ∀ v, 2 * a (v + 1) ≤ a v + a (v + 2)) :
    ∃ s : Multiset ℕ, (∀ q ∈ s, 1 ≤ q) ∧ ∀ v, a v = (s.map fun q => q - v).sum := by
  classical
  induction h0 : a 0 using Nat.strong_induction_on generalizing a with
  | _ N ih =>
    have hdrop : ∀ v, a (v + 1) ≤ a v := by
      by_contra! h
      obtain ⟨v, hv⟩ := h
      have h1 : ∀ k, a (v + k) < a (v + k + 1) := by
        intro k
        induction k with
        | zero => exact hv
        | succ k ih =>
          have h2 : 2 * a (v + k + 1) ≤ a (v + k) + a (v + k + 1 + 1) := hc (v + k)
          rw [← add_assoc]
          omega
      have := h1 n
      rw [hn (v + n + 1) (by omega)] at this
      omega
    have hex : ∃ q, a q = 0 := ⟨n + 1, hn _ (by omega)⟩
    set q := Nat.find hex with hq
    have hq0 : a q = 0 := Nat.find_spec hex
    have hqmin : ∀ v < q, a v ≠ 0 := fun v hv => Nat.find_min hex hv
    have hmono : ∀ k v, a (v + k) ≤ a v := by
      intro k
      induction k with
      | zero => exact fun v => le_rfl
      | succ k ih => exact fun v => (hdrop (v + k)).trans (ih v)
    have hzero : ∀ v, q ≤ v → a v = 0 := fun v hv => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hv
      have := hmono k q
      omega
    rcases Nat.eq_zero_or_pos q with h | hpos
    · exact ⟨0, by simp, fun v => by simpa using hzero v (by omega)⟩
    have hge : ∀ k ≤ q, k ≤ a (q - k) := by
      intro k
      induction k with
      | zero => intro _; omega
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · exact Nat.one_le_iff_ne_zero.2 (hqmin _ (by omega))
        · -- the drops do not increase
          have h2 : ∀ m, ∀ v, v + m = q - 1 → 1 ≤ a v - a (v + 1) := by
            intro m
            induction m with
            | zero =>
              intro v hv
              have := hqmin v (by omega)
              rw [hzero (v + 1) (by omega)]
              omega
            | succ m ih' =>
              intro v hv
              have h3 := ih' (v + 1) (by omega)
              have h4 : 2 * a (v + 1) ≤ a v + a (v + 1 + 1) := hc v
              omega
          have h3 := h2 k (q - (k + 1)) (by omega)
          rw [show q - (k + 1) + 1 = q - k by omega] at h3
          omega
    have hge' : ∀ v, q - v ≤ a v := by
      intro v
      rcases le_total q v with h | h
      · omega
      · have := hge (q - v) (by omega)
        rwa [Nat.sub_sub_self h] at this
    have h1 := hge' 0
    obtain ⟨s, hs, hsa⟩ := ih (a 0 - (q - 0)) (by omega) (a := fun v => a v - (q - v))
      (fun v hv => by simp [hn v hv]) (fun v => by
        have h2 := hc v
        have h3 := hge' v
        have h4 := hge' (v + 1)
        have h5 := hge' (v + 2)
        have h6 := hdrop (v + 1)
        rcases lt_trichotomy (v + 1) q with h | h | h
        · change 2 * (a (v + 1) - (q - (v + 1))) ≤ a v - (q - v) + (a (v + 2) - (q - (v + 2)))
          omega
        · have := hzero (v + 1) (by omega)
          change 2 * (a (v + 1) - (q - (v + 1))) ≤ a v - (q - v) + (a (v + 2) - (q - (v + 2)))
          omega
        · have := hzero (v + 1) (by omega)
          change 2 * (a (v + 1) - (q - (v + 1))) ≤ a v - (q - v) + (a (v + 2) - (q - (v + 2)))
          omega) rfl
    refine ⟨q ::ₘ s, ?_, fun v => ?_⟩
    · intro x hx
      rcases Multiset.mem_cons.1 hx with rfl | hx
      · exact hpos
      · exact hs x hx
    · rw [Multiset.map_cons, Multiset.sum_cons, ← hsa v]
      have := hge' v
      omega

variable {F : Type*} [Field F]

/-- Multiplication of a space of binary forms by the two variables. -/
theorem two_mul_finrank_le {m : ℕ} {U V W : Submodule F (MvPolynomial (Fin 2) F)}
    (hU : U ≤ Pol (Fin 2) F m) [FiniteDimensional F V] [FiniteDimensional F W]
    (hV : ∀ f ∈ U, X 0 * f ∈ V ∧ X 1 * f ∈ V)
    (hW : ∀ w, X 0 * w ∈ U → X 1 * w ∈ U → w ∈ W) :
    2 * finrank F U ≤ finrank F V + finrank F W := by
  have : FiniteDimensional F U := finite_of_le_pol hU
  let φ : (U × U) →ₗ[F] V := LinearMap.codRestrict V
    ((LinearMap.mulLeft F (X 0)).comp (U.subtype.comp (LinearMap.fst F U U)) -
      (LinearMap.mulLeft F (X 1)).comp (U.subtype.comp (LinearMap.snd F U U)))
    fun p => sub_mem (hV _ p.1.2).1 (hV _ p.2.2).2
  have h1 := φ.finrank_range_add_finrank_ker
  rw [finrank_prod] at h1
  have h2 := (LinearMap.range φ).finrank_le
  have hX : (X 1 : MvPolynomial (Fin 2) F) ≠ 0 := X_ne_zero 1
  have hX0 : (X 0 : MvPolynomial (Fin 2) F) ≠ 0 := X_ne_zero 0
  -- the kernel consists of the pairs `(y w, x w)`
  have h3 : ∀ p : LinearMap.ker φ, ∃ w ∈ W, (p.1.1 : MvPolynomial (Fin 2) F) = X 1 * w ∧
      (p.1.2 : MvPolynomial (Fin 2) F) = X 0 * w := by
    intro p
    have h4 : X 0 * (p.1.1 : MvPolynomial (Fin 2) F) =
        X 1 * (p.1.2 : MvPolynomial (Fin 2) F) :=
      sub_eq_zero.1 (congrArg Subtype.val p.2)
    have h5 : (X 1 : MvPolynomial (Fin 2) F) ∣ X 0 * (p.1.1 : MvPolynomial (Fin 2) F) := ⟨_, h4⟩
    have h6 : ¬ (X 1 : MvPolynomial (Fin 2) F) ∣ X 0 := by
      rw [X_dvd_X]
      simp
    obtain ⟨w, hw⟩ := ((MvPolynomial.X_prime (R := F) (i := (1 : Fin 2))).dvd_or_dvd h5).resolve_left h6
    have h7 : (p.1.2 : MvPolynomial (Fin 2) F) = X 0 * w := by
      apply mul_left_cancel₀ hX
      rw [← h4, hw]
      ring
    exact ⟨w, hW w (h7 ▸ p.1.2.2) (hw ▸ p.1.1.2), hw, h7⟩
  have h4 : finrank F (LinearMap.ker φ) ≤ finrank F W := by
    choose w hwW hw1 hw2 using h3
    let ψ : LinearMap.ker φ →ₗ[F] W :=
      { toFun := fun p => ⟨w p, hwW p⟩
        map_add' := fun p p' => Subtype.ext (mul_left_cancel₀ hX (by
          change X 1 * w (p + p') = X 1 * (w p + w p')
          rw [mul_add, ← hw1, ← hw1, ← hw1]
          rfl))
        map_smul' := fun c p => Subtype.ext (mul_left_cancel₀ hX (by
          change X 1 * w (c • p) = X 1 * (c • w p)
          rw [mul_smul_comm, ← hw1, ← hw1]
          rfl)) }
    refine LinearMap.finrank_le_finrank_of_injective (f := ψ) ?_
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h5 : w p = 0 := congrArg Subtype.val hp
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · rw [hw1, h5, mul_zero]; rfl
    · rw [hw2, h5, mul_zero]; rfl
  omega

/-- The dimensions of the forms of degree `n - v` with all multiples of degree `n` in `U`. -/
noncomputable def colonDim (U : Submodule F (MvPolynomial (Fin 2) F)) (n v : ℕ) : ℕ :=
  if v ≤ n then finrank F (colon U n v) else 0

theorem mem_colon_of_X {σ : Type*} {U : Submodule F (MvPolynomial σ F)} {n v : ℕ}
    {w : MvPolynomial σ F} (hw : w ∈ Pol σ F (n - (v + 1)))
    (h : ∀ i, X i * w ∈ colon U n v) : w ∈ colon U n (v + 1) := by
  refine ⟨hw, fun g hg => ?_⟩
  have hg' : g ∈ Pol σ F v * Pol σ F 1 := by rw [pol_mul_pol]; exact hg
  refine Submodule.mul_induction_on hg' (fun a ha y hy => ?_) fun a b ha hb => by
    rw [add_mul]; exact add_mem ha hb
  have h1 : Pol σ F 1 ≤ (colon U n v).comap (LinearMap.mulRight F w) := by
    rw [Pol, homogeneousSubmodule_one_eq_span_X, span_le]
    rintro _ ⟨i, rfl⟩
    exact h i
  rw [mul_assoc]
  exact (h1 hy).2 a ha

theorem X_mul_mem_colon {σ : Type*} {U : Submodule F (MvPolynomial σ F)} {n v : ℕ}
    (hv : v + 1 ≤ n) {w : MvPolynomial σ F} (hw : w ∈ colon U n (v + 1)) (i : σ) :
    X i * w ∈ colon U n v := by
  refine ⟨?_, fun g hg => ?_⟩
  · have := mul_mem_pol (isHomogeneous_X F i) hw.1
    rwa [show 1 + (n - (v + 1)) = n - v by omega] at this
  · rw [← mul_assoc]
    exact hw.2 _ (mul_mem_pol hg (isHomogeneous_X F i))

theorem finite_colon {σ : Type*} [Finite σ] (U : Submodule F (MvPolynomial σ F)) (n v : ℕ) :
    FiniteDimensional F (colon U n v) := finite_of_le_pol (colon_le U n v)

/-- A form `w` with `X i * w` homogeneous of degree `m + 1` for one variable is homogeneous. -/
theorem mem_pol_of_X_mul {σ : Type*} {m : ℕ} {i : σ} {w : MvPolynomial σ F}
    (h : X i * w ∈ Pol σ F (m + 1)) : w ∈ Pol σ F m := by
  intro d hd
  have h1 : (X i * w).coeff (Finsupp.single i 1 + d) ≠ 0 := by
    rwa [coeff_X_mul]
  have h2 := h h1
  rw [map_add] at h2
  have h3 : Finsupp.weight (1 : σ → ℕ) (Finsupp.single i 1) = 1 := by
    simp [Finsupp.weight_apply]
  omega

theorem eq_zero_of_X_mul_mem_zero {σ : Type*} {i : σ} {w : MvPolynomial σ F}
    (h : X i * w ∈ Pol σ F 0) : w = 0 := by
  by_contra hw
  obtain ⟨d, hd⟩ := ne_zero_iff.1 hw
  have h1 : (X i * w).coeff (Finsupp.single i 1 + d) ≠ 0 := by
    rwa [coeff_X_mul]
  have h2 := h h1
  rw [map_add] at h2
  have h3 : Finsupp.weight (1 : σ → ℕ) (Finsupp.single i 1) = 1 := by
    simp [Finsupp.weight_apply]
  omega

theorem colonDim_convex (U : Submodule F (MvPolynomial (Fin 2) F)) (n v : ℕ) :
    2 * colonDim U n (v + 1) ≤ colonDim U n v + colonDim U n (v + 2) := by
  have := finite_colon U n
  rw [colonDim, colonDim, colonDim]
  split_ifs with h1 h2 h3 h3 <;> try omega
  · refine two_mul_finrank_le (colon_le U n (v + 1))
      (fun f hf => ⟨X_mul_mem_colon h1 hf 0, X_mul_mem_colon h1 hf 1⟩) fun w h4 h5 => ?_
    refine mem_colon_of_X (mem_pol_of_X_mul (i := 0) ?_) fun i => ?_
    · rw [show n - (v + 1 + 1) + 1 = n - (v + 1) by omega]
      exact h4.1
    · fin_cases i
      · exact h4
      · exact h5
  · have h4 := two_mul_finrank_le (V := colon U n v) (W := ⊥) (colon_le U n (v + 1))
      (fun f hf => ⟨X_mul_mem_colon h1 hf 0, X_mul_mem_colon h1 hf 1⟩) fun w h4 _ => by
        have h5 := h4.1
        rw [show n - (v + 1) = 0 by omega] at h5
        exact (mem_bot F).2 (eq_zero_of_X_mul_mem_zero h5)
    rw [finrank_bot] at h4
    exact h4

/-- The products of `U` with the two variables. -/
theorem two_mul_colonDim_le {U V : Submodule F (MvPolynomial (Fin 2) F)} {n : ℕ}
    [FiniteDimensional F V] (hV : ∀ f ∈ colon U n 0, X 0 * f ∈ V ∧ X 1 * f ∈ V) :
    2 * colonDim U n 0 ≤ finrank F V + colonDim U n 1 := by
  have := finite_colon U n
  rw [colonDim, colonDim, ite_eq_left (Nat.zero_le n)]
  split_ifs with h1
  · refine two_mul_finrank_le (colon_le U n 0) hV fun w h4 h5 => ?_
    refine mem_colon_of_X (mem_pol_of_X_mul (i := 0) ?_) fun i => ?_
    · rw [show n - (0 + 1) + 1 = n - 0 by omega]
      exact h4.1
    · fin_cases i
      · exact h4
      · exact h5
  · have h4 := two_mul_finrank_le (V := V) (W := ⊥) (colon_le U n 0) hV fun w h4 _ => by
        have h5 := h4.1
        rw [show n - 0 = 0 by omega] at h5
        exact (mem_bot F).2 (eq_zero_of_X_mul_mem_zero h5)
    rw [finrank_bot] at h4
    exact h4

/-- The profile of a space of binary forms. -/
theorem exists_colon_profile (U : Submodule F (MvPolynomial (Fin 2) F)) (n : ℕ) :
    ∃ s : Multiset ℕ, (∀ q ∈ s, 1 ≤ q) ∧ ∀ v, colonDim U n v = (s.map fun q => q - v).sum :=
  exists_profile (n := n) (fun v hv => by rw [colonDim, ite_eq_right (by omega)])
    (colonDim_convex U n)

end GorensteinFourSI
