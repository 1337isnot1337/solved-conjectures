import Conjectures.UnitriangularCliques.Component

/-!
# The conic and its field of definition
-/

namespace UnitriangularCliques

open Finset Polynomial

open scoped Polynomial.Bivariate

open Conjectures.AsgarliGhiocaYip (planeEval planeMap card_twisted_frobenius_le
  mem_base_of_pow_card)

theorem numeric_bound {q t : ℕ} (hq : 10 ^ 4 ≤ q) (ht : (4 * t) ^ 8 ≤ q) :
    48 * (t : ℝ) ^ 3 + 32 * (t : ℝ) ^ 2 * √q < q / 4 := by
  have hs : (100 : ℝ) ≤ √q := by
    rw [show (100 : ℝ) = √(100 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    refine Real.sqrt_le_sqrt ?_
    have : ((10 ^ 4 : ℕ) : ℝ) ≤ q := by exact_mod_cast hq
    norm_num at this ⊢; exact this
  have hss : √(q : ℝ) * √q = q := Real.mul_self_sqrt (Nat.cast_nonneg q)
  set s : ℝ := √q
  have ht' : (4 * (t : ℝ)) ^ 8 ≤ s ^ 2 := by
    rw [pow_two, hss]; exact_mod_cast ht
  have h4 : (4 * (t : ℝ)) ^ 4 ≤ s := by
    refine le_of_sq_le_sq ?_ (by linarith)
    calc _ = (4 * (t : ℝ)) ^ 8 := by ring
      _ ≤ _ := ht'
  have h2 : (4 * (t : ℝ)) ^ 2 ≤ s / 10 := by
    refine le_of_sq_le_sq ?_ (by linarith)
    calc _ = (4 * (t : ℝ)) ^ 4 := by ring
      _ ≤ s := h4
      _ ≤ _ := by nlinarith
  have h3 : 48 * (t : ℝ) ^ 3 ≤ s := by
    rcases Nat.eq_zero_or_pos t with rfl | h
    · simp; linarith
    · have h1 : (1 : ℝ) ≤ t := by exact_mod_cast h
      have h5 : (t : ℝ) ^ 3 ≤ t ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
      have h6 : 0 ≤ (t : ℝ) ^ 4 := by positivity
      nlinarith
  rw [← hss]
  nlinarith

section Global

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k] {S A : Finset (k × k)} {t : ℕ}

local notation "𝔼" => AlgebraicClosure k
local notation "ψ" => algebraMap k (AlgebraicClosure k)

omit [Fintype k] [DecidableEq k] in
theorem eval_component_root {b : k × k} {R : Finset k} {F : 𝔼[X][Y]} {c : 𝔼}
    (h : F.eval (pencil (up b)) = C c * (∏ τ ∈ R, (X - C (ψ τ))) ^ 2) {x : k} (hx : x ∈ R) :
    F.evalEval (ψ x) (ψ (b.2 - b.1 * x)) = 0 := by
  rw [← eval_pencil_up, evalEval_eval, h, eval_mul, eval_pow, eval_prod,
    prod_eq_zero hx (by simp)]
  simp

/-- **The component is a conic**, tangent to almost every pencil at a rational point. -/
theorem exists_conic (hchar : (2 : k) ≠ 0) (h₁ : Set.InjOn Prod.fst (S : Set (k × k)))
    (h₂ : Set.InjOn Prod.snd (S : Set (k × k))) (ht : S.card + t = Fintype.card k) (hA : A ⊆ S)
    (hs : ∀ b ∈ A, Simple S b) (hq : 10 ^ 4 ≤ Fintype.card k)
    (htq : (4 * t) ^ 8 ≤ Fintype.card k) (hAq : 3 * Fintype.card k ≤ 4 * A.card) :
    ∃ (F : 𝔼[X][Y]) (A' : Finset (k × k)) (x : k × k → k), F.Monic ∧
      Irreducible F ∧ F.natDegree = 2 ∧ Bivariate.WeightedDegreeLE 1 2 F ∧
      A' ⊆ A ∧ A.card ≤ A'.card + 16 * t ^ 3 ∧ ∀ b ∈ A', x b ∈ tang S b ∧
        ∃ c : 𝔼, F.eval (pencil (up b)) = C c * (X - C (ψ (x b))) ^ 2 := by
  classical
  have hnum := numeric_bound hq htq
  set q := Fintype.card k with hqd
  have hs0 : 0 ≤ √(q : ℝ) := Real.sqrt_nonneg _
  have hAR : 3 * (q : ℝ) ≤ 4 * A.card := by exact_mod_cast hAq
  have hqR : (10 : ℝ) ^ 4 ≤ q := by exact_mod_cast hq
  have ht3 : 48 * (t : ℝ) ^ 3 < q / 4 := by
    have : 0 ≤ 32 * (t : ℝ) ^ 2 * √q := by positivity
    linarith
  have h2t : 2 * t < A.card := by
    have h3 : (t : ℝ) ≤ t ^ 3 := by exact_mod_cast Nat.le_self_pow (by norm_num) t
    have : 2 * (t : ℝ) < A.card := by linarith
    exact_mod_cast this
  obtain ⟨F, d, A', R, hF, hFi, hFd, hd0, hdt, hw, hA', hcard, hR⟩ :=
    exists_component hchar h₁ h₂ ht hA hs h2t (by omega)
  have hcR : (A.card : ℝ) ≤ A'.card + 16 * (t : ℝ) ^ 3 := by exact_mod_cast hcard
  -- the rational points
  let P : Finset ((_ : k × k) × k) := A'.sigma R
  let g : ((_ : k × k) × k) → 𝔼 × 𝔼 := fun p => (ψ p.2, ψ (p.1.2 - p.1.1 * p.2))
  have hψ : Function.Injective ψ := (algebraMap k 𝔼).injective
  have hg : Set.InjOn g P := by
    rintro ⟨b, x⟩ hb ⟨c, y⟩ hc h
    obtain ⟨hb, hx⟩ := mem_sigma.1 (mem_coe.1 hb)
    obtain ⟨hc, -⟩ := mem_sigma.1 (mem_coe.1 hc)
    obtain ⟨e1, e2⟩ := Prod.mk.inj h
    have e1 : x = y := hψ e1
    subst e1
    have e2 : b.2 - b.1 * x = c.2 - c.1 * x := hψ e2
    by_cases hbc : b = c
    · subst hbc; rfl
    · exfalso
      have hbc1 : b.1 ≠ c.1 := fun e => hbc (h₁ (hA (hA' hb)) (hA (hA' hc)) e)
      have h3 : x = slp b c := by
        rw [slp, eq_div_iff (sub_ne_zero.2 hbc1)]; linear_combination -e2
      rw [h3] at hx
      exact slp_notMem_tang (hA (hA' hc)) (Ne.symm hbc) ((hR b hb).1 hx)
  have hPc : 2 * P.card = A'.card * d := by
    rw [card_sigma, mul_sum]
    exact sum_const_nat fun b hb => (hR b hb).2.1
  have hP0 : ∀ p ∈ P, F.evalEval (g p).1 (g p).2 = 0 := by
    rintro ⟨b, x⟩ hb
    obtain ⟨hb, hx⟩ := mem_sigma.1 hb
    obtain ⟨c, hc⟩ := (hR b hb).2.2
    exact eval_component_root hc hx
  -- the derivative does not vanish identically
  have hder : F.derivative ≠ 0 := by
    intro hder
    obtain ⟨p, hp⟩ := CharP.exists k
    have hpp : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
    have hpE : CharP 𝔼 p := charP_of_injective_algebraMap hψ p
    have hp3 : 3 ≤ p := by
      have h2 := hpp.out.two_le
      rcases h2.lt_or_eq with h | h
      · exact h
      · exfalso; apply hchar
        have := CharP.cast_eq_zero k p
        rw [← h] at this; exact_mod_cast this
    have h3 : ∀ x ∈ (univ : Finset k), 3 * (P.filter fun p => p.2 = x).card ≤ d := by
      intro x _
      have hinj : Set.InjOn (fun p => (g p).2) (P.filter fun p => p.2 = x) := by
        intro a ha b hb hab
        obtain ⟨ha, ha'⟩ := mem_filter.1 (mem_coe.1 ha)
        obtain ⟨hb, hb'⟩ := mem_filter.1 (mem_coe.1 hb)
        exact hg ha hb (Prod.ext (by simp only [g]; rw [ha', hb']) hab)
      rw [← card_image_of_injOn hinj]
      have hm : (F.map (evalRingHom (ψ x))).Monic := hF.map _
      refine (card_zeros_of_derivative_eq_zero (p := p) hp3 hm ?_ _ fun y hy => ?_).trans
        (natDegree_map_le.trans hFd.le)
      · rw [derivative_map, hder, Polynomial.map_zero]
      · obtain ⟨a, ha, rfl⟩ := mem_image.1 hy
        obtain ⟨haP, hax⟩ := mem_filter.1 ha
        rw [map_evalRingHom_eval, ← hax]
        exact hP0 a haP
    have h4 := card_eq_sum_card_fiberwise (f := fun p : (_ : k × k) × k => p.2) (s := P)
      (t := (univ : Finset k)) fun _ _ => mem_coe.2 (mem_univ _)
    have h5 := sum_le_sum h3
    rw [← mul_sum, ← h4, sum_const, card_univ, smul_eq_mul, ← hqd] at h5
    have h6 : 3 * A'.card ≤ 2 * q := by
      refine Nat.le_of_mul_le_mul_right ?_ hd0
      calc 3 * A'.card * d = 3 * (2 * P.card) := by rw [hPc]; ring
        _ ≤ 2 * (q * d) := by omega
        _ = _ := by ring
    have h7 : 3 * (A'.card : ℝ) ≤ 2 * q := by exact_mod_cast h6
    linarith
  have ht0 : 0 < t := by omega
  -- the bound of Stepanov type
  have hbound : (P.card : ℝ) ≤ q + 16 * (t : ℝ) ^ 3 + 32 * (t : ℝ) ^ 2 * √q := by
    let bad := P.filter fun p => (F.derivative).evalEval (g p).1 (g p).2 = 0
    let good := P.filter fun p => ¬ (F.derivative).evalEval (g p).1 (g p).2 = 0
    have h3 : bad.card ≤ 16 * t ^ 3 := by
      rw [← card_image_of_injOn (hg.mono (coe_subset.2 (filter_subset _ _)))]
      refine (Bivariate.card_le_of_evalEval_eq_zero_of_not_dvd hFi
        (hF.not_dvd_of_natDegree_lt hder ?_) (D := 2 * t)
        (fun i => (hw.coeff_natDegree_le i).trans hdt)
        (fun i => (hw.derivative.coeff_natDegree_le i).trans hdt) (hFd.le.trans hdt)
        ((natDegree_derivative_le F).trans (by omega)) _ ?_).trans (le_of_eq (by ring))
      · exact natDegree_derivative_lt (by omega)
      · intro p hp
        obtain ⟨a, ha, rfl⟩ := mem_image.1 hp
        obtain ⟨ha, ha'⟩ := mem_filter.1 ha
        exact ⟨hP0 a ha, ha'⟩
    have hwX : Bivariate.WeightedDegreeLE 1 (2 * t) (X : 𝔼[X][Y]) := by
      intro j hj
      rw [coeff_X] at hj ⊢
      split_ifs at hj ⊢ with h
      · rw [natDegree_one]; omega
      · exact absurd rfl hj
    have h4 : (good.card : ℝ) ≤ q + 8 * ((2 * t : ℕ) : ℝ) ^ 2 * √q := by
      rw [← card_image_of_injOn (hg.mono (coe_subset.2 (filter_subset _ _)))]
      refine card_twisted_frobenius_le (K := k) (R := X) (B := 1) (N := 2 * t) (D := 4 * t) hF hFi
        hder (by omega) (by omega) (by omega) htq (by rw [hFd]; exact hw) hwX
        Bivariate.WeightedDegreeLE.one _ ?_
      intro p hp
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hp
      obtain ⟨ha, ha'⟩ := mem_filter.1 ha
      simp only [planeEval_eq]
      refine ⟨hP0 a ha, ha', ?_, by simp, ?_⟩
      · simp only [g]; rw [← map_pow, FiniteField.pow_card]
      · simp only [g]; rw [← map_pow, FiniteField.pow_card]; simp
    have h5 : bad.card + good.card = P.card := card_filter_add_card_filter_not _
    have h6 : (P.card : ℝ) = bad.card + good.card := by exact_mod_cast h5.symm
    have h7 : (bad.card : ℝ) ≤ 16 * (t : ℝ) ^ 3 := by exact_mod_cast h3
    push_cast at h4
    rw [h6]
    nlinarith
  have hA'0 : A'.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < A'.card := by linarith
    exact_mod_cast this
  have hd2 : d = 2 := by
    obtain ⟨b, hb⟩ := hA'0
    have h3 := (hR b hb).2.1
    by_contra hne
    have h4 : 4 ≤ d := by omega
    have h5 : 2 * A'.card ≤ P.card := by
      have := Nat.mul_le_mul_left A'.card h4
      omega
    have h6 : 2 * (A'.card : ℝ) ≤ P.card := by exact_mod_cast h5
    linarith
  subst hd2
  have hch : ∀ b, ∃ x : k, b ∈ A' → R b = {x} := by
    intro b
    by_cases hb : b ∈ A'
    · obtain ⟨x, hx⟩ := card_eq_one.1 (show (R b).card = 1 by have := (hR b hb).2.1; omega)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose x hx using hch
  refine ⟨F, A', x, hF, hFi, hFd, hw, hA', hcard, fun b hb => ?_⟩
  obtain ⟨h3, -, c, hc⟩ := hR b hb
  rw [hx b hb] at h3 hc
  rw [prod_singleton] at hc
  exact ⟨h3 (mem_singleton_self _), c, hc⟩

end Global

end UnitriangularCliques
