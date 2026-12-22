import Mathlib.Analysis.Normed.Field.Approximation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! Nonreal roots under coefficientwise limits, and averages of monomials over
finite sets. -/

namespace GraphicalDistFamily

open Polynomial Filter Topology

/-- There are `r` distinct nonreal roots. -/
def NonrealRoots (F : ℂ[X]) (r : ℕ) : Prop :=
  ∃ z : Fin r → ℂ, Function.Injective z ∧ ∀ i, F.eval (z i) = 0 ∧ (z i).im ≠ 0

theorem root_near (F : ℂ[X]) (G : ℕ → ℂ[X]) (hF : F ≠ 0)
    (deg : ∀ k, (G k).natDegree ≤ F.natDegree)
    (lim : ∀ i, Tendsto (fun k => (G k).coeff i) atTop (𝓝 (F.coeff i)))
    (a : ℂ) (ha : F.eval a = 0) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∃ b, (G k).eval b = 0 ∧ ‖a - b‖ < δ := by
  set N := F.natDegree with hN
  set c := F.leadingCoeff with hc
  have c0 : c ≠ 0 := leadingCoeff_ne_zero.mpr hF
  have Npos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · obtain ⟨x,hx⟩ := natDegree_eq_zero.mp h
      rw [← hx, eval_C] at ha
      exact absurd (by rw [← hx, ha, C_0]) hF
    · exact h
  have limN : Tendsto (fun k => (G k).coeff N) atTop (𝓝 c) := lim N
  have top : ∀ᶠ k in atTop, (G k).coeff N ≠ 0 := limN.eventually_ne c0
  set m := max ‖a‖ 1 with hm
  have mpos : 0 < m := lt_of_lt_of_le one_pos (le_max_right _ _)
  set ε : ℝ := (δ/m)^N/(N+1) with hε
  have εpos : 0 < ε := by positivity
  have close : ∀ᶠ k in atTop, ∀ i ∈ Finset.range (N+1),
      ‖((G k).coeff N)⁻¹ * (G k).coeff i - c⁻¹ * F.coeff i‖ < ε := by
    rw [Finset.eventually_all]
    intro i _
    have := (limN.inv₀ c0).mul (lim i)
    have := (tendsto_iff_norm_sub_tendsto_zero.mp this)
    exact this.eventually_lt_const εpos
  filter_upwards [top, close] with k hk hcl
  have dk : (G k).natDegree = N := le_antisymm (deg k) (le_natDegree_of_ne_zero hk)
  have lk : (G k).leadingCoeff = (G k).coeff N := by rw [leadingCoeff, dk]
  have Gk0 : G k ≠ 0 := fun h => hk (by rw [h, coeff_zero])
  let f := C c⁻¹ * F
  let g := C ((G k).coeff N)⁻¹ * G k
  have fm : f.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, ← hc, inv_mul_cancel₀ c0]
  have gm : g.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, lk, inv_mul_cancel₀ hk]
  have fd : f.natDegree = N := natDegree_C_mul (inv_ne_zero c0)
  have gd : g.natDegree = N := (natDegree_C_mul (inv_ne_zero hk)).trans dk
  obtain ⟨b,hb,hab⟩ := exists_roots_norm_sub_lt_of_norm_coeff_sub_lt (f := f) (g := g) εpos
    (a := a) (by simp [f, ha]) fm gm (gd.trans fd.symm) (by
      intro i
      by_cases hi : i < N+1
      · simpa [f,g] using hcl i (Finset.mem_range.mpr hi)
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
        simpa using εpos) (IsAlgClosed.splits g)
  refine ⟨b, ?_, ?_⟩
  · have := (mem_roots'.mp hb).2
    simpa [g, IsRoot, hk] using this
  · rw [fd] at hab
    have e : ((N:ℝ)+1)*ε = (δ/m)^N := by rw [hε]; field_simp
    rw [e, Real.pow_rpow_inv_natCast (by positivity) Npos.ne', ← hm,
      div_mul_cancel₀ _ mpos.ne'] at hab
    exact hab

/-- Distinct nonreal roots persist under coefficientwise limits of bounded degree. -/
theorem NonrealRoots.eventually {F : ℂ[X]} {G : ℕ → ℂ[X]} {r : ℕ} (hF : F ≠ 0)
    (deg : ∀ k, (G k).natDegree ≤ F.natDegree)
    (lim : ∀ i, Tendsto (fun k => (G k).coeff i) atTop (𝓝 (F.coeff i)))
    (h : NonrealRoots F r) : ∀ᶠ k in atTop, NonrealRoots (G k) r := by
  obtain ⟨z,inj,hz⟩ := h
  have sep : ∃ δ > 0, (∀ i, δ ≤ |(z i).im|) ∧ ∀ i j, i ≠ j → 2*δ ≤ ‖z i - z j‖ := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i, δ ≤ |(z i).im| := by
      rw [eventually_all]
      intro i
      exact nhdsWithin_le_nhds (eventually_le_nhds (abs_pos.mpr (hz i).2))
    have h2 : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → 2*δ ≤ ‖z i - z j‖ := by
      rw [eventually_all]
      intro i
      rw [eventually_all]
      intro j
      by_cases e : i = j
      · exact Eventually.of_forall fun _ n => absurd e n
      · have p : 0 < ‖z i - z j‖/2 := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (inj.ne e)))
        filter_upwards [nhdsWithin_le_nhds (eventually_le_nhds p)] with δ hd _
        linarith
    obtain ⟨δ,⟨a,b⟩,c⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    exact ⟨δ,c,a,b⟩
  obtain ⟨δ,δpos,him,hsep⟩ := sep
  have ev : ∀ᶠ k in atTop, ∀ i, ∃ b, (G k).eval b = 0 ∧ ‖z i - b‖ < δ := by
    rw [eventually_all]
    exact fun i => root_near F G hF deg lim (z i) (hz i).1 δ δpos
  filter_upwards [ev] with k hk
  choose w hw using hk
  refine ⟨w, ?_, fun i => ⟨(hw i).1, ?_⟩⟩
  · intro i j e
    by_contra ne
    have a := (hw i).2
    have b := (hw j).2
    rw [← e] at b
    have : ‖z i - z j‖ ≤ ‖z i - w i‖ + ‖z j - w i‖ := by
      rw [show z i - z j = (z i - w i) - (z j - w i) by ring]
      exact norm_sub_le _ _
    linarith [hsep i j ne]
  · intro zero
    have a := (hw i).2
    have b := Complex.abs_im_le_norm (z i - w i)
    rw [Complex.sub_im, zero, sub_zero] at b
    linarith [him i]

/-- The average of `X ^ K` over a finite type. -/
noncomputable def avg {Ω : Type*} [Fintype Ω] (K : Ω → ℕ) : ℂ[X] :=
  C ((Fintype.card Ω : ℂ)⁻¹) * ∑ ω, X^(K ω)

theorem avg_natDegree {Ω : Type*} [Fintype Ω] (K : Ω → ℕ) (n : ℕ) (h : ∀ ω, K ω ≤ n) :
    (avg K).natDegree ≤ n := by
  refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun ω _ => ?_)
  simpa using h ω

/-- Two statistics that agree outside a set have averages whose coefficients differ
by at most the proportion of that set. -/
theorem avg_coeff_sub {Ω : Type*} [Fintype Ω] (K K' : Ω → ℕ) (B : Finset Ω)
    (h : ∀ ω ∉ B, K ω = K' ω) (i : ℕ) :
    ‖(avg K).coeff i - (avg K').coeff i‖ ≤ (B.card : ℝ) / Fintype.card Ω := by
  classical
  have e : (avg K).coeff i - (avg K').coeff i = (Fintype.card Ω : ℂ)⁻¹ *
      ∑ ω ∈ B, ((X^(K ω) : ℂ[X]).coeff i - (X^(K' ω) : ℂ[X]).coeff i) := by
    rw [avg, avg, coeff_C_mul, coeff_C_mul, ← mul_sub, finsetSum_coeff, finsetSum_coeff,
      ← Finset.sum_sub_distrib]
    congr 1
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun ω _ hω => ?_
    rw [h ω hω, sub_self]
  rw [e, norm_mul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_one, ← Finset.sum_const]
  refine Finset.sum_le_sum fun ω _ => ?_
  rw [coeff_X_pow, coeff_X_pow]
  split_ifs <;> simp

theorem avg_limit {Ω : ℕ → Type*} [∀ k, Fintype (Ω k)] (K K' : ∀ k, Ω k → ℕ)
    (B : ∀ k, Finset (Ω k)) (h : ∀ᶠ k in atTop, ∀ ω ∉ B k, K k ω = K' k ω) (F : ℂ[X])
    (hF : ∀ k, avg (K' k) = F)
    (small : Tendsto (fun k => ((B k).card : ℝ) / Fintype.card (Ω k)) atTop (𝓝 0)) (i : ℕ) :
    Tendsto (fun k => (avg (K k)).coeff i) atTop (𝓝 (F.coeff i)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ small
  filter_upwards [h] with k hk
  have := avg_coeff_sub (K k) (K' k) (B k) hk i
  rwa [hF k] at this

theorem avg_prod {Ω S : Type*} [Fintype Ω] [Fintype S] [Nonempty S] (J : Ω → ℕ) (L : ℕ) :
    avg (fun p : Ω × S => L + J p.1) = X^L * avg J := by
  have s0 : (Fintype.card S : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [avg, avg, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, pow_add, ← Finset.mul_sum,
    Fintype.card_prod, Nat.cast_mul, mul_inv, nsmul_eq_mul]
  rw [C_mul, ← C_eq_natCast]
  calc _ = C ((Fintype.card Ω : ℂ)⁻¹) * (C ((Fintype.card S : ℂ)⁻¹) * C (Fintype.card S : ℂ)) *
        (X^L * ∑ ω, X^(J ω)) := by ring
    _ = _ := by rw [← C_mul, inv_mul_cancel₀ s0, C_1]; ring

/-- Functions into a finite type that miss a value. -/
theorem card_not_surjective_le {ι P : Type*} [Fintype ι] [DecidableEq ι] [Fintype P]
    [DecidableEq P] :
    (Finset.univ.filter (fun f : ι → P => ¬ Function.Surjective f)).card ≤
      Fintype.card P * (Fintype.card P - 1)^Fintype.card ι := by
  have sub : Finset.univ.filter (fun f : ι → P => ¬ Function.Surjective f) ⊆
      Finset.univ.biUnion fun p : P => Fintype.piFinset fun _ : ι => Finset.univ.erase p := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.Surjective, not_forall,
      not_exists] at hf
    obtain ⟨p,hp⟩ := hf
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨p, fun i => Finset.mem_erase.mpr ⟨hp i, Finset.mem_univ _⟩⟩
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
  simp [Fintype.card_piFinset, Finset.card_erase_of_mem]

/-- As the number of coordinates grows, almost all functions are surjective. -/
theorem miss_tendsto (P : Type*) [Fintype P] [DecidableEq P] [Nonempty P] :
    Tendsto (fun R : ℕ => ((Finset.univ.filter
      (fun f : Fin R → P => ¬ Function.Surjective f)).card : ℝ) / Fintype.card (Fin R → P))
      atTop (𝓝 0) := by
  set p := Fintype.card P with hp
  have p1 : 1 ≤ p := Fintype.card_pos
  have q : (0:ℝ) < p := by exact_mod_cast p1
  have lim : Tendsto (fun R : ℕ => (p:ℝ) * (((p:ℝ)-1)/p)^R) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := ((p:ℝ)-1)/p)
      (div_nonneg (by simpa using p1) q.le) (by rw [div_lt_one q]; linarith)).const_mul (p:ℝ)
    simpa using this
  refine squeeze_zero (fun _ => by positivity) (fun R => ?_) lim
  have c := card_not_surjective_le (ι := Fin R) (P := P)
  rw [Fintype.card_fin, ← hp] at c
  have c' : ((Finset.univ.filter
      (fun f : Fin R → P => ¬ Function.Surjective f)).card : ℝ) ≤ p * ((p:ℝ)-1)^R := by
    have := (Nat.cast_le (α := ℝ)).mpr c
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub p1, Nat.cast_one] at this
  rw [Fintype.card_fun, Fintype.card_fin, ← hp, Nat.cast_pow, div_pow, ← mul_div_assoc]
  gcongr

/-- A statistic that equals `L + J` whenever the second component is surjective has the
law of `L + J` in the limit of many coordinates. -/
theorem cover_limit {Ω P : Type*} [Fintype Ω] [Nonempty Ω] [Fintype P] [DecidableEq P]
    [Nonempty P] (J : Ω → ℕ) (K : ∀ R : ℕ, Ω × (Fin R → P) → ℕ) (L : ℕ)
    (h : ∀ R p, Function.Surjective p.2 → K R p = L + J p.1) (i : ℕ) :
    Tendsto (fun R => (avg (K R)).coeff i) atTop (𝓝 ((X^L * avg J).coeff i)) := by
  refine avg_limit K (fun R p => L + J p.1)
    (fun R => Finset.univ ×ˢ Finset.univ.filter fun σ => ¬ Function.Surjective σ) ?_ _
    (fun R => avg_prod _ _) ?_ i
  · refine Eventually.of_forall fun R p hp => h R p ?_
    by_contra hs
    exact hp (Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩)
  · refine (miss_tendsto P).congr fun R => ?_
    have c0 : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_left _ _ c0]

/-- The second moment of a sum of independent choices with mean zero. -/
theorem second_moment (a : Fin 3 → ℤ) (h0 : ∑ x, a x = 0) (h1 : ∑ x, a x^2 = 6) (m : ℕ) :
    ∑ d : Fin m → Fin 3, (∑ j, a (d j))^2 = 2*m*3^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have lin : ∑ x, ∑ d : Fin m → Fin 3, (a x + ∑ j, a (d j))^2 =
        (∑ x, a x^2) * 3^m + 2 * (∑ x, a x) * (∑ d : Fin m → Fin 3, ∑ j, a (d j)) +
          3 * ∑ d : Fin m → Fin 3, (∑ j, a (d j))^2 := by
      simp only [add_sq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, ← Finset.mul_sum, ← Finset.sum_mul]
      simp only [nsmul_eq_mul, ← Finset.mul_sum]
      push_cast
      ring
    rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Fin 3)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.sum_univ_succ (n := m), Fin.cons_zero, Fin.cons_succ]
    rw [lin, h0, h1, ih]
    push_cast
    ring

end GraphicalDistFamily
