import Conjectures.PeriodicDecompositionAbelianGroups.Lemma6
import Conjectures.PeriodicDecompositionAbelianGroups.Construction
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Lemma 7 and the necessity part of Theorem 2

For the two kinds of subgroups in Lemma 6 there are characters `ψ k` and `θ k` of the whole group with
`ψ k a = 0` and `θ k b = 0` that are close to each other on compact subsets of `H`, while `ψ k` is not
trivial on `H`. With the construction of Section 3 this gives a function without a decomposition.
-/

open Filter Topology Set Pointwise

namespace PeriodicDecompositionAbelianGroups

universe u

local notation "𝕋" => UnitAddCircle

variable {A : Type u} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [LocallyCompactSpace A] [T2Space A]

/-- There is a function `f` in `BC(A)` with `Δ_a Δ_b f = 0` that is not a sum of an `a`-periodic and a
`b`-periodic continuous function, bounded or not. -/
def NoDecomposition (a b : A) : Prop :=
  ∃ f : A → ℝ, BC f ∧ fwdDiff a (fwdDiff b f) = 0 ∧
    ∀ F₁ F₂ : A → ℝ, Continuous F₁ → Continuous F₂ → Per a F₁ → Per b F₂ → f ≠ F₁ + F₂

/-- The conclusion of Lemma 7: there are characters `ψ k` and `θ k` of `A` with `ψ k a = 0` and
`θ k b = 0` such that no `ψ k` is trivial on `H`, and `ψ k - θ k` tends to `0` uniformly on compact
subsets of `H`. -/
def CloseChars (H : AddSubgroup A) (a b : A) : Prop :=
  ∃ ψ θ : ℕ → A →ₜ+ 𝕋, (∀ k, ψ k a = 0) ∧ (∀ k, θ k b = 0) ∧ (∀ k, ∃ h ∈ H, ψ k h ≠ 0) ∧
    ∀ Q ⊆ (H : Set A), IsCompact Q → ∀ ε > 0, ∃ m, ∀ k ≥ m, ∀ x ∈ Q, ‖ψ k x - θ k x‖ ≤ ε

/-- Some multiple of a nonzero element of the circle has nonpositive cosine. -/
lemma exists_nsmul_re_nonpos {t : 𝕋} (ht : t ≠ 0) :
    ∃ n : ℕ, (AddCircle.toCircle (n • t) : ℂ).re ≤ 0 := by
  by_contra hcon
  push Not at hcon
  refine ht (AddCircle.injective_toCircle one_ne_zero ?_)
  rw [AddCircle.toCircle_zero]
  refine Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun n _ => ?_
  rw [Circle.mem_centeredArc (by linarith [Real.pi_pos]), ← AddCircle.toCircle_nsmul]
  exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hcon n))

omit [T2Space A] in
/-- The construction, stated for characters. -/
theorem no_decomposition_of_chars {H : AddSubgroup A} (hHc : IsClosed (H : Set A))
    (hHo : ¬ IsOpen (H : Set A)) {a b : A}
    (hab : (AddSubgroup.closure {a, b}).topologicalClosure = H) {S : Set A} (hS : IsCompact S)
    (hSH : S ⊆ H) (haS : ∀ h ∈ H, ∃ n : ℤ, h - n • a ∈ S) (h0S : (0 : A) ∈ S)
    (h : CloseChars H a b) : NoDecomposition a b := by
  obtain ⟨ψ, θ, hψ, hθ, hne, hconv⟩ := h
  have hc : ∀ γ : A →ₜ+ 𝕋, Continuous fun x => (AddCircle.toCircle (γ x) : ℂ).re := fun γ =>
    Complex.continuous_re.comp (continuous_subtype_val.comp
      (AddCircle.continuous_toCircle.comp γ.continuous_toFun))
  have h1 : ∀ (γ : A →ₜ+ 𝕋) x, |(AddCircle.toCircle (γ x) : ℂ).re| ≤ 1 := fun γ x =>
    (Complex.abs_re_le_norm _).trans (Circle.norm_coe _).le
  have hper : ∀ (γ : A →ₜ+ 𝕋) (d : A), γ d = 0 →
      Per d fun x => (AddCircle.toCircle (γ x) : ℂ).re := fun γ d hd x => by
    show (AddCircle.toCircle (γ (x + d)) : ℂ).re = _
    rw [map_add, hd, add_zero]
  refine no_decomposition hHc hHo hab hS hSH haS (fun k => hc (ψ k)) (fun k => hc (θ k))
    (fun k => h1 _) (fun k => h1 _) (fun k => hper _ a (hψ k)) (fun k => hper _ b (hθ k))
    (fun k => by simp) (fun k => ?_) h0S fun Q hQ hQc ε hε => ?_
  · obtain ⟨h, hh, hψh⟩ := hne k
    obtain ⟨n, hn⟩ := exists_nsmul_re_nonpos hψh
    obtain ⟨m, hm⟩ := haS (n • h) (nsmul_mem hh n)
    refine ⟨_, hm, ?_⟩
    rw [map_sub, map_nsmul, map_zsmul, hψ, smul_zero, sub_zero]
    exact hn
  · have h2 : ContinuousAt (fun t : 𝕋 => (AddCircle.toCircle t : ℂ)) 0 :=
      (continuous_subtype_val.comp AddCircle.continuous_toCircle).continuousAt
    obtain ⟨δ, hδ, h3⟩ := Metric.continuousAt_iff.1 h2 ε hε
    obtain ⟨m, hm⟩ := hconv Q hQ hQc (δ / 2) (by positivity)
    refine ⟨m, fun x hx => ?_⟩
    have h4 := h3 (x := ψ m x - θ m x) (by
      rw [dist_zero_right]; exact (hm m le_rfl x hx).trans_lt (by linarith))
    rw [AddCircle.toCircle_zero, Circle.coe_one, dist_eq_norm] at h4
    have h5 : (AddCircle.toCircle (ψ m x) : ℂ) - AddCircle.toCircle (θ m x) =
        (AddCircle.toCircle (ψ m x - θ m x) - 1) * AddCircle.toCircle (θ m x) := by
      rw [sub_mul, one_mul, ← Circle.coe_mul, ← AddCircle.toCircle_add, sub_add_cancel]
    rw [← Complex.sub_re, h5]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Circle.norm_coe, mul_one]
    exact h4.le

omit [T2Space A] in
/-- The character `φ t ↦ n t` of a closed line extends to the whole group. -/
lemma extend_line {φ : ℝ →+ A} (hφ : IsClosedEmbedding φ) (n : ℤ) :
    ∃ Γ : A →ₜ+ 𝕋, ∀ t : ℝ, Γ (φ t) = ((n * t : ℝ) : 𝕋) := by
  let N : AddSubgroup A := (AddSubgroup.zmultiples (1 : ℝ)).map φ
  have hN : IsClosed (N : Set A) := by
    rw [AddSubgroup.coe_map]
    exact hφ.isClosedMap _ (AddSubgroup.isClosed_of_discreteTopology)
  let j : 𝕋 →+ A ⧸ N := QuotientAddGroup.lift _ ((QuotientAddGroup.mk' N).comp φ) fun r hr =>
    (QuotientAddGroup.eq_zero_iff (N := N) _).2 ⟨r, hr, rfl⟩
  have hj : Continuous j := (QuotientAddGroup.continuous_mk.comp hφ.continuous).quotient_lift _
  have hinj : Function.Injective j := by
    refine (injective_iff_map_eq_zero j).2 fun t ht => ?_
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
    obtain ⟨s, hs, hsr⟩ := (QuotientAddGroup.eq_zero_iff (N := N) (φ r)).1 ht
    rw [← hφ.injective hsr]
    exact (QuotientAddGroup.eq_zero_iff s).2 hs
  obtain ⟨Γ, hΓ⟩ := extend_char hj hinj
    { toFun := fun t : 𝕋 => n • t
      map_zero' := smul_zero _
      map_add' := smul_add _
      continuous_toFun := continuous_zsmul n }
  refine ⟨{ toAddMonoidHom := (Γ : A ⧸ N →+ 𝕋).comp (QuotientAddGroup.mk' N)
            continuous_toFun := Γ.continuous_toFun.comp QuotientAddGroup.continuous_mk },
    fun t => ?_⟩
  have h1 : Γ (j (t : 𝕋)) = n • (t : 𝕋) := hΓ _
  have h2 : ((n * t : ℝ) : 𝕋) = n • (t : 𝕋) := by
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
  rw [h2]; exact h1

omit [T2Space A] in
/-- **Lemma 7**, case (R): a closed line, with steps `1` and `√2`. -/
theorem lemma7_line {φ : ℝ →+ A} (hφ : IsClosedEmbedding φ) :
    CloseChars φ.range (φ 1) (φ √2) := by
  have h20 : (√2 : ℝ) ≠ 0 := by positivity
  have hφ2 : IsClosedEmbedding (φ.comp (AddMonoidHom.mulRight (√2 : ℝ))) :=
    hφ.comp (Homeomorph.mulRight₀ (√2 : ℝ) h20).isClosedEmbedding
  choose p q hq0 hqk hpq using fun k : ℕ =>
    Real.exists_int_int_abs_mul_sub_le √2 (n := k + 1) (by omega)
  choose ψ hψ using fun k => extend_line hφ (q k)
  choose θ hθ using fun k => extend_line hφ2 (p k)
  have hθ' : ∀ k t, θ k (φ t) = ((p k * (t / √2) : ℝ) : 𝕋) := fun k t => by
    rw [← hθ k]; show _ = θ k (φ (t / √2 * √2)); rw [div_mul_cancel₀ _ h20]
  have hint : ∀ n : ℤ, ((n : ℝ) : 𝕋) = 0 := fun n =>
    (QuotientAddGroup.eq_zero_iff (n : ℝ)).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨n, by simp⟩)
  refine ⟨ψ, θ, fun k => ?_, fun k => ?_, fun k => ?_, ?_⟩
  · rw [hψ, mul_one, hint]
  · rw [hθ', div_self h20, mul_one, hint]
  · have hq : (q k : ℝ) ≠ 0 := by exact_mod_cast (hq0 k).ne'
    refine ⟨φ (1 / (2 * q k)), ⟨_, rfl⟩, fun h => ?_⟩
    rw [hψ, show (q k * (1 / (2 * q k)) : ℝ) = 1 / 2 by field_simp] at h
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 h)
    rw [zsmul_eq_mul, mul_one] at hn
    have h2 : (2 * n : ℝ) = 1 := by linarith
    have h3 : 2 * n = 1 := by exact_mod_cast h2
    omega
  · intro Q hQ hQc ε hε
    obtain ⟨R, hR⟩ := (hφ.isCompact_preimage hQc).isBounded.exists_norm_le
    obtain ⟨k, hk⟩ := exists_nat_gt (|R| / √2 / ε)
    refine ⟨k, fun l hl x hx => ?_⟩
    replace hk : |R| / √2 / ε < l := hk.trans_le (by exact_mod_cast hl)
    clear hl
    obtain ⟨t, rfl⟩ := hQ hx
    have ht : |t| ≤ |R| := (hR t hx).trans (le_abs_self R)
    rw [hψ, hθ', ← AddCircle.coe_sub]
    refine (show ‖((q l * t - p l * (t / √2) : ℝ) : 𝕋)‖ ≤ |(q l * t - p l * (t / √2) : ℝ)| by
      rw [UnitAddCircle.norm_eq]; simpa using round_le (q l * t - p l * (t / √2) : ℝ) 0).trans ?_
    have h1 : (q l * t - p l * (t / √2) : ℝ) = (q l * √2 - p l) * (t / √2) := by field_simp
    have h2 : |(q l * √2 - p l : ℝ)| ≤ 1 / (l + 1) := by
      refine (hpq l).trans ?_
      push_cast
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [h1, abs_mul, abs_div, abs_of_pos (show (0 : ℝ) < √2 by positivity)]
    calc |(q l * √2 - p l : ℝ)| * (|t| / √2) ≤ 1 / (l + 1) * (|R| / √2) := by gcongr
      _ ≤ ε := by
        rw [div_lt_iff₀ hε] at hk
        rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
        nlinarith

omit [T2Space A] in
/-- Case (R): a closed line that is not open, with steps `1` and `√2`. -/
theorem line_case {φ : ℝ →+ A} (hφ : IsClosedEmbedding φ) (ho : ¬ IsOpen (range φ)) :
    NoDecomposition (φ 1) (φ √2) := by
  refine no_decomposition_of_chars (H := φ.range) (S := φ '' Icc 0 1)
    hφ.isClosed_range ho ?_ (isCompact_Icc.image hφ.continuous) (image_subset_range _ _) ?_
    ⟨0, by simp, map_zero φ⟩ (lemma7_line hφ)
  · have hd : Dense (AddSubgroup.closure {√2, 1} : Set ℝ) :=
      dense_addSubgroupClosure_pair_iff.2 (by simpa using irrational_sqrt_two)
    apply SetLike.coe_injective
    rw [AddSubgroup.topologicalClosure_coe, AddMonoidHom.coe_range, ← image_univ, ← hd.closure_eq,
      ← hφ.closure_image_eq, ← AddSubgroup.coe_map, AddMonoidHom.map_closure, image_pair, pair_comm]
  · rintro _ ⟨t, rfl⟩
    refine ⟨⌊t⌋, Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
    rw [← map_zsmul, ← map_sub, zsmul_eq_mul, mul_one]; rfl

/-- If `c` has infinite order in the compact group `C`, then there are nontrivial characters of `C`
with arbitrarily small values at `c`. -/
lemma exists_small_chars {C : Type u} [AddCommGroup C] [TopologicalSpace C]
    [IsTopologicalAddGroup C] [CompactSpace C] [T2Space C] {c : C} (hc : ¬ IsOfFinAddOrder c)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ χ : C →ₜ+ 𝕋, (∃ x, χ x ≠ 0) ∧ ‖χ c‖ < δ := by
  have hinf : (range fun χ : C →ₜ+ 𝕋 => χ c).Infinite := by
    intro hfin
    let R : AddSubgroup 𝕋 :=
      { carrier := range fun χ : C →ₜ+ 𝕋 => χ c
        zero_mem' := ⟨0, rfl⟩
        add_mem' := by rintro _ _ ⟨χ, rfl⟩ ⟨χ', rfl⟩; exact ⟨χ + χ', rfl⟩
        neg_mem' := by rintro _ ⟨χ, rfl⟩; exact ⟨-χ, rfl⟩ }
    have : Finite R := hfin
    refine hc (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨Nat.card R, Nat.card_pos, eq_of_chars fun χ => ?_⟩)
    rw [map_nsmul, map_zero]
    exact congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨χ c, χ, rfl⟩ : R)))
  obtain ⟨t, -, ht⟩ := hinf.exists_accPt_of_subset_isCompact isCompact_univ (subset_univ _)
  have h1 := accPt_iff_nhds.1 ht (Metric.ball t (δ / 2)) (Metric.ball_mem_nhds t (by positivity))
  obtain ⟨y, ⟨hy, χ, rfl⟩, hyt⟩ := h1
  have h2 := accPt_iff_nhds.1 ht (Metric.ball t (dist (χ c) t ⊓ (δ / 2))) (Metric.ball_mem_nhds t
    (by have := dist_pos.2 hyt; positivity))
  obtain ⟨z, ⟨hz, χ', rfl⟩, -⟩ := h2
  refine ⟨χ - χ', ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    have h3 : χ c - χ' c = 0 := hcon c
    rw [Metric.mem_ball] at hz
    change dist (χ' c) t < _ at hz
    rw [← sub_eq_zero.1 h3] at hz
    have := inf_le_left (a := dist (χ c) t) (b := δ / 2)
    have h4 := dist_pos.2 hyt
    linarith
  · show ‖χ c - χ' c‖ < δ
    rw [← dist_eq_norm]
    rw [Metric.mem_ball] at hy hz
    change dist (χ c) t < _ at hy
    change dist (χ' c) t < _ at hz
    have := inf_le_right (a := dist (χ c) t) (b := δ / 2)
    linarith [dist_triangle_right (χ c) (χ' c) t]

/-- **Lemma 7**, case (Z): the subgroup `ℤ d + C`, with steps `d` and `d + c`. -/
theorem lemma7_int {d c : A} (hd : Isolated d) (hcc : CompactElt c) (hc : ¬ IsOfFinAddOrder c) :
    CloseChars (AddSubgroup.zmultiples d ⊔ (AddSubgroup.zmultiples c).topologicalClosure)
      d (d + c) := by
  let K : AddSubgroup A := (AddSubgroup.zmultiples c).topologicalClosure
  have hKc : IsCompact (K : Set A) := hcc
  have hcK : c ∈ K := AddSubgroup.le_topologicalClosure _ (AddSubgroup.mem_zmultiples c)
  have hdc : Isolated (d + c) := by
    refine (compactElt_or_isolated _).resolve_left fun h => ?_
    have h1 := isCompact_sup (J := (AddSubgroup.zmultiples (d + c)).topologicalClosure) h hKc
    have h2 : (1 : ℤ) • d ∈ (AddSubgroup.zmultiples (d + c)).topologicalClosure ⊔ K := by
      have h3 : (1 : ℤ) • d = (d + c) - c := by rw [one_smul]; abel
      rw [h3]
      exact sub_mem (AddSubgroup.mem_sup_left (AddSubgroup.le_topologicalClosure _
        (AddSubgroup.mem_zmultiples _))) (AddSubgroup.mem_sup_right hcK)
    exact one_ne_zero (hd.eq_zero_of_mem h1 h2)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  let c' : K := ⟨c, hcK⟩
  have hc' : ¬ IsOfFinAddOrder c' := by
    rwa [← Subtype.val_injective.isOfFinAddOrder_iff (f := K.subtype)]
  choose χ hχ hχc using fun k : ℕ => exists_small_chars hc' (1 / ((k : ℝ) + 1)) (by positivity)
  have hiso : ∀ e : A, Isolated e → ∀ x : K, K.subtype x ∈ AddSubgroup.zmultiples e → x = 0 := by
    rintro e he x hx
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
    have h1 : n = 0 := he.eq_zero_of_mem hKc (n := n) (by rw [hn]; exact x.2)
    rw [h1, zero_smul] at hn; exact Subtype.ext hn.symm
  choose ψ hψd hψ using fun k =>
    extend_char_isolated hd (j := K.subtype) continuous_subtype_val (hiso d hd) (χ k)
  choose θ hθd hθ using fun k =>
    extend_char_isolated hdc (j := K.subtype) continuous_subtype_val (hiso _ hdc) (χ k)
  refine ⟨ψ, θ, hψd, hθd, fun k => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hχ k
    exact ⟨x, AddSubgroup.mem_sup_right x.2, by rw [← hψ k x] at hx; exact hx⟩
  · intro Q hQ hQc ε hε
    have hfin := hd.isoHom.finite_preimage (hQc.add hKc.neg)
    obtain ⟨M, hM⟩ := (hfin.image Int.natAbs).bddAbove
    obtain ⟨k, hk⟩ := exists_nat_gt (M / ε)
    refine ⟨k, fun l hl x hx => ?_⟩
    replace hk : M / ε < l := hk.trans_le (by exact_mod_cast hl)
    clear hl
    obtain ⟨_, ⟨n, rfl⟩, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 (hQ hx)
    have hn : n.natAbs ≤ M := hM ⟨n, ⟨_, hx, -z, by simpa using hz, by
      show n • d + z + -z = n • d; abel⟩, rfl⟩
    have h1 : ψ l (n • d + z) = χ l ⟨z, hz⟩ := by
      rw [map_add, map_zsmul, hψd, smul_zero, zero_add]; exact hψ l ⟨z, hz⟩
    have h2 : θ l (n • d + z) = -(n • χ l c') + χ l ⟨z, hz⟩ := by
      have h3 : θ l d = -χ l c' := by
        have h4 : θ l c = χ l c' := hθ l c'
        have h5 := hθd l
        rw [map_add, h4] at h5; exact eq_neg_of_add_eq_zero_left h5
      rw [map_add, map_zsmul, h3, smul_neg]; congr 1; exact hθ l ⟨z, hz⟩
    show ‖ψ l (n • d + z) - θ l (n • d + z)‖ ≤ ε
    rw [h1, h2, show χ l ⟨z, hz⟩ - (-(n • χ l c') + χ l ⟨z, hz⟩) = n • χ l c' by abel]
    refine (norm_zsmul_le _ _).trans ?_
    have h3 : ‖n‖ ≤ M := by
      rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast hn
    have h6 : (0 : ℝ) < l + 1 := by positivity
    calc ‖n‖ * ‖χ l c'‖ ≤ M * (1 / (l + 1)) := by gcongr; exact (hχc l).le
      _ ≤ ε := by
        rw [div_lt_iff₀ hε] at hk
        rw [mul_one_div, div_le_iff₀ h6]
        nlinarith

/-- Case (Z): the subgroup `ℤ d + C`, with steps `d` and `d + c`. -/
theorem int_case {d c : A} (hd : Isolated d) (hcc : CompactElt c) (hc : ¬ IsOfFinAddOrder c)
    (ho : ¬ IsOpen ((AddSubgroup.zmultiples d ⊔ (AddSubgroup.zmultiples c).topologicalClosure :
      AddSubgroup A) : Set A)) : NoDecomposition d (d + c) := by
  let K : AddSubgroup A := (AddSubgroup.zmultiples c).topologicalClosure
  have hKc : IsCompact (K : Set A) := hcc
  have hcK : c ∈ K := AddSubgroup.le_topologicalClosure _ (AddSubgroup.mem_zmultiples c)
  have hHcl : IsClosed ((AddSubgroup.zmultiples d ⊔ K : AddSubgroup A) : Set A) := hd.isClosed_sup hKc
  refine no_decomposition_of_chars (S := (K : Set A)) hHcl ho ?_ hKc
    (fun x hx => AddSubgroup.mem_sup_right hx) ?_ (zero_mem K) (lemma7_int hd hcc hc)
  · apply le_antisymm
    · refine AddSubgroup.topologicalClosure_minimal _ ((AddSubgroup.closure_le _).2 ?_) hHcl
      have h1 : d ∈ AddSubgroup.zmultiples d ⊔ K :=
        AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples d)
      rintro x (rfl | rfl)
      · exact h1
      · exact add_mem h1 (AddSubgroup.mem_sup_right hcK)
    · have h1 : d ∈ AddSubgroup.closure {d, d + c} := AddSubgroup.subset_closure (by simp)
      have h2 : d + c ∈ AddSubgroup.closure {d, d + c} := AddSubgroup.subset_closure (by simp)
      have h3 : c ∈ AddSubgroup.closure {d, d + c} := by simpa using sub_mem h2 h1
      refine sup_le ((AddSubgroup.zmultiples_le_of_mem h1).trans
        (AddSubgroup.le_topologicalClosure _)) ?_
      exact AddSubgroup.topologicalClosure_mono (AddSubgroup.zmultiples_le_of_mem h3)
  · intro h hh
    obtain ⟨_, ⟨n, rfl⟩, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 hh
    exact ⟨n, by simpa using hz⟩

/-- **Theorem 2, necessity.** If (a), (b) and (c) all fail, there are `a`, `b` and a function without
a decomposition. -/
theorem necessity (ha : ¬ CondA A) (hb : ¬ CondB A) (hc : ¬ CondC A) :
    ∃ a b : A, NoDecomposition a b := by
  rcases lemma6 ha hb hc with ⟨φ, hφ, ho⟩ | ⟨d, c, hd, hcc, hci, ho⟩
  · exact ⟨_, _, line_case hφ ho⟩
  · exact ⟨_, _, int_case hd hcc hci ho⟩

omit [IsTopologicalAddGroup A] [LocallyCompactSpace A] [T2Space A] in
lemma NoDecomposition.not_dec {a b : A} (h : NoDecomposition a b) : ¬ DecompositionProperty 2 A := by
  intro hD
  obtain ⟨f, hf, hab, hF⟩ := h
  obtain ⟨g, hg, hga, g', hg', hgb, h2⟩ := hD.dec (l := [a, b]) rfl hf hab
  have h3 : f - g - g' = 0 := h2
  exact hF g g' hg.1 hg'.1 hga hgb (by rw [sub_sub, sub_eq_zero] at h3; exact h3)

end PeriodicDecompositionAbelianGroups
