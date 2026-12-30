import Conjectures.SeparablePackingConstant.C0

/-!
# James' distortion theorem for `c₀`

A space with a copy of `c₀` contains, for every `Λ > 1`, a sequence `u` with
`Λ⁻¹ max |a_i| ≤ ‖∑ a_i u_i‖ ≤ max |a_i|`. The coordinate functionals extend to the whole space
with norm at most `Λ`.
-/

namespace SeparablePackingConstant

open Set Filter Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The lengths of combinations with coefficients in `[-1, 1]` and indices at least `n`. -/
def tailSet (w : ℕ → X) (n : ℕ) : Set ℝ :=
  {r | ∃ (F : Finset ℕ) (a : ℕ → ℝ), (∀ i ∈ F, n ≤ i) ∧ (∀ i ∈ F, |a i| ≤ 1) ∧
    r = ‖∑ i ∈ F, a i • w i‖}

/-- **James' distortion theorem for `c₀`.** -/
theorem IsC0Seq.james {c C : ℝ} (hc : 0 < c) {w : ℕ → X} (hw : IsC0Seq c C w) {Λ : ℝ}
    (hΛ : 1 < Λ) : ∃ u : ℕ → X, IsC0Seq Λ⁻¹ 1 u := by
  classical
  set K : ℕ → ℝ := fun n => sSup (tailSet w n) with hK
  have hbdd : ∀ n, BddAbove (tailSet w n) := fun n => ⟨C, by
    rintro _ ⟨F, a, -, ha, rfl⟩
    simpa using (hw F a 1 zero_le_one ha).1⟩
  have hKc : ∀ n, c ≤ K n := fun n => by
    refine le_trans ?_ (le_csSup (hbdd n) ⟨{n}, 1, by simp, by simp, rfl⟩)
    have := (hw {n} 1 1 zero_le_one (by simp)).2 n (by simp)
    simpa using this
  have hbelow : BddBelow (range K) := ⟨c, by rintro _ ⟨n, rfl⟩; exact hKc n⟩
  set K₀ := sInf (range K) with hK₀
  have hK₀c : c ≤ K₀ := le_csInf (range_nonempty K) (by rintro _ ⟨n, rfl⟩; exact hKc n)
  have hK₀0 : 0 < K₀ := by linarith
  -- a constant `t < 1` with `2 t² - 1 ≥ Λ⁻¹`
  have hΛ0 : 0 < Λ := by linarith
  have hΛi : Λ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hΛ
  have hΛi0 : 0 < Λ⁻¹ := by positivity
  obtain ⟨t, ht0, ht1, ht2⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ Λ⁻¹ ≤ 2 * (t * t) - 1 := by
    refine ⟨(1 + (1 + Λ⁻¹) / 2) / 2, by positivity, by linarith, ?_⟩
    nlinarith [sq_nonneg (1 - Λ⁻¹)]
  obtain ⟨_, ⟨n₀, rfl⟩, hn₀⟩ := exists_lt_of_csInf_lt (range_nonempty K)
    (show sInf (range K) < K₀ / t by rw [← hK₀, lt_div_iff₀ ht0]; nlinarith)
  have hKn0 : 0 < K n₀ := hc.trans_le (hKc n₀)
  -- successive long blocks
  obtain ⟨B, hB, hBr⟩ := exists_seq_of_forall_finset_exists (α := Finset ℕ × (ℕ → ℝ))
    (fun p => (∀ i ∈ p.1, n₀ ≤ i ∧ |p.2 i| ≤ 1) ∧ t * K₀ < ‖∑ i ∈ p.1, p.2 i • w i‖)
    (fun p q => ∀ i ∈ p.1, ∀ j ∈ q.1, i < j) (by
      intro s _
      set m := max n₀ (s.sup (fun p => p.1.sup id) + 1) with hm
      have h1 : t * K₀ < K m := lt_of_lt_of_le (by nlinarith) (csInf_le hbelow ⟨m, rfl⟩)
      obtain ⟨_, ⟨F, a, hF, ha, rfl⟩, h2⟩ := exists_lt_of_lt_csSup
        (⟨_, ∅, 0, by simp, by simp, rfl⟩ : (tailSet w m).Nonempty) h1
      refine ⟨(F, a), ⟨fun i hi => ⟨(le_max_left _ _).trans (hF i hi), ha i hi⟩, h2⟩, ?_⟩
      intro p hp i hi j hj
      have h3 : i ≤ p.1.sup id := Finset.le_sup (f := id) hi
      have h4 : p.1.sup id ≤ s.sup (fun p => p.1.sup id) :=
        Finset.le_sup (f := fun p : Finset ℕ × (ℕ → ℝ) => p.1.sup id) hp
      have := hF j hj
      omega)
  have hdisj : ∀ i j x, x ∈ (B i).1 → x ∈ (B j).1 → i = j := by
    intro i j x hi hj
    rcases lt_trichotomy i j with h | h | h
    · exact absurd (hBr i j h x hi x hj) (lt_irrefl _)
    · exact h
    · exact absurd (hBr j i h x hj x hi) (lt_irrefl _)
  let u : ℕ → X := fun j => (K n₀)⁻¹ • ∑ i ∈ (B j).1, (B j).2 i • w i
  -- the upper estimate
  have hup : ∀ (F : Finset ℕ) (a : ℕ → ℝ) (M : ℝ), 0 ≤ M → (∀ i ∈ F, |a i| ≤ M) →
      ‖∑ i ∈ F, a i • u i‖ ≤ M := by
    intro F a M hM ha
    rcases hM.eq_or_lt with rfl | hM0
    · rw [Finset.sum_eq_zero fun i hi => by rw [abs_nonpos_iff.1 (ha i hi), zero_smul], norm_zero]
    let β : ℕ → ℝ := fun x => ∑ j ∈ F, if x ∈ (B j).1 then M⁻¹ * (a j * (B j).2 x) else 0
    have hβ : ∀ j ∈ F, ∀ x ∈ (B j).1, β x = M⁻¹ * (a j * (B j).2 x) := by
      intro j hj x hx
      simp only [β]
      rw [Finset.sum_eq_single_of_mem j hj fun i _ hij => ite_eq_right fun h =>
        hij (hdisj i j x h hx), ite_eq_left hx]
    have e : ∑ i ∈ F, a i • u i =
        (M * (K n₀)⁻¹) • ∑ x ∈ F.biUnion fun j => (B j).1, β x • w x := by
      rw [Finset.sum_biUnion (fun i _ j _ hij => Finset.disjoint_left.2 fun x hx hx' =>
        hij (hdisj i j x hx hx')), Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [u]
      rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hβ j hj x hx, smul_smul, smul_smul, smul_smul]
      congr 1
      field_simp
    have h1 : ‖∑ x ∈ F.biUnion fun j => (B j).1, β x • w x‖ ≤ K n₀ := by
      refine le_csSup (hbdd n₀) ⟨_, β, ?_, ?_, rfl⟩
      · intro x hx
        obtain ⟨j, -, hx⟩ := Finset.mem_biUnion.1 hx
        exact ((hB j).1 x hx).1
      · intro x hx
        obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.1 hx
        rw [hβ j hj x hx, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < M⁻¹)]
        have h1 := ha j hj
        have h2 := ((hB j).1 x hx).2
        calc M⁻¹ * (|a j| * |(B j).2 x|) ≤ M⁻¹ * (M * 1) := by gcongr
          _ = 1 := by field_simp
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc M * (K n₀)⁻¹ * ‖_‖ ≤ M * (K n₀)⁻¹ * K n₀ := by gcongr
      _ = M := by field_simp
  have hlow : ∀ j, t * t ≤ ‖u j‖ := by
    intro j
    simp only [u]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, le_div_iff₀ hKn0]
    have h1 := (hB j).2
    rw [lt_div_iff₀ ht0] at hn₀
    have h2 : t * (K n₀ * t) ≤ t * K₀ := by gcongr
    linarith
  refine ⟨u, fun F a M hM ha => ⟨by rw [one_mul]; exact hup F a M hM ha, fun k₀ hk₀ => ?_⟩⟩
  obtain ⟨k, hk, hmax⟩ := F.exists_max_image (fun i => |a i|) ⟨k₀, hk₀⟩
  refine le_trans (mul_le_mul_of_nonneg_left (hmax k₀ hk₀) hΛi0.le) ?_
  -- change the signs of all other coefficients
  have h1 := hup F (fun i => if i = k then a i else -a i) |a k| (abs_nonneg _) fun i hi => by
    split_ifs
    · exact hmax i hi
    · rw [abs_neg]; exact hmax i hi
  have e : ∑ i ∈ F, a i • u i + ∑ i ∈ F, (if i = k then a i else -a i) • u i =
      (2 * a k) • u k := by
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single_of_mem k hk]
    · rw [ite_eq_left rfl, ← add_smul, two_mul]
    · intro i _ hik
      rw [ite_eq_right hik, neg_smul, add_neg_cancel]
  have h2 := norm_add_le (∑ i ∈ F, a i • u i) (∑ i ∈ F, (if i = k then a i else -a i) • u i)
  rw [e, norm_smul, Real.norm_eq_abs, abs_mul, abs_two] at h2
  have h3 : 2 * |a k| * (t * t) ≤ 2 * |a k| * ‖u k‖ := by gcongr; exact hlow k
  have h4 : Λ⁻¹ * |a k| ≤ (2 * (t * t) - 1) * |a k| := by gcongr
  linarith

/-- The coordinate functionals of a sequence equivalent to the basis of `c₀` extend to the whole
space. -/
theorem IsC0Seq.exists_functionals {c C : ℝ} (hc : 0 < c) {u : ℕ → X} (hu : IsC0Seq c C u) :
    ∃ φ : ℕ → StrongDual ℝ X, (∀ i j, φ i (u j) = if j = i then 1 else 0) ∧ ∀ i, ‖φ i‖ ≤ c⁻¹ := by
  classical
  have hli : LinearIndependent ℝ u := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have h1 := (hu s g (∑ j ∈ s, |g j|) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      fun j hj => Finset.single_le_sum (f := fun j => |g j|) (fun _ _ => abs_nonneg _) hj).2 i hi
    rw [hg, norm_zero] at h1
    have h2 : |g i| ≤ 0 := by nlinarith [abs_nonneg (g i)]
    exact abs_nonpos_iff.1 h2
  have hbd : ∀ i (x : Submodule.span ℝ (range u)), ‖hli.repr x i‖ ≤ c⁻¹ * ‖x‖ := by
    intro i x
    set r := hli.repr x with hr
    have hx : (x : X) = ∑ j ∈ r.support, r j • u j := by
      rw [← hli.linearCombination_repr x, Finsupp.linearCombination_apply]; rfl
    by_cases hi : i ∈ r.support
    · have h1 := (hu r.support r (∑ j ∈ r.support, |r j|)
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        fun j hj => Finset.single_le_sum (f := fun j => |r j|) (fun _ _ => abs_nonneg _) hj).2 i hi
      rw [← hx] at h1
      rw [inv_mul_eq_div, le_div_iff₀' hc]
      exact h1
    · rw [Finsupp.notMem_support_iff.1 hi, norm_zero]; positivity
  choose φ hφ hφn using fun i => exists_extension_norm_eq (Submodule.span ℝ (range u))
    (((Finsupp.lapply i : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ) ∘ₗ hli.repr).mkContinuous c⁻¹ (hbd i))
  refine ⟨φ, fun i j => ?_, fun i => ?_⟩
  · have h1 := hφ i ⟨u j, Submodule.subset_span (mem_range_self j)⟩
    rw [h1]
    change hli.repr ⟨u j, _⟩ i = _
    rw [hli.repr_eq_single j _ rfl, Finsupp.single_apply]
  · rw [hφn]
    exact LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- All the data that Section 5 uses: an almost isometric basis of `c₀`, coordinate functionals and
a weak* limit of these functionals along an ultrafilter. -/
theorem ContainsC0.exists_system (h : ContainsC0 X) {Λ : ℝ} (hΛ : 1 < Λ) :
    ∃ (u : ℕ → X) (φ : ℕ → StrongDual ℝ X) (φ₀ : StrongDual ℝ X),
      (∀ (F : Finset ℕ) (s : ℕ → ℝ), (∀ i ∈ F, |s i| ≤ 1) → ‖∑ i ∈ F, s i • u i‖ ≤ 1) ∧
      (∀ i j, φ i (u j) = if j = i then 1 else 0) ∧ (∀ i, ‖φ i‖ ≤ Λ) ∧
      ∀ x, Tendsto (fun i => φ i x) (hyperfilter ℕ) (𝓝 (φ₀ x)) := by
  obtain ⟨c, C, hc, w, hw⟩ := h.exists_seq
  obtain ⟨u, hu⟩ := hw.james hc hΛ
  obtain ⟨φ, h1, h2⟩ := hu.exists_functionals (by positivity)
  rw [inv_inv] at h2
  obtain ⟨φ₀, -, h3⟩ := exists_dual_limit (hyperfilter ℕ) h2
  exact ⟨u, φ, φ₀, fun F s hs => by simpa using (hu F s 1 zero_le_one hs).1, h1, h2, h3⟩

end SeparablePackingConstant
