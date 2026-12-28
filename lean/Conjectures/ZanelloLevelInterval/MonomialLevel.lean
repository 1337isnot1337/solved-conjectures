import Conjectures.ZanelloLevelInterval.Monomial

/-!
# Hilbert functions of the monomial constructions

The entries are `t s + q`, where `s` and `q` count divisors, and the pure power contributes one more
dimension exactly when its complementary powers do not divide members of `M`.
-/

namespace ZanelloLevelInterval

open MvPolynomial Module

variable {K : Type*} [Field K] {σ ι : Type*}

theorem exists_sum_of_mem_der [Fintype ι] {F : ι → Fun σ K} {m : ℕ} {G : Fun σ K}
    (hG : G ∈ Der m (Submodule.span K (Set.range F))) :
    ∃ g : ι → MvPolynomial σ K, (∀ i, g i ∈ Pol σ K m) ∧ G = ∑ i, con (g i) (F i) := by
  classical
  have h : Der m (Submodule.span K (Set.range F)) ≤
      LinearMap.range ((∑ i, (con.flip (F i)) ∘ₗ (Pol σ K m).subtype ∘ₗ
        LinearMap.proj i : (ι → Pol σ K m) →ₗ[K] Fun σ K)) := by
    rw [Der]
    conv_lhs => rw [← Submodule.span_eq (Pol σ K m)]
    rw [Submodule.map₂_span_span, Submodule.span_le]
    rintro _ ⟨g, hg, _, ⟨i, rfl⟩, rfl⟩
    refine ⟨Pi.single i ⟨g, hg⟩, ?_⟩
    rw [LinearMap.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · exact fun h => absurd (Finset.mem_univ i) h
  obtain ⟨g, rfl⟩ := h hG
  exact ⟨fun i => (g i).1, fun i => (g i).2, by simp [LinearMap.sum_apply]⟩

/-- In degree zero there is one dimension. -/
theorem finrank_der_top [Finite σ] {W : Submodule K (Fun σ K)} {e : ℕ} (hW : W ≤ Form σ K e)
    (h0 : W ≠ ⊥) : finrank K (Der e W) = 1 := by
  have := Fintype.ofFinite σ
  have hle := der_le_form hW (add_zero e)
  have hfin := finite_of_le_form hle
  have h1 := finrank_add_perp hle
  rw [finrank_pol, Nat.multichoose_zero_right] at h1
  have h2 : finrank K (Der e W) ≠ 0 := by
    rw [Ne, Submodule.finrank_eq_zero]
    intro hb
    obtain ⟨F, hF, hne⟩ := (Submodule.ne_bot_iff _).1 h0
    refine hne (form_eq_zero (hW hF) fun g hg => ?_)
    have h3 : con g F ∈ Der e W := con_mem_der hg hF
    rw [hb, Submodule.mem_bot] at h3
    simpa using LinearMap.congr_fun h3 1
  omega

variable {k t : ℕ} {M : Finset (Fin k →₀ ℕ)} {e : ℕ} {z : Fin k} {i₀ : Fin t} {c : K}

theorem basePart_newVars {G : Fun (Vars t M) K} (hG : G ∈ basePart (newVars K M)) (i : Fin t)
    (m : M) : con (X (Sum.inr (i, m))) G = 0 :=
  mem_basePart.1 hG i _ (Submodule.subset_span ⟨m, rfl⟩)

theorem mem_basePart_newVars {G : Fun (Vars t M) K}
    (hG : ∀ (i : Fin t) (m : M), con (X (Sum.inr (i, m))) G = 0) :
    G ∈ basePart (newVars K M) := by
  refine mem_basePart.2 fun i x hx => ?_
  have : newVars K M i ≤ LinearMap.ker (con.flip G) := by
    rw [newVars, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    exact hG i m
  exact this hx

/-- A form in the base variables is the sum of its base monomials. -/
theorem eq_sum_of_basePart {G : Fun (Vars t M) K} {j : ℕ} (hG : G ∈ Form _ K j)
    (hG' : G ∈ basePart (newVars K M)) (T : Finset (Fin k →₀ ℕ))
    (hT : ∀ b : Fin k →₀ ℕ, b.degree = j → b ∉ T → G (monomial (base t M b) 1) = 0)
    (hTj : ∀ b ∈ T, b.degree = j) :
    G = ∑ b ∈ T, G (monomial (base t M b) 1) • lc K (base t M b) := by
  classical
  rw [← sub_eq_zero]
  refine form_ext (j := j) (sub_mem hG (sum_mem fun b hb => Submodule.smul_mem _ _
    (lc_mem_form (by rw [degree_base, hTj b hb])))) fun d hd => ?_
  rw [LinearMap.sub_apply, LinearMap.sum_apply]
  by_cases hx : ∀ x, d (Sum.inr x) = 0
  · obtain ⟨b, rfl⟩ := exists_base hx
    rw [degree_base] at hd
    by_cases hb : b ∈ T
    · rw [Finset.sum_eq_single b, LinearMap.smul_apply, lc_apply, coeff_monomial,
        ite_eq_left rfl, smul_eq_mul, mul_one, sub_self]
      · intro b' _ hne
        rw [LinearMap.smul_apply, lc_apply, coeff_monomial,
          ite_eq_right (fun h => hne (base_injective h).symm), smul_zero]
      · exact fun h => absurd hb h
    · rw [hT b hd hb, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun b' hb' => ?_
      rw [LinearMap.smul_apply, lc_apply, coeff_monomial,
        ite_eq_right (fun h => hb (by rw [base_injective h]; exact hb')), smul_zero]
  · push Not at hx
    obtain ⟨x, hx⟩ := hx
    have h1 : ∀ G' : Fun (Vars t M) K, con (X (Sum.inr x)) G' = 0 → G' (monomial d 1) = 0 := by
      intro G' hG'
      have hle : Finsupp.single (Sum.inr x) 1 ≤ d := by
        simpa [Nat.one_le_iff_ne_zero] using hx
      have : monomial d (1 : K) =
          X (Sum.inr x) * monomial (d - Finsupp.single (Sum.inr x) 1) 1 := by
        rw [X, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le hle]
      rw [this]
      exact LinearMap.congr_fun hG' _
    rw [h1 G (basePart_newVars hG' x.1 x.2), zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [LinearMap.smul_apply, h1 _ (con_new_lc_base x b), smul_zero]

theorem mform_apply_base (i : Fin t) (b : Fin k →₀ ℕ) (g : MvPolynomial (Vars t M) K)
    (hb : ∀ m ∈ M, ¬ b ≤ m) (c : K) :
    mform K M e z i₀ c i (g * monomial (base t M b) 1) =
      (if i = i₀ then c else 0) *
        (g * monomial (base t M b) 1).coeff (base t M (Finsupp.single z (e + 1))) := by
  classical
  rw [mform, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, lc_apply, smul_eq_mul,
    Finset.sum_eq_zero, zero_add]
  intro m _
  rw [lc_apply, coeff_mul_monomial', ite_eq_right]
  intro h
  refine hb m.1 m.2 fun i => ?_
  simpa [term] using h (Sum.inl i)

/-- The base part of the contractions of the monomial forms. -/
theorem finrank_basePart_mform (hM : ∀ m ∈ M, m.degree = e) {i j : ℕ} (hij : i + j = e + 1)
    (hi : 1 ≤ i)
    [Decidable (c ≠ 0 ∧ Finsupp.single z i ∉ divs M i ∧ Finsupp.single z j ∉ divs M j)] :
    finrank K ↥(Der i (Submodule.span K (Set.range (mform K M e z i₀ c))) ⊓
        basePart (newVars K M)) =
      (divs M j).card + if c ≠ 0 ∧ Finsupp.single z i ∉ divs M i ∧ Finsupp.single z j ∉ divs M j
        then 1 else 0 := by
  classical
  have hne : Nonempty (Fin t) := ⟨i₀⟩
  have hB := mform_blocks (K := K) (z := z) (i₀ := i₀) (c := c) hM
  set W := Submodule.span K (Set.range (mform K M e z i₀ c)) with hW
  have hlow : Submodule.span K ((fun b => lc K (base t M b)) '' (divs M j : Set (Fin k →₀ ℕ))) ≤
      Der i W ⊓ basePart (newVars K M) := by
    rw [← der_mspace hM (by omega : (i - 1) + j = e)]
    have := hB.der_C_le (i - 1)
    rwa [Nat.sub_add_cancel hi] at this
  have hform : ∀ G ∈ Der i W, G ∈ Form _ K j := fun G hG => der_le_form hB.span_le hij hG
  have hdiv : ∀ b : Fin k →₀ ℕ, b.degree = j → b ∉ divs M j → ∀ m ∈ M, ¬ b ≤ m :=
    fun b hb h m hm hle => h (mem_divs.2 ⟨⟨m, hm, hle⟩, hb⟩)
  -- values at base monomials outside the divisors
  have hval : ∀ (b : Fin k →₀ ℕ), b.degree = j → b ∉ divs M j →
      ∀ (g : Fin t → MvPolynomial (Vars t M) K),
      (∑ l, con (g l) (mform K M e z i₀ c l)) (monomial (base t M b) 1) =
        c * (g i₀ * monomial (base t M b) 1).coeff (base t M (Finsupp.single z (e + 1))) := by
    intro b hb hbM g
    rw [LinearMap.sum_apply, Finset.sum_eq_single i₀]
    · rw [con_apply, mform_apply_base _ _ _ (hdiv b hb hbM), ite_eq_left rfl]
    · intro l _ hl
      rw [con_apply, mform_apply_base _ _ _ (hdiv b hb hbM), ite_eq_right hl, zero_mul]
    · exact fun h => absurd (Finset.mem_univ i₀) h
  have hpow : ∀ (b : Fin k →₀ ℕ), b.degree = j → b ≠ Finsupp.single z j →
      ¬ base t M b ≤ base t M (Finsupp.single z (e + 1)) := by
    intro b hb hne h
    refine hne (Finsupp.ext fun l => ?_)
    have h1 := le_of_base_le h
    have h2 : ∀ l, l ≠ z → b l = 0 := fun l hl => by
      have := h1 l
      rw [Finsupp.single_eq_of_ne hl] at this
      omega
    by_cases hl : l = z
    · subst hl
      rw [Finsupp.degree_eq_sum, Finset.sum_eq_single l (fun l' _ h => h2 l' h)
        (fun h => absurd (Finset.mem_univ l) h)] at hb
      rw [hb, Finsupp.single_eq_same]
    · rw [h2 l hl, Finsupp.single_eq_of_ne hl]
  have hzero : ∀ G ∈ Der i W, ∀ (b : Fin k →₀ ℕ), b.degree = j → b ∉ divs M j →
      b ≠ Finsupp.single z j → G (monomial (base t M b) 1) = 0 := by
    intro G hG b hb hbM hbz
    obtain ⟨g, -, rfl⟩ := exists_sum_of_mem_der hG
    rw [hval b hb hbM, coeff_mul_monomial', ite_eq_right (hpow b hb hbz), mul_zero]
  have hdegz : (Finsupp.single z j).degree = j := Finsupp.degree_single _ _
  split_ifs with hcond
  · obtain ⟨hc, hzi, hzj⟩ := hcond
    have hT : Der i W ⊓ basePart (newVars K M) = Submodule.span K ((fun b => lc K (base t M b)) ''
        ((insert (Finsupp.single z j) (divs M j) : Finset (Fin k →₀ ℕ)) :
          Set (Fin k →₀ ℕ))) := by
      apply le_antisymm
      · rintro G ⟨hG, hG'⟩
        rw [eq_sum_of_basePart (hform G hG) hG' (insert (Finsupp.single z j) (divs M j))
          (fun b hb hbT => hzero G hG b hb (fun h => hbT (Finset.mem_insert_of_mem h))
            (fun h => hbT (h ▸ Finset.mem_insert_self _ _)))
          (fun b hb => by
            rcases Finset.mem_insert.1 hb with rfl | hb
            · exact hdegz
            · exact (mem_divs.1 hb).2)]
        exact Submodule.sum_mem _ fun b hb =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, hb, rfl⟩)
      · rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert]
        refine sup_le ?_ hlow
        rw [Submodule.span_singleton_le_iff_mem]
        refine ⟨?_, mem_basePart_newVars fun l m => con_new_lc_base _ _⟩
        have h1 : con (monomial (base t M (Finsupp.single z i)) 1) (mform K M e z i₀ c i₀) =
            c • lc K (base t M (Finsupp.single z j)) := by
          rw [mform, map_add, map_smul, map_sum, Finset.sum_eq_zero, zero_add, ite_eq_left rfl]
          · rw [show e + 1 = j + i by omega, Finsupp.single_add, base_add, con_monomial_lc_add]
          · intro m _
            refine con_monomial_lc_of_not_le fun h => ?_
            refine hzi (mem_divs.2 ⟨⟨m.1, m.2, fun l => ?_⟩, Finsupp.degree_single _ _⟩)
            simpa [term] using h (Sum.inl l)
        have h2 : con (monomial (base t M (Finsupp.single z i)) 1) (mform K M e z i₀ c i₀) ∈
            Der i W := con_mem_der (isHomogeneous_monomial _
              (by rw [degree_base, Finsupp.degree_single])) (Submodule.subset_span ⟨i₀, rfl⟩)
        rw [h1] at h2
        have h3 := Submodule.smul_mem _ c⁻¹ h2
        rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h3
    rw [hT, finrank_span_lc _ _ base_injective, Finset.card_insert_of_notMem hzj]
  · have hT : Der i W ⊓ basePart (newVars K M) = Submodule.span K ((fun b => lc K (base t M b)) ''
        (divs M j : Set (Fin k →₀ ℕ))) := by
      refine le_antisymm ?_ hlow
      rintro G ⟨hG, hG'⟩
      have hGz : Finsupp.single z j ∉ divs M j →
          G (monomial (base t M (Finsupp.single z j)) 1) = 0 := by
        intro hzj
        obtain ⟨g, -, rfl⟩ := exists_sum_of_mem_der hG
        rw [hval _ hdegz hzj]
        by_cases hc : c = 0
        · rw [hc, zero_mul]
        · have hzi : Finsupp.single z i ∈ divs M i := by
            by_contra h
            exact hcond ⟨hc, h, hzj⟩
          obtain ⟨⟨m, hm, hle⟩, -⟩ := mem_divs.1 hzi
          have h1 := basePart_newVars hG' i₀ ⟨m, hm⟩
          rw [map_sum, Finset.sum_eq_single i₀] at h1
          · rw [con_comm, con_new, ite_eq_left rfl] at h1
            have h2 := LinearMap.congr_fun h1 (monomial (base t M (m - Finsupp.single z i)) 1)
            rw [con_apply, lc_apply, LinearMap.zero_apply] at h2
            have h3 : base t M m = base t M (Finsupp.single z i) +
                base t M (m - Finsupp.single z i) := by
              rw [← base_add, add_tsub_cancel_of_le hle]
            dsimp only at h2
            rw [h3, coeff_mul_monomial, mul_one] at h2
            rw [← hij, Finsupp.single_add, base_add, coeff_mul_monomial, h2, zero_mul, mul_zero]
          · intro l _ hl
            rw [con_comm, con_new, ite_eq_right hl.symm, map_zero]
          · exact fun h => absurd (Finset.mem_univ i₀) h
      rw [eq_sum_of_basePart (hform G hG) hG' (divs M j) (fun b hb hbT => by
          by_cases hbz : b = Finsupp.single z j
          · subst hbz; exact hGz hbT
          · exact hzero G hG b hb hbT hbz)
        (fun b hb => (mem_divs.1 hb).2)]
      exact Submodule.sum_mem _ fun b hb =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, hb, rfl⟩)
    rw [hT, finrank_span_lc _ _ base_injective, add_zero]

theorem mform_linearIndependent (hne : M.Nonempty) :
    LinearIndependent K (mform K M e z i₀ c) := by
  classical
  obtain ⟨m, hm⟩ := hne
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have h1 := congrArg (con (X (Sum.inr (i, ⟨m, hm⟩)))) ha
  rw [map_sum, map_zero, Finset.sum_eq_single i] at h1
  · rw [map_smul, con_new, ite_eq_left rfl] at h1
    have h2 := LinearMap.congr_fun h1 (monomial (base t M m) 1)
    simpa [lc_apply] using h2
  · intro l _ hl
    rw [map_smul, con_new, ite_eq_right hl.symm, smul_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- The Hilbert function of the monomial construction. The proposition `P` says whether a pure power
of the base variable `z` is added to one form. -/
theorem isLevelHilbert_of_monomials (K : Type*) [Field K] {k t e : ℕ} {M : Finset (Fin k →₀ ℕ)}
    (hM : ∀ m ∈ M, m.degree = e) (hne : M.Nonempty) (ht : 0 < t) (z : Fin k) (P : Prop)
    {h : ℕ → ℕ} (h0 : h 0 = 1) (htop : h (e + 1) = t) (hbig : ∀ j, e + 1 < j → h j = 0)
    (hP : ∀ i j, i + j = e + 1 → 1 ≤ i → 1 ≤ j → P → Finsupp.single z i ∉ divs M i →
      Finsupp.single z j ∉ divs M j → h j = t * (divs M i).card + (divs M j).card + 1)
    (hP' : ∀ i j, i + j = e + 1 → 1 ≤ i → 1 ≤ j →
      ¬ (P ∧ Finsupp.single z i ∉ divs M i ∧ Finsupp.single z j ∉ divs M j) →
      h j = t * (divs M i).card + (divs M j).card) :
    IsLevelHilbert K (e + 1) h := by
  classical
  let i₀ : Fin t := ⟨0, ht⟩
  have hnon : Nonempty (Fin t) := ⟨i₀⟩
  let c : K := if P then 1 else 0
  have hc : c ≠ 0 ↔ P := by
    by_cases hp : P <;> simp [c, hp]
  let F := mform K M e z i₀ c
  have hB : Blocks F (mspace K t M) (newVars K M) (e + 1) k := mform_blocks hM
  have hli : LinearIndependent K F := mform_linearIndependent hne
  have hbot : Submodule.span K (Set.range F) ≠ ⊥ := by
    refine (Submodule.ne_bot_iff _).2 ⟨F i₀, Submodule.subset_span ⟨i₀, rfl⟩, hli.ne_zero i₀⟩
  refine isLevelHilbert_of_isSystem (W := Submodule.span K (Set.range F))
    ⟨hB.span_le, hbot, fun i j hij => ?_, hbig⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [h0, show i = e + 1 by omega]
    exact finrank_der_top hB.span_le hbot
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [der_zero, finrank_span_eq_card hli, Fintype.card_fin, show j = e + 1 by omega, htop]
  · have h1 := hB.finrank_der (m := i) (j := j - 1) (by omega)
    rw [der_mspace hM (by omega : j - 1 + i = e), finrank_span_lc _ _ base_injective,
      Fintype.card_fin, finrank_basePart_mform hM hij hi, ← add_assoc] at h1
    rw [h1]
    split_ifs with hcond
    · exact (hP i j hij hi hj (hc.1 hcond.1) hcond.2.1 hcond.2.2).symm
    · exact (hP' i j hij hi hj fun h => hcond ⟨hc.2 h.1, h.2⟩).symm

end ZanelloLevelInterval
