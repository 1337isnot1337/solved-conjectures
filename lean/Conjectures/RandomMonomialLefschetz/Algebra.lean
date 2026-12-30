import Conjectures.RandomMonomialLefschetz.Defs
import Conjectures.UnexpectedParametersAcyclic.Algebra

/-!
# Quotients by monomial ideals and the test for the weak Lefschetz property

The Hilbert function counts monomials. `not_hasWLP` is Lemma 6 of the written proof.
-/

namespace RandomMonomialLefschetz

open MvPolynomial HollebenSkeletonQuestions

variable {n : ℕ} {K : Type*} [Field K]

/-- The multiples of the monomials in `M`. -/
def up (M : Set (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ) := {u | ∃ m ∈ M, m ≤ u}

theorem up_mono {M : Set (Fin n →₀ ℕ)} {u v : Fin n →₀ ℕ} (hu : u ∈ up M) (h : u ≤ v) :
    v ∈ up M := by
  obtain ⟨m, hm, hmu⟩ := hu
  exact ⟨m, hm, hmu.trans h⟩

theorem up_union (M N : Set (Fin n →₀ ℕ)) : up (M ∪ N) = up M ∪ up N := by
  ext u; simp [up, or_and_right, exists_or]

theorem hasExponents_monIdeal (M : Set (Fin n →₀ ℕ)) : HasExponents (monIdeal K M) (up M) :=
  fun _ => mem_ideal_span_monomial_image

theorem monIdeal_sup (M N : Set (Fin n →₀ ℕ)) :
    monIdeal K M ⊔ monIdeal K N = monIdeal K (M ∪ N) := by
  rw [monIdeal, monIdeal, monIdeal, Set.image_union, Ideal.span_union]

theorem purePowers_eq (e : ℕ) :
    purePowers n K e = monIdeal K (Set.range fun i => Finsupp.single i e) := by
  rw [purePowers, monIdeal, ← Set.range_comp]
  congr 2; funext i; exact X_pow_eq_monomial

/-- The monomials that divide no element of `B`. -/
def nonDivisors (B : Set (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ) := {u | ∀ b ∈ B, ¬ u ≤ b}

theorem up_nonDivisors (B : Set (Fin n →₀ ℕ)) : up (nonDivisors B) = nonDivisors B := by
  ext u
  exact ⟨fun ⟨m, hm, hmu⟩ b hb h => hm b hb (hmu.trans h), fun h => ⟨u, h, le_rfl⟩⟩

/-- The ideal of the level algebra is spanned by the monomials that divide no element of `B`. -/
theorem levelIdeal_eq (B : Set (Fin n →₀ ℕ)) : levelIdeal K B = monIdeal K (nonDivisors B) := by
  ext f
  rw [hasExponents_monIdeal, up_nonDivisors]
  change (∀ b ∈ B, contract f b = 0) ↔ _
  simp only [contract_eq_zero_iff]
  constructor
  · intro h u hu b hb hub
    exact mem_support_iff.mp hu (h b hb u hub)
  · intro h b hb s hs
    by_contra hne
    exact h s (mem_support_iff.mpr hne) b hb hs

theorem hilb_monIdeal (M : Set (Fin n →₀ ℕ)) (d : ℕ) :
    hilb (monIdeal K M) d = {u : Fin n →₀ ℕ | u ∉ up M ∧ u.degree = d}.ncard :=
  UnexpectedParametersAcyclic.finrank_gradedPiece (hasExponents_monIdeal M) d

/-! ### The Lefschetz maps -/

theorem mem_gradedPiece {I : Ideal (MvPolynomial (Fin n) K)} {f : MvPolynomial (Fin n) K} {d : ℕ}
    (hf : f.IsHomogeneous d) : Ideal.Quotient.mkₐ K I f ∈ gradedPiece I d := ⟨f, hf, rfl⟩

theorem injective_iff {I : Ideal (MvPolynomial (Fin n) K)} {l : MvPolynomial (Fin n) K}
    (hl : l.IsHomogeneous 1) (d : ℕ) : Function.Injective (mulPow I hl d 1) ↔
      ∀ f : MvPolynomial (Fin n) K, f.IsHomogeneous d → l * f ∈ I → f ∈ I := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h f hf hlf
    have h1 := h ⟨_, mem_gradedPiece hf⟩ (Subtype.ext ?_)
    · exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val h1)
    · change Ideal.Quotient.mk I l ^ 1 * Ideal.Quotient.mk I f = 0
      rw [pow_one, ← map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hlf
  · rintro h ⟨_, f, hf, rfl⟩ h0
    refine Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr (h f hf ?_))
    have h1 : Ideal.Quotient.mk I l ^ 1 * Ideal.Quotient.mk I f = 0 := congrArg Subtype.val h0
    rw [pow_one, ← map_mul] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.mp h1

theorem surjective_iff {I : Ideal (MvPolynomial (Fin n) K)} {l : MvPolynomial (Fin n) K}
    (hl : l.IsHomogeneous 1) (d : ℕ) : Function.Surjective (mulPow I hl d 1) ↔
      ∀ g : MvPolynomial (Fin n) K, g.IsHomogeneous (d + 1) →
        ∃ f : MvPolynomial (Fin n) K, f.IsHomogeneous d ∧ l * f - g ∈ I := by
  have key : ∀ f g : MvPolynomial (Fin n) K,
      Ideal.Quotient.mk I l ^ 1 * Ideal.Quotient.mk I f = Ideal.Quotient.mk I g ↔
        l * f - g ∈ I := fun f g => by
    rw [pow_one, ← map_mul, Ideal.Quotient.eq]
  constructor
  · intro h g hg
    obtain ⟨⟨_, f, hf, rfl⟩, h1⟩ := h ⟨_, mem_gradedPiece hg⟩
    exact ⟨f, hf, (key f g).mp (congrArg Subtype.val h1)⟩
  · rintro h ⟨_, g, hg, rfl⟩
    obtain ⟨f, hf, h1⟩ := h g hg
    exact ⟨⟨_, mem_gradedPiece hf⟩, Subtype.ext ((key f g).mpr h1)⟩

theorem finite_gradedPiece (I : Ideal (MvPolynomial (Fin n) K)) (d : ℕ) :
    Module.Finite K (gradedPiece I d) := by
  have h : gradedPiece I d ≤ Submodule.span K
      ((fun u => Ideal.Quotient.mkₐ K I (monomial u 1)) '' {u : Fin n →₀ ℕ | u.degree = d}) := by
    rintro _ ⟨p, hp, rfl⟩
    rw [p.as_sum, map_sum]
    refine Submodule.sum_mem _ fun u hu => ?_
    have hd : u.degree = d := by
      by_contra h'
      exact mem_support_iff.mp hu (hp.coeff_eq_zero h')
    have h1 : (monomial u (p.coeff u) : MvPolynomial (Fin n) K) = p.coeff u • monomial u 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [h1, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, hd, rfl⟩)
  have := FiniteDimensional.span_of_finite K
    ((UnexpectedParametersAcyclic.finite_degree (V := Fin n) d).image
      fun u => Ideal.Quotient.mkₐ K I (monomial u (1 : K)))
  exact Submodule.finiteDimensional_of_le h

theorem hilb_le_of_injective {I : Ideal (MvPolynomial (Fin n) K)} {l : MvPolynomial (Fin n) K}
    {hl : l.IsHomogeneous 1} {d : ℕ} (h : Function.Injective (mulPow I hl d 1)) :
    hilb I d ≤ hilb I (d + 1) :=
  have := finite_gradedPiece I (d + 1)
  LinearMap.finrank_le_finrank_of_injective h

theorem hilb_le_of_surjective {I : Ideal (MvPolynomial (Fin n) K)} {l : MvPolynomial (Fin n) K}
    {hl : l.IsHomogeneous 1} {d : ℕ} (h : Function.Surjective (mulPow I hl d 1)) :
    hilb I (d + 1) ≤ hilb I d :=
  have := finite_gradedPiece I d
  LinearMap.finrank_le_finrank_of_surjective h

theorem injective_of_surjective {I : Ideal (MvPolynomial (Fin n) K)} {l : MvPolynomial (Fin n) K}
    {hl : l.IsHomogeneous 1} {d : ℕ} (h : Function.Surjective (mulPow I hl d 1))
    (hle : hilb I d ≤ hilb I (d + 1)) : Function.Injective (mulPow I hl d 1) := by
  have := finite_gradedPiece I d
  have := finite_gradedPiece I (d + 1)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hle.antisymm (hilb_le_of_surjective h))).mpr h

/-- Once a multiplication map is surjective, the next one is surjective. -/
theorem surjective_succ {I : Ideal (MvPolynomial (Fin n) K)} {l : MvPolynomial (Fin n) K}
    (hl : l.IsHomogeneous 1) {d : ℕ} (h : Function.Surjective (mulPow I hl d 1)) :
    Function.Surjective (mulPow I hl (d + 1) 1) := by
  rw [surjective_iff] at h ⊢
  intro g hg
  have hm : ∀ u ∈ g.support, ∃ f : MvPolynomial (Fin n) K, f.IsHomogeneous (d + 1) ∧
      l * f - monomial u (g.coeff u) ∈ I := fun u hu => by
    have hd : u.degree = d + 1 + 1 := by
      by_contra h'
      exact mem_support_iff.mp hu (hg.coeff_eq_zero h')
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra hne
      push Not at hne
      have : u = 0 := Finsupp.ext hne
      rw [this, map_zero] at hd
      omega
    have hle : Finsupp.single i 1 ≤ u := Finsupp.single_le_iff.mpr (by omega)
    have hu' : (u - Finsupp.single i 1).degree = d + 1 := by
      have h1 := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
      rw [map_add, Finsupp.degree_single, hd] at h1
      omega
    obtain ⟨f, hf, h1⟩ := h (monomial (u - Finsupp.single i 1) (g.coeff u))
      (isHomogeneous_monomial _ hu')
    refine ⟨X i * f, by simpa [add_comm] using (isHomogeneous_X K i).mul hf, ?_⟩
    have h2 : (monomial u (g.coeff u) : MvPolynomial (Fin n) K) =
        X i * monomial (u - Finsupp.single i 1) (g.coeff u) := by
      rw [X, monomial_mul_monomial, one_mul, add_comm, tsub_add_cancel_of_le hle]
    rw [h2, show l * (X i * f) - X i * monomial (u - Finsupp.single i 1) (g.coeff u) =
      X i * (l * f - monomial (u - Finsupp.single i 1) (g.coeff u)) by ring]
    exact I.mul_mem_left _ h1
  choose! F hF1 hF2 using hm
  refine ⟨∑ u ∈ g.support, F u, IsHomogeneous.sum _ _ _ hF1, ?_⟩
  have : l * ∑ u ∈ g.support, F u - g =
      ∑ u ∈ g.support, (l * F u - monomial u (g.coeff u)) := by
    rw [Finset.sum_sub_distrib, ← g.as_sum, Finset.mul_sum]
  rw [this]
  exact I.sum_mem hF2

/-- The Hilbert function of an algebra with the weak Lefschetz property is unimodal. -/
theorem HasWLP.isUnimodal {I : Ideal (MvPolynomial (Fin n) K)} (h : HasWLP I) :
    IsUnimodal (hilb I) := by
  obtain ⟨l, hl, h⟩ := h
  intro i j hij hlt
  have hs : Function.Surjective (mulPow I hl i 1) :=
    (h i).resolve_left fun hi => absurd (hilb_le_of_injective hi) (by omega)
  have : ∀ j, i ≤ j → Function.Surjective (mulPow I hl j 1) := fun j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact hs
    | succ j _ ih => exact surjective_succ hl ih
  exact hilb_le_of_surjective (this j hij)

/-! ### Lemma 6 -/

theorem linear_eq_sum {l : MvPolynomial (Fin n) K} (hl : l.IsHomogeneous 1) :
    l = ∑ i, C (l.coeff (Finsupp.single i 1)) * X i := by
  classical
  ext u
  rw [coeff_sum]
  simp only [coeff_C_mul, coeff_X]
  by_cases hu : u.degree = 1
  · obtain ⟨i, rfl⟩ : ∃ i, u = Finsupp.single i 1 := by
      obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
        by_contra hne
        push Not at hne
        have : u = 0 := Finsupp.ext hne
        rw [this, map_zero] at hu
        omega
      have hle : Finsupp.single i 1 ≤ u := Finsupp.single_le_iff.mpr (by omega)
      have h1 := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
      rw [map_add, Finsupp.degree_single, hu] at h1
      have h2 : u - Finsupp.single i 1 = 0 := by
        rw [← Finsupp.degree_eq_zero_iff]; omega
      exact ⟨i, by rw [← tsub_add_cancel_of_le hle, h2, zero_add]⟩
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [ite_eq_right fun e => hj (Finsupp.single_left_injective one_ne_zero e), mul_zero]
    · simp
  · rw [hl.coeff_eq_zero hu]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [ite_eq_right, mul_zero]
    rintro rfl
    exact hu (Finsupp.degree_single _ _)

theorem eval_linear {l : MvPolynomial (Fin n) K} (hl : l.IsHomogeneous 1) (q : Fin n → K) :
    eval q l = ∑ i, l.coeff (Finsupp.single i 1) * q i := by
  conv_lhs => rw [linear_eq_sum hl]
  simp

/-- Lemma 6, first part. If the monomial ideal contains no monomial of degree `d + 1` in two of
the variables, then no linear form maps degree `d` onto degree `d + 1`. -/
theorem not_surjective {M : Set (Fin n →₀ ℕ)} {d : ℕ} {i₀ i₁ : Fin n} (hi : i₀ ≠ i₁)
    (hM : ∀ u ∈ up M, u.degree = d + 1 → ∃ i, i ≠ i₀ ∧ i ≠ i₁ ∧ u i ≠ 0)
    {l : MvPolynomial (Fin n) K} (hl : l.IsHomogeneous 1) :
    ¬ Function.Surjective (mulPow (monIdeal K M) hl d 1) := by
  classical
  rw [surjective_iff]
  intro h
  -- evaluation at a point of the line spanned by the two variables where `l` vanishes
  obtain ⟨q, hq, hlq, j, hj⟩ : ∃ q : Fin n → K, (∀ i, i ≠ i₀ → i ≠ i₁ → q i = 0) ∧
      eval q l = 0 ∧ ∃ j, q j ≠ 0 := by
    set a := l.coeff (Finsupp.single i₀ 1) with ha
    set b := l.coeff (Finsupp.single i₁ 1) with hb
    have he : ∀ s t : K, eval (fun i => if i = i₀ then s else if i = i₁ then t else 0) l =
        a * s + b * t := fun s t => by
      rw [eval_linear hl, Finset.sum_eq_add_of_mem i₀ i₁ (Finset.mem_univ _) (Finset.mem_univ _) hi]
      · simp [hi.symm, ← ha, ← hb]
      · rintro c _ ⟨h0, h1⟩
        simp [h0, h1]
    by_cases hab : a = 0 ∧ b = 0
    · refine ⟨_, fun i h0 h1 => ?_, (he 1 0).trans (by simp [hab.1]), i₀, by simp⟩
      simp [h0, h1]
    · refine ⟨_, fun i h0 h1 => ?_, (he b (-a)).trans (by ring), ?_⟩
      · simp [h0, h1]
      · by_cases hb0 : b = 0
        · exact ⟨i₁, by simpa [hi.symm] using fun h => hab ⟨h, hb0⟩⟩
        · exact ⟨i₀, by simpa using hb0⟩
  have hker : ∀ g ∈ monIdeal K M, g.IsHomogeneous (d + 1) → eval q g = 0 := fun g hg hgd => by
    rw [eval_eq]
    refine Finset.sum_eq_zero fun u hu => ?_
    have hd : u.degree = d + 1 := by
      by_contra h'
      exact mem_support_iff.mp hu (hgd.coeff_eq_zero h')
    obtain ⟨i, h0, h1, h2⟩ := hM u ((hasExponents_monIdeal M g).mp hg u hu) hd
    rw [Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr h2) (by rw [hq i h0 h1, zero_pow h2]),
      mul_zero]
  obtain ⟨f, hf, h1⟩ := h (X j ^ (d + 1)) (by simpa using (isHomogeneous_X K j).pow (d + 1))
  have h2 := hker _ h1 (((by simpa [add_comm] using hl.mul hf : (l * f).IsHomogeneous (d + 1))).sub
    (by simpa using (isHomogeneous_X K j).pow (d + 1)))
  rw [map_sub, map_mul, hlq, zero_mul, zero_sub, neg_eq_zero, map_pow, eval_X] at h2
  exact hj (pow_eq_zero_iff (Nat.succ_ne_zero d) |>.mp h2)

/-- A nonzero monomial that every variable kills makes the multiplication non-injective. -/
theorem not_injective_of_socle {M : Set (Fin n →₀ ℕ)} {u : Fin n →₀ ℕ} (hu : u ∉ up M)
    (hs : ∀ i, u + Finsupp.single i 1 ∈ up M) {l : MvPolynomial (Fin n) K}
    (hl : l.IsHomogeneous 1) :
    ¬ Function.Injective (mulPow (monIdeal K M) hl u.degree 1) := by
  rw [injective_iff]
  intro h
  refine hu (((hasExponents_monIdeal (K := K) M).monomial_mem u).mp
    (h (monomial u 1) (isHomogeneous_monomial _ rfl) ?_))
  rw [linear_eq_sum hl, Finset.sum_mul]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [mul_assoc]
  refine Ideal.mul_mem_left _ _ ?_
  rw [X, monomial_mul_monomial, one_mul, (hasExponents_monIdeal M).monomial_mem, add_comm]
  exact hs i

/-- Lemma 6. Suppose that the monomial ideal contains no monomial of degree `d + 1` in two of the
variables. If the Hilbert function falls from `d` to `d + 1`, or if a monomial of degree `d`
outside the ideal is multiplied into it by every variable, then the quotient does not have the
weak Lefschetz property. -/
theorem not_hasWLP {M : Set (Fin n →₀ ℕ)} {d : ℕ} {i₀ i₁ : Fin n} (hi : i₀ ≠ i₁)
    (hM : ∀ u ∈ up M, u.degree = d + 1 → ∃ i, i ≠ i₀ ∧ i ≠ i₁ ∧ u i ≠ 0)
    (h : hilb (monIdeal K M) (d + 1) < hilb (monIdeal K M) d ∨
      ∃ u : Fin n →₀ ℕ, u.degree = d ∧ u ∉ up M ∧ ∀ i, u + Finsupp.single i 1 ∈ up M) :
    ¬ HasWLP (monIdeal K M) := by
  rintro ⟨l, hl, hw⟩
  rcases hw d with hinj | hsurj
  · rcases h with h | ⟨u, rfl, hu, hs⟩
    · exact absurd (hilb_le_of_injective hinj) (by omega)
    · exact not_injective_of_socle hu hs hl hinj
  · exact not_surjective hi hM hl hsurj

end RandomMonomialLefschetz
