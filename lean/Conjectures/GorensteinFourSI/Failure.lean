import Conjectures.GorensteinFourSI.GenericLine

/-!
# A failure of Macaulay growth forces a long row

If the first differences of the Hilbert function of a Gorenstein algebra violate Macaulay's bound,
the equations restricted to the general line contain all multiples of one binary form, up to a small
remainder.
-/

namespace GorensteinFourSI

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Pol Fun Form con con_mem hilbertFunction hilbertFunction_add finrank_pol)
open ZanelloLevelFirstHalf (quo finrank_quo_add finrank_map_add mul_mem_pol firstDiff)
open GorensteinHilbertMinima (growth)

variable {K : Type*} [Field K] {Φ : Fun (Fin 4) K} {e : ℕ}

/-- The Hilbert function of a general hyperplane section. -/
noncomputable def sect (Φ : Fun (Fin 4) K) (j : ℕ) : ℕ :=
  hilbertFunction (gen Φ ⊔ Ideal.span {X 3}) j

theorem hilbert_step' (hΦ : Φ ∈ Form (Fin 4) K e) {n : ℕ} (hn : n ≤ e) :
    sect Φ (n + 1) + hilbertFunction (kerIdeal Φ) n =
      hilbertFunction (kerIdeal Φ) (n + 1) + sect Φ (e - n) := by
  have := hilbert_step hΦ hn
  rwa [hilbertFunction_gen hΦ, hilbertFunction_gen hΦ] at this

theorem finrank_map_le_map {V V' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup V']
    [Module K V'] {f : V →ₗ[K] V'} {U : Submodule K V} [FiniteDimensional K U] {T : Submodule K V'}
    [FiniteDimensional K T] (h : ∀ x ∈ U, f x ∈ T) (h0 : ∀ x ∈ U, f x = 0 → x = 0) :
    finrank K U ≤ finrank K T := by
  have h1 := finrank_map_add U f
  have h2 : U ⊓ LinearMap.ker f = ⊥ := by
    rw [eq_bot_iff]
    exact fun x hx => (mem_bot K).2 (h0 x hx.1 hx.2)
  rw [h2, finrank_bot] at h1
  have h3 := finrank_mono (show U.map f ≤ T by rintro _ ⟨x, hx, rfl⟩; exact h x hx)
  omega

theorem finrank_quo_le_of_mul {σ F : Type*} [Field F] {J : Ideal (MvPolynomial σ F)}
    {A B : Submodule F (MvPolynomial σ F)} [FiniteDimensional F A] [FiniteDimensional F B]
    {P : MvPolynomial σ F} (h : ∀ v ∈ A, P * v ∈ B) (hinj : ∀ v ∈ A, P * v ∈ J → v ∈ J) :
    finrank F (A.map (quo J)) ≤ finrank F (B.map (quo J)) := by
  refine finrank_map_le_map (f := LinearMap.mulLeft F (Ideal.Quotient.mk J P)) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨P * v, h v hv, map_mul (Ideal.Quotient.mk J) _ _⟩
  · rintro _ ⟨v, hv, rfl⟩ h5
    refine Ideal.Quotient.eq_zero_iff_mem.2 (hinj v hv (Ideal.Quotient.eq_zero_iff_mem.1 ?_))
    rw [map_mul]
    exact h5

/-- The Hilbert function of a Gorenstein algebra in four variables does not decrease through the
middle. -/
theorem hilbert_mono [CharZero K] (hK : TwoSection K) (hΦ : Φ ∈ Form (Fin 4) K e) {n : ℕ}
    (hn : 2 * n + 1 ≤ e) :
    hilbertFunction (kerIdeal Φ) n ≤ hilbertFunction (kerIdeal Φ) (n + 1) := by
  have h1 := hilbert_step' hΦ (show n ≤ e by omega)
  obtain ⟨P, hP, hinj⟩ := exists_injective_product hK hΦ (l := n) (e - (2 * n + 1)) (by omega)
  have h2 := finrank_killed hΦ (n := n) (m := e - n) (by omega)
  have h3 := finrank_killed hΦ (n := e - (n + 1)) (m := n + 1) (by omega)
  have hP' := phi_mem_pol hP
  have : FiniteDimensional (Fr K) (killed (gen Φ) (X 3) n) := finite_of_le_pol (killed_le _ _ _)
  have : FiniteDimensional (Fr K) (killed (gen Φ) (X 3) (e - (n + 1))) :=
    finite_of_le_pol (killed_le _ _ _)
  have h4 : finrank (Fr K) ((killed (gen Φ) (X 3) n).map (quo (gen Φ))) ≤
      finrank (Fr K) ((killed (gen Φ) (X 3) (e - (n + 1))).map (quo (gen Φ))) := by
    refine finrank_quo_le_of_mul (P := phi K P) (fun v hv => mem_killed.2 ⟨?_, ?_⟩)
      fun v hv => hinj v (mem_killed.1 hv).1 (mem_killed.1 hv).2
    · have := mul_mem_pol hP' (mem_killed.1 hv).1
      rwa [show e - (2 * n + 1) + n = e - (n + 1) by omega] at this
    · rw [mul_left_comm]
      exact Ideal.mul_mem_left _ _ (mem_killed.1 hv).2
  change _ = sect Φ (e - n) at h2
  change _ = sect Φ (n + 1) at h3
  omega

section CommonFactor

variable {F : Type*} [Field F]

theorem dvd_of_X_mul {P f : MvPolynomial (Fin 4) F} (h0 : P ∣ X 0 * f) (h1 : P ∣ X 1 * f) :
    P ∣ f := by
  obtain ⟨a, ha⟩ := h0
  obtain ⟨b, hb⟩ := h1
  rcases eq_or_ne P 0 with rfl | hP
  · rw [zero_mul] at ha
    rw [(mul_eq_zero.1 ha).resolve_left (X_ne_zero 0)]
  · have h2 : X 1 * a = X 0 * b := by
      apply mul_left_cancel₀ hP
      calc P * (X 1 * a) = X 1 * (P * a) := by ring
        _ = X 0 * (X 1 * f) := by rw [← ha]; ring
        _ = P * (X 0 * b) := by rw [hb]; ring
    have h3 : ¬ (X 0 : MvPolynomial (Fin 4) F) ∣ X 1 := by
      rw [X_dvd_X]
      simp
    obtain ⟨a', rfl⟩ := ((MvPolynomial.X_prime (R := F) (i := (0 : Fin 4))).dvd_or_dvd
      (Dvd.intro b h2.symm)).resolve_left h3
    refine ⟨a', mul_left_cancel₀ (X_ne_zero (R := F) (0 : Fin 4)) ?_⟩
    rw [ha]
    ring

/-- The part of degree `n` of an ideal whose members are multiples of `P`. -/
theorem finrank_part_eq {Φ : Fun (Fin 4) F} {P : MvPolynomial (Fin 4) F} {d n : ℕ}
    (hP : P ∈ Pol (Fin 4) F d) (hP0 : P ≠ 0) (h : ∀ f ∈ part (kerIdeal Φ) (d + n), P ∣ f) :
    finrank F (part (kerIdeal Φ) (d + n)) = finrank F (part (kerIdeal (con P Φ)) n) := by
  have hinj : Function.Injective (LinearMap.mulLeft F P) := mul_right_injective₀ hP0
  rw [(equivMapOfInjective _ hinj (part (kerIdeal (con P Φ)) n)).finrank_eq]
  refine congrArg (fun W : Submodule F (MvPolynomial (Fin 4) F) => finrank F W)
    (le_antisymm ?_ ?_)
  · intro f hf
    obtain ⟨g, rfl⟩ := h f hf
    refine ⟨g, ⟨?_, mem_kerIdeal_con.2 hf.2⟩, rfl⟩
    rcases eq_or_ne (P * g) 0 with h0 | h0
    · rw [(mul_eq_zero.1 h0).resolve_left hP0]
      exact zero_mem _
    · obtain ⟨m, hm, h1, h2⟩ := homogeneous_of_mul hf.1 h0
      obtain rfl : d = m := IsHomogeneous.inj_right hP h1 hP0
      rwa [Nat.add_sub_cancel_left] at h2
  · rintro _ ⟨g, hg, rfl⟩
    exact ⟨mul_mem_pol hP hg.1, mem_kerIdeal_con.1 hg.2⟩

end CommonFactor

/-- **Common factors.** If all equations of degree `i` have a common factor of degree `d`, the
dimension of the equations grows by at most the number of ternary forms of degree `i - d`. -/
theorem relations_le_of_factor [CharZero K] (hK : TwoSection K) (hΦ : Φ ∈ Form (Fin 4) K e)
    {i d : ℕ} (hi : 1 ≤ i) (hie : 2 * i ≤ e) (hd : d ≤ i) {P : MvPolynomial (Fin 4) K}
    (hP : P ∈ Pol (Fin 4) K d) (hP0 : P ≠ 0) (h : ∀ f ∈ part (kerIdeal Φ) i, P ∣ f) :
    finrank K (part (kerIdeal Φ) i) ≤ finrank K (part (kerIdeal Φ) (i - 1)) + tri (i - d + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [finrank_part_eq hP hP0 h, Nat.add_sub_cancel_left]
  have hΨ := con_mem hΦ hP (Nat.add_sub_cancel' (by omega : d ≤ e))
  have h1 := hilbertFunction_add (kerIdeal (con P Φ)) n
  rw [finrank_pol, Fintype.card_fin] at h1
  change _ + finrank K (part (kerIdeal (con P Φ)) n) = _ at h1
  rcases n with _ | n
  · have h2 : Nat.multichoose 4 0 = 1 := Nat.multichoose_zero_right 4
    have h3 : tri (0 + 1) = 1 := rfl
    omega
  · have h2 : ∀ f ∈ part (kerIdeal Φ) (d + n), P ∣ f := by
      intro f hf
      have h3 : ∀ k : Fin 4, P ∣ X k * f := by
        intro k
        refine h _ ⟨?_, Ideal.mul_mem_left _ _ hf.2⟩
        have := mul_mem_pol (isHomogeneous_X K k) hf.1
        rwa [show 1 + (d + n) = d + (n + 1) by ring] at this
      exact dvd_of_X_mul (h3 0) (h3 1)
    rw [show d + (n + 1) - 1 = d + n by omega, finrank_part_eq hP hP0 h2]
    have h3 := hilbertFunction_add (kerIdeal (con P Φ)) n
    rw [finrank_pol, Fintype.card_fin] at h3
    change _ + finrank K (part (kerIdeal (con P Φ)) n) = _ at h3
    have h4 := hilbert_mono hK hΨ (n := n) (by omega)
    have h5 : Nat.multichoose 4 (n + 1) = Nat.multichoose 3 (n + 1) + Nat.multichoose 4 n :=
      Nat.multichoose_succ_succ 3 n
    rw [mc_three_eq] at h5
    omega

/-- If the profile of a space of binary forms has a single part, the space consists of the multiples
of one form. -/
theorem exists_common_factor {F : Type*} [Field F] {i q : ℕ}
    {U : Submodule F (MvPolynomial (Fin 2) F)} (hU : U ≤ Pol (Fin 2) F i) (hq : 1 ≤ q)
    (h : ∀ v, colonDim U i v = q - v) :
    q ≤ i + 1 ∧ ∃ g ∈ Pol (Fin 2) F (i + 1 - q), ∀ f ∈ U, g ∣ f := by
  have hqi : q ≤ i + 1 := by
    have h1 := h (i + 1)
    rw [colonDim, ite_eq_right (by omega)] at h1
    omega
  refine ⟨hqi, ?_⟩
  have h1 := h (q - 1)
  rw [colonDim, ite_eq_left (by omega), show q - (q - 1) = 1 by omega] at h1
  have hne : colon U i (q - 1) ≠ ⊥ := by
    intro h2
    rw [h2, finrank_bot] at h1
    omega
  obtain ⟨g, hg, hg0⟩ := (Submodule.ne_bot_iff _).1 hne
  have hgp := hg.1
  rw [show i - (q - 1) = i + 1 - q by omega] at hgp
  refine ⟨g, hgp, ?_⟩
  have hfin : FiniteDimensional F U := finite_of_le_pol hU
  have hinj : Function.Injective (LinearMap.mulRight F g) := mul_left_injective₀ hg0
  have h2 := (equivMapOfInjective _ hinj (Pol (Fin 2) F (q - 1))).finrank_eq
  rw [finrank_pol, Fintype.card_fin, mc_two_eq] at h2
  have h3 := h 0
  rw [colonDim, ite_eq_left (Nat.zero_le _), colon_zero hU] at h3
  have h4 : (Pol (Fin 2) F (q - 1)).map (LinearMap.mulRight F g) = U := by
    refine eq_of_le_of_finrank_le ?_ (by omega)
    rintro _ ⟨u, hu, rfl⟩
    exact hg.2 u hu
  intro f hf
  rw [← h4] at hf
  obtain ⟨u, -, rfl⟩ := hf
  exact dvd_mul_left g u

theorem exists_mem_part_ne_zero (hΦ : Φ ∈ Form (Fin 4) K e) {i : ℕ}
    (h : lineForms (gen Φ) i ≠ ⊥) : ∃ f ∈ part (kerIdeal Φ) i, f ≠ 0 := by
  by_contra! h1
  refine h ?_
  have h2 := hilbertFunction_add (kerIdeal Φ) i
  have h3 := hilbertFunction_add (gen Φ) i
  have h4 : Pol (Fin 4) K i ⊓ (kerIdeal Φ).restrictScalars K = ⊥ := by
    rw [eq_bot_iff]
    exact fun f hf => (mem_bot K).2 (h1 f hf)
  rw [h4, finrank_bot, finrank_pol] at h2
  rw [finrank_pol, hilbertFunction_gen hΦ] at h3
  have : FiniteDimensional (Fr K) (part (gen Φ) i) := finite_of_le_pol inf_le_left
  have h5 : part (gen Φ) i = ⊥ := Submodule.finrank_eq_zero.1 (by
    change _ + finrank (Fr K) (part (gen Φ) i) = _ at h3
    omega)
  rw [lineForms, h5, Submodule.map_bot]

theorem lineMap_mem_lineForms {i : ℕ} {f : MvPolynomial (Fin 4) K} (hf : f ∈ part (kerIdeal Φ) i) :
    lineMap K f ∈ lineForms (gen Φ) i :=
  ⟨phi K f, ⟨phi_mem_pol hf.1, phi_mem_gen.2 hf.2⟩, rfl⟩

/-- The numerical data of a failure in degree `i`. The profile of the equations on the general line
consists of a long part `q` and of the parts in `R`. -/
structure LongRow (Φ : Fun (Fin 4) K) (e i q b r : ℕ) (R : Multiset ℕ) : Prop where
  two_mul_lt : 2 * b < q
  sum_add_le : R.sum + r ≤ b
  one_le_sum : 1 ≤ R.sum
  le_degree : q + b + 1 ≤ i
  profile : ∀ v, colonDim (lineForms (gen Φ) i) i v = q - v + (R.map fun x => x - v).sum
  drop : sect Φ (e - i) = sect Φ (e + 1 - i) + r
  relations : tri (q + b + 1) + sect Φ i < tri (i + 1) + sect Φ (e + 1 - i)
  kernel_gt : tri (q + b + 1) < sect Φ (e + 1 - i) + tri q + (R.map tri).sum
  kernel_le : 2 * ((e + 1 - i + 3) * sect Φ (e + 1 - i)) ≤ q ^ 3 + R.sum ^ 3

/-- **A failure of Macaulay growth gives a long row.** -/
theorem exists_longRow [CharZero K] (hK : TwoSection K) (hΦ : Φ ∈ Form (Fin 4) K e) (h0 : Φ ≠ 0)
    {i : ℕ} (hi : 1 ≤ i) (hie : 2 * (i + 1) ≤ e)
    (hfail : (growth i (firstDiff (hilbertFunction (kerIdeal Φ)) i).toNat : ℤ) <
      firstDiff (hilbertFunction (kerIdeal Φ)) (i + 1)) :
    ∃ (q b r : ℕ) (R : Multiset ℕ), LongRow Φ e i q b r R := by
  have : CharZero (Fr K) := charZero_of_injective_algebraMap (algebraMap K (Fr K)).injective
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
  -- the first differences in terms of the hyperplane section
  have hs1 := hilbert_step' hΦ (show n ≤ e by omega)
  have hs2 := hilbert_step' hΦ (show n + 1 ≤ e by omega)
  have hd1 : firstDiff (hilbertFunction (kerIdeal Φ)) (n + 1) =
      (hilbertFunction (kerIdeal Φ) (n + 1) : ℤ) - hilbertFunction (kerIdeal Φ) n := by
    simp [firstDiff]
  have hd2 : firstDiff (hilbertFunction (kerIdeal Φ)) (n + 1 + 1) =
      (hilbertFunction (kerIdeal Φ) (n + 1 + 1) : ℤ) - hilbertFunction (kerIdeal Φ) (n + 1) := by
    simp [firstDiff]
  have hmono := hilbert_mono hK hΦ (n := n) (by omega)
  rw [hd1, hd2] at hfail
  obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_le hmono
  rw [hD, Nat.cast_add, add_sub_cancel_left, Int.toNat_natCast] at hfail
  have hanti : sect Φ (e - n) ≤ sect Φ (e - (n + 1)) := by
    have := section_antitone hK hΦ h0 (j := e - (n + 1)) (by omega)
    rwa [show e - (n + 1) + 1 = e - n by omega] at this
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hanti
  have hgrow := section_growth hΦ (n + 1)
  change sect Φ (n + 1 + 1) + _ ≤ sect Φ (n + 1) + _ at hgrow
  have hbi : sect Φ (n + 1) = D + sect Φ (e - n) := by omega
  have hbN : sect Φ (n + 1) ≤ tri (n + 1 + 1) := by
    have h1 := hilbertFunction_mono (le_sup_right : Ideal.span {(X 3 : Sf K)} ≤
      gen Φ ⊔ Ideal.span {X 3}) (n + 1)
    rw [← hilbertFunction_X3 (K := K)]
    exact h1
  have hself := self_le_growth (a := D) hi
  obtain ⟨c, hc⟩ : ∃ c : ℕ, sect Φ (n + 1 + 1) = sect Φ (n + 1) + r + c := by
    refine ⟨sect Φ (n + 1 + 1) - (sect Φ (n + 1) + r), ?_⟩
    omega
  have hcpos : growth (n + 1) D < D + c := by omega
  have hc2 : c + r + finrank (Fr K) (lineForms (gen Φ) (n + 1 + 1)) ≤ n + 1 + 2 := by omega
  have ht : tri (n + 1 + 1 - c) + sect Φ (n + 1) < tri (n + 1 + 1) + sect Φ (e - n) := by
    by_contra! h1
    have := add_le_growth c (n + 1) D hi (by omega) (by omega) (by omega)
    omega
  -- the profile
  obtain ⟨S, hS, hSv⟩ := exists_colon_profile (lineForms (gen Φ) (n + 1)) (n + 1)
  have hU := lineForms_le (gen Φ) (n + 1)
  have hsum0 : colonDim (lineForms (gen Φ) (n + 1)) (n + 1) 0 = S.sum := by
    rw [hSv]
    simp
  have hsum1 : colonDim (lineForms (gen Φ) (n + 1)) (n + 1) 1 + Multiset.card S = S.sum := by
    rw [hSv]
    clear hSv hsum0
    induction S using Multiset.induction_on with
    | empty => rfl
    | cons a S ih =>
      have h1 := ih fun q hq => hS q (Multiset.mem_cons_of_mem hq)
      have h2 := hS a (Multiset.mem_cons_self a S)
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, Multiset.card_cons]
      omega
  have : FiniteDimensional (Fr K) (lineForms (gen Φ) (n + 1 + 1)) :=
    finite_of_le_pol (lineForms_le _ _)
  have hmul : ∀ j : Fin 2, ∀ f ∈ colon (lineForms (gen Φ) (n + 1)) (n + 1) 0,
      X j * f ∈ lineForms (gen Φ) (n + 1 + 1) := by
    intro j f hf
    rw [colon_zero hU] at hf
    have := lineForms_mul hf (X j) (isHomogeneous_X (Fr K) j)
    rwa [add_comm 1] at this
  have hgr := two_mul_colonDim_le fun f hf => ⟨hmul 0 f hf, hmul 1 f hf⟩
  have hp : S.sum + Multiset.card S + r ≤ n + 1 + 2 - c := by omega
  -- the two estimates for the kernel
  have hrel := section_relations_le hΦ (n + 1)
  change _ ≤ sect Φ (n + 1) + _ at hrel
  have hrel2 : ∑ v ∈ Finset.range (n + 1 + 1), colonDim (lineForms (gen Φ) (n + 1)) (n + 1) v ≤
      (S.map tri).sum := by
    simp only [hSv]
    rw [finset_sum_multiset_sum]
    refine multiset_sum_mono S fun q _ => ?_
    have := sum_Ico_sub_le q 0 (n + 1 + 1)
    rwa [← Finset.range_eq_Ico, Nat.sub_zero] at this
  obtain ⟨δ, hδ, hδ1, hδ2⟩ := exists_contraction (μ := 2) (α := 0) (β := 1) (n := n)
    (k := e - n) (by decide) all_cases (lift_mem hΦ) (by omega) (Dα := move 2 0) (Dβ := move 2 1)
    (by rw [move_X, ite_eq_left rfl]) (by rw [move_X, ite_eq_left rfl])
    (fun f hf => move_mem_gen 2 0 hf) (fun f hf => move_mem_gen 2 1 hf)
    (W := killed (gen Φ) (X 3) n) (killed_le _ _ _)
    (move_mem_killed (fun f hf => move_mem_gen 2 0 hf) (by rw [move_X, ite_eq_right (by decide)]))
    (move_mem_killed (fun f hf => move_mem_gen 2 1 hf) (by rw [move_X, ite_eq_right (by decide)]))
    fun f hf => hf.2
  have hker : ∑ v ∈ Finset.range (e - n + 1), δ v = sect Φ (e - n) := by
    rw [← hδ _ le_rfl, Nat.sub_self, pow_zero, LinearMap.mulLeft_one, Submodule.map_id]
    exact finrank_killed hΦ (by omega)
  have hpencil := sum_rank_le_profile hΦ hi (by omega) hSv (e - n + 1)
  rw [Nat.add_sub_cancel, ← Finset.sum_range_reflect] at hpencil
  have hpencil2 : ∑ l ∈ Finset.range (e - n + 1), ∑ v ∈ Finset.range (l + 1), δ v ≤
      (S.map tet).sum := by
    refine le_trans (Finset.sum_le_sum fun l hl => ?_) hpencil
    have hl' := Finset.mem_range.1 hl
    rw [← hδ l (by omega), show e - n + 1 - 1 - l = e - n - l by omega]
  have hnorm := sum_partial_le (x := fun l => ∑ v ∈ Finset.range (l + 1), δ v) (k := e - n)
    fun l hl => partial_sum_step hδ2 hδ1 hl
  change (e - n + 3) * (∑ v ∈ Finset.range (e - n + 1), δ v) ≤ _ at hnorm
  rw [hker] at hnorm
  have hkernel : tri (n + 1 + 2 - c - 1) < sect Φ (e - n) + (S.map tri).sum := by
    rw [show n + 1 + 2 - c - 1 = n + 1 + 1 - c by omega]
    omega
  have hupper : (e - n + 3) * sect Φ (e - n) ≤ 3 * (S.map tet).sum :=
    hnorm.trans (Nat.mul_le_mul_left 3 hpencil2)
  -- there are at least two parts
  have hw : 2 ≤ Multiset.card S := by
    by_contra! hw
    rcases Nat.lt_or_ge (Multiset.card S) 1 with h1 | h1
    · obtain rfl := Multiset.card_eq_zero.1 (by omega : Multiset.card S = 0)
      rw [Multiset.map_zero, Multiset.sum_zero] at hupper hkernel
      have : 0 < (e - n + 3) * sect Φ (e - n) := Nat.mul_pos (by omega) (by omega)
      omega
    · obtain ⟨q, rfl⟩ := Multiset.card_eq_one.1 (by omega : Multiset.card S = 1)
      have hq := hS q (Multiset.mem_singleton_self q)
      obtain ⟨hqi, g, hg, hgU⟩ := exists_common_factor hU hq fun v => by rw [hSv]; simp
      obtain ⟨f₀, hf₀, hf₀0⟩ := exists_mem_part_ne_zero hΦ (i := n + 1) (by
        intro h2
        rw [colonDim, ite_eq_left (Nat.zero_le _), colon_zero hU, h2, finrank_bot] at hsum0
        rw [Multiset.sum_singleton] at hsum0
        omega)
      obtain ⟨P, hP, hPf, a, ha, hga⟩ := exists_factor hf₀.1 hf₀0 hg
        (hgU _ (lineMap_mem_lineForms hf₀))
      have hP0 : P ≠ 0 := by
        rintro rfl
        exact hf₀0 (zero_dvd_iff.1 hPf)
      have hall : ∀ f ∈ part (kerIdeal Φ) (n + 1), P ∣ f := by
        intro f hf
        refine dvd_of_lineMap_dvd hP hP0 (dvd_trans ⟨C a, ?_⟩ (hgU _ (lineMap_mem_lineForms hf)))
        rw [hga, smul_eq_C_mul, mul_comm]
      rw [Multiset.sum_singleton, Multiset.card_singleton] at hp
      have h2 := relations_le_of_factor hK hΦ hi (by omega) (by omega) hP hP0 hall
      have h3 := hilbertFunction_add (kerIdeal Φ) (n + 1)
      have h4 := hilbertFunction_add (kerIdeal Φ) n
      rw [finrank_pol, Fintype.card_fin] at h3 h4
      change _ + finrank K (part (kerIdeal Φ) (n + 1)) = _ at h3
      change _ + finrank K (part (kerIdeal Φ) n) = _ at h4
      have h5 : Nat.multichoose 4 (n + 1) = Nat.multichoose 3 (n + 1) + Nat.multichoose 4 n :=
        Nat.multichoose_succ_succ 3 n
      rw [mc_three_eq] at h5
      rw [Nat.add_sub_cancel] at h2
      have h6 := tri_mono (show n + 1 - (n + 1 + 1 - q) + 1 ≤ n + 1 + 1 - c by omega)
      omega
  obtain ⟨q, b, R, rfl, hqb, h1, h2, h3⟩ :=
    exists_long_row (k := e - n) hS hw hp (by omega) hkernel hupper
  have he : e + 1 - (n + 1) = e - n := by omega
  refine ⟨q, b, r, R, h1, h2, h3, by omega, fun v => ?_, ?_, ?_, ?_, ?_⟩
  · rw [hSv, Multiset.map_cons, Multiset.sum_cons]
  · rw [he]
    exact hr
  · rw [he, show q + b + 1 = n + 1 + 1 - c by omega]
    exact ht
  · rw [he, show q + b + 1 = n + 1 + 2 - c - 1 by omega]
    rw [Multiset.map_cons, Multiset.sum_cons] at hkernel
    omega
  · rw [he]
    exact s_le rfl hupper

end GorensteinFourSI
