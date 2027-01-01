import Conjectures.QuinticSquares.Characters
import Conjectures.QuinticSquares.Construct
import Mathlib.RingTheory.DedekindDomain.Different

/-!
# The binary form over the ring of integers

The input to Section 1 of the written proof.  For a totally real field of odd degree some
fractional ideal `D⁻¹𝔞`, where `𝔞` is odd and `-1` is a square modulo `𝔞`, has a totally positive
generator.  The prime ideal of the written proof is replaced by the integral ideal `𝔞`.
-/

namespace QuinticSquares

open Set NumberField NumberField.InfinitePlace Module nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
theorem prime_ne_one {P : Ideal (𝓞 K)} (hP : Prime P) : P ≠ 1 := fun h ↦
  hP.not_isUnit (h ▸ isUnit_one)

/-- Some sum of two squares generates the square of a given ideal times an ideal all of whose
prime factors are odd with `-1` a square in the residue field. -/
theorem exists_two_squares [IsTotallyReal K] (F : (Ideal (𝓞 K))⁰) :
    ∃ u v : 𝓞 K, u ≠ 0 ∧ ∃ A : (Ideal (𝓞 K))⁰, GoodIdeal A ∧
      Ideal.span {u ^ 2 + v ^ 2} = (F : Ideal (𝓞 K)) ^ 2 * A := by
  obtain ⟨F, hF⟩ := F
  have hF0 : F ≠ 0 := nonZeroDivisors.ne_zero hF
  simp only
  have h20 : (2 : 𝓞 K) ≠ 0 := two_ne_zero
  have h2F : Ideal.span {(2 : 𝓞 K)} * F ≠ 0 := mul_ne_zero
    (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact h20) hF0
  obtain ⟨u, hu⟩ := IsDedekindDomain.exists_sup_span_eq
    (Ideal.mul_le_right : Ideal.span {(2 : 𝓞 K)} * F ≤ F) h2F
  have huF : u ∈ F := hu ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self u)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [show Ideal.span {(0 : 𝓞 K)} = ⊥ by simp, sup_bot_eq] at hu
    have h1 : Ideal.span {(2 : 𝓞 K)} = 1 := mul_right_cancel₀ hF0 (by rw [hu, one_mul])
    have h2 : (1 : 𝓞 K) ∈ Ideal.span {(2 : 𝓞 K)} := by rw [h1]; simp
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 h2
    have h3 := congrArg (Algebra.norm ℤ) hy
    rw [map_mul, map_one, show (2 : 𝓞 K) = algebraMap ℤ (𝓞 K) 2 by simp,
      Algebra.norm_algebraMap] at h3
    have h4 : (2 : ℤ) ∣ 1 := by
      rw [← h3]
      exact Dvd.dvd.mul_left (dvd_pow_self 2 (by rw [RingOfIntegers.rank]; exact finrank_pos.ne')) _
    norm_num at h4
  obtain ⟨v, hv⟩ := IsDedekindDomain.exists_sup_span_eq
    (I := Ideal.span {2 * u}) (J := Ideal.span {(2 : 𝓞 K)} * F)
    ((Ideal.span_singleton_le_iff_mem _).2
      (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) huF))
    (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact mul_ne_zero h20 hu0)
  have hv2F : v ∈ Ideal.span {(2 : 𝓞 K)} * F :=
    hv ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self v)
  have hvF : v ∈ F := Ideal.mul_le_right hv2F
  have hgen : ∀ Q : Ideal (𝓞 K), u ∈ Q → v ∈ Q → F ≤ Q := by
    intro Q h1 h2
    rw [← hu, ← hv]
    refine sup_le (sup_le ?_ ?_) ?_ <;> rw [Ideal.span_singleton_le_iff_mem]
    · exact Ideal.mul_mem_left _ _ h1
    · exact h2
    · exact h1
  have hs0 : u ^ 2 + v ^ 2 ≠ 0 := by
    intro h
    obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
    have h1 := congrArg (fun x : 𝓞 K ↦ sig w (x : K)) h
    simp only [map_add, map_pow, map_zero] at h1
    have h2 : sig w (u : K) ≠ 0 := sig_ne_zero w (fun h ↦ hu0 (RingOfIntegers.ext h))
    exact absurd h1 (by positivity)
  have hsF : u ^ 2 + v ^ 2 ∈ F ^ 2 :=
    add_mem (Ideal.pow_mem_pow huF 2) (Ideal.pow_mem_pow hvF 2)
  obtain ⟨A, hA⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hsF)
  have hA0 : A ≠ 0 := by
    rintro rfl
    rw [mul_zero, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] at hA
    exact hs0 hA
  have hF2 : F ^ 2 ≠ 0 := pow_ne_zero 2 hF0
  refine ⟨u, v, hu0, ⟨A, mem_nonZeroDivisors_of_ne_zero hA0⟩, ?_, hA⟩
  rintro ⟨P, hP0⟩ hP hPA
  simp only at hP hPA
  have hPF : ¬ F ≤ P * F := fun h ↦ prime_ne_one hP
    (mul_right_cancel₀ hF0 ((le_antisymm Ideal.mul_le_right h).trans (one_mul F).symm))
  have hsP : u ^ 2 + v ^ 2 ∈ P * F ^ 2 := by
    rw [← Ideal.span_singleton_le_iff_mem, hA, mul_comm]
    exact Ideal.mul_mono (Ideal.dvd_iff_le.1 hPA) le_rfl
  have hsq : ∀ x ∈ P * F, ∀ y ∈ F, x * y ∈ P * F ^ 2 := fun x hx y hy ↦ by
    rw [pow_two, ← mul_assoc]; exact Ideal.mul_mem_mul hx hy
  have hroot : u ^ 2 ∈ P * F ^ 2 → u ∈ P * F := by
    intro h
    obtain ⟨U, hU⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 huF)
    rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.span_singleton_pow, hU, mul_pow, mul_comm,
      ← Ideal.dvd_iff_le, mul_dvd_mul_iff_right hF2] at h
    rw [← Ideal.span_singleton_le_iff_mem, hU, mul_comm]
    exact Ideal.mul_mono (Ideal.dvd_iff_le.1 (hP.dvd_of_dvd_pow h)) le_rfl
  have hvP : v ∉ P * F := by
    intro h
    have h1 : v ^ 2 ∈ P * F ^ 2 := by rw [pow_two v]; exact hsq v h v hvF
    refine hPF (hgen _ (hroot ?_) h)
    have := sub_mem hsP h1
    rwa [add_sub_cancel_right] at this
  have hPm : P.IsMaximal := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
  refine ⟨hP, fun h2 ↦ hvP (Ideal.mul_mono
    ((Ideal.span_singleton_le_iff_mem _).2 h2) le_rfl hv2F), ?_⟩
  obtain ⟨V, hV⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hvF)
  have hPV : ¬ P ∣ V := by
    intro h
    apply hvP
    rw [← Ideal.span_singleton_le_iff_mem, hV, mul_comm]
    exact Ideal.mul_mono (Ideal.dvd_iff_le.1 h) le_rfl
  have hVP : V ⊔ P = ⊤ := by
    rw [sup_comm]
    exact hPm.1.2 _ (left_lt_sup.2 fun h ↦ hPV (Ideal.dvd_iff_le.2 h))
  have h1 : u ∈ Ideal.span {v} ⊔ P * F := by
    rw [hV, mul_comm P F, ← Ideal.mul_sup, hVP, Ideal.mul_top]; exact huF
  obtain ⟨x, w, hw, hxw⟩ := Ideal.mem_span_singleton_sup.1 h1
  refine ⟨x, ?_⟩
  have h3 : (x ^ 2 + 1) * v ^ 2 ∈ P * F ^ 2 := by
    have h4 : (x ^ 2 + 1) * v ^ 2 = u ^ 2 + v ^ 2 - w * (2 * (x * v) + w) := by
      rw [← hxw]; ring
    rw [h4]
    exact sub_mem hsP (hsq w hw _ (add_mem
      (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hvF)) (Ideal.mul_le_right hw)))
  rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.span_singleton_mul_span_singleton,
    ← Ideal.span_singleton_pow, hV, mul_pow, mul_comm (F ^ 2), ← mul_assoc, ← Ideal.dvd_iff_le,
    mul_dvd_mul_iff_right hF2] at h3
  rcases hP.dvd_or_dvd h3 with h4 | h4
  · exact (Ideal.span_singleton_le_iff_mem _).1 (Ideal.dvd_iff_le.1 h4)
  · exact absurd (hP.dvd_of_dvd_pow h4) hPV

/-- Lifting a square root of `-1` to prime powers and then to products. -/
theorem exists_sq_add_one {A : Ideal (𝓞 K)} (hA : A ≠ 0)
    (h : ∀ P : Ideal (𝓞 K), Prime P → P ∣ A → (2 : 𝓞 K) ∉ P ∧ ∃ x : 𝓞 K, x ^ 2 + 1 ∈ P) :
    ∃ b : 𝓞 K, b ^ 2 + 1 ∈ A := by
  revert hA h
  refine UniqueFactorizationMonoid.induction_on_coprime A (fun h ↦ absurd rfl h)
    (fun {I} hI _ _ ↦ ⟨0, by rw [Ideal.isUnit_iff.1 hI]; trivial⟩) (fun {P} i hP h0 h ↦ ?_)
    (fun {I J} hIJ hI hJ h0 h ↦ ?_)
  · have hPm : P.IsMaximal := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
    rcases i with _ | i
    · exact ⟨0, by simp⟩
    · obtain ⟨h2, x, hx⟩ := h P hP (dvd_pow_self P i.succ_ne_zero)
      clear h h0
      induction i with
      | zero => exact ⟨x, by simpa using hx⟩
      | succ i ih =>
        obtain ⟨b, hb⟩ := ih
        have hbP : b ^ 2 + 1 ∈ P := Ideal.pow_le_self i.succ_ne_zero hb
        have h3 : 2 * b ∉ P := by
          intro h4
          rcases (Ideal.isPrime_of_prime hP).mem_or_mem h4 with h5 | h5
          · exact h2 h5
          · refine hPm.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
            have h6 := sub_mem hbP (Ideal.mul_mem_left P b h5)
            rwa [show b ^ 2 + 1 - b * b = 1 by ring] at h6
        obtain ⟨y, z, hz, hyz⟩ := hPm.exists_inv h3
        refine ⟨b - (b ^ 2 + 1) * y, ?_⟩
        have h4 : (b - (b ^ 2 + 1) * y) ^ 2 + 1 =
            (b ^ 2 + 1) * z + (b ^ 2 + 1) * ((b ^ 2 + 1) * y ^ 2) := by
          linear_combination (-(b ^ 2 + 1)) * hyz
        rw [h4, pow_succ P (i + 1)]
        exact add_mem (Ideal.mul_mem_mul hb hz)
          (Ideal.mul_mem_mul hb (Ideal.mul_mem_right _ _ hbP))
  · obtain ⟨b₁, h₁⟩ := hI (left_ne_zero_of_mul h0) fun P hP hd ↦ h P hP (hd.mul_right _)
    obtain ⟨b₂, h₂⟩ := hJ (right_ne_zero_of_mul h0) fun P hP hd ↦ h P hP (hd.mul_left _)
    have hsup : I ⊔ J = ⊤ := Ideal.isUnit_iff.1
      (hIJ (Ideal.dvd_iff_le.2 le_sup_left) (Ideal.dvd_iff_le.2 le_sup_right))
    obtain ⟨i, hi, j, hj, hij⟩ := Submodule.mem_sup.1
      ((Ideal.eq_top_iff_one _).1 hsup)
    refine ⟨b₁ * j + b₂ * i, ?_⟩
    rw [Ideal.mul_eq_inf_of_coprime hsup]
    constructor
    · have h3 : (b₁ * j + b₂ * i) ^ 2 + 1 =
          (b₁ ^ 2 + 1) + i * ((b₂ - b₁) * (b₁ * j + b₂ * i + b₁)) := by
        linear_combination (b₁ ^ 2 * j + 2 * b₁ * b₂ * i - b₁ * b₂ * i + b₁ ^ 2) * hij
      rw [h3]; exact add_mem h₁ (Ideal.mul_mem_right _ _ hi)
    · have h3 : (b₁ * j + b₂ * i) ^ 2 + 1 =
          (b₂ ^ 2 + 1) + j * ((b₁ - b₂) * (b₁ * j + b₂ * i + b₂)) := by
        linear_combination (b₂ ^ 2 * i + b₁ * b₂ * j + b₂ ^ 2) * hij
      rw [h3]; exact add_mem h₂ (Ideal.mul_mem_right _ _ hj)

/-- The codifferent as an invertible fractional ideal. -/
noncomputable def codiffUnit (K : Type*) [Field K] [NumberField K] :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Units.mk0 (FractionalIdeal.dual ℤ ℚ 1) (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)

theorem mem_codiffUnit (y : K) :
    y ∈ (codiffUnit K : FractionalIdeal (𝓞 K)⁰ K) ↔ y ∈ codiff K := by
  rw [codiffUnit, Units.val_mk0, FractionalIdeal.mem_dual one_ne_zero]
  constructor
  · intro h x
    obtain ⟨n, hn⟩ := h (x : K) ((FractionalIdeal.mem_one_iff _).2 ⟨x, rfl⟩)
    exact ⟨n, by rw [← Algebra.traceForm_apply, ← hn]; rfl⟩
  · intro h a ha
    obtain ⟨x, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 ha
    obtain ⟨n, hn⟩ := h x
    exact ⟨n, by rw [Algebra.traceForm_apply]; exact hn.symm⟩

/-- **The binary form.**  A totally real field of odd degree has the totally positive element
and the square root of `-1` required for the lattice. -/
theorem exists_oddNorm [IsTotallyReal K] (hodd : Odd (finrank ℚ K)) :
    ∃ (a : K) (b : 𝓞 K) (c : K), OddNorm a b c := by
  have hE : codiffUnit K ∈ goodGroup K := by rw [goodGroup_eq_top hodd]; trivial
  obtain ⟨t, ht, A, hA, g, hg⟩ := hE
  obtain ⟨d, F, hd, hF⟩ := FractionalIdeal.exists_eq_spanSingleton_mul
    ((FractionalIdeal.mk0 K A * g : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact (FractionalIdeal.mk0 K A * g).ne_zero (by rw [hF]; exact mul_zero _)
  let F' : (Ideal (𝓞 K))⁰ := ⟨F, mem_nonZeroDivisors_of_ne_zero hF0⟩
  have hd' : (d : K) ≠ 0 := fun h ↦ hd (RingOfIntegers.ext h)
  let δ : Kˣ := Units.mk0 (d : K) hd'
  have hF' : FractionalIdeal.mk0 K A * g =
      (toPrincipalIdeal (𝓞 K) K δ)⁻¹ * FractionalIdeal.mk0 K F' := by
    rw [← map_inv]
    refine Units.ext ?_
    rw [hF, Units.val_mul, coe_toPrincipalIdeal, FractionalIdeal.coe_mk0]
    rfl
  obtain ⟨u, v, hu, A₂, hA₂, hs⟩ := exists_two_squares F'
  have hspos : ∀ w : InfinitePlace K, 0 < sig w ((u ^ 2 + v ^ 2 : 𝓞 K) : K) := by
    intro w
    have h2 : sig w (u : K) ≠ 0 := sig_ne_zero w (fun h ↦ hu (RingOfIntegers.ext h))
    simp only [map_add, map_pow]
    positivity
  have hs0 : ((u ^ 2 + v ^ 2 : 𝓞 K) : K) ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
    intro h
    have := hspos w
    rw [h, map_zero] at this
    exact lt_irrefl _ this
  let σ : Kˣ := Units.mk0 _ hs0
  have hσ : toPrincipalIdeal (𝓞 K) K σ =
      FractionalIdeal.mk0 K F' ^ 2 * FractionalIdeal.mk0 K A₂ := by
    rw [toPrincipalIdeal_eq_iff, ← map_pow, ← map_mul, FractionalIdeal.coe_mk0]
    change _ = (((F' : Ideal (𝓞 K)) ^ 2 * A₂ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
    rw [← hs, FractionalIdeal.coeIdeal_span_singleton]; rfl
  let a : Kˣ := t * σ * (δ⁻¹) ^ 2
  let B := A * A₂
  have hB : GoodIdeal B := hA.mul hA₂
  have ha : toPrincipalIdeal (𝓞 K) K a = codiffUnit K * FractionalIdeal.mk0 K B := by
    have h1 : toPrincipalIdeal (𝓞 K) K t = codiffUnit K * (FractionalIdeal.mk0 K A * g ^ 2)⁻¹ := by
      rw [hg]; group
    have h2 : g = (FractionalIdeal.mk0 K A)⁻¹ *
        ((toPrincipalIdeal (𝓞 K) K δ)⁻¹ * FractionalIdeal.mk0 K F') := by
      rw [← hF', inv_mul_cancel_left]
    have h3 : ∀ {G : Type _} [AddCommGroup G] (E A A₂ x f : G),
        E + -(A + 2 • (-A + (-x + f))) + (2 • f + A₂) + 2 • (-x) = E + (A + A₂) := by
      intros; abel
    rw [map_mul, map_mul, map_pow, map_inv, h1, hσ, h2, map_mul]
    exact h3 (G := Additive (FractionalIdeal (𝓞 K)⁰ K)ˣ) _ _ _ _ _
  have ha' : FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K) =
      codiffUnit K * ((B : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [← coe_toPrincipalIdeal, ha, Units.val_mul, FractionalIdeal.coe_mk0]
  have hdiv : ∀ x ∈ (B : Ideal (𝓞 K)), ∀ y ∈ codiff K, ∃ z : 𝓞 K, (x : K) * y = a * z := by
    intro x hx y hy
    have h1 := FractionalIdeal.mul_mem_mul ((mem_codiffUnit y).2 hy)
      (FractionalIdeal.mem_coeIdeal_of_mem (𝓞 K)⁰ hx)
    rw [← ha', FractionalIdeal.mem_spanSingleton] at h1
    obtain ⟨z, hz⟩ := h1
    refine ⟨z, ?_⟩
    rw [mul_comm, mul_comm (a : K)]
    exact hz.symm.trans (Algebra.smul_def _ _)
  have hB0 : (B : Ideal (𝓞 K)) ≠ 0 := nonZeroDivisors.ne_zero B.2
  have hBP : ∀ P : Ideal (𝓞 K), Prime P → P ∣ B →
      (2 : 𝓞 K) ∉ P ∧ ∃ x : 𝓞 K, x ^ 2 + 1 ∈ P := fun P hP h ↦
    have h1 := hB ⟨P, mem_nonZeroDivisors_of_ne_zero hP.ne_zero⟩ hP h
    ⟨h1.odd, h1.sq⟩
  obtain ⟨b, hb⟩ := exists_sq_add_one hB0 hBP
  refine ⟨a, b, (1 + (b : K) ^ 2) / a, ?_, ?_, ?_, ?_, ?_⟩
  · intro φ
    let w := InfinitePlace.mk φ
    have h1 : w.embedding = φ :=
      embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)
    refine ⟨sig w (a : K), ?_, by rw [sig_coe, h1]⟩
    have h2 : (a : K) = t * ((u ^ 2 + v ^ 2 : 𝓞 K) : K) * ((d : K)⁻¹) ^ 2 := rfl
    rw [h2, map_mul, map_mul, map_pow]
    exact mul_pos (mul_pos (ht w) (hspos w))
      (sq_pos_of_ne_zero (sig_ne_zero w (inv_ne_zero hd')))
  · rw [← mem_codiffUnit]
    have h1 : (a : K) ∈ FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K) :=
      FractionalIdeal.mem_spanSingleton_self _ _
    rw [ha'] at h1
    exact (mul_le_of_le_one_right' FractionalIdeal.coeIdeal_le_one :
      (codiffUnit K : FractionalIdeal (𝓞 K)⁰ K) * ((B : Ideal (𝓞 K)) : FractionalIdeal _ K) ≤ _) h1
  · intro y hy
    obtain ⟨z, hz⟩ := hdiv _ hb y hy
    have h1 : (1 + (b : K) ^ 2) / a * y = z := by
      have h2 : (1 + (b : K) ^ 2) * y = a * z := by
        rw [← hz, add_comm]; push_cast; rfl
      rw [div_mul_eq_mul_div, h2, mul_div_cancel_left₀ _ a.ne_zero]
    rw [h1]; exact z.isIntegral_coe
  · exact mul_div_cancel₀ _ a.ne_zero
  · have hsup : (B : Ideal (𝓞 K)) ⊔ Ideal.span {(2 : 𝓞 K)} = ⊤ := by
      by_contra hne
      obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
      have hP0 : P ≠ ⊥ := by
        rintro rfl
        exact hB0 (le_bot_iff.1 (le_sup_left.trans hle))
      exact (hBP P (Ideal.prime_of_isPrime hP0 hP.isPrime)
        (Ideal.dvd_iff_le.2 (le_sup_left.trans hle))).1
        (hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 hsup)
    obtain ⟨β, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    have h1 := odd_absNorm hB0 (β := β) (by
      rw [← hxy]; convert hx using 1; ring)
    refine ⟨Ideal.absNorm (B : Ideal (𝓞 K)), by exact_mod_cast h1, fun y hy ↦ ?_⟩
    obtain ⟨z, hz⟩ := hdiv _ (Ideal.absNorm_mem _) y hy
    exact ⟨z, by rw [← hz]; push_cast; rfl⟩

end QuinticSquares
