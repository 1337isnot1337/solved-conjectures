import Conjectures.ZanelloLevelUnimodality.Three
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Codimension five, type one

The construction of Bernstein and Iarrobino: two general functionals of degree fifteen in three
variables are combined, by means of two new variables, into one functional of degree sixteen in five
variables. The Hilbert function of its Gorenstein algebra has the entries `91, 90, 91` in degrees
`7, 8, 9`.
-/

namespace ZanelloLevelUnimodality

open MvPolynomial Module ZanelloLevelInterval

variable {K : Type*} [Field K]

theorem finrank_prod_submodule {V V' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup V']
    [Module K V'] (A : Submodule K V) (B : Submodule K V') [FiniteDimensional K A]
    [FiniteDimensional K B] : finrank K (A.prod B) = finrank K A + finrank K B := by
  let f : (A × B) →ₗ[K] V × V' := A.subtype.prodMap B.subtype
  have hf : Function.Injective f :=
    Prod.map_injective.2 ⟨Subtype.val_injective, Subtype.val_injective⟩
  have h : LinearMap.range f = A.prod B := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.1.2, y.2.2⟩
    · exact fun hx => ⟨(⟨x.1, hx.1⟩, ⟨x.2, hx.2⟩), rfl⟩
  rw [← h, LinearMap.finrank_range_of_inj hf, finrank_prod]

/-- Setting the two new variables to zero. -/
noncomputable def base₅ (K : Type*) [Field K] :
    MvPolynomial (Fin 5) K →ₐ[K] MvPolynomial (Fin 3) K := aeval ![X 0, X 1, X 2, 0, 0]

/-- The coefficient of the variable `i`, one of the two new ones, restricted to the old
variables. -/
noncomputable def coeff₅ (K : Type*) [Field K] (i : Fin 5) :
    MvPolynomial (Fin 5) K →ₗ[K] MvPolynomial (Fin 3) K :=
  (base₅ K).toLinearMap ∘ₗ (pderiv i).toLinearMap

/-- The old variables. -/
noncomputable def incl₅ (K : Type*) [Field K] :
    MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 5) K := aeval ![X 0, X 1, X 2]

theorem base₅_linear (i : Fin 5) : base₅ K (X i) ∈ Pol (Fin 3) K 1 := by
  rw [base₅, aeval_X]
  fin_cases i
  · exact isHomogeneous_X K 0
  · exact isHomogeneous_X K 1
  · exact isHomogeneous_X K 2
  · exact zero_mem _
  · exact zero_mem _

theorem incl₅_linear (i : Fin 3) : incl₅ K (X i) ∈ Pol (Fin 5) K 1 := by
  rw [incl₅, aeval_X]
  fin_cases i
  · exact isHomogeneous_X K 0
  · exact isHomogeneous_X K 1
  · exact isHomogeneous_X K 2

theorem base₅_incl₅ (g : MvPolynomial (Fin 3) K) : base₅ K (incl₅ K g) = g := by
  have : (base₅ K).comp (incl₅ K) = AlgHom.id K _ := by
    refine algHom_ext fun i => ?_
    fin_cases i <;> simp [base₅, incl₅]
  exact DFunLike.congr_fun this g

theorem coeff₅_mul (i : Fin 5) (f g : MvPolynomial (Fin 5) K) :
    coeff₅ K i (f * g) = coeff₅ K i f * base₅ K g + base₅ K f * coeff₅ K i g := by
  change base₅ K (pderiv i (f * g)) = _
  rw [pderiv_mul, map_add, map_mul, map_mul]
  rfl

theorem coeff₅_mem {i : Fin 5} {j : ℕ} {g : MvPolynomial (Fin 5) K} (hg : g ∈ Pol (Fin 5) K j) :
    coeff₅ K i g ∈ Pol (Fin 3) K (j - 1) := map_mem_pol base₅_linear (IsHomogeneous.pderiv hg)

theorem coeff₅_incl₅ {i : Fin 5} (hi : 3 ≤ i) (g : MvPolynomial (Fin 3) K) :
    coeff₅ K i (incl₅ K g) = 0 := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [coeff₅, incl₅]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p j hp =>
    have h : coeff₅ K i (incl₅ K (X j)) = 0 := by
      change base₅ K (pderiv i (incl₅ K (X j))) = 0
      rw [incl₅, aeval_X]
      have h1 : ∀ k : Fin 5, k < 3 → base₅ K (pderiv i (X k)) = 0 := fun k hk => by
        rw [pderiv_X_of_ne (hk.trans_le hi).ne, map_zero]
      fin_cases j
      · exact h1 0 (by decide)
      · exact h1 1 (by decide)
      · exact h1 2 (by decide)
    rw [map_mul, coeff₅_mul, hp, h, zero_mul, mul_zero, add_zero]

/-- A polynomial with given parts. -/
noncomputable def lift₅ (a b c : MvPolynomial (Fin 3) K) : MvPolynomial (Fin 5) K :=
  incl₅ K a + X 3 * incl₅ K b + X 4 * incl₅ K c

theorem base₅_lift₅ (a b c : MvPolynomial (Fin 3) K) : base₅ K (lift₅ a b c) = a := by
  have h3 : base₅ K (X 3) = 0 := by simp [base₅]
  have h4 : base₅ K (X 4) = 0 := by simp [base₅]
  rw [lift₅, map_add, map_add, map_mul, map_mul, h3, h4, base₅_incl₅, zero_mul, zero_mul, add_zero,
    add_zero]

theorem coeff₅_X (i j : Fin 5) : coeff₅ K i (X j) = if i = j then 1 else 0 := by
  change base₅ K (pderiv i (X j)) = _
  split_ifs with h
  · rw [h, pderiv_X_self, map_one]
  · rw [pderiv_X_of_ne (Ne.symm h), map_zero]

theorem coeff₅_lift₅ (a b c : MvPolynomial (Fin 3) K) :
    coeff₅ K 3 (lift₅ a b c) = b ∧ coeff₅ K 4 (lift₅ a b c) = c := by
  have h34 : (3 : Fin 5) ≠ 4 := by decide
  constructor
  · rw [lift₅, map_add, map_add, coeff₅_mul, coeff₅_mul, coeff₅_incl₅ (by decide),
      coeff₅_incl₅ (by decide), coeff₅_incl₅ (by decide), coeff₅_X, coeff₅_X, ite_eq_left rfl,
      ite_eq_right h34, base₅_incl₅]
    ring
  · rw [lift₅, map_add, map_add, coeff₅_mul, coeff₅_mul, coeff₅_incl₅ (by decide),
      coeff₅_incl₅ (by decide), coeff₅_incl₅ (by decide), coeff₅_X, coeff₅_X, ite_eq_left rfl,
      ite_eq_right h34.symm, base₅_incl₅, base₅_incl₅]
    ring

theorem lift₅_mem {j : ℕ} {a b c : MvPolynomial (Fin 3) K} (ha : a ∈ Pol (Fin 3) K (j + 1))
    (hb : b ∈ Pol (Fin 3) K j) (hc : c ∈ Pol (Fin 3) K j) :
    lift₅ a b c ∈ Pol (Fin 5) K (j + 1) := by
  have h : ∀ i : Fin 5, ∀ b ∈ Pol (Fin 3) K j, X i * incl₅ K b ∈ Pol (Fin 5) K (j + 1) := by
    intro i b hb
    have h1 : incl₅ K b ∈ Pol (Fin 5) K j := map_mem_pol incl₅_linear hb
    rw [add_comm]
    exact IsHomogeneous.mul (isHomogeneous_X K i) h1
  exact add_mem (add_mem (map_mem_pol incl₅_linear ha) (h 3 b hb)) (h 4 c hc)

/-- The functional in five variables. -/
noncomputable def join (F : Fin 2 → Fun (Fin 3) K) : Fun (Fin 5) K :=
  F 0 ∘ₗ coeff₅ K 3 + F 1 ∘ₗ coeff₅ K 4

theorem join_mem {F : Fin 2 → Fun (Fin 3) K} {e : ℕ} (he : e ≠ 0)
    (hF : ∀ v, F v ∈ Form (Fin 3) K e) : join F ∈ Form (Fin 5) K (e + 1) := by
  intro i hi g hg
  change F 0 (coeff₅ K 3 g) + F 1 (coeff₅ K 4 g) = 0
  rw [hF 0 (i - 1) (by omega) _ (coeff₅_mem hg), hF 1 (i - 1) (by omega) _ (coeff₅_mem hg),
    add_zero]

/-- The two parts of a contraction. -/
noncomputable def parts (F : Fin 2 → Fun (Fin 3) K) :
    MvPolynomial (Fin 5) K →ₗ[K] (Fun (Fin 3) K × Fun (Fin 3) K) × Fun (Fin 3) K :=
  (((con.flip (F 0)).prod (con.flip (F 1))) ∘ₗ (base₅ K).toLinearMap).prod
    (con.flip (F 0) ∘ₗ coeff₅ K 3 + con.flip (F 1) ∘ₗ coeff₅ K 4)

theorem con_join_eq_zero (F : Fin 2 → Fun (Fin 3) K) (g : MvPolynomial (Fin 5) K) :
    con g (join F) = 0 ↔ parts F g = 0 := by
  have h : ∀ p, con g (join F) p = (con (coeff₅ K 3 g) (F 0) + con (coeff₅ K 4 g) (F 1))
      (base₅ K p) + (con (base₅ K g) (F 0) (coeff₅ K 3 p) +
        con (base₅ K g) (F 1) (coeff₅ K 4 p)) := by
    intro p
    change F 0 (coeff₅ K 3 (g * p)) + F 1 (coeff₅ K 4 (g * p)) =
      F 0 (coeff₅ K 3 g * base₅ K p) + F 1 (coeff₅ K 4 g * base₅ K p) +
        (F 0 (base₅ K g * coeff₅ K 3 p) + F 1 (base₅ K g * coeff₅ K 4 p))
    rw [coeff₅_mul, coeff₅_mul, map_add, map_add]
    ring
  constructor
  · intro h0
    have h1 := fun a b c => h (lift₅ a b c)
    simp only [h0, LinearMap.zero_apply, base₅_lift₅, (coeff₅_lift₅ _ _ _).1,
      (coeff₅_lift₅ _ _ _).2] at h1
    refine Prod.ext (Prod.ext (LinearMap.ext fun p => ?_) (LinearMap.ext fun p => ?_))
      (LinearMap.ext fun p => ?_)
    · have := h1 0 p 0
      rw [map_zero, map_zero, zero_add, add_zero] at this
      exact this.symm
    · have := h1 0 0 p
      rw [map_zero, map_zero, zero_add, zero_add] at this
      exact this.symm
    · have := h1 p 0 0
      rw [map_zero, map_zero, add_zero, add_zero] at this
      exact this.symm
  · intro h0
    have h1 : con (base₅ K g) (F 0) = 0 := congrArg (fun x => x.1.1) h0
    have h2 : con (base₅ K g) (F 1) = 0 := congrArg (fun x => x.1.2) h0
    have h3 : con (coeff₅ K 3 g) (F 0) + con (coeff₅ K 4 g) (F 1) = 0 := congrArg Prod.snd h0
    refine LinearMap.ext fun p => ?_
    rw [h p, h1, h2, h3]
    simp

/-- The space generated by two functionals under contraction by the forms of degree `k`. -/
noncomputable def pairDer (F : Fin 2 → Fun (Fin 3) K) (k : ℕ) : Submodule K (Fun (Fin 3) K) :=
  (Pol (Fin 3) K k).map (con.flip (F 0)) ⊔ (Pol (Fin 3) K k).map (con.flip (F 1))

theorem mem_pairDer {F : Fin 2 → Fun (Fin 3) K} {k : ℕ} {H : Fun (Fin 3) K} :
    H ∈ pairDer F k ↔ ∃ b ∈ Pol (Fin 3) K k, ∃ c ∈ Pol (Fin 3) K k,
      con b (F 0) + con c (F 1) = H := by
  rw [pairDer, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, _, ⟨c, hc, rfl⟩, h⟩
    exact ⟨b, hb, c, hc, h⟩
  · rintro ⟨b, hb, c, hc, h⟩
    exact ⟨_, ⟨b, hb, rfl⟩, _, ⟨c, hc, rfl⟩, h⟩

theorem pairDer_le {F : Fin 2 → Fun (Fin 3) K} {e k l : ℕ} (hF : ∀ v, F v ∈ Form (Fin 3) K e)
    (h : k + l = e) : pairDer F k ≤ Form (Fin 3) K l := by
  intro H hH
  obtain ⟨b, hb, c, hc, rfl⟩ := mem_pairDer.1 hH
  exact add_mem (con_mem (hF 0) hb h) (con_mem (hF 1) hc h)

theorem finrank_common {F : Fin 2 → Fun (Fin 3) K} {e k l : ℕ} (hF : ∀ v, F v ∈ Form (Fin 3) K e)
    (h : l + k = e) : finrank K ((Pol (Fin 3) K l).map ((con.flip (F 0)).prod (con.flip (F 1)))) =
      finrank K (pairDer F k) := by
  have h1 := rank_nullity ((con.flip (F 0)).prod (con.flip (F 1))) (Pol (Fin 3) K l)
  have h2 := finrank_add_perp (pairDer_le hF (show k + l = e by omega))
  have h3 : Pol (Fin 3) K l ⊓ LinearMap.ker ((con.flip (F 0)).prod (con.flip (F 1))) =
      perp l (pairDer F k) := by
    ext f
    constructor
    · rintro ⟨hf, hf'⟩
      have h4 : con f (F 0) = 0 := congrArg Prod.fst hf'
      have h5 : con f (F 1) = 0 := congrArg Prod.snd hf'
      refine ⟨hf, (Submodule.mem_dualCoannihilator _).2 fun H hH => ?_⟩
      obtain ⟨b, hb, c, hc, rfl⟩ := mem_pairDer.1 hH
      change F 0 (b * f) + F 1 (c * f) = 0
      rw [mul_comm b, mul_comm c]
      change con f (F 0) b + con f (F 1) c = 0
      rw [h4, h5]
      simp
    · rintro ⟨hf, hf'⟩
      have h4 := (Submodule.mem_dualCoannihilator _).1 hf'
      refine ⟨hf, Prod.ext (form_eq_zero (con_mem (hF 0) hf h) fun u hu => ?_)
        (form_eq_zero (con_mem (hF 1) hf h) fun u hu => ?_)⟩
      · have h5 := h4 _ (mem_pairDer.2 ⟨u, hu, 0, zero_mem _, rfl⟩)
        rw [map_zero, LinearMap.zero_apply, add_zero] at h5
        change F 0 (f * u) = 0
        rw [mul_comm]
        exact h5
      · have h5 := h4 _ (mem_pairDer.2 ⟨0, zero_mem _, u, hu, rfl⟩)
        rw [map_zero, LinearMap.zero_apply, zero_add] at h5
        change F 1 (f * u) = 0
        rw [mul_comm]
        exact h5
  rw [h3] at h1
  omega

/-- The Hilbert function of the Gorenstein algebra of the joined functional. -/
theorem finrank_der_join {F : Fin 2 → Fun (Fin 3) K} {e j l : ℕ}
    (hF : ∀ v, F v ∈ Form (Fin 3) K e) (h : j + l = e) :
    finrank K (Der (j + 1) (K ∙ join F)) =
      finrank K (pairDer F j) + finrank K ((Pol (Fin 3) K (j + 1)).map
        ((con.flip (F 0)).prod (con.flip (F 1)))) := by
  have h1 : Der (j + 1) (K ∙ join F) = (Pol (Fin 5) K (j + 1)).map (con.flip (join F)) := by
    apply le_antisymm
    · refine der_le.2 fun g hg H hH => ?_
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hH
      rw [map_smul]
      exact Submodule.smul_mem _ _ ⟨g, hg, rfl⟩
    · rintro _ ⟨g, hg, rfl⟩
      exact con_mem_der hg (Submodule.mem_span_singleton_self _)
  have h2 := rank_nullity (con.flip (join F)) (Pol (Fin 5) K (j + 1))
  have h3 := rank_nullity (parts F) (Pol (Fin 5) K (j + 1))
  have h4 : LinearMap.ker (con.flip (join F)) = LinearMap.ker (parts F) := by
    ext g
    exact con_join_eq_zero F g
  have h5 : (Pol (Fin 5) K (j + 1)).map (parts F) = ((Pol (Fin 3) K (j + 1)).map
      ((con.flip (F 0)).prod (con.flip (F 1)))).prod (pairDer F j) := by
    ext x
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨_, map_mem_pol base₅_linear hg, rfl⟩,
        mem_pairDer.2 ⟨_, coeff₅_mem hg, _, coeff₅_mem hg, rfl⟩⟩
    · rintro ⟨⟨a, ha, h6⟩, hx⟩
      obtain ⟨b, hb, c, hc, h7⟩ := mem_pairDer.1 hx
      refine ⟨lift₅ a b c, lift₅_mem ha hb hc, Prod.ext ?_ ?_⟩
      · rw [← h6]
        change (con.flip (F 0)).prod (con.flip (F 1)) (base₅ K (lift₅ a b c)) = _
        rw [base₅_lift₅]
      · rw [← h7]
        change con (coeff₅ K 3 (lift₅ a b c)) (F 0) + con (coeff₅ K 4 (lift₅ a b c)) (F 1) = _
        rw [(coeff₅_lift₅ a b c).1, (coeff₅_lift₅ a b c).2]
  have hfin := finite_of_le_form (pairDer_le hF h)
  rw [h5, finrank_prod_submodule] at h3
  rw [h1]
  rw [h4] at h2
  omega

/-- Two general functionals of degree fifteen. -/
theorem exists_pair [Infinite K] : ∃ F : Fin 2 → Fun (Fin 3) K,
    (∀ v, F v ∈ Form (Fin 3) K 15) ∧
      ∀ k l, k + l = 15 → finrank K (pairDer F k) = min (P l) (2 * P k) := by
  let ψ := AlgHom.id K (MvPolynomial (Fin 3) K)
  have hψ : ∀ l, hilb ψ l = P l := hilb_id
  obtain ⟨F, hF⟩ := (General.forall_mem (Finset.range 16) fun k hk =>
    general_rank (φ := ψ) (e := 15) (l := 15 - k) (ι := Fin 2) (ρ := fun _ => 1)
      (d := fun _ => 0) (j := fun _ => k) (fun _ => isHomogeneous_one _ _)
      (fun _ => one_ne_zero) (fun _ => by have := Finset.mem_range.1 hk; omega)).nonempty
  have hF' : ∀ v, (F v : Fun (Fin 3) K) ∈ Form (Fin 3) K 15 := fun v => (F v).2.1
  refine ⟨fun v => F v, hF', fun k l hkl => le_antisymm (le_min ?_ ?_) ?_⟩
  · have := Submodule.finrank_mono (pairDer_le hF' hkl)
    rwa [finrank_form] at this
  · refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
    have h1 := fun v => Submodule.finrank_map_le (con.flip (F v : Fun (Fin 3) K)) (Pol (Fin 3) K k)
    rw [finrank_pol_three] at h1
    exact (add_le_add (h1 0) (h1 1)).trans (two_mul _).ge
  · have h1 := hF k (Finset.mem_range.2 (by omega))
    rw [show 15 - k = l by omega, hψ, Fin.sum_univ_two, hψ, ← two_mul] at h1
    refine h1.trans ?_
    have hfin := finite_of_le_form (pairDer_le hF' hkl)
    refine Submodule.finrank_mono ?_
    rintro _ ⟨g, hg, rfl⟩
    refine mem_pairDer.2 ⟨g 0, hg 0 trivial, g 1, hg 1 trivial, ?_⟩
    rw [contr_apply, Fin.sum_univ_two, mul_one, mul_one]

/-- **The example of Bernstein and Iarrobino.** -/
theorem exists_five [Infinite K] : ∃ W ≤ Form (Fin 5) K 16, finrank K W = 1 ∧
    finrank K (Der 15 W) = 5 ∧ finrank K (Der 9 W) = 91 ∧ finrank K (Der 8 W) = 90 ∧
      finrank K (Der 7 W) = 91 := by
  obtain ⟨F, hF, hr⟩ := exists_pair (K := K)
  have h : ∀ j k, j + k = 14 → finrank K (Der (j + 1) (K ∙ join F)) =
      min (P (k + 1)) (2 * P j) + min (P (j + 1)) (2 * P k) := fun j k hjk => by
    rw [finrank_der_join hF (l := k + 1) (by omega), hr j (k + 1) (by omega),
      finrank_common hF (k := k) (by omega), hr k (j + 1) (by omega)]
  have h15 := h 14 0 rfl
  refine ⟨K ∙ join F, (Submodule.span_singleton_le_iff_mem _ _).2 (join_mem (by omega) hF), ?_,
    h15.trans (by decide), (h 8 6 rfl).trans (by decide), (h 7 7 rfl).trans (by decide),
    (h 6 8 rfl).trans (by decide)⟩
  refine finrank_span_singleton fun h0 => ?_
  rw [h0, Submodule.span_zero_singleton, Der, Submodule.map₂_bot_right, finrank_bot] at h15
  exact absurd h15 (by decide)

end ZanelloLevelUnimodality
