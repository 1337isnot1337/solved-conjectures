import Conjectures.GorensteinFourSI.Failure
import Conjectures.GorensteinFourSI.Descent

/-!
# The factor on the general line comes from a surface

Let `g` be the binary form given by the long row. The fixed space consists of the forms over the
ground field whose multiples of degree `i` restrict to the equations on the general line. We show
that `g` is the restriction of a form over the ground field, unless the fixed space is small.
-/

namespace GorensteinFourSI

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Pol Fun Form)
open ZanelloLevelFirstHalf (quo mul_mem_pol pol_mul_pol)

variable {K : Type*} [Field K] {Φ : Fun (Fin 4) K} {e i : ℕ}

attribute [local instance] MvPolynomial.gradedAlgebra

section Fixed

theorem bot_isHomogeneous {σ F : Type*} [Field F] :
    (⊥ : Ideal (MvPolynomial σ F)).IsHomogeneous (homogeneousSubmodule σ F) :=
  Ideal.IsHomogeneous.bot _

/-- The forms of degree `i - 1` over the ground field all of whose multiples of degree `i` restrict
to restrictions of equations on the general line. -/
def fixedForms (Φ : Fun (Fin 4) K) (i : ℕ) : Submodule K (MvPolynomial (Fin 4) K) where
  carrier := {f | f ∈ Pol (Fin 4) K (i - 1) ∧ ∀ k, lineMap K (X k * f) ∈ lineForms (gen Φ) i}
  zero_mem' := ⟨zero_mem _, fun k => by rw [mul_zero, map_zero]; exact zero_mem _⟩
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun k => by
    rw [mul_add, map_add]; exact add_mem (ha.2 k) (hb.2 k)⟩
  smul_mem' c f hf := ⟨smul_mem _ _ hf.1, fun k => by
    rw [smul_eq_C_mul, mul_left_comm, map_mul]
    have h : lineMap K (C c) = C (algebraMap K (Fr K) c) := by
      rw [lineMap_apply, phi_C, ← algebraMap_eq, AlgHom.commutes, algebraMap_eq]
    rw [h, ← smul_eq_C_mul]
    exact smul_mem _ _ (hf.2 k)⟩

/-- The space spanned by the fixed forms in the generic frame. -/
noncomputable def fixedSpace (Φ : Fun (Fin 4) K) (i : ℕ) : Submodule (Fr K) (Sf K) :=
  span (Fr K) (phi K '' (fixedForms Φ i : Set (MvPolynomial (Fin 4) K)))

theorem fixedSpace_le : fixedSpace Φ i ≤ Pol (Fin 4) (Fr K) (i - 1) := by
  rw [fixedSpace, span_le]
  rintro _ ⟨f, hf, rfl⟩
  exact phi_mem_pol hf.1

theorem move_mem_span_phi {A : Set (MvPolynomial (Fin 4) K)} (j l : Fin 4) {f : Sf K}
    (hf : f ∈ span (Fr K) (phi K '' A)) : move j l f ∈ span (Fr K) (phi K '' A) := by
  refine span_induction (p := fun f _ => move j l f ∈ span (Fr K) (phi K '' A)) ?_
    (by rw [map_zero]; exact zero_mem _) (fun a b _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun c a ha' ha => ?_) hf
  · rintro _ ⟨u, -, rfl⟩
    rw [move_phi]
    exact zero_mem _
  · rw [move_smul]
    exact add_mem (smul_mem _ _ ha') (smul_mem _ _ ha)

theorem fixedSpace_mul {v : Sf K} (hv : v ∈ fixedSpace Φ i) {y : Sf K}
    (hy : y ∈ Pol (Fin 4) (Fr K) 1) : lineRestr K (y * v) ∈ lineForms (gen Φ) i := by
  have h1 : ∀ k, lineRestr K (phi K (X k) * v) ∈ lineForms (gen Φ) i := by
    intro k
    refine span_induction (p := fun v _ => lineRestr K (phi K (X k) * v) ∈ lineForms (gen Φ) i) ?_
      (by rw [mul_zero, map_zero]; exact zero_mem _)
      (fun a b _ _ ha hb => by rw [mul_add, map_add]; exact add_mem ha hb)
      (fun c a _ ha => by rw [mul_smul_comm, map_smul]; exact smul_mem _ _ ha) hv
    rintro _ ⟨u, hu, rfl⟩
    rw [← map_mul]
    exact hu.2 k
  have h2 : ∀ u ∈ Pol (Fin 4) K 1, lineRestr K (phi K u * v) ∈ lineForms (gen Φ) i := by
    intro u hu
    rw [Pol, homogeneousSubmodule_one_eq_span_X] at hu
    refine span_induction (p := fun u _ => lineRestr K (phi K u * v) ∈ lineForms (gen Φ) i) ?_
      (by rw [map_zero, zero_mul, map_zero]; exact zero_mem _)
      (fun a b _ _ ha hb => by rw [map_add, add_mul, map_add]; exact add_mem ha hb)
      (fun c a _ ha => ?_) hu
    · rintro _ ⟨k, rfl⟩
      exact h1 k
    · rw [smul_eq_C_mul, map_mul (phi K), phi_C, mul_assoc, ← smul_eq_C_mul, map_smul]
      exact smul_mem _ _ ha
  rw [pol_eq_span_phi] at hy
  refine span_induction (p := fun y _ => lineRestr K (y * v) ∈ lineForms (gen Φ) i) ?_
    (by rw [zero_mul, map_zero]; exact zero_mem _)
    (fun a b _ _ ha hb => by rw [add_mul, map_add]; exact add_mem ha hb)
    (fun c a _ ha => by rw [smul_mul_assoc, map_smul]; exact smul_mem _ _ ha) hy
  rintro _ ⟨u, hu, rfl⟩
  exact h2 u hu

/-- The ideal of the general line. -/
noncomputable abbrev lineIdeal (K : Type*) [Field K] : Ideal (Sf K) := Ideal.span {X 3} ⊔ Ideal.span {X 2}

/-- The solutions of `X ν ^ u f ∈ V` for the fixed space `V` restrict to forms all of whose multiples
of degree `i` are restrictions of equations. -/
theorem fixed_sol_colon [CharZero K] {ν : Fin 4} (hν : ν = 2 ∨ ν = 3) {u : ℕ} (hu : u + 1 ≤ i)
    {f : Sf K} (hf : f ∈ sol (fixedSpace Φ i) (X ν) (i - 1) u) :
    lineRestr K f ∈ colon (lineForms (gen Φ) i) i (u + 1) := by
  have : CharZero (Fr K) := charZero_of_injective_algebraMap (algebraMap K (Fr K)).injective
  have h2 : (X 2 : Sf K) ∈ lineIdeal K := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have h3 : (X 3 : Sf K) ∈ lineIdeal K := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  have hmove : ∀ j : Fin 4, X j ∈ lineIdeal K ∨
      ∃ D : Derivation ℤ (Sf K) (Sf K), PreservesDegree D ∧ D (X ν) = X j ∧
        ∀ f ∈ fixedSpace Φ i, D f ∈ fixedSpace Φ i := fun j =>
    Or.inr ⟨move ν j, move_preserves ν j, by rw [move_X, ite_eq_left rfl],
      fun f hf => move_mem_span_phi ν j hf⟩
  have h4 := sol_le_colon (isHomogeneous_X (Fr K) ν) (K := lineIdeal K)
    (by rcases hν with rfl | rfl <;> assumption) hmove (show u ≤ i - 1 by omega) hf
  refine ⟨?_, ?_⟩
  · have := restr_mem (α := 0) (β := 1) hf.1
    rwa [show i - 1 - u = i - (u + 1) by omega] at this
  · have h5 : Pol (Fin 2) (Fr K) (u + 1) ≤
        (lineForms (gen Φ) i).comap (LinearMap.mulRight (Fr K) (lineRestr K f)) := by
      rw [add_comm, ← pol_mul_pol, Submodule.mul_le]
      intro y hy z hz
      obtain ⟨v, hv, k, hk, hvk⟩ := Submodule.mem_sup.1 (h4.2 _ (incl_mem (α := 0) (β := 1) hz))
      change y * z * lineRestr K f ∈ lineForms (gen Φ) i
      have h6 : y * z * lineRestr K f = lineRestr K (incl 0 1 y * v) := by
        have h7 : lineRestr K (incl 0 1 z * f) = lineRestr K v := by
          rw [← hvk, map_add, lineRestr_eq_zero.2 hk, add_zero]
        rw [map_mul, ← h7, map_mul, restr_incl (by decide), restr_incl (by decide), mul_assoc]
      rw [h6]
      exact fixedSpace_mul hv (incl_mem hy)
    exact fun y hy => h5 hy

end Fixed

section Inner

/-- The moves that do not change the line act on the restrictions. -/
theorem inner_move {j l : Fin 4} (h : (j = 0 ∨ j = 1) ∨ (l = 2 ∨ l = 3)) (f : Sf K) :
    lineRestr K (move j l f) = lineRestr K (move j l (incl 0 1 (lineRestr K f))) := by
  have h1 := sub_incl_restr_mem (F := Fr K) (α := 0) (β := 1) (μ := 2) (ν := 3) all_cases f
  have h2 : ∀ g ∈ Ideal.span {(X 2 : Sf K), X 3}, lineRestr K (move j l g) = 0 := by
    intro g hg
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hg
    have hr2 : lineRestr K (X 2) = 0 := by simp [restr]
    have hr3 : lineRestr K (X 3) = 0 := by simp [restr]
    have h3 : lineRestr K (move j l (X 2)) = 0 ∧ lineRestr K (move j l (X 3)) = 0 := by
      rw [move_X, move_X]
      rcases h with (rfl | rfl) | (rfl | rfl)
      · simp
      · simp
      · constructor <;> split_ifs <;> simp [hr2]
      · constructor <;> split_ifs <;> simp [hr3]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, map_mul, hr2, hr3, h3.1, h3.2, mul_zero,
      zero_mul, add_zero]
  have h3 := h2 _ h1
  rwa [map_sub, map_sub, sub_eq_zero] at h3

theorem lineForms_inner {j l : Fin 4} (h : (j = 0 ∨ j = 1) ∨ (l = 2 ∨ l = 3))
    {f : MvPolynomial (Fin 2) (Fr K)} (hf : f ∈ lineForms (gen Φ) i) :
    lineRestr K (move j l (incl 0 1 f)) ∈ lineForms (gen Φ) i := by
  obtain ⟨a, ha, rfl⟩ := hf
  change lineRestr K (move j l (incl 0 1 (lineRestr K a))) ∈ _
  rw [← inner_move h]
  exact ⟨_, move_mem_part (fun f hf => move_mem_gen j l hf) a ha, rfl⟩

theorem inner_mul (j l : Fin 4) (a b : MvPolynomial (Fin 2) (Fr K)) :
    lineRestr K (move j l (incl 0 1 (a * b))) = a * lineRestr K (move j l (incl 0 1 b)) +
      b * lineRestr K (move j l (incl 0 1 a)) := by
  rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
    restr_incl (by decide), restr_incl (by decide)]

theorem inner_mem {j l : Fin 4} {n : ℕ} {a : MvPolynomial (Fin 2) (Fr K)}
    (ha : a ∈ Pol (Fin 2) (Fr K) n) :
    lineRestr K (move j l (incl 0 1 a)) ∈ Pol (Fin 2) (Fr K) n :=
  restr_mem (move_preserves j l n _ (incl_mem ha))

theorem colon_inner {j l : Fin 4} (h : (j = 0 ∨ j = 1) ∨ (l = 2 ∨ l = 3)) {v : ℕ}
    {f : MvPolynomial (Fin 2) (Fr K)} (hf : f ∈ colon (lineForms (gen Φ) i) i v) :
    lineRestr K (move j l (incl 0 1 f)) ∈ colon (lineForms (gen Φ) i) i v := by
  refine ⟨inner_mem hf.1, fun y hy => ?_⟩
  have h1 := lineForms_inner h (hf.2 y hy)
  rw [inner_mul] at h1
  have h2 := hf.2 _ (inner_mem (j := j) (l := l) hy)
  rw [mul_comm] at h2
  exact (add_mem_cancel_right h2).1 h1

/-- An irreducible factor of a form that is preserved up to a multiple is preserved as well. -/
theorem factor_stable [CharZero K] {N : MvPolynomial (Fin 2) (Fr K) → MvPolynomial (Fin 2) (Fr K)}
    (hN : ∀ a b, N (a * b) = a * N b + b * N a) {γ g : MvPolynomial (Fin 2) (Fr K)}
    (hγ : Irreducible γ) (hg : g ≠ 0) (hγg : γ ∣ g) (h : g ∣ N g) : γ ∣ N γ := by
  have : CharZero (Fr K) := charZero_of_injective_algebraMap (algebraMap K (Fr K)).injective
  obtain ⟨u, hu, hγu⟩ :=
    (FiniteMultiplicity.of_not_isUnit hγ.not_isUnit hg).exists_eq_pow_mul_and_not_dvd
  obtain ⟨a, ha⟩ : ∃ a, multiplicity γ g = a + 1 := by
    refine Nat.exists_eq_add_one.2 (Nat.pos_of_ne_zero fun h0 => hγu ?_)
    rw [h0, pow_zero, one_mul] at hu
    rwa [← hu]
  rw [ha] at hu
  have hpow : ∀ n, N (γ ^ (n + 1)) = ((n + 1 : ℕ) : MvPolynomial (Fin 2) (Fr K)) * γ ^ n * N γ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ γ (n + 1), hN, ih]
      push_cast
      ring
  rw [hu, hN, hpow] at h
  have h1 : γ ^ (a + 1) ∣ u * (((a + 1 : ℕ) : MvPolynomial (Fin 2) (Fr K)) * γ ^ a * N γ) :=
    (dvd_add_right (dvd_mul_right _ _)).1 ((dvd_mul_right _ _).trans h)
  have h2 : γ ∣ u * (((a + 1 : ℕ) : MvPolynomial (Fin 2) (Fr K)) * N γ) := by
    refine (mul_dvd_mul_iff_left (pow_ne_zero a hγ.ne_zero)).1 ?_
    rw [← pow_succ]
    convert h1 using 1
    ring
  have h3 : IsUnit ((a + 1 : ℕ) : MvPolynomial (Fin 2) (Fr K)) := by
    rw [← map_natCast (C : Fr K →+* MvPolynomial (Fin 2) (Fr K))]
    exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 a.succ_ne_zero)).map C
  rcases hγ.prime.dvd_or_dvd ((hγ.prime.dvd_or_dvd h2).resolve_left hγu) with h4 | h4
  · exact absurd (isUnit_of_dvd_unit h4 h3) hγ.not_isUnit
  · exact h4

end Inner

section Spine

variable {q b r : ℕ} {R : Multiset ℕ}

theorem le_of_mem_multiset {x : ℕ} (h : x ∈ R) : x ≤ R.sum := by
  obtain ⟨R', rfl⟩ := Multiset.exists_cons_of_mem h
  rw [Multiset.sum_cons]
  exact Nat.le_add_right _ _

theorem LongRow.colonDim_eq (hL : LongRow Φ e i q b r R) {v : ℕ} (hv : R.sum ≤ v) :
    colonDim (lineForms (gen Φ) i) i v = q - v := by
  rw [hL.profile, Nat.add_eq_left]
  refine Multiset.sum_eq_zero fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
  have := le_of_mem_multiset hy
  omega

/-- **The long row** consists of the multiples of one binary form `g`. -/
theorem LongRow.exists_spine (hL : LongRow Φ e i q b r R) :
    ∃ g ∈ Pol (Fin 2) (Fr K) (i + 1 - q), g ≠ 0 ∧
      (∀ y ∈ Pol (Fin 2) (Fr K) (q - 1), y * g ∈ lineForms (gen Φ) i) ∧
      ∀ v, R.sum ≤ v → v ≤ i → ∀ f ∈ colon (lineForms (gen Φ) i) i v, g ∣ f := by
  have hd := hL.le_degree
  have hb := hL.two_mul_lt
  have hR := hL.sum_add_le
  have h1 := hL.colonDim_eq (v := q - 1) (by omega)
  rw [colonDim, ite_eq_left (by omega), show q - (q - 1) = 1 by omega] at h1
  have hne : colon (lineForms (gen Φ) i) i (q - 1) ≠ ⊥ := by
    intro h2
    rw [h2, finrank_bot] at h1
    omega
  obtain ⟨g, hg, hg0⟩ := (Submodule.ne_bot_iff _).1 hne
  have hgp := hg.1
  rw [show i - (q - 1) = i + 1 - q by omega] at hgp
  refine ⟨g, hgp, hg0, hg.2, fun v hv hvi => ?_⟩
  have h3 := hL.colonDim_eq hv
  rw [colonDim, ite_eq_left hvi] at h3
  have hfin := finite_colon (lineForms (gen Φ) i) i v
  rcases Nat.lt_or_ge v q with hvq | hvq
  · have hinj : Function.Injective (LinearMap.mulRight (Fr K) g) := mul_left_injective₀ hg0
    have h2 := (equivMapOfInjective _ hinj (Pol (Fin 2) (Fr K) (q - 1 - v))).finrank_eq
    rw [ZanelloLevelInterval.finrank_pol, Fintype.card_fin, mc_two_eq] at h2
    have h4 : (Pol (Fin 2) (Fr K) (q - 1 - v)).map (LinearMap.mulRight (Fr K) g) =
        colon (lineForms (gen Φ) i) i v := by
      refine eq_of_le_of_finrank_le ?_ (by omega)
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨?_, fun z hz => ?_⟩
      · have := mul_mem_pol hu hgp
        rwa [show q - 1 - v + (i + 1 - q) = i - v by omega] at this
      · change z * (u * g) ∈ _
        rw [← mul_assoc]
        refine hg.2 _ ?_
        have := mul_mem_pol hz hu
        rwa [show v + (q - 1 - v) = q - 1 by omega] at this
    intro f hf
    rw [← h4] at hf
    obtain ⟨u, -, rfl⟩ := hf
    exact dvd_mul_left g u
  · have h4 : colon (lineForms (gen Φ) i) i v = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    intro f hf
    rw [h4, mem_bot] at hf
    rw [hf]
    exact dvd_zero g

/-- If all irreducible factors divide restrictions of forms over the ground field, so does the
product. -/
theorem exists_form_of_factors (g : MvPolynomial (Fin 2) (Fr K)) : g ≠ 0 →
    (∀ γ, Irreducible γ → γ ∣ g → ∃ (n : ℕ), ∃ F ∈ Pol (Fin 4) K n, F ≠ 0 ∧ γ ∣ lineMap K F) →
      ∃ (n : ℕ), ∃ F ∈ Pol (Fin 4) K n, F ≠ 0 ∧ g ∣ lineMap K F := by
  induction g using WfDvdMonoid.induction_on_irreducible with
  | zero => exact fun h => absurd rfl h
  | unit u hu => exact fun _ _ => ⟨0, 1, isHomogeneous_one _ K, one_ne_zero, hu.dvd⟩
  | mul a γ ha hγ ih =>
    intro _ h
    obtain ⟨n, F, hF, hF0, h1⟩ := ih ha fun γ' hγ' h' => h γ' hγ' (h'.mul_left γ)
    obtain ⟨n', F', hF', hF'0, h2⟩ := h γ hγ (dvd_mul_right γ a)
    refine ⟨n' + n, F' * F, mul_mem_pol hF' hF, mul_ne_zero hF'0 hF0, ?_⟩
    rw [map_mul]
    exact mul_dvd_mul h2 h1

/-- **Descent of the binary factor.** Either the binary form of the long row is the restriction of a
form over the ground field, or the fixed space has no long pieces along one of the coordinate
planes through the line. -/
theorem LongRow.descent [CharZero K] (hL : LongRow Φ e i q b r R) :
    (∃ P ∈ Pol (Fin 4) K (i + 1 - q), P ≠ 0 ∧
      ∀ y ∈ Pol (Fin 2) (Fr K) (q - 1), y * lineMap K P ∈ lineForms (gen Φ) i) ∨
    ∃ ν : Fin 4, (ν = 2 ∨ ν = 3) ∧ ∀ u, R.sum ≤ u + 1 → u + 1 ≤ i →
      ∀ f ∈ sol (fixedSpace Φ i) (X ν) (i - 1) u, f ∈ Ideal.span {(X ν : Sf K)} := by
  refine or_iff_not_imp_right.2 fun hν => ?_
  push Not at hν
  obtain ⟨g, hg, hg0, hgU, hgc⟩ := hL.exists_spine
  have hd := hL.le_degree
  have hb := hL.two_mul_lt
  have hR := hL.sum_add_le
  have hgcolon : g ∈ colon (lineForms (gen Φ) i) i (q - 1) := by
    refine ⟨?_, hgU⟩
    rwa [show i - (q - 1) = i + 1 - q by omega]
  obtain ⟨n, F, hF, hF0, hgF⟩ := exists_form_of_factors g hg0 fun γ hγ hγg => by
    obtain ⟨a, ha⟩ := hγg
    obtain ⟨m, -, hγm, -⟩ := homogeneous_of_mul (ha ▸ hg) (ha ▸ hg0)
    refine exists_form_of_stationary hγm hγ (fun j l h => ?_) fun ν h => ?_
    · exact factor_stable (N := fun f => lineRestr K (move j l (incl 0 1 f))) (inner_mul j l) hγ hg0
        ⟨a, ha⟩ (hgc _ (by omega) (by omega) _ (colon_inner h hgcolon))
    · obtain ⟨u, hu, hui, f, hf, hf'⟩ := hν ν h
      refine ⟨i - 1 - u, sol (fixedSpace Φ i) (X ν) (i - 1) u, sol_le _ _ _ _, ?_, ?_, f, hf, hf'⟩
      · intro j l hj f hf
        refine ⟨move_preserves j l _ f hf.1, ?_⟩
        have h1 : move j l (X ν ^ u * f) ∈ fixedSpace Φ i := move_mem_span_phi j l hf.2
        have h2 : move j l (X ν : Sf K) = 0 := by rw [move_X, ite_eq_right (Ne.symm hj)]
        rwa [Derivation.leibniz, Derivation.leibniz_pow, h2, smul_zero, smul_zero, smul_zero,
          add_zero, smul_eq_mul] at h1
      · exact fun f hf => (Dvd.intro a ha.symm).trans (hgc _ hu hui _ (fixed_sol_colon h hui hf))
  obtain ⟨P, hP, hPF, c, hc, hgP⟩ := exists_factor hF hF0 hg hgF
  refine ⟨P, hP, ?_, fun y hy => ?_⟩
  · rintro rfl
    exact hF0 (zero_dvd_iff.1 hPF)
  · have h1 := smul_mem _ c⁻¹ (hgU y hy)
    rwa [hgP, mul_smul_comm, smul_smul, inv_mul_cancel₀ hc, one_smul] at h1

/-- The fixed space is small if it has no long pieces along a coordinate plane. -/
theorem LongRow.finrank_fixedSpace_le [CharZero K] (hL : LongRow Φ e i q b r R) {ν : Fin 4}
    (hν : ν = 2 ∨ ν = 3) (h : ∀ u, R.sum ≤ u + 1 → u + 1 ≤ i →
      ∀ f ∈ sol (fixedSpace Φ i) (X ν) (i - 1) u, f ∈ Ideal.span {(X ν : Sf K)}) :
    finrank (Fr K) (fixedSpace Φ i) ≤
      ∑ l ∈ Finset.range (R.sum - 1), (tri (q - (l + 1)) + (R.map fun x => tri (x - (l + 1))).sum) := by
  have : CharZero (Fr K) := charZero_of_injective_algebraMap (algebraMap K (Fr K)).injective
  have hd := hL.le_degree
  have hR := hL.sum_add_le
  obtain ⟨μ, hμν, hμ, hline⟩ : ∃ μ : Fin 4, μ ≠ ν ∧ (μ = 2 ∨ μ = 3) ∧
      Ideal.span {(X ν : Sf K)} ⊔ Ideal.span {X μ} = lineIdeal K := by
    rcases hν with rfl | rfl
    · exact ⟨3, by decide, Or.inr rfl, sup_comm _ _⟩
    · exact ⟨2, by decide, Or.inl rfl, rfl⟩
  set V := fixedSpace Φ i with hV
  have hVle : V ≤ Pol (Fin 4) (Fr K) (i - 1) := fixedSpace_le
  have hVfin : FiniteDimensional (Fr K) V := finite_of_le_pol hVle
  have h0 : sol V (X ν) (i - 1) 0 = V := by
    ext f
    rw [mem_sol, pow_zero, one_mul, Nat.sub_zero]
    exact ⟨fun h => h.2, fun h => ⟨hVle h, h⟩⟩
  have h1 := finrank_sol_le (b := (⊥ : Ideal (Sf K))) (bot_isHomogeneous (F := Fr K))
    (isHomogeneous_X (Fr K) ν) (V := V) (n := i - 1)
    (by rintro f ⟨-, hf⟩; rw [(Submodule.mem_bot _).1 hf]; exact zero_mem _) (Nat.zero_le _)
  have h2 : finrank (Fr K) (V.map (quo (⊥ : Ideal (Sf K)))) = finrank (Fr K) V := by
    have := finrank_quo_of_ker (f := LinearMap.id) (J := (⊥ : Ideal (Sf K)))
      (fun x => (Submodule.mem_bot _).symm) V
    rwa [Submodule.map_id] at this
  rw [h0, h2, bot_sup_eq] at h1
  refine h1.trans ?_
  -- pieces of large index vanish
  have h3 : ∀ u ∈ Finset.Ico 0 (i - 1 + 1), u ∉ Finset.range (R.sum - 1) →
      finrank (Fr K) ((sol V (X ν) (i - 1) u).map (quo (Ideal.span {(X ν : Sf K)}))) = 0 := by
    intro u hu hu'
    have hu1 := Finset.mem_Ico.1 hu
    rw [Finset.mem_range] at hu'
    have h4 : (sol V (X ν) (i - 1) u).map (quo (Ideal.span {(X ν : Sf K)})) = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨f, hf, rfl⟩
      exact Ideal.Quotient.eq_zero_iff_mem.2 (h u (by omega) (by omega) f hf)
    rw [h4, finrank_bot]
  rw [← Finset.sum_subset (s₁ := Finset.range (R.sum - 1)) (fun u hu => Finset.mem_Ico.2
    ⟨Nat.zero_le _, by have := Finset.mem_range.1 hu; omega⟩) h3]
  refine Finset.sum_le_sum fun u hu => ?_
  have hu1 := Finset.mem_range.1 hu
  -- cut the pieces by the second plane
  set S := sol V (X ν) (i - 1) u with hS
  set S' := S ⊔ part (Ideal.span {(X ν : Sf K)}) (i - 1 - u) with hS'
  have hSle : S ≤ Pol (Fin 4) (Fr K) (i - 1 - u) := sol_le _ _ _ _
  have hS'le : S' ≤ Pol (Fin 4) (Fr K) (i - 1 - u) := sup_le hSle inf_le_left
  have hSmove : ∀ l, ∀ f ∈ S', move μ l f ∈ S' := by
    intro l f hf
    have h2 : move μ l (X ν : Sf K) = 0 := by rw [move_X, ite_eq_right (Ne.symm hμν)]
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hf
    rw [map_add]
    refine add_mem (mem_sup_left ⟨move_preserves μ l _ a ha.1, ?_⟩)
      (mem_sup_right (move_mem_part (move_mem_span h2) b hb))
    have h3 : move μ l (X ν ^ u * a) ∈ V := move_mem_span_phi μ l ha.2
    rwa [Derivation.leibniz, Derivation.leibniz_pow, h2, smul_zero, smul_zero, smul_zero,
      add_zero, smul_eq_mul] at h3
  have hS'fin : FiniteDimensional (Fr K) S' := finite_of_le_pol hS'le
  have h4 := finrank_sol_le (span_isHomogeneous (isHomogeneous_X (Fr K) ν))
    (isHomogeneous_X (Fr K) μ) (V := S') (n := i - 1 - u) le_sup_right (Nat.zero_le _)
  have h5 : sol S' (X μ) (i - 1 - u) 0 = S' := by
    ext f
    rw [mem_sol, pow_zero, one_mul, Nat.sub_zero]
    exact ⟨fun h => h.2, fun h => ⟨hS'le h, h⟩⟩
  rw [h5, hline] at h4
  have h6 : finrank (Fr K) (S.map (quo (Ideal.span {(X ν : Sf K)}))) ≤
      finrank (Fr K) (S'.map (quo (Ideal.span {(X ν : Sf K)}))) :=
    finrank_mono (Submodule.map_mono le_sup_left)
  refine (h6.trans h4).trans ?_
  have hX3 : (X 3 : Sf K) ∈ lineIdeal K := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  have hX2 : (X 2 : Sf K) ∈ lineIdeal K := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hXν : Ideal.span {(X ν : Sf K)} ≤ lineIdeal K := by rw [← hline]; exact le_sup_left
  have h7 : ∀ v ∈ Finset.Ico 0 (i - 1 - u + 1),
      finrank (Fr K) ((sol S' (X μ) (i - 1 - u) v).map (quo (lineIdeal K))) ≤
        colonDim (lineForms (gen Φ) i) i (u + 1 + v) := by
    intro v hv
    have hv1 := Finset.mem_Ico.1 hv
    have : FiniteDimensional (Fr K) (sol S' (X μ) (i - 1 - u) v) :=
      finite_of_le_pol (sol_le _ _ _ _)
    rw [finrank_quo_of_ker (f := (lineRestr K).toLinearMap) fun _ => lineRestr_eq_zero, colonDim,
      ite_eq_left (by omega)]
    have := finite_colon (lineForms (gen Φ) i) i (u + 1 + v)
    refine finrank_mono ?_
    rintro _ ⟨f, hf, rfl⟩
    change lineRestr K f ∈ _
    have h8 := sol_le_colon (isHomogeneous_X (Fr K) μ) (K := lineIdeal K)
      (by rcases hμ with rfl | rfl <;> assumption) (fun j => Or.inr ⟨move μ j, move_preserves μ j,
        by rw [move_X, ite_eq_left rfl], hSmove j⟩) (show v ≤ i - 1 - u by omega) hf
    refine ⟨?_, ?_⟩
    · have := restr_mem (α := 0) (β := 1) hf.1
      rwa [show i - 1 - u - v = i - (u + 1 + v) by omega] at this
    · have h9 : Pol (Fin 2) (Fr K) (u + 1 + v) ≤
          (lineForms (gen Φ) i).comap (LinearMap.mulRight (Fr K) (lineRestr K f)) := by
        rw [← pol_mul_pol, Submodule.mul_le]
        intro y hy z hz
        obtain ⟨s, hs, k, hk, hsk⟩ := Submodule.mem_sup.1 (h8.2 _ (incl_mem (α := 0) (β := 1) hz))
        obtain ⟨s', hs', k', hk', rfl⟩ := Submodule.mem_sup.1 hs
        change y * z * lineRestr K f ∈ lineForms (gen Φ) i
        have h10 : y * z * lineRestr K f = y * lineRestr K s' := by
          have h7 : lineRestr K (incl 0 1 z * f) = lineRestr K s' := by
            rw [← hsk, map_add, map_add, lineRestr_eq_zero.2 hk, lineRestr_eq_zero.2 (hXν hk'.2),
              add_zero, add_zero]
          rw [← h7, map_mul, restr_incl (by decide), mul_assoc]
        rw [h10]
        exact (fixed_sol_colon hν (by omega) hs').2 y hy
      exact fun y hy => h9 hy
  refine (Finset.sum_le_sum h7).trans ?_
  simp only [hL.profile, Finset.sum_add_distrib]
  rw [finset_sum_multiset_sum]
  simp only [Nat.sub_add_eq _ (u + 1)]
  refine add_le_add ?_ (multiset_sum_mono R fun x _ => ?_)
  · have := sum_Ico_sub_le (q - (u + 1)) 0 (i - 1 - u + 1)
    rwa [Nat.sub_zero] at this
  · have := sum_Ico_sub_le (x - (u + 1)) 0 (i - 1 - u + 1)
    rwa [Nat.sub_zero] at this

end Spine

end GorensteinFourSI
