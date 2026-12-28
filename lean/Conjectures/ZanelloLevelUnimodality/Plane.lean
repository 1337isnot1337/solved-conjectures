import Conjectures.ZanelloLevelInterval.Points
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Lines and points of the plane

Linear forms in three variables, the point where two lines meet, and the functionals that are killed
by a linear form. For a space `M` of functionals of degree `l` the number `beta M v` is the
dimension of the members killed by the linear form with coefficients `v`. If `M` is the space of all
functionals on `A_l`, this is the dimension of `(A / L A)_l`.
-/

namespace ZanelloLevelUnimodality

open MvPolynomial Module ZanelloLevelInterval

variable {K : Type*} [Field K]

/-- The number of monomials of degree `n` in three variables. -/
def P (n : ℕ) : ℕ := (n + 2).choose 2

theorem two_mul_P (n : ℕ) : 2 * P n = (n + 1) * (n + 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : P (n + 1) = (n + 2) + P n := by
      rw [P, P, Nat.choose_succ_succ' (n + 2) 1, Nat.choose_one_right]
    rw [this, mul_add, ih]
    ring

theorem P_succ (n : ℕ) : P (n + 1) = P n + (n + 2) := by
  have := two_mul_P n
  have := two_mul_P (n + 1)
  nlinarith

theorem finrank_pol_three (n : ℕ) : finrank K (Pol (Fin 3) K n) = P n := by
  rw [finrank_pol, Fintype.card_fin, Nat.multichoose_eq, P, show 3 + n - 1 = n + 2 by omega,
    ← Nat.choose_symm_add]

/-- Rank and nullity on a subspace. -/
theorem rank_nullity {V V' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
    (f : V →ₗ[K] V') (U : Submodule K V) [FiniteDimensional K U] :
    finrank K (U.map f) + finrank K ↥(U ⊓ LinearMap.ker f) = finrank K U := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict U)
  have h2 : (LinearMap.ker (f.domRestrict U)).map U.subtype = U ⊓ LinearMap.ker f := by
    ext x
    simp [and_comm]
  rw [LinearMap.range_domRestrict] at h
  rw [← h2, Submodule.finrank_map_subtype_eq]
  exact h

theorem pol_add {σ : Type*} (a b : ℕ) : Pol σ K (a + b) = Pol σ K a * Pol σ K b := by
  have h : ∀ n, Pol σ K 1 ^ n = Pol σ K n := fun n =>
    homogeneousSubmodule_one_pow (σ := σ) (R := K) n
  rw [← h (a + b), ← h a, ← h b, pow_add]

/-- Contractions of contractions. -/
theorem der_der {σ : Type*} (a b : ℕ) (W : Submodule K (Fun σ K)) :
    Der a (Der b W) = Der (a + b) W := by
  apply le_antisymm
  · refine der_le.2 fun g hg => ?_
    have h : Der b W ≤ (Der (a + b) W).comap (con g) := der_le.2 fun g' hg' F hF => by
      rw [Submodule.mem_comap, ← con_mul]
      exact con_mem_der (IsHomogeneous.mul hg hg') hF
    exact fun F hF => h hF
  · refine der_le.2 fun g hg F hF => ?_
    rw [pol_add] at hg
    induction hg using Submodule.mul_induction_on' with
    | mem_mul_mem g hg g' hg' =>
      rw [con_mul]
      exact con_mem_der hg (con_mem_der hg' hF)
    | add g _ g' _ h1 h2 =>
      rw [map_add, LinearMap.add_apply]
      exact add_mem h1 h2

/-! ### Conditions that hold for general coefficients -/

/-- The property holds outside the zero set of some nonzero polynomial. -/
def Gen (Q : (Fin 3 → K) → Prop) : Prop :=
  ∃ f : MvPolynomial (Fin 3) K, f ≠ 0 ∧ ∀ v, eval v f ≠ 0 → Q v

theorem Gen.and {Q Q' : (Fin 3 → K) → Prop} (h : Gen Q) (h' : Gen Q') :
    Gen fun v => Q v ∧ Q' v := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨f', hf', h'⟩ := h'
  refine ⟨f * f', mul_ne_zero hf hf', fun v hv => ?_⟩
  rw [map_mul] at hv
  exact ⟨h v (left_ne_zero_of_mul hv), h' v (right_ne_zero_of_mul hv)⟩

theorem Gen.mono {Q Q' : (Fin 3 → K) → Prop} (h : Gen Q) (h' : ∀ v, Q v → Q' v) : Gen Q' := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨f, hf, fun v hv => h' v (h v hv)⟩

theorem Gen.of_forall {Q : (Fin 3 → K) → Prop} (h : ∀ v, Q v) : Gen Q :=
  ⟨1, one_ne_zero, fun v _ => h v⟩

theorem gen_ne_zero : Gen fun v : Fin 3 → K => v ≠ 0 := by
  refine ⟨X 0, X_ne_zero 0, fun v hv h => hv ?_⟩
  rw [h]
  simp

theorem Gen.forall_mem {ι : Type*} (s : Finset ι) {Q : ι → (Fin 3 → K) → Prop}
    (h : ∀ i ∈ s, Gen (Q i)) : Gen fun v => ∀ i ∈ s, Q i v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Gen.of_forall fun v i hi => absurd hi (Finset.notMem_empty i)
  | insert a s _ ih =>
    refine ((h a (Finset.mem_insert_self a s)).and
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).mono fun v hv i hi => ?_
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hv.1
    · exact hv.2 i hi

theorem exists_eval_ne_zero [Infinite K] {σ : Type*} {f : MvPolynomial σ K} (hf : f ≠ 0) :
    ∃ v, eval v f ≠ 0 := by
  by_contra! h
  exact hf (MvPolynomial.funext fun v => by rw [h v, map_zero])

theorem Gen.exists [Infinite K] {Q : (Fin 3 → K) → Prop} (h : Gen Q) : ∃ v, Q v := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨v, hv⟩ := exists_eval_ne_zero hf
  exact ⟨v, h v hv⟩

/-! ### Linear forms and points -/

/-- The linear form with given coefficients. -/
noncomputable def lin (v : Fin 3 → K) : MvPolynomial (Fin 3) K :=
  C (v 0) * X 0 + C (v 1) * X 1 + C (v 2) * X 2

theorem lin_mem (v : Fin 3 → K) : lin v ∈ Pol (Fin 3) K 1 :=
  add_mem (add_mem (isHomogeneous_C_mul_X _ _) (isHomogeneous_C_mul_X _ _))
    (isHomogeneous_C_mul_X _ _)

theorem eval_lin (u v : Fin 3 → K) : eval u (lin v) = v 0 * u 0 + v 1 * u 1 + v 2 * u 2 := by
  simp [lin]

theorem lin_ne_zero {v : Fin 3 → K} (hv : v ≠ 0) : lin v ≠ 0 := by
  intro h
  refine hv (funext fun i => ?_)
  have h1 := eval_lin (Pi.single i 1) v
  rw [h, map_zero] at h1
  rw [Pi.zero_apply, h1]
  fin_cases i <;> simp

/-- The point where two lines meet. -/
def cr (v w : Fin 3 → K) : Fin 3 → K :=
  ![v 1 * w 2 - v 2 * w 1, v 2 * w 0 - v 0 * w 2, v 0 * w 1 - v 1 * w 0]

theorem eval_cr_left (v w : Fin 3 → K) : eval (cr v w) (lin v) = 0 := by
  rw [eval_lin]
  simp only [cr, Matrix.cons_val]
  ring

/-- Every relation between two variables at the point of intersection is a combination of the two
linear forms. -/
theorem cr_rel (v w : Fin 3 → K) (i j : Fin 3) : ∃ a b : K,
    C (cr v w i) * X j - C (cr v w j) * X i = C a * lin v + C b * lin w := by
  fin_cases i <;> fin_cases j
  · exact ⟨0, 0, by simp⟩
  · exact ⟨w 2, -v 2, by simp [cr, lin]; ring⟩
  · exact ⟨-w 1, v 1, by simp [cr, lin]; ring⟩
  · exact ⟨-w 2, v 2, by simp [cr, lin]; ring⟩
  · exact ⟨0, 0, by simp⟩
  · exact ⟨w 0, -v 0, by simp [cr, lin]; ring⟩
  · exact ⟨w 1, -v 1, by simp [cr, lin]; ring⟩
  · exact ⟨-w 0, v 0, by simp [cr, lin]; ring⟩
  · exact ⟨0, 0, by simp⟩

theorem con_C_mul (a : K) (g : MvPolynomial (Fin 3) K) (F : Fun (Fin 3) K) :
    con (C a * g) F = a • con g F := by
  rw [← smul_eq_C_mul, map_smul, LinearMap.smul_apply]

/-- A functional of degree zero is a multiple of the evaluation. -/
theorem form_zero {σ : Type*} (u : σ → K) {F : Fun σ K} (hF : F ∈ Form σ K 0) :
    F = F 1 • pt 0 u := by
  rw [← sub_eq_zero]
  refine form_ext (sub_mem hF (Submodule.smul_mem _ _ (pt_mem 0 u))) fun d hd => ?_
  have h0 : d = 0 := (Finsupp.degree_eq_zero_iff d).1 hd
  subst h0
  rw [show (monomial 0 (1 : K) : MvPolynomial σ K) = 1 from rfl, LinearMap.sub_apply,
    LinearMap.smul_apply, pt_apply u (isHomogeneous_one σ K), (eval u).map_one, smul_eq_mul,
    mul_one, sub_self]

/-- A functional on which the variables act as the coordinates of a point is a multiple of the
evaluation at this point. -/
theorem eq_smul_pt {σ : Type*} {u : σ → K} (hu : u ≠ 0) (n : ℕ) {F : Fun σ K}
    (hF : F ∈ Form σ K n) (h : ∀ i j, u i • con (X j) F = u j • con (X i) F) :
    ∃ c : K, F = c • pt n u := by
  induction n generalizing F with
  | zero => exact ⟨_, form_zero u hF⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hu
    have hG : con (X k) F ∈ Form σ K n := con_mem hF (isHomogeneous_X K k) (by omega)
    obtain ⟨c, hc⟩ := ih hG fun i j => by
      rw [con_comm, con_comm (X i), ← map_smul, h, map_smul]
    refine ⟨(u k)⁻¹ * c, ?_⟩
    rw [← sub_eq_zero]
    have hm : F - ((u k)⁻¹ * c) • pt (n + 1) u ∈ Form σ K (n + 1) :=
      sub_mem hF (Submodule.smul_mem _ _ (pt_mem _ u))
    refine form_eq_zero hm fun g hg => apply_eq_zero_of_con_X (fun i => ?_) (Nat.succ_ne_zero n) hg
    have h1 := h k i
    have h2 : con (X i) (pt (n + 1) u) = u i • pt n u := by
      rw [add_comm n 1, con_pt u (isHomogeneous_X K i), eval_X]
    rw [map_sub, map_smul, h2, ← inv_smul_smul₀ hk (con (X i) F), h1, hc, smul_smul, smul_smul,
      smul_smul, ← sub_smul, show (u k)⁻¹ * u i * c - (u k)⁻¹ * c * u i = 0 by ring, zero_smul]

/-- A functional killed by two linear forms is a multiple of the evaluation at the intersection. -/
theorem eq_smul_pt_cr {v w : Fin 3 → K} (h : cr v w ≠ 0) {n : ℕ} {F : Fun (Fin 3) K}
    (hF : F ∈ Form (Fin 3) K n) (hv : con (lin v) F = 0) (hw : con (lin w) F = 0) :
    ∃ c : K, F = c • pt n (cr v w) := by
  refine eq_smul_pt h n hF fun i j => ?_
  obtain ⟨a, b, hab⟩ := cr_rel v w i j
  have h1 := congrArg (fun g => con g F) hab
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, con_C_mul, hv, hw,
    smul_zero, add_zero] at h1
  exact sub_eq_zero.1 h1

/-- The linear form vanishes at the point, so it kills the evaluation. -/
theorem con_lin_pt (v w : Fin 3 → K) (n : ℕ) : con (lin v) (pt n (cr v w)) = 0 := by
  rcases n with _ | n
  · exact con_eq_zero_of_lt (pt_mem 0 _) zero_lt_one (lin_mem v)
  · rw [add_comm n 1, con_pt _ (lin_mem v), eval_cr_left, zero_smul]

/-! ### Functionals killed by a linear form -/

/-- The dimension of the space of members of `M` that are killed by the linear form. -/
noncomputable def beta (M : Submodule K (Fun (Fin 3) K)) (v : Fin 3 → K) : ℕ :=
  finrank K ↥(M ⊓ LinearMap.ker (con (lin v)))

theorem rank_add_beta {n : ℕ} {M : Submodule K (Fun (Fin 3) K)} (hM : M ≤ Form (Fin 3) K n)
    (v : Fin 3 → K) : finrank K (M.map (con (lin v))) + beta M v = finrank K M := by
  have := finite_of_le_form hM
  exact rank_nullity _ _

theorem beta_mono {n : ℕ} {M M' : Submodule K (Fun (Fin 3) K)} (hM : M ≤ M')
    (hM' : M' ≤ Form (Fin 3) K n) (v : Fin 3 → K) : beta M v ≤ beta M' v := by
  have := finite_of_le_form (inf_le_left.trans hM' : M' ⊓ LinearMap.ker (con (lin v)) ≤ _)
  exact Submodule.finrank_mono (inf_le_inf_right _ hM)

/-- Forms separate polynomials. -/
theorem perp_form {σ : Type*} (j : ℕ) : perp j (Form σ K j) = ⊥ := by
  classical
  rw [Submodule.eq_bot_iff]
  rintro g ⟨hg, hg'⟩
  ext d
  change g.coeff d = 0
  by_contra hd
  have hdj : d.degree = j := by
    by_contra h
    exact hd (IsHomogeneous.coeff_eq_zero hg h)
  refine hd ((Submodule.mem_dualCoannihilator _).1 hg' (lcoeff K d) ?_)
  refine monomial_apply_form fun d' hd' => ?_
  rw [lcoeff_apply, coeff_monomial, ite_eq_right]
  rintro rfl
  exact hd' hdj

theorem finrank_form (n : ℕ) : finrank K (Form (Fin 3) K n) = P n := by
  have h := finrank_add_perp (le_refl (Form (Fin 3) K n))
  rwa [perp_form, finrank_bot, add_zero, finrank_pol_three] at h

/-- A proper space of forms has a nonzero polynomial at which it vanishes. -/
theorem exists_perp {σ : Type*} [Finite σ] {n : ℕ} {M : Submodule K (Fun σ K)}
    (hM : M ≤ Form σ K n) (h : M ≠ Form σ K n) : ∃ q ∈ perp n M, q ≠ 0 := by
  refine (Submodule.ne_bot_iff _).1 fun h0 => h ?_
  have h1 := finrank_add_perp hM
  have h2 := finrank_add_perp (le_refl (Form σ K n))
  rw [h0, finrank_bot] at h1
  rw [perp_form, finrank_bot] at h2
  exact Submodule.eq_of_le_of_finrank_eq hM (by omega)

/-- At most `n + 1` independent forms of degree `n` are killed by a nonzero linear form. -/
theorem beta_form_le {v : Fin 3 → K} (hv : v ≠ 0) (n : ℕ) : beta (Form (Fin 3) K n) v ≤ n + 1 := by
  rcases n with _ | n
  · refine (Submodule.finrank_mono inf_le_left).trans ?_
    rw [finrank_form]
    rfl
  · have h1 := rank_add_beta (le_refl (Form (Fin 3) K (n + 1))) v
    have hle : (Form (Fin 3) K (n + 1)).map (con (lin v)) ≤ Form (Fin 3) K n := by
      rw [Submodule.map_le_iff_le_comap]
      exact fun F hF => con_mem hF (lin_mem v) (by omega)
    have h2 : (Form (Fin 3) K (n + 1)).map (con (lin v)) = Form (Fin 3) K n := by
      by_contra h
      obtain ⟨q, ⟨hq, hq'⟩, hq0⟩ := exists_perp hle h
      have h3 : lin v * q ∈ perp (n + 1) (Form (Fin 3) K (n + 1)) := by
        refine ⟨by rw [add_comm]; exact IsHomogeneous.mul (lin_mem v) hq,
          (Submodule.mem_dualCoannihilator _).2 fun F hF => ?_⟩
        exact (Submodule.mem_dualCoannihilator _).1 hq' _ (Submodule.mem_map_of_mem hF)
      rw [perp_form, Submodule.mem_bot] at h3
      exact mul_ne_zero (lin_ne_zero hv) hq0 h3
    rw [h2, finrank_form, finrank_form, P_succ] at h1
    omega

/-- Two directions that give independent points on a line. -/
theorem exists_directions {v : Fin 3 → K} (hv : v ≠ 0) :
    ∃ p q : Fin 3 → K, eval (cr v q) (lin p) ≠ 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hv
  rw [Pi.zero_apply] at hk
  fin_cases k
  · exact ⟨![0, 1, 0], ![0, 0, 1], by simpa [eval_lin, cr] using hk⟩
  · exact ⟨![1, 0, 0], ![0, 0, 1], by simpa [eval_lin, cr] using hk⟩
  · exact ⟨![1, 0, 0], ![0, 1, 0], by simpa [eval_lin, cr] using hk⟩

theorem eval_pencil (v p q : Fin 3 → K) (t t' : K) :
    eval (cr v (p + t • q)) (lin (p + t' • q)) = (t - t') * eval (cr v q) (lin p) := by
  simp only [eval_lin, cr, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- If a space contains the evaluations at all points of a line, it has at least `l + 1` independent
members killed by the equation of the line. -/
theorem le_beta_of_points [Infinite K] {l : ℕ} {M : Submodule K (Fun (Fin 3) K)}
    (hM : M ≤ Form (Fin 3) K l) {v : Fin 3 → K} (hv : v ≠ 0)
    (h : ∀ w, cr v w ≠ 0 → pt l (cr v w) ∈ M) : l + 1 ≤ beta M v := by
  classical
  obtain ⟨p, q, hpq⟩ := exists_directions hv
  let t : ℕ ↪ K := Infinite.natEmbedding K
  let u : Fin (l + 1) → Fin 3 → K := fun i => cr v (p + t i • q)
  have hu : ∀ i, u i ≠ 0 := fun i h0 => by
    have h1 := eval_pencil v p q (t i) (t i - 1)
    change eval (u i) _ = _ at h1
    rw [h0, sub_sub_cancel, one_mul, eval_lin] at h1
    exact hpq (by rw [← h1]; simp)
  have hmem : ∀ i, pt l (u i) ∈ M ⊓ LinearMap.ker (con (lin v)) := fun i =>
    ⟨h _ (hu i), con_lin_pt v _ l⟩
  have hli : LinearIndependent K fun i => pt l (u i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    let g := ∏ j ∈ Finset.univ.erase k, lin (p + t j • q)
    have hg : g ∈ Pol (Fin 3) K l := by
      have := IsHomogeneous.prod (Finset.univ.erase k) (fun j => lin (p + t j • q)) (fun _ => 1)
        fun j _ => lin_mem _
      simpa using this
    have hval : ∀ i, eval (u i) g =
        ∏ j ∈ Finset.univ.erase k, (t i - t j) * eval (cr v q) (lin p) := fun i => by
      rw [map_prod]
      exact Finset.prod_congr rfl fun j _ => eval_pencil v p q _ _
    have h1 := LinearMap.congr_fun hc g
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, pt_apply _ hg, smul_eq_mul,
      LinearMap.zero_apply] at h1
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)] at h1
    · refine (mul_eq_zero.1 h1).resolve_right ?_
      rw [hval]
      refine Finset.prod_ne_zero_iff.2 fun j hj => mul_ne_zero (sub_ne_zero.2 fun h => ?_) hpq
      exact Finset.ne_of_mem_erase hj (Fin.ext (t.injective h)).symm
    · intro i _ hi
      rw [hval, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩), mul_zero]
      rw [sub_self, zero_mul]
  have hfin := finite_of_le_form (inf_le_left.trans hM : M ⊓ LinearMap.ker (con (lin v)) ≤ _)
  have h2 : LinearIndependent K fun i =>
      (⟨_, hmem i⟩ : ↥(M ⊓ LinearMap.ker (con (lin v)))) :=
    LinearIndependent.of_comp (Submodule.subtype _) hli
  have h3 := h2.fintype_card_le_finrank
  rwa [Fintype.card_fin] at h3

/-- Growth in two variables: the dimensions do not increase after the first degree in which some
functional on the line is missing. -/
theorem beta_succ_le [Infinite K] {l : ℕ} {M M' : Submodule K (Fun (Fin 3) K)}
    (hM : M ≤ Form (Fin 3) K l) (hM' : M' ≤ Form (Fin 3) K (l + 1))
    (hder : ∀ g ∈ Pol (Fin 3) K 1, ∀ F ∈ M', con g F ∈ M) {v : Fin 3 → K} (hv : v ≠ 0) :
    beta M' v ≤ beta M v ∨ l + 1 ≤ beta M v := by
  by_cases h : ∃ w, ∀ F ∈ M', con (lin v) F = 0 → con (lin w) F = 0 → F = 0
  · left
    obtain ⟨w, hw⟩ := h
    have h1 : FiniteDimensional K ↥(M ⊓ LinearMap.ker (con (lin v))) :=
      finite_of_le_form (inf_le_left.trans hM)
    refine LinearMap.finrank_le_finrank_of_injective
      (f := (con (lin w)).restrict (p := M' ⊓ LinearMap.ker (con (lin v))) fun F hF => ?_) ?_
    · refine ⟨hder _ (lin_mem w) F hF.1, ?_⟩
      change con (lin v) (con (lin w) F) = 0
      rw [con_comm, LinearMap.mem_ker.1 hF.2, map_zero]
    · rw [injective_iff_map_eq_zero]
      exact fun F hF => Subtype.ext (hw F F.2.1 F.2.2 (congrArg Subtype.val hF))
  · right
    push Not at h
    refine le_beta_of_points hM hv fun w hw => ?_
    obtain ⟨F, hF, h1, h2, h3⟩ := h w
    obtain ⟨c, rfl⟩ := eq_smul_pt_cr hw (hM' hF) h1 h2
    have hc : c ≠ 0 := left_ne_zero_of_smul h3
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hw
    have h4 := hder _ (isHomogeneous_X K k) _ ((Submodule.smul_mem_iff _ hc).1 hF)
    rw [add_comm l 1, con_pt _ (isHomogeneous_X K k), eval_X] at h4
    exact (Submodule.smul_mem_iff _ hk).1 h4

/-- A nonzero polynomial does not vanish at the intersection of general lines. -/
theorem gen_cr [Infinite K] {q : MvPolynomial (Fin 3) K} (hq : q ≠ 0) :
    Gen fun v => Gen fun w => eval (cr v w) q ≠ 0 := by
  obtain ⟨u, hu⟩ := exists_eval_ne_zero (mul_ne_zero hq (X_ne_zero (R := K) (2 : Fin 3)))
  rw [map_mul, eval_X] at hu
  have hu2 := right_ne_zero_of_mul hu
  let w₀ : Fin 3 → K := ![0, 1, -(u 1 / u 2)]
  let v₀ : Fin 3 → K := ![u 2, 0, -u 0]
  have h0 : cr v₀ w₀ = u := by
    funext i
    fin_cases i <;> simp [cr, v₀, w₀]
    field_simp
  let f : MvPolynomial (Fin 3) K := aeval ![X 1 * C (w₀ 2) - X 2 * C (w₀ 1),
    X 2 * C (w₀ 0) - X 0 * C (w₀ 2), X 0 * C (w₀ 1) - X 1 * C (w₀ 0)] q
  have hf : ∀ v, eval v f = eval (cr v w₀) q := fun v => by
    change eval v (aeval _ q) = _
    rw [← aeval_eq_eval, ← AlgHom.comp_apply, comp_aeval, ← aeval_eq_eval]
    congr 2
    funext i
    fin_cases i <;> simp [cr]
  refine ⟨f, fun h => left_ne_zero_of_mul hu ?_, fun v hv => ?_⟩
  · rw [← h0, ← hf, h, map_zero]
  · rw [hf] at hv
    refine ⟨aeval ![C (v 1) * X 2 - C (v 2) * X 1, C (v 2) * X 0 - C (v 0) * X 2,
      C (v 0) * X 1 - C (v 1) * X 0] q, fun h => hv ?_, fun w hw => ?_⟩
    · have := congrArg (aeval (R := K) w₀) h
      rw [← AlgHom.comp_apply, comp_aeval, map_zero, aeval_eq_eval] at this
      rw [← this]
      congr 2
      funext i
      fin_cases i <;> simp [cr]
    · rw [← aeval_eq_eval, ← AlgHom.comp_apply, comp_aeval, aeval_eq_eval] at hw
      convert hw using 3
      funext i
      fin_cases i <;> simp [cr]

/-- If some form is missing, then some functional on a general line is missing. -/
theorem gen_beta_le [Infinite K] {l : ℕ} {M : Submodule K (Fun (Fin 3) K)}
    (hM : M ≤ Form (Fin 3) K l) (h : M ≠ Form (Fin 3) K l) : Gen fun v => beta M v ≤ l := by
  obtain ⟨q, hq, hq0⟩ := exists_perp hM h
  refine (gen_ne_zero.and (gen_cr hq0)).mono fun v ⟨hv, hw⟩ => ?_
  obtain ⟨w, hw⟩ := hw.exists
  by_contra hlt
  have hfin := finite_of_le_form (inf_le_left :
    Form (Fin 3) K l ⊓ LinearMap.ker (con (lin v)) ≤ _)
  have h1 := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right (LinearMap.ker (con (lin v))) hM)
    ((beta_form_le hv l).trans (not_le.1 hlt))
  have h2 : pt l (cr v w) ∈ M ⊓ LinearMap.ker (con (lin v)) := by
    rw [h1]
    exact ⟨pt_mem _ _, con_lin_pt v w l⟩
  refine hw ?_
  rw [← pt_apply _ hq.1]
  exact (Submodule.mem_dualCoannihilator _).1 hq.2 _ h2.1

end ZanelloLevelUnimodality
