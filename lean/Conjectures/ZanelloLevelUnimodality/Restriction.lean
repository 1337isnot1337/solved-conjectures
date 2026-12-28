import Conjectures.ZanelloLevelUnimodality.Plane

/-!
# The restriction lemma

If a space of forms of degree `n` in three variables contains at least `d` independent members that
are killed by a general linear form, then its dimension is at least `phi d n`. This is the special
case of Green's hyperplane restriction theorem stated as Lemma 3 (`le_finrank_of_general`, and
`codimension_le` in the wording for subspaces of `S_n`).
-/

namespace ZanelloLevelUnimodality

open MvPolynomial Module ZanelloLevelInterval

variable {K : Type*} [Field K]

theorem P_mono : StrictMono P := strictMono_nat_of_lt_succ fun n => by
  rw [P_succ]
  omega

/-- `phi d n = ∑_{v < d} (n + 1 - v)`. -/
def phi (d n : ℕ) : ℕ := ∑ v ∈ Finset.range d, (n + 1 - v)

theorem phi_succ_right {d n : ℕ} (h : d ≤ n + 1) : phi d (n + 1) = d + phi d n := by
  have : ∀ v ∈ Finset.range d, n + 1 + 1 - v = 1 + (n + 1 - v) := fun v hv => by
    have := Finset.mem_range.1 hv
    omega
  rw [phi, Finset.sum_congr rfl this, Finset.sum_add_distrib, phi]
  simp

theorem two_mul_phi {d n : ℕ} (h : d ≤ n + 2) : 2 * phi d n + d * d = d * (2 * n + 3) := by
  induction d with
  | zero => simp [phi]
  | succ d ih =>
    have h1 := ih (by omega)
    have h2 : phi (d + 1) n = phi d n + (n + 1 - d) := Finset.sum_range_succ _ _
    obtain ⟨k, hk⟩ : ∃ k, n + 1 = d + k := ⟨n + 1 - d, by omega⟩
    rw [h2, hk, Nat.add_sub_cancel_left]
    have h3 : 2 * n + 3 = 2 * d + 2 * k + 1 := by omega
    rw [h3] at h1 ⊢
    linarith

/-- Equation (1): `phi d n = P n - P (n - d)` for `d ≤ n`. -/
theorem phi_add_P {d n : ℕ} (h : d ≤ n) : phi d n + P (n - d) = P n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 := two_mul_phi (d := d) (n := d + k) (by omega)
  have h2 := two_mul_P (d + k)
  have h3 := two_mul_P k
  rw [Nat.add_sub_cancel_left]
  nlinarith

theorem phi_le_P {d n : ℕ} (h : d ≤ n + 1) : phi d n ≤ P n := by
  rcases Nat.lt_or_ge n d with h1 | h1
  · obtain rfl : d = n + 1 := by omega
    have h2 := two_mul_phi (d := n + 1) (n := n) (by omega)
    have h3 := two_mul_P n
    nlinarith
  · have := phi_add_P h1
    omega

/-- **Lemma 3** for spaces of functionals. -/
theorem le_finrank_of_general [Infinite K] (n : ℕ) : ∀ {N : Submodule K (Fun (Fin 3) K)},
    N ≤ Form (Fin 3) K n → ∀ {d : ℕ}, (Gen fun v => d ≤ beta N v) → phi d n ≤ finrank K N := by
  induction n with
  | zero =>
    intro N hN d hd
    by_cases h : N = Form (Fin 3) K 0
    · obtain ⟨v, h1, h2⟩ := (hd.and gen_ne_zero).exists
      subst h
      rw [finrank_form]
      exact phi_le_P (h1.trans (beta_form_le h2 0))
    · obtain ⟨v, h1, h2⟩ := (hd.and (gen_beta_le hN h)).exists
      obtain rfl : d = 0 := by omega
      exact Nat.zero_le _
  | succ n ih =>
    intro N hN d hd
    by_cases h : N = Form (Fin 3) K (n + 1)
    · obtain ⟨v, h1, h2⟩ := (hd.and gen_ne_zero).exists
      subst h
      rw [finrank_form]
      exact phi_le_P (h1.trans (beta_form_le h2 _))
    · obtain ⟨q, hq, hq0⟩ := exists_perp hN h
      obtain ⟨v, ⟨h1, h2⟩, h3⟩ := ((hd.and (gen_beta_le hN h)).and
        (gen_cr (mul_ne_zero hq0 (X_ne_zero (R := K) (2 : Fin 3))))).exists
      have hle : N.map (con (lin v)) ≤ Form (Fin 3) K n := by
        rw [Submodule.map_le_iff_le_comap]
        exact fun F hF => con_mem (hN hF) (lin_mem v) (by omega)
      have h4 : phi d n ≤ finrank K (N.map (con (lin v))) :=
        ih hle ((hd.and h3).mono fun w ⟨h5, h6⟩ => ?_)
      · have h5 := rank_add_beta hN v
        rw [phi_succ_right (h1.trans h2)]
        omega
      · refine h5.trans ?_
        rw [map_mul, eval_X] at h6
        have hcr : cr v w ≠ 0 := fun h0 => right_ne_zero_of_mul h6 (by rw [h0]; rfl)
        have hfin := finite_of_le_form (inf_le_left.trans hle :
          N.map (con (lin v)) ⊓ LinearMap.ker (con (lin w)) ≤ _)
        refine LinearMap.finrank_le_finrank_of_injective
          (f := (con (lin v)).restrict (p := N ⊓ LinearMap.ker (con (lin w)))
            (q := N.map (con (lin v)) ⊓ LinearMap.ker (con (lin w))) fun F hF => ?_) ?_
        · refine ⟨Submodule.mem_map_of_mem hF.1, ?_⟩
          change con (lin w) (con (lin v) F) = 0
          rw [con_comm, LinearMap.mem_ker.1 hF.2, map_zero]
        · rw [injective_iff_map_eq_zero]
          rintro ⟨F, hF⟩ h0
          obtain ⟨c, hc⟩ := eq_smul_pt_cr hcr (hN hF.1) (congrArg Subtype.val h0) hF.2
          have h7 := (Submodule.mem_dualCoannihilator _).1 hq.2 F hF.1
          rw [hc, LinearMap.smul_apply, pt_apply _ hq.1, smul_eq_mul] at h7
          have h8 := (mul_eq_zero.1 h7).resolve_right (left_ne_zero_of_mul h6)
          exact Subtype.ext (hc.trans (by rw [h8, zero_smul]; rfl))

/-! ### The wording for subspaces of `S_n` -/

/-- The functionals of degree `n` that vanish on a space of polynomials. -/
noncomputable def dualOf (n : ℕ) (W : Submodule K (MvPolynomial (Fin 3) K)) :
    Submodule K (Fun (Fin 3) K) :=
  Form (Fin 3) K n ⊓ W.dualAnnihilator

theorem perp_dualOf {n : ℕ} {W : Submodule K (MvPolynomial (Fin 3) K)} (hW : W ≤ Pol (Fin 3) K n) :
    perp n (dualOf n W) = W := by
  classical
  apply le_antisymm
  · rintro g ⟨hg, hg'⟩
    by_contra hgW
    obtain ⟨φ, hφ, hφW⟩ := Submodule.exists_le_ker_of_notMem hgW
    have hF : φ ∘ₗ homogeneousComponent n ∈ dualOf n W := by
      refine ⟨fun i hi u hu => ?_, (Submodule.mem_dualAnnihilator _).2 fun u hu => ?_⟩
      · rw [LinearMap.comp_apply, homogeneousComponent_of_mem hu, ite_eq_right (Ne.symm hi),
          map_zero]
      · rw [LinearMap.comp_apply, homogeneousComponent_of_mem (hW hu), ite_eq_left rfl]
        exact hφW hu
    have := (Submodule.mem_dualCoannihilator _).1 hg' _ hF
    rw [LinearMap.comp_apply, homogeneousComponent_of_mem hg, ite_eq_left rfl] at this
    exact hφ this
  · exact fun g hg => ⟨hW hg, (Submodule.mem_dualCoannihilator _).2 fun F hF =>
      (Submodule.mem_dualAnnihilator _).1 hF.2 g hg⟩

theorem finrank_dualOf {n : ℕ} {W : Submodule K (MvPolynomial (Fin 3) K)}
    (hW : W ≤ Pol (Fin 3) K n) : finrank K (dualOf n W) + finrank K W = P n := by
  have hle : dualOf n W ≤ Form (Fin 3) K n := inf_le_left
  have := finrank_add_perp hle
  rwa [perp_dualOf hW, finrank_pol_three] at this

/-- **Lemma 3.** The restriction of `W ⊆ S_n` to the line of `L` has the codimension of
`W + L S_(n-1)` in `S_n`, which consists of the forms of degree `n` whose restriction lies in that
of `W`. If this is at least `d` for general `L`, then `W` has codimension at least `phi d n`. -/
theorem codimension_le [Infinite K] {n d : ℕ} {W : Submodule K (MvPolynomial (Fin 3) K)}
    (hW : W ≤ Pol (Fin 3) K n)
    (h : Gen fun v => finrank K ↥(W ⊔ Pol (Fin 3) K n ⊓
      (Ideal.span {lin v}).restrictScalars K) + d ≤ finrank K (Pol (Fin 3) K n)) :
    finrank K W + phi d n ≤ finrank K (Pol (Fin 3) K n) := by
  have h1 := finrank_dualOf hW
  rw [finrank_pol_three]
  refine (Nat.add_le_add_left (le_finrank_of_general n (N := dualOf n W) inf_le_left
    (h.mono fun v hv => ?_)) _).trans (by omega)
  have h2 := finrank_dualOf (sup_le hW inf_le_left : W ⊔ Pol (Fin 3) K n ⊓
      (Ideal.span {lin v}).restrictScalars K ≤ Pol (Fin 3) K n)
  rw [finrank_pol_three] at hv
  have hfin := finite_of_le_form (inf_le_left.trans inf_le_left :
    dualOf n W ⊓ LinearMap.ker (con (lin v)) ≤ _)
  refine le_trans (by omega) (Submodule.finrank_mono (?_ : dualOf n (W ⊔ Pol (Fin 3) K n ⊓
      (Ideal.span {lin v}).restrictScalars K) ≤ dualOf n W ⊓ LinearMap.ker (con (lin v))))
  rintro F ⟨hF, hF'⟩
  rw [SetLike.mem_coe, Submodule.mem_dualAnnihilator] at hF'
  refine ⟨⟨hF, (Submodule.mem_dualAnnihilator _).2 fun g hg => hF' g (Submodule.mem_sup_left hg)⟩,
    ?_⟩
  rcases n with _ | n
  · exact con_eq_zero_of_lt hF zero_lt_one (lin_mem v)
  · refine form_eq_zero (con_mem hF (lin_mem v) (add_comm 1 n)) fun g hg => ?_
    refine hF' _ (Submodule.mem_sup_right ⟨?_, ?_⟩)
    · rw [add_comm]
      exact IsHomogeneous.mul (lin_mem v) hg
    · exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end ZanelloLevelUnimodality
