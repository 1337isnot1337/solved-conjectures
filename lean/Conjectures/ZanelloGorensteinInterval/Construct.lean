import Conjectures.ZanelloGorensteinInterval.CoeffRing
import Conjectures.ZanelloGorensteinInterval.Extension
import Conjectures.ZanelloGorensteinInterval.Transfer
import Mathlib.Algebra.MvPolynomial.Division

/-!
# From a level algebra to a Gorenstein algebra

Let `F_1, …, F_t` be forms of degree `e` in the variables `u` that define a level algebra. The form
`P` of degree `d = c + e + 3` is, in divided powers, the sum of the products
`x ^ [5] y_t ^ [c - 3] y_ν F_ν`. The Gorenstein algebra of `P + ∑ z_T T`, where `T` runs through the
monomials of degree `d - 1` outside the ideal (1), has the transferred Hilbert function.
-/

namespace ZanelloGorensteinInterval

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Pol Fun Form con con_apply con_mul con_mem hilbertFunction pull pull_mem
  map_mem_pol IsSystem Der der_zero IsLevelHilbert isLevelHilbert_iff isLevelHilbert_of_isSystem
  Retract exists_retract finrank_der_add_ann mem_ann_iff finrank_pol ann hilbertFunction_add)
open ZanelloLevelFirstHalf (rk rk_comm finrank_map_add mul_mem_pol)
open GorensteinFourSI (IsGorenstein kerIdeal part finite_of_le_pol hilbertFunction_symm)
open GorensteinHilbertMinima (deg finite_deg)

variable {K : Type*} [Field K]

section Square

variable {σ : Type*} {P : Fun σ K} {g : MvPolynomial σ K}

/-- The multiples of `g` contribute nothing to the family if `g ^ 2` annihilates `P`. -/
theorem family_mulBy (h : con (g * g) P = 0) (U : Submodule K (MvPolynomial σ K)) :
    family P g (U.map (mulBy g)) = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨_, ⟨s, _, rfl⟩, rfl⟩
  have h1 : con (g * (g * s)) P = 0 := by
    rw [show g * (g * s) = s * (g * g) by ring, con_mul, h, map_zero]
  exact h1

theorem rk_mulBy_mulBy (h : con (g * g) P = 0) (U U' : Submodule K (MvPolynomial σ K)) :
    rk P (U.map (mulBy g)) (U'.map (mulBy g)) = 0 := by
  have h1 : (U.map (mulBy g)).map (ZanelloLevelFirstHalf.pair P (U'.map (mulBy g))) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨_, ⟨s, _, rfl⟩, rfl⟩
    refine LinearMap.ext ?_
    rintro ⟨_, s', _, rfl⟩
    have h2 : P (g * s * (g * s')) = 0 := by
      rw [mul_mul_mul_comm]
      exact LinearMap.congr_fun h (s * s')
    exact h2
  rw [rk, h1, finrank_bot]

end Square

section Form

variable {n r t c e : ℕ}

/-- Set all variables of index at least `n` to zero. -/
noncomputable def restrictVars (K : Type*) [Field K] (n r t : ℕ) :
    MvPolynomial (Fin (r + t + 1)) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval fun i => if h : (i : ℕ) < n then X ⟨i, h⟩ else 0

theorem restrictVars_eq_zero {f : MvPolynomial (Fin (r + t + 1)) K}
    (h : ∀ m ∈ f.support, ∃ i : Fin (r + t + 1), n ≤ i ∧ m i ≠ 0) : restrictVars K n r t f = 0 := by
  rw [f.as_sum, map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  obtain ⟨i, hi, hm⟩ := h m hm
  rw [restrictVars, aeval_monomial, Finsupp.prod, Finset.prod_eq_zero (i := i), mul_zero]
  · exact Finsupp.mem_support_iff.2 hm
  · rw [dite_eq_right (by omega), zero_pow hm]

theorem restrictVars_linear (i : Fin (r + t + 1)) :
    restrictVars K n r t (X i) ∈ Pol (Fin n) K 1 := by
  rw [restrictVars, aeval_X]
  split_ifs
  · exact isHomogeneous_X K _
  · exact zero_mem _

theorem restrictVars_div {p q : Fin (r + t + 1) →₀ ℕ} {i : Fin (r + t + 1)} (hi : n ≤ i)
    (h : p i < q i) (s : MvPolynomial (Fin (r + t + 1)) K) :
    restrictVars K n r t (divMonomial (monomial q 1 * s) p) = 0 := by
  refine restrictVars_eq_zero fun m hm => ⟨i, hi, fun h0 => ?_⟩
  rw [mem_support_iff, coeff_divMonomial, coeff_monomial_mul'] at hm
  split_ifs at hm with h1
  · have := h1 i
    rw [Finsupp.add_apply, h0] at this
    omega
  · exact hm rfl

/-- Division by a monomial as a linear map. -/
noncomputable def divBy (p : Fin (r + t + 1) →₀ ℕ) :
    MvPolynomial (Fin (r + t + 1)) K →ₗ[K] MvPolynomial (Fin (r + t + 1)) K where
  toFun f := divMonomial f p
  map_add' f g := add_divMonomial f g p
  map_smul' a f := by
    ext m
    rw [RingHom.id_apply, coeff_smul, coeff_divMonomial, coeff_divMonomial, coeff_smul]

/-- The exponent of `x ^ 5 y_t ^ (c - 3) y_ν`. -/
noncomputable def topExp (r c : ℕ) {t : ℕ} (ν : Fin t) : Fin (r + t + 1) →₀ ℕ :=
  Finsupp.single (Fin.last (r + t)) 3 + relExp r c ν

/-- The form `P`. On a monomial it is the sum of the values of the forms `F_ν` on the quotients by
`x ^ 5 y_t ^ (c - 3) y_ν`. -/
noncomputable def levelForm (r c : ℕ) {t : ℕ} (F : Fin t → Fun (Fin n) K) :
    Fun (Fin (r + t + 1)) K :=
  ∑ ν, F ν ∘ₗ (restrictVars K n r t).toLinearMap ∘ₗ divBy (topExp r c ν)

variable {F : Fin t → Fun (Fin n) K}

theorem levelForm_apply (f : MvPolynomial (Fin (r + t + 1)) K) : levelForm r c F f =
    ∑ ν, F ν (restrictVars K n r t (divMonomial f (topExp r c ν))) := by
  rw [levelForm, LinearMap.sum_apply]
  rfl

theorem levelForm_mem (hc : 3 ≤ c) (hF : ∀ ν, F ν ∈ Form (Fin n) K e) :
    levelForm r c F ∈ Form _ K (c + e + 3) := by
  intro j hj f hf
  rw [levelForm_apply]
  refine Finset.sum_eq_zero fun ν _ => ?_
  have h1 : (topExp r c ν).degree = c + 3 := by
    rw [topExp, map_add, Finsupp.degree_single, degree_relExp hc]
    omega
  have h2 : ∀ m, (divMonomial f (topExp r c ν)).coeff m ≠ 0 → c + 3 + m.degree = j := by
    intro m hm
    rw [coeff_divMonomial] at hm
    by_contra h3
    refine hm (IsHomogeneous.coeff_eq_zero hf ?_)
    rwa [map_add, h1]
  have h3 : divMonomial f (topExp r c ν) ∈ Pol (Fin (r + t + 1)) K (j - (c + 3)) := by
    rw [Pol, mem_homogeneousSubmodule, MvPolynomial.IsHomogeneous, IsWeightedHomogeneous]
    intro m hm
    change Finsupp.weight (fun _ => 1) m = _
    rw [← Finsupp.degree_eq_weight_one]
    have := h2 m hm
    omega
  by_cases h4 : j - (c + 3) = e
  · have h5 : divMonomial f (topExp r c ν) = 0 := by
      ext m
      by_contra hm
      have := h2 m hm
      omega
    rw [h5, map_zero, map_zero]
  · exact hF ν _ h4 _ (map_mem_pol restrictVars_linear h3)

theorem con_rel (hn : n ≤ r) (ν : Fin t) :
    con (X (Fin.last (r + t)) ^ 3 * monomial (relExp r c ν) 1) (levelForm r c F) =
      pull (restrictVars K n r t) (F ν) := by
  refine LinearMap.ext fun s => ?_
  change levelForm r c F (_ * s) = F ν (restrictVars K n r t s)
  have h1 : (X (Fin.last (r + t)) ^ 3 * monomial (relExp r c ν) 1 :
      MvPolynomial (Fin (r + t + 1)) K) = monomial (topExp r c ν) 1 := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, topExp]
  rw [h1, levelForm_apply, Finset.sum_eq_single ν, divMonomial_monomial_mul]
  · intro μ _ hμ
    rw [restrictVars_div (i := yVar r ν) (by simp only [yVar]; omega), map_zero]
    have h2 : yVar r ν ≠ Fin.last (r + t) := fun h => by
      have := congrArg Fin.val h
      simp only [yVar, Fin.val_last] at this
      omega
    have h3 : yVar r μ ≠ yVar r ν := fun h => hμ (Fin.ext (by
      have := congrArg Fin.val h
      simp only [yVar] at this
      omega))
    rw [topExp, topExp, Finsupp.add_apply, Finsupp.add_apply, relExp_of_ne μ h2, relExp_of_ne ν h2,
      ite_eq_right h3, ite_eq_left rfl]
    omega
  · exact fun h => absurd (Finset.mem_univ ν) h

theorem con_cubic_sq (hn : n ≤ r) :
    con (X (Fin.last (r + t)) ^ 3 * X (Fin.last (r + t)) ^ 3) (levelForm r c F) = 0 := by
  refine LinearMap.ext fun s => ?_
  change levelForm r c F (_ * s) = 0
  rw [← pow_add, X_pow_eq_monomial, levelForm_apply]
  refine Finset.sum_eq_zero fun μ _ => ?_
  rw [restrictVars_div (i := Fin.last (r + t)) (by rw [Fin.val_last]; omega), map_zero]
  rw [topExp, Finsupp.add_apply, relExp_last, Finsupp.single_eq_same, Finsupp.single_eq_same]
  omega

/-- The forms `F_ν` as forms in all variables. -/
theorem retract_restrictVars (hn : n ≤ r) (V : Submodule K (Fun (Fin n) K)) :
    Retract (rename (Fin.castLE (by omega) : Fin n → Fin (r + t + 1))) (restrictVars K n r t)
        (V.map (pull (restrictVars K n r t))) ∧
      (V.map (pull (restrictVars K n r t))).map
        (pull (rename (Fin.castLE (by omega) : Fin n → Fin (r + t + 1)))) = V := by
  have h1 : ∀ u, restrictVars K n r t (rename (Fin.castLE (by omega)) u) = u := fun u => by
    rw [restrictVars, aeval_rename]
    convert aeval_X_left_apply u using 2
    refine congrArg _ (funext fun i => ?_)
    rw [Function.comp_apply, dite_eq_left (by simp)]
    rfl
  refine ⟨⟨fun i => by rw [rename_X]; exact isHomogeneous_X K _, restrictVars_linear, h1, ?_⟩, ?_⟩
  · rintro _ ⟨G, _, rfl⟩ u
    exact congrArg G (h1 _)
  · rw [← Submodule.map_comp]
    convert Submodule.map_id V
    refine LinearMap.ext fun G => LinearMap.ext fun u => ?_
    exact congrArg G (h1 u)

end Form

/-- A level algebra has a system of forms in as many variables as its entry in degree one. -/
theorem exists_system {e : ℕ} (he : 1 ≤ e) {v : ℕ → ℕ} (hv : IsLevelHilbert K e v) :
    ∃ V : Submodule K (Fun (Fin (v 1)) K), IsSystem V e v := by
  obtain ⟨n, V, hV⟩ := isLevelHilbert_iff.1 hv
  have h1 := finrank_der_add_ann hV.le_form (by omega : e - 1 + 1 = e)
  rw [hV.finrank_eq (e - 1) 1 (by omega)] at h1
  obtain ⟨φ, π, h2⟩ := exists_retract (L := Pol (Fin n) K 1 ⊓ (ann V).restrictScalars K)
    inf_le_left (k := v 1) (by omega) (W := V) fun F hF l hl => hl.2 F hF
  exact ⟨_, h2.isSystem hV⟩

/-- Gorenstein Hilbert functions are the level Hilbert functions with last entry one. -/
theorem isGorensteinHilbert_iff {d : ℕ} {h : ℕ → ℕ} :
    IsGorensteinHilbert K d h ↔ IsLevelHilbert K d h ∧ h d = 1 := by
  constructor
  · rintro ⟨n, I, hI, hh⟩
    exact ⟨⟨n, I, hI.level, hh⟩, by rw [← hh, hI.type_one]⟩
  · rintro ⟨⟨n, I, hI, hh⟩, h1⟩
    exact ⟨n, I, ⟨hI, by rw [hh, h1]⟩, hh⟩

/-- The Gorenstein algebra of a form in any finite set of variables. -/
theorem isGorensteinHilbert_of_form {ρ : Type*} [Finite ρ] {Φ : Fun ρ K} {d : ℕ} {h : ℕ → ℕ}
    (hΦ : Φ ∈ Form ρ K d) (h0 : Φ ≠ 0) (hh : ∀ j, hilbertFunction (kerIdeal Φ) j = h j) :
    IsGorensteinHilbert K d h := by
  have h1 := isGorenstein_kerIdeal hΦ h0
  obtain rfl : hilbertFunction (kerIdeal Φ) = h := funext hh
  exact isGorensteinHilbert_iff.2 ⟨isLevelHilbert_of_isSystem h1.level.isSystem, h1.type_one⟩

section Ranks

variable {n r t c e d : ℕ} {v : ℕ → ℕ}

theorem copies_comm {a b : ℕ} (h : a + b = d) : copies e d v a = copies e d v b := by
  obtain rfl : b = d - a := by omega
  have h1 : d - (d - a) = a := by omega
  rw [copies, copies, h1, add_comm]

theorem cubic_mem : (X (Fin.last (r + t)) ^ 3 : MvPolynomial (Fin (r + t + 1)) K) ∈
    part (coeffIdeal K r t c) 3 :=
  ⟨isHomogeneous_X_pow _ 3, Ideal.subset_span (Set.mem_insert _ _)⟩

/-- The family of the ideal (1) and the form `P` consists of the forms `F_ν`. -/
theorem family_levelForm (hr : 1 ≤ r) (ht : 1 ≤ t) (hc : 3 ≤ c) (hn : n ≤ r)
    {V : Submodule K (Fun (Fin n) K)} {F : Fin t → Fun (Fin n) K} (hF : ∀ ν, F ν ∈ Form (Fin n) K e)
    (hV : span K (Set.range F) = V) (hVt : finrank K V = t) :
    family (levelForm r c F) (X (Fin.last (r + t)) ^ 3) (part (coeffIdeal K r t c) c) =
      V.map (pull (restrictVars K n r t)) := by
  have hI : ∀ l ≤ c + e + 2, hilbertFunction (coeffIdeal K r t c) l = coeffDim r t c l :=
    fun l _ => hilbertFunction_coeffIdeal hr ht l
  have hg0 : (X (Fin.last (r + t)) ^ 3 : MvPolynomial (Fin (r + t + 1)) K) ≠ 0 :=
    pow_ne_zero _ (X_ne_zero _)
  have hle := family_le (levelForm_mem (r := r) hc hF) (isHomogeneous_X_pow (Fin.last (r + t)) 3)
    (inf_le_left : part (coeffIdeal K r t c) c ≤ _) (by omega : 3 + c + e = _)
  have f1 := ZanelloLevelInterval.finite_of_le_form hle
  symm
  refine eq_of_le_of_finrank_le ?_ ?_
  · rw [← hV, map_span, span_le]
    rintro _ ⟨_, ⟨ν, rfl⟩, rfl⟩
    refine SetLike.mem_coe.2 (mem_family.2 ⟨monomial (relExp r c ν) 1,
      ⟨isHomogeneous_monomial 1 (degree_relExp hc ν), ?_⟩, con_rel hn ν⟩)
    rw [monomial_relExp]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨ν, rfl⟩)
  · obtain ⟨h1, h2⟩ := retract_restrictVars (t := t) hn V
    have h3 := h1.finrank_map
    rw [h2] at h3
    rw [← h3, hVt]
    have f2 : FiniteDimensional K (part (coeffIdeal K r t c) c) := finite_of_le_pol inf_le_left
    have h4 := finrank_map_add (part (coeffIdeal K r t c) c)
      (con.flip (levelForm r c F) ∘ₗ mulBy (X (Fin.last (r + t)) ^ 3))
    have h5 : (Pol _ K (c - 3)).map (mulBy (X (Fin.last (r + t)) ^ 3)) ≤
        part (coeffIdeal K r t c) c ⊓
          LinearMap.ker (con.flip (levelForm r c F) ∘ₗ mulBy (X (Fin.last (r + t)) ^ 3)) := by
      refine le_inf ?_ ?_
      · have := mulBy_pol_le (cubic_mem (K := K) (r := r) (t := t) (c := c)) (c - 3)
        rwa [Nat.sub_add_cancel hc] at this
      · exact LinearMap.le_ker_iff_map.2 (family_mulBy (con_cubic_sq hn) _)
    have f3 : FiniteDimensional K ↥(part (coeffIdeal K r t c) c ⊓
        LinearMap.ker (con.flip (levelForm r c F) ∘ₗ mulBy (X (Fin.last (r + t)) ^ 3))) :=
      finiteDimensional_of_le inf_le_left
    have h6 := finrank_mono (R := K) h5
    rw [finrank_mulBy hg0, finrank_pol, Fintype.card_fin] at h6
    have h7 := finrank_part hI (l := c) (by omega)
    have h8 := coeffDim_add_self (r := r) (t := t) (c := c) hc ht
    have h9 : finrank K (family (levelForm r c F) (X (Fin.last (r + t)) ^ 3)
        (part (coeffIdeal K r t c) c)) ≤ t := by
      change finrank K ((part (coeffIdeal K r t c) c).map
        (con.flip (levelForm r c F) ∘ₗ mulBy (X (Fin.last (r + t)) ^ 3))) ≤ t
      omega
    exact h9

/-- **The pairing on the ideal (1)** has the ranks prescribed by `v`. -/
theorem rk_levelForm (hr : 1 ≤ r) (ht : 1 ≤ t) (he : 1 ≤ e) (hc : e + 3 ≤ c) (hd : c + e + 3 = d)
    (hn : n ≤ r) (hve : v e = t) {V : Submodule K (Fun (Fin n) K)} (hV : IsSystem V e v)
    {F : Fin t → Fun (Fin n) K} (hF : span K (Set.range F) = V) {a b : ℕ} (hab : a + b = d)
    (ha : 1 ≤ a) (hb : 1 ≤ b) : rk (levelForm r c F) (part (coeffIdeal K r t c) a)
      (part (coeffIdeal K r t c) b) = copies e d v a := by
  have hFe : ∀ ν, F ν ∈ Form (Fin n) K e := fun ν =>
    hV.le_form (hF ▸ subset_span (Set.mem_range_self ν))
  have hVt : finrank K V = t := by rw [← der_zero V, hV.finrank_eq 0 e (zero_add e), hve]
  have hI : ∀ l ≤ c + e + 2, hilbertFunction (coeffIdeal K r t c) l = coeffDim r t c l :=
    fun l _ => hilbertFunction_coeffIdeal hr ht l
  have hP : levelForm r c F ∈ Form _ K d := hd ▸ levelForm_mem (by omega) hFe
  have hg := cubic_mem (K := K) (r := r) (t := t) (c := c)
  have hg0 : (X (Fin.last (r + t)) ^ 3 : MvPolynomial (Fin (r + t + 1)) K) ≠ 0 :=
    pow_ne_zero _ (X_ne_zero _)
  have hfam := family_levelForm (c := c) hr ht (by omega) hn hFe hF hVt
  obtain ⟨h1, h2⟩ := retract_restrictVars (t := t) hn V
  have hder : ∀ m j, m + j = e → finrank K (Der m (family (levelForm r c F)
      (X (Fin.last (r + t)) ^ 3) (part (coeffIdeal K r t c) c))) = v j := fun m j hj => by
    rw [hfam, ← h1.finrank_der, h2, hV.finrank_eq m j hj]
  have key : ∀ a b, a + b = d → a < c → rk (levelForm r c F) (part (coeffIdeal K r t c) a)
      (part (coeffIdeal K r t c) b) = copies e d v a := by
    intro a b hab hac
    rcases lt_or_ge a 3 with h3 | h3
    · rw [part_eq_bot hI h3 (by omega) ht, rk, Submodule.map_bot, finrank_bot,
        copies_eq_zero h3 (by omega)]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h3
    rcases Nat.lt_or_ge e j with h4 | h4
    · obtain ⟨l, rfl⟩ : ∃ l, b = l + 3 := ⟨b - 3, by omega⟩
      rw [copies, ite_eq_right (by omega), ite_eq_right (by omega), add_comm 3 j,
        part_eq_of_lt hI hg hg0 (by omega) ht (by omega),
        part_eq_of_lt hI hg hg0 (by omega) ht (by omega),
        rk_mulBy_mulBy (con_cubic_sq hn)]
    · obtain ⟨m, rfl⟩ : ∃ m, b = c + m := ⟨b - c, by omega⟩
      rw [← finrank_der_family ht (by omega) hd hP hI hg hg0 (by omega) hac, hder m j (by omega),
        copies_eq h4 (by omega)]
  rcases lt_or_ge a c with hac | hac
  · exact key a b hab hac
  rcases lt_or_ge b c with hbc | hbc
  · rw [rk_comm, key b a (by omega) hbc, copies_comm hab]
  obtain rfl : c = e + 3 := by omega
  obtain rfl : a = e + 3 := by omega
  obtain rfl : b = e + 3 := by omega
  have hXe : part (coeffIdeal K r t (e + 3)) (e + 3) ≤ Pol _ K (3 + e) := by
    rw [add_comm 3 e]
    exact inf_le_left
  obtain ⟨h3, h4⟩ := middle_bounds hP hg.1 hg0 hXe (mulBy_pol_le hg e) (by omega)
  have h5 := hder 0 e (zero_add e)
  rw [der_zero, hve] at h5
  have h6 : family (levelForm r (e + 3) F) (X (Fin.last (r + t)) ^ 3)
      ((Pol _ K e).map (mulBy (X (Fin.last (r + t)) ^ 3))) = ⊥ :=
    family_mulBy (con_cubic_sq hn) _
  rw [h5, h6, finrank_bot] at h3
  rw [h5, finrank_pol, Fintype.card_fin] at h4
  have h7 := finrank_part hI (l := e + 3) (by omega)
  have h8 := coeffDim_add_self (r := r) (t := t) (c := e + 3) (by omega) ht
  rw [Nat.add_sub_cancel] at h8
  rw [copies, ite_eq_left (by omega), ite_eq_left (by omega), show d - (e + 3) - 3 = e by omega,
    Nat.add_sub_cancel, hve]
  omega

end Ranks

section Algebra

variable {r t c e d : ℕ} {v : ℕ → ℕ}

/-- Powers of the first variable `u_1` do not lead into the ideal (1). -/
theorem Allowed.add_single (hr : 1 ≤ r) (ht : 1 ≤ t) {m : Fin (r + t + 1) →₀ ℕ}
    (h : Allowed r t c m) (n : ℕ) :
    Allowed r t c (m + Finsupp.single 0 n : Fin (r + t + 1) →₀ ℕ) := by
  have h1 : ∀ i : Fin (r + t + 1), 1 ≤ (i : ℕ) →
      (m + Finsupp.single 0 n : Fin (r + t + 1) →₀ ℕ) i = m i := fun i hi => by
    rw [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right, add_zero]
    rintro rfl
    simp at hi
  rw [Allowed, h1 _ (by rw [Fin.val_last]; omega), h1 _ (by simp only [yLast]; omega)]
  exact ⟨h.1, fun h2 h3 => ⟨(h.2 h2 h3).1, fun i hi hi' => by
    rw [h1 i (by omega)]
    exact (h.2 h2 h3).2 i hi hi'⟩⟩

/-- The monomials of degree `D` outside the ideal (1). -/
def Tops (r t c D : ℕ) : Type := {m : Fin (r + t + 1) → ℕ // deg m = D ∧ Allowed r t c m}

theorem finite_tops (r t c D : ℕ) : Finite (Tops r t c D) :=
  ((finite_deg (V := r + t + 1) D).subset fun _ h => h.1).to_subtype

/-- The exponent of a monomial of degree `D` outside the ideal (1). -/
noncomputable def topMono {D : ℕ} (i : Tops r t c D) : Fin (r + t + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm i.1

theorem degree_topMono {D : ℕ} (i : Tops r t c D) : (topMono i).degree = D := by
  rw [Finsupp.degree_eq_sum]
  exact i.2.1

theorem exists_topMono {D : ℕ} {m : Fin (r + t + 1) →₀ ℕ} (hm : m.degree = D)
    (h : Allowed r t c m) : ∃ i : Tops r t c D, topMono i = m := by
  rw [Finsupp.degree_eq_sum] at hm
  exact ⟨⟨m, hm, h⟩, Finsupp.ext fun _ => rfl⟩

/-- In degrees at most `D` the monomials of degree `D` outside the ideal determine it. -/
theorem part_coeffAnn (hr : 1 ≤ r) (ht : 1 ≤ t) {D l : ℕ} (hl : l ≤ D) [Fintype (Tops r t c D)]
    (P : Fun (Fin (r + t + 1)) K) :
    part (coeffAnn (rename Sum.inl) (extForm P (topMono (r := r) (t := t) (c := c) (D := D)))
      (newVars K _ _)) l = part (coeffIdeal K r t c) l := by
  ext s
  refine and_congr_right fun hs => ?_
  rw [Submodule.coe_restrictScalars, Submodule.coe_restrictScalars, SetLike.mem_coe,
    SetLike.mem_coe, mem_coeffAnn]
  constructor
  · intro h
    rw [mem_coeffIdeal ht]
    intro m hm hA
    have h1 : m.degree = l := by
      by_contra h1
      exact mem_support_iff.1 hm (IsHomogeneous.coeff_eq_zero hs h1)
    obtain ⟨i, hi⟩ := exists_topMono (D := D) (m := m + Finsupp.single 0 (D - l))
      (by rw [map_add, h1, Finsupp.degree_single]; omega) (hA.add_single hr ht _)
    have h2 := h i (monomial (Finsupp.single 0 (D - l)) 1)
    rw [hi, coeff_mul_monomial, mul_one] at h2
    exact mem_support_iff.1 hm h2
  · intro h i u
    by_contra h1
    exact (mem_coeffIdeal ht).1 (Ideal.mul_mem_right u _ h) _ (mem_support_iff.2 h1) i.2.2

theorem hilbertFunction_congr {σ : Type*} [Finite σ] {I J : Ideal (MvPolynomial σ K)} {l : ℕ}
    (h : part I l = part J l) : hilbertFunction I l = hilbertFunction J l := by
  have h1 : hilbertFunction I l + finrank K (part I l) = finrank K (Pol σ K l) :=
    hilbertFunction_add I l
  have h2 : hilbertFunction J l + finrank K (part J l) = finrank K (Pol σ K l) :=
    hilbertFunction_add J l
  rw [h] at h1
  omega

/-- **Sufficiency in the transfer theorem.** Here the two copies of `v` may meet in the middle
degree. -/
theorem transfer_of_level (hr : 1 ≤ r) (ht : 1 ≤ t) (he : 1 ≤ e) (hd : 2 * e + 6 ≤ d)
    (hve : v e = t) (hv1 : v 1 ≤ r) (hv : IsLevelHilbert K e v) :
    IsGorensteinHilbert K d (transferVec r t e d v) := by
  obtain ⟨c, hdc⟩ : ∃ c, c + e + 3 = d := ⟨d - e - 3, by omega⟩
  obtain ⟨V, hV⟩ := exists_system he hv
  have hVt : finrank K V = t := by rw [← der_zero V, hV.finrank_eq 0 e (zero_add e), hve]
  have f0 := ZanelloLevelInterval.finite_of_le_form hV.le_form
  have f3 : Module.Free K V := Module.Free.of_divisionRing K V
  let b := finBasisOfFinrankEq K V hVt
  let F : Fin t → Fun (Fin (v 1)) K := fun ν => b ν
  have hF : span K (Set.range F) = V := by
    have h1 := congrArg (Submodule.map V.subtype) b.span_eq
    rwa [map_subtype_top, map_span, ← Set.range_comp] at h1
  have hFe : ∀ ν, F ν ∈ Form (Fin (v 1)) K e := fun ν => hV.le_form (b ν).2
  have f1 := finite_tops r t c (c + e + 2)
  have f2 := Fintype.ofFinite (Tops r t c (c + e + 2))
  have hΦ : extForm (levelForm r c F) (topMono (r := r) (t := t) (c := c) (D := c + e + 2)) ∈
      Form _ K d := by
    rw [← hdc]
    exact extForm_mem (levelForm_mem (by omega) hFe) degree_topMono
  have h0 : extForm (levelForm r c F)
      (topMono (r := r) (t := t) (c := c) (D := c + e + 2)) ≠ 0 := by
    intro h0
    have hA : Allowed r t c (0 : Fin (r + t + 1) →₀ ℕ) :=
      ⟨Nat.zero_le _, fun h => absurd h (by simp)⟩
    obtain ⟨i, hi⟩ := exists_topMono (D := c + e + 2) (m := 0 + Finsupp.single 0 (c + e + 2))
      (by rw [zero_add, Finsupp.degree_single]) (hA.add_single hr ht _)
    have h1 := extForm_mul (P := levelForm r c F) (T := topMono) i
      (rename Sum.inl (monomial (topMono i) 1))
    rw [h0, evZero_rename, coeff_monomial, ite_eq_left rfl] at h1
    exact zero_ne_one h1
  have hG := isGorenstein_kerIdeal hΦ h0
  have hC : ∀ l ≤ c + e + 2, hilbertFunction (coeffAnn (rename Sum.inl) (extForm (levelForm r c F)
      (topMono (r := r) (t := t) (c := c) (D := c + e + 2))) (newVars K _ _)) l =
        coeffDim r t c l := by
    intro l hl
    rw [hilbertFunction_congr (part_coeffAnn hr ht hl _), hilbertFunction_coeffIdeal hr ht]
  refine isGorensteinHilbert_of_form hΦ h0 fun j => ?_
  rcases lt_or_ge d j with hj | hj
  · rw [transferVec, ite_eq_right (by omega)]
    exact hG.level.isSystem.eq_zero j hj
  have hends : transferVec r t e d v 0 = 1 ∧ transferVec r t e d v d = 1 := by
    simp only [transferVec, coeffEntry, copies, Nat.sub_self, Nat.sub_zero, coeffDim_zero]
    constructor
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [hilbertFunction_symm hΦ (zero_add d), hG.type_one, hends.1]
  rcases hj.eq_or_lt with rfl | hjd
  · rw [hG.type_one, hends.2]
  obtain ⟨b', hb'⟩ : ∃ b', j + b' = d := ⟨d - j, by omega⟩
  rw [squareZero_extForm.hilbertFunction_eq hΦ hb' hj0 (by omega), pull_extForm,
    part_coeffAnn hr ht (by omega), part_coeffAnn hr ht (by omega),
    rk_levelForm hr ht he (by omega) hdc hv1 hve hV hF hb' hj0 (by omega), hC j (by omega),
    hC b' (by omega), transferVec_eq hdc hj0 (by omega) hb']

end Algebra

end ZanelloGorensteinInterval
