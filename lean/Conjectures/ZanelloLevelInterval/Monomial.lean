import Conjectures.ZanelloLevelInterval.BaseChange
import Conjectures.ZanelloLevelInterval.Blocks
import Mathlib.Data.Finsupp.Interval

/-!
# Forms built from monomials

For a finite set `M` of monomials of degree `e` in `k` base variables, each of the `t` forms is the
sum of the products of the members of `M` with separate new variables. One form may also contain a
pure power of a base variable. All dimensions of contractions are counted by divisors of `M`.
-/

namespace ZanelloLevelInterval

open MvPolynomial Module

variable {K : Type*} [Field K] {σ : Type*}

/-- The functional that takes the coefficient of a monomial. -/
noncomputable def lc (K : Type*) [Field K] (a : σ →₀ ℕ) : Fun σ K := lcoeff K a

theorem lc_apply (a : σ →₀ ℕ) (f : MvPolynomial σ K) : lc K a f = f.coeff a := rfl

theorem lc_mem_form {a : σ →₀ ℕ} {j : ℕ} (h : a.degree = j) : lc K a ∈ Form σ K j := by
  intro i hi g hg
  rw [lc_apply]
  exact IsHomogeneous.coeff_eq_zero hg (h.trans_ne hi.symm)

theorem con_monomial_lc_add (a c : σ →₀ ℕ) : con (monomial c 1) (lc K (a + c)) = lc K a := by
  refine LinearMap.ext fun u => ?_
  rw [con_apply, lc_apply, lc_apply, add_comm a c, coeff_monomial_mul, one_mul]

theorem con_monomial_lc_of_not_le {a c : σ →₀ ℕ} (h : ¬ c ≤ a) :
    con (monomial c 1) (lc K a) = 0 := by
  classical
  refine LinearMap.ext fun u => ?_
  rw [con_apply, lc_apply, coeff_monomial_mul', ite_eq_right h]
  rfl

theorem lc_linearIndependent : LinearIndependent K fun a : σ →₀ ℕ => lc K a := by
  classical
  rw [linearIndependent_iff']
  intro s c hc i hi
  have := LinearMap.congr_fun hc (monomial i 1)
  rw [LinearMap.sum_apply, Finset.sum_eq_single i] at this
  · simpa [lc_apply] using this
  · intro j _ hj
    rw [LinearMap.smul_apply, lc_apply, coeff_monomial, ite_eq_right hj.symm, smul_zero]
  · exact fun h => absurd hi h

theorem finrank_span_lc {α : Type*} [Finite σ] (T : Finset α) (f : α → σ →₀ ℕ)
    (hf : Function.Injective f) :
    finrank K (Submodule.span K ((fun b => lc K (f b)) '' (T : Set α))) = T.card := by
  have h := (lc_linearIndependent (K := K) (σ := σ)).comp (fun b : T => f b.1)
    fun a b hab => Subtype.ext (hf hab)
  have h1 := finrank_span_eq_card h
  rw [Fintype.card_coe] at h1
  rw [← h1, Set.image_eq_range]
  rfl

variable {k : ℕ}

/-- Divisors of degree `j` of the members of `M`. -/
noncomputable def divs (M : Finset (Fin k →₀ ℕ)) (j : ℕ) : Finset (Fin k →₀ ℕ) :=
  (M.biUnion fun m => Finset.Icc 0 m).filter fun b => b.degree = j

theorem mem_divs {M : Finset (Fin k →₀ ℕ)} {j : ℕ} {b : Fin k →₀ ℕ} :
    b ∈ divs M j ↔ (∃ m ∈ M, b ≤ m) ∧ b.degree = j := by
  simp [divs]

theorem divs_self {M : Finset (Fin k →₀ ℕ)} {e : ℕ} (hM : ∀ m ∈ M, m.degree = e) :
    divs M e = M := by
  ext b
  rw [mem_divs]
  constructor
  · rintro ⟨⟨m, hm, hle⟩, hb⟩
    have h1 := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
    rw [map_add, hb, hM m hm] at h1
    have h2 : m - b = 0 := (Finsupp.degree_eq_zero_iff _).1 (by omega)
    have h3 := tsub_add_cancel_of_le hle
    rw [h2, zero_add] at h3
    rwa [h3]
  · exact fun hb => ⟨⟨b, hb, le_rfl⟩, hM b hb⟩

/-- The variables: `k` base variables and one variable for each form and each member of `M`. -/
abbrev Vars (t : ℕ) (M : Finset (Fin k →₀ ℕ)) : Type := Fin k ⊕ Fin t × M

variable {t : ℕ} {M : Finset (Fin k →₀ ℕ)}

/-- A base monomial among all monomials. -/
noncomputable def base (t : ℕ) (M : Finset (Fin k →₀ ℕ)) (b : Fin k →₀ ℕ) : Vars t M →₀ ℕ :=
  b.mapDomain Sum.inl

theorem base_injective : Function.Injective (base t M) :=
  Finsupp.mapDomain_injective Sum.inl_injective

theorem base_add (b c : Fin k →₀ ℕ) : base t M (b + c) = base t M b + base t M c :=
  Finsupp.mapDomain_add

@[simp] theorem base_inl (b : Fin k →₀ ℕ) (i : Fin k) : base t M b (Sum.inl i) = b i :=
  Finsupp.mapDomain_apply_of_injective Sum.inl_injective _ _

@[simp] theorem base_inr (b : Fin k →₀ ℕ) (x : Fin t × M) : base t M b (Sum.inr x) = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by simp)

theorem degree_base (b : Fin k →₀ ℕ) : (base t M b).degree = b.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_sum_type]
  simp

theorem le_of_base_le {b c : Fin k →₀ ℕ} (h : base t M b ≤ base t M c) : b ≤ c := fun i => by
  simpa using h (Sum.inl i)

theorem exists_base {d : Vars t M →₀ ℕ} (h : ∀ x, d (Sum.inr x) = 0) : ∃ b, d = base t M b := by
  refine ⟨d.comapDomain Sum.inl Sum.inl_injective.injOn, ?_⟩
  ext (i | x)
  · simp
  · rw [h, base_inr]

/-- The monomial obtained from `m` by the extra variable of the form `i`. -/
noncomputable def term (i : Fin t) (m : M) : Vars t M →₀ ℕ :=
  base t M m.1 + Finsupp.single (Sum.inr (i, m)) 1

/-- The forms. The scalar `c` multiplies the pure power in the form number `i₀`. -/
noncomputable def mform (K : Type*) [Field K] (M : Finset (Fin k →₀ ℕ)) (e : ℕ) (z : Fin k)
    (i₀ : Fin t) (c : K) (i : Fin t) : Fun (Vars t M) K :=
  ∑ m : M, lc K (term i m) +
    (if i = i₀ then c else 0) • lc K (base t M (Finsupp.single z (e + 1)))

variable {e : ℕ} {z : Fin k} {i₀ : Fin t} {c : K}

theorem mform_mem (hM : ∀ m ∈ M, m.degree = e) (i : Fin t) :
    mform K M e z i₀ c i ∈ Form _ K (e + 1) := by
  refine add_mem (sum_mem fun m _ => lc_mem_form ?_) (Submodule.smul_mem _ _ (lc_mem_form ?_))
  · rw [term, map_add, degree_base, hM m.1 m.2, Finsupp.degree_single]
  · rw [degree_base, Finsupp.degree_single]

/-- Contraction by a new variable. -/
theorem con_new (i l : Fin t) (m : M) : con (X (Sum.inr (i, m))) (mform K M e z i₀ c l) =
    if i = l then lc K (base t M m.1) else 0 := by
  classical
  rw [mform, map_add, map_smul, map_sum]
  have h1 : con (X (Sum.inr (i, m))) (lc K (base t M (Finsupp.single z (e + 1)))) = 0 := by
    refine con_monomial_lc_of_not_le fun h => ?_
    have := h (Sum.inr (i, m))
    simp at this
  have h2 : ∀ m' : M, (i, m) ≠ (l, m') → con (X (Sum.inr (i, m))) (lc K (term l m')) = 0 := by
    intro m' hne
    refine con_monomial_lc_of_not_le fun h => ?_
    have h3 := h (Sum.inr (i, m))
    rw [term, Finsupp.add_apply, base_inr, zero_add, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by simpa using hne)] at h3
    omega
  rw [h1, smul_zero, add_zero]
  split_ifs with hil
  · subst hil
    rw [Finset.sum_eq_single m (fun m' _ hm' => h2 m' (by simpa using hm'.symm))
      (fun h => absurd (Finset.mem_univ m) h)]
    exact con_monomial_lc_add _ _
  · exact Finset.sum_eq_zero fun m' _ => h2 m' (by simp [hil])

/-- The common space of derivatives. -/
noncomputable def mspace (K : Type*) [Field K] (t : ℕ) (M : Finset (Fin k →₀ ℕ)) :
    Submodule K (Fun (Vars t M) K) :=
  Submodule.span K ((fun b => lc K (base t M b)) '' (M : Set (Fin k →₀ ℕ)))

theorem con_new_lc_base (x : Fin t × M) (b : Fin k →₀ ℕ) :
    con (X (Sum.inr x)) (lc K (base t M b)) = 0 := by
  refine con_monomial_lc_of_not_le fun h => ?_
  have := h (Sum.inr x)
  simp at this

/-- The new variables of the form `i`. -/
noncomputable def newVars (K : Type*) [Field K] (M : Finset (Fin k →₀ ℕ)) (i : Fin t) :
    Submodule K (MvPolynomial (Vars t M) K) :=
  Submodule.span K (Set.range fun m : M => X (Sum.inr (i, m)))

theorem mform_blocks (hM : ∀ m ∈ M, m.degree = e) :
    Blocks (mform K M e z i₀ c) (mspace K t M) (newVars K M) (e + 1) k where
  form := mform_mem hM
  le_pol i := by
    rw [newVars, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    exact isHomogeneous_X K _
  kill i l hil x hx := by
    have : newVars K M i ≤ LinearMap.ker (con.flip (mform K M e z i₀ c l)) := by
      rw [newVars, Submodule.span_le]
      rintro _ ⟨m, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.flip_apply, con_new, ite_eq_right hil]
    exact this hx
  map_eq i := by
    rw [newVars, Submodule.map_span, ← Set.range_comp, mspace]
    congr 1
    ext G
    simp [con_new]
  kill_C i x hx G hG := by
    have h1 : ∀ m : M, mspace K t M ≤ LinearMap.ker (con (X (Sum.inr (i, m)))) := by
      intro m
      rw [mspace, Submodule.span_le]
      rintro _ ⟨b, _, rfl⟩
      exact con_new_lc_base _ _
    have : newVars K M i ≤ LinearMap.ker (con.flip G) := by
      rw [newVars, Submodule.span_le]
      rintro _ ⟨m, rfl⟩
      exact h1 m hG
    exact this hx
  finrank_add := by
    classical
    have h1 : ⨆ i, newVars K M i =
        Submodule.span K (Set.range fun x : Fin t × M => (X (Sum.inr x) :
          MvPolynomial (Vars t M) K)) := by
      simp only [newVars, ← Submodule.span_iUnion]
      congr 1
      ext p
      simp
    have h2 : LinearIndependent K fun x : Fin t × M => (X (Sum.inr x) :
        MvPolynomial (Vars t M) K) :=
      (linearIndependent_X (Vars t M) K).comp _ Sum.inr_injective
    rw [h1, finrank_span_eq_card h2, finrank_pol, Nat.multichoose_one_right, Fintype.card_sum,
      Fintype.card_fin, add_comm]

/-- The contractions of the common space are counted by divisors. -/
theorem der_mspace (hM : ∀ m ∈ M, m.degree = e) {i j : ℕ} (hij : i + j = e) :
    Der i (mspace K t M) =
      Submodule.span K ((fun b => lc K (base t M b)) '' (divs M j : Set (Fin k →₀ ℕ))) := by
  apply le_antisymm
  · rw [Der, pol_eq_span, mspace, Submodule.map₂_span_span, Submodule.span_le]
    rintro _ ⟨_, ⟨d, rfl⟩, _, ⟨m, hm, rfl⟩, rfl⟩
    by_cases hd : d.1 ≤ base t M m
    · obtain ⟨b, hb⟩ := exists_base (d := d.1) fun x => by simpa using hd (Sum.inr x)
      dsimp only
      rw [hb] at hd ⊢
      have hle := le_of_base_le hd
      have h1 := tsub_add_cancel_of_le hle
      rw [← h1, base_add, con_monomial_lc_add]
      refine Submodule.subset_span ⟨m - b, mem_divs.2 ⟨⟨m, hm, tsub_le_self⟩, ?_⟩, rfl⟩
      have h2 := congrArg Finsupp.degree h1
      have h3 := d.2
      rw [hb, degree_base] at h3
      rw [map_add, hM m hm, h3] at h2
      omega
    · dsimp only
      rw [con_monomial_lc_of_not_le hd]
      exact zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨⟨m, hm, hle⟩, hbj⟩ := mem_divs.1 hb
    have h1 := add_tsub_cancel_of_le hle
    have h2 : con (monomial (base t M (m - b)) 1) (lc K (base t M m)) = lc K (base t M b) := by
      conv_lhs => rw [← h1, base_add]
      rw [add_tsub_cancel_left, con_monomial_lc_add]
    dsimp only
    rw [← h2]
    refine con_mem_der (isHomogeneous_monomial _ ?_) (Submodule.subset_span ⟨m, hm, rfl⟩)
    have h3 := congrArg Finsupp.degree h1
    rw [map_add, hbj, hM m hm] at h3
    rw [degree_base]
    omega

end ZanelloLevelInterval
