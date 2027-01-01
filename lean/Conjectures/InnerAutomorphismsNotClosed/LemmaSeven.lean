import Conjectures.InnerAutomorphismsNotClosed.LemmaSix

/-!
# Lemma 7: the group `Q` of automorphisms

Let `F` be a pro-`p` group with a convergent basis `b` that is indexed by `ℤ × T ⊕ ℕ × T`.  We write
`w_{n,s}` and `a_{m,s}` for its members.  For a function `e : T → ℤ` we use three families of
automorphisms, which fix all members of the basis that are not mentioned:

* `Rf e` maps `w_{n,s}` to `w_{n+e(s),s}`;
* `Lf k e` maps `w_{k(s)+1,s}` to `w_{k(s),s}^{e(s)} w_{k(s)+1,s}`;
* `Uf e` maps `a_{m,s}` to `w_{m+2,s}^{e(s)} a_{m,s}`.

If `e` is the indicator function of `{1}`, then `Rf e`, `Lf 0 e` and `Uf e` are the automorphisms `R`,
`L` and `U` of the written proof.  (The index `m` is shifted by 1.)  For the indicator functions `e2`
of `{1, ρ₂}` and `e1` of `{1, ρ₁}` we obtain `R̂`, `L̂` and `Û`.
-/

namespace InnerAutomorphismsNotClosed

open Filter Topology
open FreeProPPerfectAutomorphisms FreeProPCommensuratorRank

variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F]

section Aut

variable {ι : Type} {b : ι → F}

theorem IsConvBasis.aut_ext (hb : IsConvBasis p b) {φ ψ : F ≃ₜ* F} (h : ∀ i, φ (b i) = ψ (b i)) :
    φ = ψ := by
  have := hb.proP.toProfin
  have h1 : (φ : F →ₜ* F) = (ψ : F →ₜ* F) := hb.hom_ext h
  exact ContinuousMulEquiv.ext fun u => DFunLike.congr_fun h1 u

/-- A family converges to 1 if almost all members are in any given open normal subgroup. -/
theorem tendsto_of_finite [Profin F] {f : ι → F}
    (h : ∀ N : OpenNormalSubgroup F, {i | f i ∉ N.toSubgroup}.Finite) : Tendsto f cofinite (𝓝 1) := by
  intro W hW
  obtain ⟨N, hN⟩ := exists_openNormal_le isOpen_interior (mem_interior_iff_mem_nhds.2 hW)
  exact (h N).subset fun i hi hi' =>
    hi (show f i ∈ W from interior_subset (hN hi'))

omit hp in
theorem IsConvBasis.finite (hb : IsConvBasis p b) (N : OpenNormalSubgroup F) :
    {i | b i ∉ N.toSubgroup}.Finite :=
  hb.tendsto.eventually (N.isOpen'.mem_nhds N.toSubgroup.one_mem)

/-- An automorphism with prescribed values on the basis, if the inverse is given in the same way. -/
theorem IsConvBasis.exists_aut (hb : IsConvBasis p b) {f g : ι → F} (hf : Tendsto f cofinite (𝓝 1))
    (hg : Tendsto g cofinite (𝓝 1))
    (h1 : ∀ φ : F →ₜ* F, (∀ i, φ (b i) = f i) → ∀ i, φ (g i) = b i)
    (h2 : ∀ φ : F →ₜ* F, (∀ i, φ (b i) = g i) → ∀ i, φ (f i) = b i) :
    ∃ e : F ≃ₜ* F, ∀ i, e (b i) = f i := by
  have := hb.proP.toProfin
  obtain ⟨φ, hφ⟩ := hb.exists_hom hb.proP f hf
  obtain ⟨ψ, hψ⟩ := hb.exists_hom hb.proP g hg
  have h3 : ψ.comp φ = ContinuousMonoidHom.id F := hb.hom_ext fun i => by
    change ψ (φ (b i)) = b i; rw [hφ, h2 ψ hψ]
  have h4 : φ.comp ψ = ContinuousMonoidHom.id F := hb.hom_ext fun i => by
    change φ (ψ (b i)) = b i; rw [hψ, h1 φ hφ]
  exact ⟨{ φ.toMonoidHom with
    invFun := ψ
    left_inv := DFunLike.congr_fun h3
    right_inv := DFunLike.congr_fun h4
    continuous_toFun := φ.continuous_toFun
    continuous_invFun := ψ.continuous_toFun }, hφ⟩

end Aut

variable {b : BI → F} (hb : IsConvBasis p b)

/-- The shift of the index set. -/
def shift (e : TT → ℤ) : BI ≃ BI where
  toFun := Sum.map (fun j => (j.1 + e j.2, j.2)) id
  invFun := Sum.map (fun j => (j.1 - e j.2, j.2)) id
  left_inv := by rintro (⟨n, s⟩ | j) <;> simp
  right_inv := by rintro (⟨n, s⟩ | j) <;> simp

/-- The automorphism that is defined by the element `t ∈ T`. -/
noncomputable def Sf (t : TT) : F ≃ₜ* F := (hb.exists_equiv (hb.reindex (lmul t))).choose

theorem Sf_w (t : TT) (n : ℤ) (s : TT) : Sf hb t (b (Sum.inl (n, s))) = b (Sum.inl (n, t * s)) :=
  (hb.exists_equiv (hb.reindex (lmul t))).choose_spec _
theorem Sf_a (t : TT) (m : ℕ) (s : TT) : Sf hb t (b (Sum.inr (m, s))) = b (Sum.inr (m, t * s)) :=
  (hb.exists_equiv (hb.reindex (lmul t))).choose_spec _

/-- The automorphisms `w_{n,s} ↦ w_{n+e(s),s}`. -/
noncomputable def Rf (e : TT → ℤ) : F ≃ₜ* F := (hb.exists_equiv (hb.reindex (shift e))).choose

theorem Rf_w (e : TT → ℤ) (n : ℤ) (s : TT) :
    Rf hb e (b (Sum.inl (n, s))) = b (Sum.inl (n + e s, s)) :=
  (hb.exists_equiv (hb.reindex (shift e))).choose_spec _
theorem Rf_a (e : TT → ℤ) (m : ℕ) (s : TT) : Rf hb e (b (Sum.inr (m, s))) = b (Sum.inr (m, s)) :=
  (hb.exists_equiv (hb.reindex (shift e))).choose_spec _

/-- The values of `Lf k e` on the basis. -/
def Lval (b : BI → F) (k e : TT → ℤ) : BI → F
  | Sum.inl (n, s) => if n = k s + 1 then b (Sum.inl (k s, s)) ^ e s * b (Sum.inl (n, s))
      else b (Sum.inl (n, s))
  | Sum.inr j => b (Sum.inr j)

/-- The values of `Uf e` on the basis. -/
def Uval (b : BI → F) (e : TT → ℤ) : BI → F
  | Sum.inl j => b (Sum.inl j)
  | Sum.inr (m, s) => b (Sum.inl (m + 2, s)) ^ e s * b (Sum.inr (m, s))

include hb in
omit hp in
theorem tendsto_Lval (k e : TT → ℤ) : Tendsto (Lval b k e) cofinite (𝓝 1) := by
  have := hb.proP.toProfin
  refine tendsto_of_finite fun N => ((hb.finite N).union
    (Set.finite_range fun s : TT => (Sum.inl (k s + 1, s) : BI))).subset ?_
  rintro (⟨n, s⟩ | j) hj
  · by_cases h : n = k s + 1
    · exact Or.inr ⟨s, by rw [h]⟩
    · left
      have h1 : Lval b k e (Sum.inl (n, s)) ∉ N.toSubgroup := hj
      rwa [Lval, ite_eq_right h] at h1
  · exact Or.inl hj

include hb in
omit hp in
theorem tendsto_Uval (e : TT → ℤ) : Tendsto (Uval b e) cofinite (𝓝 1) := by
  have := hb.proP.toProfin
  refine tendsto_of_finite fun N => ((hb.finite N).union (((hb.finite N).preimage
    (f := fun j : ℕ × TT => (Sum.inl ((j.1 : ℤ) + 2, j.2) : BI)) fun x _ y _ h => ?_).image
      Sum.inr)).subset ?_
  · obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    simp only [Sum.inl.injEq, Prod.mk.injEq, add_left_inj, Nat.cast_inj] at h
    rw [h.1, h.2]
  · rintro (j | ⟨m, s⟩) hj
    · exact Or.inl hj
    · by_contra h
      rw [Set.mem_union, not_or] at h
      have h1 : b (Sum.inr (m, s)) ∈ N.toSubgroup := not_not.1 h.1
      have h2 : b (Sum.inl ((m : ℤ) + 2, s)) ∈ N.toSubgroup := by
        by_contra h3; exact h.2 ⟨(m, s), h3, rfl⟩
      exact hj (mul_mem (zpow_mem h2 _) h1)

omit [TopologicalSpace F] in
theorem Lval_base (b : BI → F) (k e : TT → ℤ) (s : TT) :
    Lval b k e (Sum.inl (k s, s)) = b (Sum.inl (k s, s)) := by
  rw [Lval, ite_eq_right (by omega)]

theorem Lval_inv (k e : TT → ℤ) (φ : F →ₜ* F) (h : ∀ i, φ (b i) = Lval b k e i) (i : BI) :
    φ (Lval b k (-e) i) = b i := by
  rcases i with ⟨n, s⟩ | j
  · by_cases hn : n = k s + 1
    · rw [Lval, ite_eq_left hn, map_mul, map_zpow, h, h, Lval_base, Lval, ite_eq_left hn, Pi.neg_apply,
        zpow_neg, inv_mul_cancel_left]
    · rw [Lval, ite_eq_right hn, h, Lval, ite_eq_right hn]
  · exact h _

theorem Uval_inv (e : TT → ℤ) (φ : F →ₜ* F) (h : ∀ i, φ (b i) = Uval b e i) (i : BI) :
    φ (Uval b (-e) i) = b i := by
  rcases i with j | ⟨m, s⟩
  · exact h _
  · rw [Uval, map_mul, map_zpow, h, h, Uval, Uval, Pi.neg_apply, zpow_neg, inv_mul_cancel_left]

include hb in
theorem exists_Lf (k e : TT → ℤ) : ∃ φ : F ≃ₜ* F, ∀ i, φ (b i) = Lval b k e i :=
  hb.exists_aut (tendsto_Lval hb k e) (tendsto_Lval hb k (-e)) (Lval_inv k e) fun φ h => by
    have := Lval_inv k (-e) φ h
    rwa [neg_neg] at this

include hb in
theorem exists_Uf (e : TT → ℤ) : ∃ φ : F ≃ₜ* F, ∀ i, φ (b i) = Uval b e i :=
  hb.exists_aut (tendsto_Uval hb e) (tendsto_Uval hb (-e)) (Uval_inv e) fun φ h => by
    have := Uval_inv (-e) φ h
    rwa [neg_neg] at this

/-- The automorphisms `w_{k(s)+1,s} ↦ w_{k(s),s}^{e(s)} w_{k(s)+1,s}`. -/
noncomputable def Lf (k e : TT → ℤ) : F ≃ₜ* F := (exists_Lf hb k e).choose

theorem Lf_w (k e : TT → ℤ) (s : TT) : Lf hb k e (b (Sum.inl (k s + 1, s))) =
    b (Sum.inl (k s, s)) ^ e s * b (Sum.inl (k s + 1, s)) :=
  ((exists_Lf hb k e).choose_spec _).trans (by rw [Lval, ite_eq_left rfl])
theorem Lf_w_ne (k e : TT → ℤ) {n : ℤ} {s : TT} (h : n ≠ k s + 1) :
    Lf hb k e (b (Sum.inl (n, s))) = b (Sum.inl (n, s)) :=
  ((exists_Lf hb k e).choose_spec _).trans (by rw [Lval, ite_eq_right h])
theorem Lf_a (k e : TT → ℤ) (j : ℕ × TT) : Lf hb k e (b (Sum.inr j)) = b (Sum.inr j) :=
  (exists_Lf hb k e).choose_spec _

/-- The automorphisms `a_{m,s} ↦ w_{m+2,s}^{e(s)} a_{m,s}`. -/
noncomputable def Uf (e : TT → ℤ) : F ≃ₜ* F := (exists_Uf hb e).choose

theorem Uf_w (e : TT → ℤ) (j : ℤ × TT) : Uf hb e (b (Sum.inl j)) = b (Sum.inl j) :=
  (exists_Uf hb e).choose_spec _
theorem Uf_a (e : TT → ℤ) (m : ℕ) (s : TT) : Uf hb e (b (Sum.inr (m, s))) =
    b (Sum.inl (m + 2, s)) ^ e s * b (Sum.inr (m, s)) :=
  (exists_Uf hb e).choose_spec _

/-! ### Relations -/

theorem Sf_mul (t t' : TT) : Sf hb (t * t') = Sf hb t * Sf hb t' := hb.aut_ext fun i => by
  rcases i with ⟨n, s⟩ | ⟨m, s⟩
  · rw [aut_mul_apply, Sf_w, Sf_w, Sf_w, mul_assoc]
  · rw [aut_mul_apply, Sf_a, Sf_a, Sf_a, mul_assoc]

/-- `T` as a group of automorphisms. -/
noncomputable def SS : TT →* (F ≃ₜ* F) := MonoidHom.mk' (Sf hb) (Sf_mul hb)

theorem Rf_add (e e' : TT → ℤ) : Rf hb (e + e') = Rf hb e * Rf hb e' := hb.aut_ext fun i => by
  rcases i with ⟨n, s⟩ | ⟨m, s⟩
  · rw [aut_mul_apply, Rf_w, Rf_w, Rf_w, Pi.add_apply, add_assoc, add_comm (e s)]
  · rw [aut_mul_apply, Rf_a, Rf_a, Rf_a]

theorem Lf_add (k e e' : TT → ℤ) : Lf hb k (e + e') = Lf hb k e * Lf hb k e' :=
  hb.aut_ext fun i => by
    rcases i with ⟨n, s⟩ | j
    · by_cases h : n = k s + 1
      · subst h
        rw [aut_mul_apply, Lf_w, Lf_w, map_mul, map_zpow, Lf_w, Lf_w_ne hb k e (by omega),
          Pi.add_apply, add_comm, zpow_add, mul_assoc]
      · rw [aut_mul_apply, Lf_w_ne hb _ _ h, Lf_w_ne hb _ _ h, Lf_w_ne hb _ _ h]
    · rw [aut_mul_apply, Lf_a, Lf_a, Lf_a]

theorem Uf_add (e e' : TT → ℤ) : Uf hb (e + e') = Uf hb e * Uf hb e' := hb.aut_ext fun i => by
  rcases i with j | ⟨m, s⟩
  · rw [aut_mul_apply, Uf_w, Uf_w, Uf_w]
  · rw [aut_mul_apply, Uf_a, Uf_a, map_mul, map_zpow, Uf_w, Uf_a, Pi.add_apply, add_comm (e s),
      zpow_add, mul_assoc]

theorem inv_of_add {A : Type} [AddGroup A] {G : Type} [Group G] (f : A → G)
    (h : ∀ a b, f (a + b) = f a * f b) (a : A) : f (-a) = (f a)⁻¹ :=
  map_inv (MonoidHom.mk' (fun x : Multiplicative A => f x.toAdd) h) (Multiplicative.ofAdd a)

theorem Rf_neg (e : TT → ℤ) : Rf hb (-e) = (Rf hb e)⁻¹ := inv_of_add _ (Rf_add hb) e
theorem Lf_neg (k e : TT → ℤ) : Lf hb k (-e) = (Lf hb k e)⁻¹ := inv_of_add _ (Lf_add hb k) e
theorem Uf_neg (e : TT → ℤ) : Uf hb (-e) = (Uf hb e)⁻¹ := inv_of_add _ (Uf_add hb) e

theorem Rf_nsmul (e : TT → ℤ) (n : ℕ) : Rf hb (n • e) = Rf hb e ^ n :=
  map_pow (MonoidHom.mk' (fun x : Multiplicative (TT → ℤ) => Rf hb x.toAdd) (Rf_add hb))
    (Multiplicative.ofAdd e) n

/-- Conjugation by `T` permutes the second index. -/
theorem Sf_Rf (t : TT) (e : TT → ℤ) : Sf hb t * Rf hb (fun s => e (t * s)) = Rf hb e * Sf hb t :=
  hb.aut_ext fun i => by
    rcases i with ⟨n, s⟩ | ⟨m, s⟩
    · rw [aut_mul_apply, aut_mul_apply, Rf_w, Sf_w, Sf_w, Rf_w]
    · rw [aut_mul_apply, aut_mul_apply, Rf_a, Sf_a, Rf_a]

theorem Sf_Lf (t : TT) (e : TT → ℤ) :
    Sf hb t * Lf hb 0 (fun s => e (t * s)) = Lf hb 0 e * Sf hb t := hb.aut_ext fun i => by
  rcases i with ⟨n, s⟩ | ⟨m, s⟩
  · by_cases h : n = (0 : TT → ℤ) s + 1
    · subst h
      rw [aut_mul_apply, aut_mul_apply, Lf_w, map_mul, map_zpow, Sf_w, Sf_w]
      exact (Lf_w hb 0 e (t * s)).symm
    · rw [aut_mul_apply, aut_mul_apply, Lf_w_ne hb _ _ h, Sf_w,
        Lf_w_ne hb 0 e (s := t * s) h]
  · rw [aut_mul_apply, aut_mul_apply, Lf_a, Sf_a, Lf_a]

theorem Sf_Uf (t : TT) (e : TT → ℤ) : Sf hb t * Uf hb (fun s => e (t * s)) = Uf hb e * Sf hb t :=
  hb.aut_ext fun i => by
    rcases i with ⟨n, s⟩ | ⟨m, s⟩
    · rw [aut_mul_apply, aut_mul_apply, Uf_w, Sf_w, Uf_w]
    · rw [aut_mul_apply, aut_mul_apply, Uf_a, map_mul, map_zpow, Sf_w, Sf_a, Uf_a]

/-- Conjugation by `Rf g` shifts the first index in `Lf`. -/
theorem Rf_Lf (g e : TT → ℤ) : Rf hb g * Lf hb 0 e = Lf hb g e * Rf hb g := hb.aut_ext fun i => by
  rcases i with ⟨n, s⟩ | ⟨m, s⟩
  · by_cases h : n = (0 : TT → ℤ) s + 1
    · have h1 : n + g s = g s + 1 := by rw [h, Pi.zero_apply]; ring
      rw [aut_mul_apply, aut_mul_apply, Rf_w, h1, Lf_w, h, Lf_w, map_mul, map_zpow, Rf_w, Rf_w,
        Pi.zero_apply, zero_add, zero_add, add_comm 1]
    · rw [aut_mul_apply, aut_mul_apply, Lf_w_ne hb _ _ h, Rf_w, Lf_w_ne]
      intro h1
      exact h (by rw [Pi.zero_apply]; omega)
  · rw [aut_mul_apply, aut_mul_apply, Lf_a, Rf_a, Lf_a]

/-! ### The group `Q` -/

/-- The indicator function of `{1, ρ₁}`. -/
def e1 : TT → ℤ := fun s => if s = 1 ∨ s = r1 then 1 else 0
/-- The indicator function of `{1, ρ₂}`. -/
def e2 : TT → ℤ := fun s => if s = 1 ∨ s = r2 then 1 else 0

/-- The automorphism `R̂`. -/
noncomputable def hatR : F ≃ₜ* F := Rf hb e2
/-- The automorphism `L̂`. -/
noncomputable def hatL : F ≃ₜ* F := Lf hb 0 e2
/-- The automorphism `Û`. -/
noncomputable def hatU : F ≃ₜ* F := Uf hb e1

/-- The copy `φ T φ⁻¹` of `T`. -/
noncomputable def conjT (φ : F ≃ₜ* F) : TT →* (F ≃ₜ* F) := (MulAut.conj φ).toMonoidHom.comp (SS hb)

theorem conjT_apply (φ : F ≃ₜ* F) (t : TT) : conjT hb φ t = φ * Sf hb t * φ⁻¹ := rfl

/-- The group `Q = ⟨T, R̂TR̂⁻¹, L̂TL̂⁻¹, ÛTÛ⁻¹⟩`. -/
noncomputable def QQ : Subgroup (F ≃ₜ* F) :=
  (SS hb).range ⊔ (conjT hb (hatR hb)).range ⊔ (conjT hb (hatL hb)).range ⊔ (conjT hb (hatU hb)).range

theorem SS_le : (SS hb).range ≤ QQ hb := le_sup_left.trans (le_sup_left.trans le_sup_left)
theorem conjR_le : (conjT hb (hatR hb)).range ≤ QQ hb :=
  le_sup_right.trans (le_sup_left.trans le_sup_left)
theorem conjL_le : (conjT hb (hatL hb)).range ≤ QQ hb := le_sup_right.trans le_sup_left
theorem conjU_le : (conjT hb (hatU hb)).range ≤ QQ hb := le_sup_right

theorem Sf_mem (t : TT) : Sf hb t ∈ QQ hb := SS_le hb ⟨t, rfl⟩

theorem hatR_comm : hatR hb * Sf hb r2 * (hatR hb)⁻¹ = Sf hb r2 := by
  have h := Sf_Rf hb r2 e2
  rw [show (fun s => e2 (r2 * s)) = e2 by decide] at h
  rw [hatR, ← h, mul_inv_cancel_right]
theorem hatL_comm : hatL hb * Sf hb r2 * (hatL hb)⁻¹ = Sf hb r2 := by
  have h := Sf_Lf hb r2 e2
  rw [show (fun s => e2 (r2 * s)) = e2 by decide] at h
  rw [hatL, ← h, mul_inv_cancel_right]
theorem hatU_comm : hatU hb * Sf hb r1 * (hatU hb)⁻¹ = Sf hb r1 := by
  have h := Sf_Uf hb r1 e1
  rw [show (fun s => e1 (r1 * s)) = e1 by decide] at h
  rw [hatU, ← h, mul_inv_cancel_right]

theorem conj_involutions (q t : TT) (hq : q = r1 ∨ q = r2 ∨ q = r3) (ht : t = r1 ∨ t = r2 ∨ t = r3) :
    ∃ g : TT, t = g * q * g⁻¹ := by
  rcases hq with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> decide

theorem TT_cases (t : TT) : t = r3 * r3 ∨ t = r1 ∨ t = r2 ∨ t = r3 ∨ t = r1 * r2 ∨ t = r2 * r1 := by
  revert t; decide

/-- The normal closure of an involution in `T` is `T`. -/
theorem eq_top_of_mem {N : Subgroup TT} (hN : N.Normal) {q : TT} (hq : q = r1 ∨ q = r2 ∨ q = r3)
    (h : q ∈ N) (t : TT) : t ∈ N := by
  have key : ∀ t, (t = r1 ∨ t = r2 ∨ t = r3) → t ∈ N := fun t ht => by
    obtain ⟨g, rfl⟩ := conj_involutions q t hq ht
    exact hN.conj_mem q h g
  have h1 := key r1 (Or.inl rfl)
  have h2 := key r2 (Or.inr (Or.inl rfl))
  have h3 := key r3 (Or.inr (Or.inr rfl))
  rcases TT_cases t with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [mul_mem h3 h3, h1, h2, h3, mul_mem h1 h2, mul_mem h2 h1]

theorem conj_mem_map {G : Type} [Group G] {Q : Subgroup G} {N : Subgroup Q} (hN : N.Normal) {g n : G}
    (hg : g ∈ Q) (hn : n ∈ N.map Q.subtype) : g * n * g⁻¹ ∈ N.map Q.subtype := by
  obtain ⟨n, hn, rfl⟩ := hn
  exact ⟨⟨g, hg⟩ * n * ⟨g, hg⟩⁻¹, hN.conj_mem n hn _, rfl⟩

/-- **Lemma 7(a)**: a normal subgroup of `Q` that contains `ρ₃` is equal to `Q`. -/
theorem lemma7a {N : Subgroup (QQ hb)} [hN : N.Normal] (h : ⟨Sf hb r3, Sf_mem hb r3⟩ ∈ N) : N = ⊤ := by
  let N' : Subgroup (F ≃ₜ* F) := N.map (QQ hb).subtype
  have hconj : ∀ g ∈ QQ hb, ∀ n ∈ N', g * n * g⁻¹ ∈ N' := fun _ hg _ hn => conj_mem_map hN hg hn
  have key : ∀ (f : TT →* (F ≃ₜ* F)) (_ : f.range ≤ QQ hb) (q : TT) (_ : q = r1 ∨ q = r2 ∨ q = r3)
      (_ : f q ∈ N'), f.range ≤ N' := by
    rintro f hf q hq hfq _ ⟨t, rfl⟩
    refine eq_top_of_mem (N := N'.comap f) ⟨fun n hn g => ?_⟩ hq hfq t
    rw [Subgroup.mem_comap, map_mul, map_mul, map_inv]
    exact hconj _ (hf ⟨g, rfl⟩) _ hn
  have hS : (SS hb).range ≤ N' := key _ (SS_le hb) r3 (Or.inr (Or.inr rfl)) ⟨_, h, rfl⟩
  have hQ : QQ hb ≤ N' := by
    refine sup_le (sup_le (sup_le hS ?_) ?_) ?_
    · refine key _ (conjR_le hb) r2 (Or.inr (Or.inl rfl)) ?_
      rw [conjT_apply, hatR_comm]; exact hS ⟨r2, rfl⟩
    · refine key _ (conjL_le hb) r2 (Or.inr (Or.inl rfl)) ?_
      rw [conjT_apply, hatL_comm]; exact hS ⟨r2, rfl⟩
    · refine key _ (conjU_le hb) r1 (Or.inl rfl) ?_
      rw [conjT_apply, hatU_comm]; exact hS ⟨r1, rfl⟩
  refine (Subgroup.eq_top_iff' _).2 fun q => ?_
  obtain ⟨n, hn, h2⟩ := hQ q.2
  have : n = q := Subtype.ext h2
  exact this ▸ hn

/-- The function `e1(s) - e1(ρ₃ s)`. -/
def f1 : TT → ℤ := e1 + -fun s => e1 (r3 * s)
/-- The function `e2(s) - e2(ρ₃ s)`. -/
def f2 : TT → ℤ := e2 + -fun s => e2 (r3 * s)

/-- The automorphism `r`. -/
theorem r_eq : hatR hb * Sf hb r3 * (hatR hb)⁻¹ * (Sf hb r3)⁻¹ = Rf hb f2 := by
  have h := Sf_Rf hb r3 (fun s => e2 (r3 * s))
  rw [show (fun s => e2 (r3 * (r3 * s))) = e2 by decide] at h
  rw [f2, Rf_add, Rf_neg, mul_assoc, mul_assoc, hatR]
  congr 1
  rw [← mul_inv_rev, h, mul_inv_rev, mul_inv_cancel_left]
/-- The automorphism `l`. -/
theorem l_eq : hatL hb * Sf hb r3 * (hatL hb)⁻¹ * (Sf hb r3)⁻¹ = Lf hb 0 f2 := by
  have h := Sf_Lf hb r3 (fun s => e2 (r3 * s))
  rw [show (fun s => e2 (r3 * (r3 * s))) = e2 by decide] at h
  rw [f2, Lf_add, Lf_neg, mul_assoc, mul_assoc, hatL]
  congr 1
  rw [← mul_inv_rev, h, mul_inv_rev, mul_inv_cancel_left]
/-- The automorphism `u`. -/
theorem u_eq : hatU hb * Sf hb r3 * (hatU hb)⁻¹ * (Sf hb r3)⁻¹ = Uf hb f1 := by
  have h := Sf_Uf hb r3 (fun s => e1 (r3 * s))
  rw [show (fun s => e1 (r3 * (r3 * s))) = e1 by decide] at h
  rw [f1, Uf_add, Uf_neg, mul_assoc, mul_assoc, hatU]
  congr 1
  rw [← mul_inv_rev, h, mul_inv_rev, mul_inv_cancel_left]

theorem f_cases (s : TT) : f1 s = 0 ∨ f2 s = 0 ∨ f2 s = -1 ∨ (s = 1 ∧ f1 s = 1 ∧ f2 s = 1) := by
  revert s; decide

/-- The commutator `[u⁻¹, l_m]`, where `l_m = r^m l r^{-m}`. -/
noncomputable def commUL (M : ℕ) : F ≃ₜ* F :=
  (Uf hb f1)⁻¹ * Lf hb (M • f2) f2 * Uf hb f1 * (Lf hb (M • f2) f2)⁻¹

theorem commUL_w (M : ℕ) (j : ℤ × TT) : commUL hb M (b (Sum.inl j)) = b (Sum.inl j) := by
  obtain ⟨n, s⟩ := j
  have h1 : Uf hb f1 ((Lf hb (M • f2) f2)⁻¹ (b (Sum.inl (n, s)))) =
      (Lf hb (M • f2) f2)⁻¹ (b (Sum.inl (n, s))) := by
    rw [← Lf_neg]
    by_cases h : n = (M • f2) s + 1
    · subst h; rw [Lf_w, map_mul, map_zpow, Uf_w, Uf_w]
    · rw [Lf_w_ne hb _ _ h, Uf_w]
  rw [commUL, aut_mul_apply, aut_mul_apply, aut_mul_apply, h1, ← aut_mul_apply (Lf hb (M • f2) f2),
    mul_inv_cancel, aut_one_apply, ← Uf_neg, Uf_w]

theorem commUL_a (M : ℕ) (k : ℕ) (s : TT) : commUL hb M (b (Sum.inr (k, s))) =
    (if s = 1 ∧ k + 1 = M then b (Sum.inl (M, 1)) else 1) * b (Sum.inr (k, s)) := by
  rw [commUL, aut_mul_apply, aut_mul_apply, aut_mul_apply, ← Lf_neg, Lf_a, Uf_a, map_mul, map_zpow,
    Lf_a, map_mul, map_zpow, ← Uf_neg, Uf_a, Pi.neg_apply]
  by_cases hk : ((k : ℤ) + 2 = (M • f2) s + 1)
  · rcases f_cases s with h | h | h | ⟨rfl, h, h'⟩
    · have hn : ¬(s = 1 ∧ k + 1 = M) := fun h1 => by
        rw [h1.1] at h; exact absurd h (by decide)
      rw [h, zpow_zero, neg_zero, zpow_zero, ite_eq_right hn, one_mul, one_mul]
    · exfalso
      rw [Pi.smul_apply, h, smul_zero] at hk
      omega
    · exfalso
      rw [Pi.smul_apply, h, nsmul_eq_mul] at hk
      omega
    · have hM : k + 1 = M := by
        rw [Pi.smul_apply, h', nsmul_eq_mul] at hk
        omega
      rw [ite_eq_left ⟨rfl, hM⟩, h, hk, zpow_one, Lf_w, map_mul, map_zpow, Uf_w, Uf_w, h', zpow_one,
        Pi.smul_apply, h', nsmul_eq_mul, mul_one, mul_assoc, zpow_neg, zpow_one, mul_inv_cancel_left]
  · have hn : ¬(s = 1 ∧ k + 1 = M) := fun h1 => hk (by
      rw [h1.1, ← h1.2, Pi.smul_apply, show f2 1 = 1 by decide, nsmul_eq_mul]; push_cast; ring)
    rw [Lf_w_ne hb _ _ hk, Uf_w, ite_eq_right hn, zpow_neg, mul_inv_cancel_left, one_mul]

/-- **Lemma 7(b)**: the group `Q` contains the automorphism `τ_m` that maps `a_{m,1}` to `X a_{m,1}`,
where `X = w_{0,1}`, and fixes all other members of the basis. -/
theorem lemma7b (m : ℕ) : ∃ τ ∈ QQ hb, (∀ j, τ (b (Sum.inl j)) = b (Sum.inl j)) ∧
    ∀ k s, τ (b (Sum.inr (k, s))) =
      (if s = 1 ∧ k = m then b (Sum.inl (0, 1)) else 1) * b (Sum.inr (k, s)) := by
  have hr : Rf hb f2 ∈ QQ hb := by
    rw [← r_eq]
    exact mul_mem (conjR_le hb ⟨r3, rfl⟩) (inv_mem (Sf_mem hb r3))
  have hl : Lf hb 0 f2 ∈ QQ hb := by
    rw [← l_eq]
    exact mul_mem (conjL_le hb ⟨r3, rfl⟩) (inv_mem (Sf_mem hb r3))
  have hu : Uf hb f1 ∈ QQ hb := by
    rw [← u_eq]
    exact mul_mem (conjU_le hb ⟨r3, rfl⟩) (inv_mem (Sf_mem hb r3))
  have hlm : Lf hb ((m + 1) • f2) f2 ∈ QQ hb := by
    have h1 := Rf_Lf hb ((m + 1) • f2) f2
    rw [eq_mul_inv_of_mul_eq h1.symm, Rf_nsmul]
    exact mul_mem (mul_mem (pow_mem hr _) hl) (inv_mem (pow_mem hr _))
  have hRw : ∀ j : ℤ × TT, (Rf hb ((m + 1) • f2))⁻¹ (Rf hb ((m + 1) • f2) (b (Sum.inl j))) =
      b (Sum.inl j) := fun j => by
    rw [← aut_mul_apply, inv_mul_cancel, aut_one_apply]
  refine ⟨(Rf hb ((m + 1) • f2))⁻¹ * commUL hb (m + 1) * Rf hb ((m + 1) • f2), ?_, fun j => ?_,
    fun k s => ?_⟩
  · have h1 : Rf hb ((m + 1) • f2) ∈ QQ hb := by rw [Rf_nsmul]; exact pow_mem hr _
    exact mul_mem (mul_mem (inv_mem h1)
      (mul_mem (mul_mem (mul_mem (inv_mem hu) hlm) hu) (inv_mem hlm))) h1
  · obtain ⟨n, s⟩ := j
    have h1 := hRw (n, s)
    rw [aut_mul_apply, aut_mul_apply]
    rw [Rf_w] at h1 ⊢
    rw [commUL_w, h1]
  · rw [aut_mul_apply, aut_mul_apply, Rf_a, commUL_a, map_mul, ← Rf_neg, Rf_a]
    congr 1
    by_cases h : s = 1 ∧ k = m
    · rw [ite_eq_left h, ite_eq_left ⟨h.1, by rw [h.2]⟩, Rf_w, Pi.neg_apply, Pi.smul_apply,
        show f2 1 = 1 by decide, nsmul_eq_mul, mul_one, add_neg_cancel]
    · rw [ite_eq_right h, ite_eq_right fun h1 => h ⟨h1.1, Nat.succ_injective h1.2⟩, map_one]

end InnerAutomorphismsNotClosed
