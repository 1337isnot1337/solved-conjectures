import Conjectures.PlateauedFourierRank.Plateaued

/-!
# Affine spaces of bent functions (Section 7 of the proof)

An affine space `b + A` of bent functions on `𝔽₂^{2m}` has `dim A ≤ 2^{m+1} - 1`, and this is
attained by a triangular Maiorana–McFarland family.
-/


open Module Finset Matrix

noncomputable section

open Classical

namespace PlateauedFourierRank

/-- The Walsh transform `W_F(u) = ∑_v (-1)^{F(v) + u·v}` of a Boolean function. -/
def walshF {n : ℕ} (F : Cube n → ZMod 2) (u : Cube n) : ℤ := ∑ v, (-1) ^ (F v + u ⬝ᵥ v).val

/-- `F : 𝔽₂^{2m} → 𝔽₂` is bent: every Walsh value has magnitude `2^m`. -/
def IsBent (m : ℕ) (F : Cube (2 * m) → ZMod 2) : Prop := ∀ u, |walshF F u| = 2 ^ m

section General

variable {X : Type} [AddCommGroup X] [Module (ZMod 2) X] [Fintype X]

/-- Walsh transform against an arbitrary linear functional. -/
def genWalsh (F : X → ZMod 2) (ℓ : Dual (ZMod 2) X) : ℤ := ∑ v, sgn (F v + ℓ v)

/-- The affine functions `v ↦ ℓ v + c`. -/
def affMap : (Dual (ZMod 2) X × ZMod 2) →ₗ[ZMod 2] (X → ZMod 2) where
  toFun p v := p.1 v + p.2
  map_add' p q := by funext v; simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, Pi.add_apply]; ring
  map_smul' c p := by
    funext v; simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]; ring

theorem genWalsh_add_aff (F : X → ZMod 2) (ℓ0 ℓ : Dual (ZMod 2) X) (c : ZMod 2) :
    genWalsh (F + affMap (ℓ0, c)) ℓ = sgn c * genWalsh F (ℓ0 + ℓ) := by
  unfold genWalsh
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  have : (F + affMap (ℓ0, c)) v + ℓ v = (F v + (ℓ0 + ℓ) v) + c := by
    simp only [Pi.add_apply, affMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]; ring
  rw [this, sgn_add]; ring

/-- Evaluation at a point, as a functional on a space of functions. -/
def evalAt (A' : Submodule (ZMod 2) (X → ZMod 2)) (x : X) : Dual (ZMod 2) A' where
  toFun g := (g : X → ZMod 2) x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Bound for affine spaces of bent functions, general form.** If `b + g` has all Walsh values
of magnitude `2^m` for every `g ∈ A`, then `dim A ≤ 2^{m+1} - 1`. -/
theorem bent_dim_le_general (m : ℕ) (b : X → ZMod 2) (A : Submodule (ZMod 2) (X → ZMod 2))
    (hA : ∀ g ∈ A, ∀ ℓ, |genWalsh (b + g) ℓ| = 2 ^ m) :
    finrank (ZMod 2) A ≤ 2 ^ (m + 1) - 1 := by
  set A' := A ⊔ LinearMap.range (affMap (X := X))
  have hA' : ∀ g ∈ A', |genWalsh (b + g) 0| = 2 ^ m := by
    intro g hg
    obtain ⟨g0, hg0, z, hz, rfl⟩ := Submodule.mem_sup.mp hg
    obtain ⟨⟨ℓ0, c⟩, rfl⟩ := hz
    rw [← add_assoc, genWalsh_add_aff, abs_mul, add_zero, hA g0 hg0]
    rcases sgn_pm c with h | h <;> rw [h] <;> simp
  set G := Dual (ZMod 2) A'
  set a : G → ℤ := fun ξ => ∑ x ∈ univ.filter (fun x => evalAt A' x = ξ), sgn (b x)
  have hspec : ∀ φ : Dual (ZMod 2) G, spec a φ = ∑ x, sgn (b x) * sgn (φ (evalAt A' x)) := by
    intro φ
    unfold spec
    simp only [a]
    simp_rw [Finset.sum_mul]
    rw [← Finset.sum_fiberwise (s := (univ : Finset X)) (g := evalAt A')]
    refine Finset.sum_congr rfl (fun ξ _ => Finset.sum_congr rfl (fun x hx => ?_))
    simp only [Finset.mem_filter] at hx
    rw [hx.2]
  have hsign : IsSign (2 ^ m) a := by
    intro φ
    obtain ⟨g, rfl⟩ := (Module.evalEquiv (ZMod 2) A').surjective φ
    rw [hspec]
    have h := hA' g.1 g.2
    have e : ∑ x, sgn (b x) * sgn ((Module.evalEquiv (ZMod 2) A') g (evalAt A' x)) = genWalsh (b + g.1) 0 := by
      unfold genWalsh
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← sgn_add]
      simp [evalAt, Module.evalEquiv]
    rw [e]
    rcases abs_cases (genWalsh (b + g.1) 0) with ⟨h1, _⟩ | ⟨h1, _⟩
    · left; push_cast; linarith
    · right; push_cast; linarith
  -- the evaluation functionals are distinct and span
  have hlin : ∀ ℓ : Dual (ZMod 2) X, (⇑ℓ : X → ZMod 2) ∈ A' := by
    intro ℓ
    apply Submodule.mem_sup_right
    exact ⟨(ℓ, 0), by funext v; simp [affMap]⟩
  have hinj : Function.Injective (evalAt A') := by
    intro x y hxy
    by_contra hne
    obtain ⟨ℓ, hℓ⟩ := exists_dual_eq_one (sub_ne_zero.mpr hne)
    have : ℓ x = ℓ y := congrArg (fun ξ : G => ξ ⟨ℓ, hlin ℓ⟩) hxy
    rw [map_sub, this, sub_self] at hℓ
    exact zero_ne_one hℓ
  have hval : ∀ x, a (evalAt A' x) = sgn (b x) := by
    intro x
    simp only [a]
    rw [Finset.sum_eq_single x]
    · intro y hy hyx
      simp only [Finset.mem_filter] at hy
      exact absurd (hinj hy.2) hyx
    · intro h; simp at h
  have hrange : ∀ x, evalAt A' x ∈ supp a := fun x => by
    rw [mem_supp, hval]; exact sgn_ne_zero _
  have hspan : Spans a := by
    by_contra hne
    obtain ⟨ψ, hψ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    obtain ⟨g, rfl⟩ := (Module.evalEquiv (ZMod 2) A').surjective ψ
    apply hψ
    have hg : g = 0 := by
      apply Subtype.ext
      funext x
      have := hle (Submodule.subset_span (hrange x))
      rw [LinearMap.mem_ker, Module.evalEquiv_apply, Dual.eval_apply] at this
      exact this
    rw [hg, map_zero]
  have hmain := mainStmt m G a hsign (evalAt A' 0)
  rw [hval] at hmain
  rw [sgn_natAbs] at hmain
  have h1 := finrank_span_le_affdim_add_one (supp a : Set G) ⟨_, hrange 0⟩
  unfold Spans at hspan
  rw [hspan, finrank_top] at h1
  unfold affdim at hmain
  have h2 : finrank (ZMod 2) G = finrank (ZMod 2) A' := Subspace.dual_finrank_eq
  have h3 : finrank (ZMod 2) A ≤ finrank (ZMod 2) A' := Submodule.finrank_mono le_sup_left
  have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  omega

theorem genWalsh_comp {Y : Type} [AddCommGroup Y] [Module (ZMod 2) Y] [Fintype Y]
    (e : Y ≃ₗ[ZMod 2] X) (F : X → ZMod 2) (ℓ : Dual (ZMod 2) Y) :
    genWalsh (F ∘ e) ℓ = genWalsh F (ℓ ∘ₗ e.symm.toLinearMap) := by
  unfold genWalsh
  exact Fintype.sum_equiv e.toEquiv _ _ (fun v => by simp)

end General

/-! ### The theorem on `𝔽₂^{2m}` -/

theorem walshF_eq_genWalsh {n : ℕ} (F : Cube n → ZMod 2) (u : Cube n) :
    walshF F u = genWalsh F (dotL u) := by
  unfold walshF genWalsh
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [sgn_eq_pow, dotL_apply, dotProduct_comm]

theorem isBent_iff {m : ℕ} (F : Cube (2 * m) → ZMod 2) :
    IsBent m F ↔ ∀ ℓ, |genWalsh F ℓ| = 2 ^ m :=
  ⟨fun h ℓ => by rw [dual_eq_dotL ℓ, ← walshF_eq_genWalsh]; exact h _,
   fun h u => by rw [walshF_eq_genWalsh]; exact h _⟩

/-! ### Theorem (c), upper bound -/

/-- **Affine spaces of bent functions.** If `b + A` is an affine space of Boolean functions on
`𝔽₂^{2m}` (with `A` a linear space of functions) all of whose members are bent, then
`dim A ≤ 2^{m+1} - 1`. -/
theorem bent_affine_dim_le (m : ℕ) (b : Cube (2 * m) → ZMod 2)
    (A : Submodule (ZMod 2) (Cube (2 * m) → ZMod 2)) (hA : ∀ g ∈ A, IsBent m (b + g)) :
    finrank (ZMod 2) A ≤ 2 ^ (m + 1) - 1 :=
  bent_dim_le_general m b A (fun g hg => (isBent_iff _).mp (hA g hg))

/-! ### Theorem (c), the triangular Maiorana–McFarland family -/

/-- Restriction of `y ∈ 𝔽₂^m` to its first `i` coordinates. -/
def pre {m : ℕ} (i : Fin m) : Cube m →ₗ[ZMod 2] Cube i.val :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) (Fin.castLE i.isLt.le)

/-- Parameters `(B, (G_i)_i)` with `G_i` a function of `(y_1, …, y_{i-1})`. -/
abbrev MMParam (m : ℕ) := (Cube m → ZMod 2) × ((i : Fin m) → (Cube i.val → ZMod 2))

/-- `(B, G) ↦ ((x, y) ↦ B(y) + ∑_i x_i G_i(y_1, …, y_{i-1}))`. -/
def mmMap (m : ℕ) : MMParam m →ₗ[ZMod 2] (Cube m × Cube m → ZMod 2) where
  toFun p xy := p.1 xy.2 + ∑ i, xy.1 i * p.2 i (pre i xy.2)
  map_add' p q := by
    funext xy
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
  map_smul' c p := by
    funext xy
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)

/-- The base function `(x, y) ↦ x · y`. -/
def mmBase (m : ℕ) : Cube m × Cube m → ZMod 2 := fun xy => xy.1 ⬝ᵥ xy.2

/-- The triangular permutation `y ↦ y + (G_i(y_1, …, y_{i-1}))_i`. -/
def piv {m : ℕ} (p : MMParam m) (y : Cube m) : Cube m := y + fun i => p.2 i (pre i y)

theorem mm_eq {m : ℕ} (p : MMParam m) (x y : Cube m) :
    (mmBase m + mmMap m p) (x, y) = x ⬝ᵥ piv p y + p.1 y := by
  simp only [Pi.add_apply, mmBase, mmMap, LinearMap.coe_mk, AddHom.coe_mk, piv, dotProduct_add]
  simp only [dotProduct]; ring

theorem piv_injective {m : ℕ} (p : MMParam m) : Function.Injective (piv p) := by
  intro y y' h
  have key : ∀ k, ∀ i : Fin m, i.val = k → y i = y' i := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k IH =>
    intro i hi
    have hpre : pre i y = pre i y' := by
      funext j
      simp only [pre, LinearMap.funLeft_apply]
      exact IH _ (by rw [← hi]; simp) _ rfl
    have := congrFun h i
    simp only [piv, Pi.add_apply, hpre] at this
    exact add_right_cancel this
  funext i; exact key _ i rfl

theorem mm_bent {m : ℕ} (p : MMParam m) (ℓ : Dual (ZMod 2) (Cube m × Cube m)) :
    |genWalsh (mmBase m + mmMap m p) ℓ| = 2 ^ m := by
  set ℓ1 := ℓ ∘ₗ LinearMap.inl (ZMod 2) (Cube m) (Cube m)
  set ℓ2 := ℓ ∘ₗ LinearMap.inr (ZMod 2) (Cube m) (Cube m)
  set u := fun i => ℓ1 (fun j => if i = j then 1 else 0)
  have hℓ1 : ℓ1 = dotL u := dual_eq_dotL ℓ1
  have hℓ : ∀ x y, ℓ (x, y) = x ⬝ᵥ u + ℓ2 y := by
    intro x y
    have : (x, y) = LinearMap.inl (ZMod 2) (Cube m) (Cube m) x + LinearMap.inr (ZMod 2) (Cube m) (Cube m) y := by
      simp
    rw [this, map_add]
    have h1 : ℓ (LinearMap.inl (ZMod 2) (Cube m) (Cube m) x) = ℓ1 x := rfl
    rw [h1, hℓ1, dotL_apply]; rfl
  obtain ⟨ys, hys⟩ := Finite.surjective_of_injective (piv_injective p) u
  have hW : genWalsh (mmBase m + mmMap m p) ℓ = 2 ^ m * sgn (p.1 ys + ℓ2 ys) := by
    unfold genWalsh
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have inner : ∀ y : Cube m, ∑ x : Cube m, sgn ((mmBase m + mmMap m p) (x, y) + ℓ (x, y)) =
        sgn (p.1 y + ℓ2 y) * (if piv p y + u = 0 then (2 : ℤ) ^ m else 0) := by
      intro y
      rw [← sum_sgn_dot, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [mm_eq, hℓ, ← sgn_add, dotProduct_add]
      congr 1; ring
    simp_rw [inner]
    rw [Finset.sum_eq_single ys]
    · rw [ite_eq_left (by rw [hys]; exact add_self' u)]; ring
    · intro y _ hy
      rw [ite_eq_right]; · ring
      intro h
      exact hy (piv_injective p (by rw [hys]; exact eq_of_add_eq_zero' h))
    · simp
  rw [hW, abs_mul]
  rcases sgn_pm (p.1 ys + ℓ2 ys) with h | h <;> rw [h] <;> simp

theorem mmMap_injective (m : ℕ) : Function.Injective (mmMap m) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  have hB : ∀ y, p.1 y = 0 := by
    intro y
    have := congrFun hp (0, y)
    simpa [mmMap] using this
  refine Prod.ext (funext hB) ?_
  funext i z
  obtain ⟨y, rfl⟩ := LinearMap.funLeft_surjective_of_injective (ZMod 2) (ZMod 2) _
    (Fin.castLE_injective i.isLt.le) z
  have := congrFun hp (Pi.single i 1, y)
  simp only [mmMap, LinearMap.coe_mk, AddHom.coe_mk, hB, zero_add, Pi.zero_apply] at this
  rw [Finset.sum_eq_single i] at this
  · simpa [pre] using this
  · intro j _ hj; simp [hj]
  · simp

theorem sum_two_pow_fin (m : ℕ) : ∑ i : Fin m, 2 ^ (i : ℕ) + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [pow_succ]; omega

theorem finrank_MMParam (m : ℕ) : finrank (ZMod 2) (MMParam m) = 2 ^ (m + 1) - 1 := by
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_pi_fintype]
  simp only [Module.finrank_fintype_fun_eq_card, card_cube]
  have := sum_two_pow_fin m
  rw [pow_succ]; omega

/-- **Sharpness of the bent bound.** For every `m` there is an affine space `b + A` of bent
functions on `𝔽₂^{2m}` with `dim A = 2^{m+1} - 1`. -/
theorem bent_affine_dim_sharp (m : ℕ) :
    ∃ (b : Cube (2 * m) → ZMod 2) (A : Submodule (ZMod 2) (Cube (2 * m) → ZMod 2)),
      (∀ g ∈ A, IsBent m (b + g)) ∧ finrank (ZMod 2) A = 2 ^ (m + 1) - 1 := by
  let e : Cube (2 * m) ≃ₗ[ZMod 2] (Cube m × Cube m) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_prod]; simp; ring)
  let P : (Cube m × Cube m → ZMod 2) →ₗ[ZMod 2] (Cube (2 * m) → ZMod 2) :=
    LinearMap.funLeft (ZMod 2) (ZMod 2) e
  have hP : Function.Injective P :=
    LinearMap.funLeft_injective_of_surjective (ZMod 2) (ZMod 2) _ e.surjective
  refine ⟨P (mmBase m), (LinearMap.range (mmMap m)).map P, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, ⟨p, rfl⟩, rfl⟩ := Submodule.mem_map.mp hg
    rw [← map_add, isBent_iff]
    intro ℓ
    have : P (mmBase m + mmMap m p) = (mmBase m + mmMap m p) ∘ e := rfl
    rw [this, genWalsh_comp]
    exact mm_bent p _
  · rw [← (Submodule.equivMapOfInjective P hP _).finrank_eq,
      LinearMap.finrank_range_of_inj (mmMap_injective m), finrank_MMParam]

end PlateauedFourierRank
