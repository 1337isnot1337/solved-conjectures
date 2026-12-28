import Conjectures.GorensteinHilbertMinima.CyclicAlgebra
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The numerical conditions for a drop

Let `V` be a subspace of a finite-dimensional commutative algebra `A` and let `φ` be a linear
functional such that `φ (a * b)` is a nondegenerate pairing of `V ^ l` and `V ^ (e - l)` for all
`l ≤ e`. This is the situation of a Gorenstein algebra with `V` its component of degree one.
If the dimension of `V ^ j` is smaller than that of `V ^ i`, a subspace `W` of `V ^ i` for which
`dim W - dim (V ^ (j - i) * W)` is largest has square zero, and multiplication by `V` does not
lower dimensions in the first degrees of the quotient by its annihilator.
-/

namespace GorensteinHilbertMinima

open Module Submodule

universe u

variable {k : Type u} [Field k]

section General

variable {A : Type*} [CommRing A] [Algebra k A] [Module.Finite k A]

/-- The members of `X` that pair to zero with `Y`. -/
def rad (φ : A →ₗ[k] k) (X Y : Submodule k A) : Submodule k A where
  carrier := {x | x ∈ X ∧ ∀ y ∈ Y, φ (x * y) = 0}
  zero_mem' := ⟨X.zero_mem, fun y _ ↦ by rw [zero_mul, map_zero]⟩
  add_mem' := fun {a b} ha hb ↦ ⟨X.add_mem ha.1 hb.1, fun y hy ↦ by
    rw [add_mul, map_add, ha.2 y hy, hb.2 y hy, add_zero]⟩
  smul_mem' := fun c a ha ↦ ⟨X.smul_mem c ha.1, fun y hy ↦ by
    rw [smul_mul_assoc, map_smul, ha.2 y hy, smul_zero]⟩

omit [Module.Finite k A] in
lemma mem_rad {φ : A →ₗ[k] k} {X Y : Submodule k A} {x : A} :
    x ∈ rad φ X Y ↔ x ∈ X ∧ ∀ y ∈ Y, φ (x * y) = 0 := Iff.rfl

omit [Module.Finite k A] in
lemma rad_le (φ : A →ₗ[k] k) (X Y : Submodule k A) : rad φ X Y ≤ X := fun _ h ↦ h.1

lemma finrank_flip {X Y : Type*} [AddCommGroup X] [Module k X] [Module.Finite k X]
    [AddCommGroup Y] [Module k Y] [Module.Finite k Y] (β : X →ₗ[k] Y →ₗ[k] k) :
    finrank k (LinearMap.range β.flip) = finrank k (LinearMap.range β) := by
  have h : β.flip = β.dualMap ∘ₗ (evalEquiv k Y).toLinearMap := by
    ext y x
    simp
  rw [h, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    LinearMap.finrank_range_dualMap_eq_finrank_range]

/-- The two radicals of a pairing have the same codimension. -/
lemma finrank_rad (φ : A →ₗ[k] k) (X Y : Submodule k A) :
    finrank k X + finrank k (rad φ Y X) = finrank k Y + finrank k (rad φ X Y) := by
  let β : X →ₗ[k] Y →ₗ[k] k :=
    ((LinearMap.mul k A).compr₂ φ).compl₁₂ X.subtype Y.subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker β
  have h2 := LinearMap.finrank_range_add_finrank_ker β.flip
  have h3 : (LinearMap.ker β).map X.subtype = rad φ X Y := by
    ext x
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, fun y hy ↦ LinearMap.congr_fun (LinearMap.mem_ker.1 hx) ⟨y, hy⟩⟩
    · rintro ⟨hx, h⟩
      exact ⟨⟨x, hx⟩, LinearMap.mem_ker.2 (LinearMap.ext fun y ↦ h y y.2), rfl⟩
  have h4 : (LinearMap.ker β.flip).map Y.subtype = rad φ Y X := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.2, fun x hx ↦ ?_⟩
      rw [mul_comm]
      exact LinearMap.congr_fun (LinearMap.mem_ker.1 hy) ⟨x, hx⟩
    · rintro ⟨hx, h⟩
      refine ⟨⟨x, hx⟩, LinearMap.mem_ker.2 (LinearMap.ext fun y ↦ ?_), rfl⟩
      have := h y y.2
      rwa [mul_comm] at this
  rw [← h3, ← h4, finrank_map_subtype_eq, finrank_map_subtype_eq]
  rw [finrank_flip] at h2
  omega

/-- The dimension of a sum with an image. -/
lemma finrank_sup_map {X Y : Type*} [AddCommGroup X] [Module k X] [Module.Finite k X]
    [AddCommGroup Y] [Module k Y] [Module.Finite k Y] (f : X →ₗ[k] Y) (S : Submodule k Y)
    (U : Submodule k X) :
    finrank k (S ⊔ U.map f : Submodule k Y) + finrank k (U ⊓ S.comap f : Submodule k X)
      = finrank k S + finrank k U := by
  have h1 := finrank_map_add_inf (S ⊔ U.map f) S.mkQ
  have h2 := finrank_map_add_inf U (S.mkQ ∘ₗ f)
  rw [LinearMap.ker_comp, ker_mkQ, Submodule.map_comp] at h2
  rw [ker_mkQ, Submodule.map_sup, mkQ_map_self, bot_sup_eq, inf_eq_right.2 le_sup_left] at h1
  omega

end General

section Multipliers

variable {B : Type*} [CommRing B] [Algebra k B] [Module.Finite k B] {V : Submodule k B}

omit [Module.Finite k B] in
lemma span_singleton_mul_eq_map (a : B) (U : Submodule k B) :
    span k {a} * U = U.map (LinearMap.mulLeft k a) := by
  ext x
  rw [mem_span_singleton_mul]
  rfl

/-- If `V` lowers the dimensions of all subspaces of `U` by at most that of `U`,
then `dim (R * V * U) ≤ dim (R * U)`. -/
lemma finrank_mul_mul_le {U : Submodule k B}
    (h : ∀ U' ≤ U, finrank k (V * U : Submodule k B) + finrank k U'
      ≤ finrank k (V * U' : Submodule k B) + finrank k U) (R : Submodule k B) :
    finrank k (R * (V * U) : Submodule k B) ≤ finrank k (R * U : Submodule k B) := by
  classical
  obtain ⟨s, rfl⟩ : R.FG := FG.of_finite
  induction s using Finset.induction with
  | empty =>
    have h0 : span k ((∅ : Finset B) : Set B) = ⊥ := by rw [Finset.coe_empty, span_empty]
    rw [h0, Submodule.bot_mul, Submodule.bot_mul]
  | insert a s _ ih =>
    rw [Finset.coe_insert, span_insert, sup_comm, Submodule.sup_mul, Submodule.sup_mul,
      span_singleton_mul_eq_map, span_singleton_mul_eq_map]
    set R' := span k (s : Set B)
    have h1 := finrank_sup_map (LinearMap.mulLeft k a) (R' * U) U
    have h2 := finrank_sup_map (LinearMap.mulLeft k a) (R' * (V * U)) (V * U)
    have h3 := h _ (inf_le_left : U ⊓ (R' * U).comap (LinearMap.mulLeft k a) ≤ U)
    have h4 : V * (U ⊓ (R' * U).comap (LinearMap.mulLeft k a))
        ≤ V * U ⊓ (R' * (V * U)).comap (LinearMap.mulLeft k a) := by
      rw [mul_le]
      intro v hv u hu
      refine ⟨mul_mem_mul hv hu.1, ?_⟩
      have h5 : a * u ∈ R' * U := hu.2
      change a * (v * u) ∈ R' * (V * U)
      rw [mul_left_comm a v u, mul_left_comm R' V U]
      exact mul_mem_mul hv h5
    have h5 := finrank_mono (R := k) h4
    omega

/-- A subspace on which a bounded function is largest, of least dimension among these. -/
lemma exists_extremal (P : Submodule k B) (f : Submodule k B → ℕ) (hf : ∀ U, f U ≤ finrank k U) :
    ∃ U ≤ P, (∀ U' ≤ P, f U' ≤ f U) ∧ ∀ U' ≤ P, f U ≤ f U' → finrank k U ≤ finrank k U' := by
  set N := finrank k B
  have hN : ∀ U : Submodule k B, finrank k U ≤ N := fun U ↦ finrank_le U
  let g : Submodule k B → ℕ := fun U ↦ f U * (N + 1) + (N - finrank k U)
  have hne : (g '' {U | U ≤ P}).Nonempty := ⟨_, ⊥, (bot_le : ⊥ ≤ P), rfl⟩
  have hb : BddAbove (g '' {U | U ≤ P}) := by
    refine ⟨N * (N + 1) + N, ?_⟩
    rintro _ ⟨U, -, rfl⟩
    exact Nat.add_le_add (Nat.mul_le_mul_right _ ((hf U).trans (hN U))) (Nat.sub_le _ _)
  obtain ⟨U, hU, h⟩ := Nat.sSup_mem hne hb
  have hmax : ∀ U' ≤ P, g U' ≤ g U := fun U' hU' ↦ h ▸ le_csSup hb ⟨U', hU', rfl⟩
  have h1 : ∀ U' ≤ P, f U' ≤ f U := by
    intro U' hU'
    by_contra! hlt
    have h2 := hmax U' hU'
    have h3 := Nat.mul_le_mul_right (N + 1) (show f U + 1 ≤ f U' from hlt)
    simp only [g] at h2
    rw [Nat.add_mul, Nat.one_mul] at h3
    omega
  refine ⟨U, hU, h1, fun U' hU' h2 ↦ ?_⟩
  have h3 := hmax U' hU'
  have h4 := hN U
  have h5 := hN U'
  simp only [g, le_antisymm (h1 U' hU') h2] at h3
  omega

/-- If multiplication by `V ^ t` does not lower dimensions, neither does multiplication by `V`. -/
lemma hall_of_pow {P : Submodule k B} {t : ℕ}
    (h : ∀ Y ≤ P, finrank k Y ≤ finrank k (V ^ (t + 1) * Y : Submodule k B)) :
    ∀ Y ≤ P, finrank k Y ≤ finrank k (V * Y : Submodule k B) := by
  obtain ⟨U, hU, hmax, -⟩ := exists_extremal P
    (fun U ↦ finrank k U - finrank k (V * U : Submodule k B)) fun U ↦ Nat.sub_le _ _
  intro Y hY
  by_contra! hlt
  have h1 := hmax Y hY
  have h2 : ∀ U' ≤ U, finrank k (V * U : Submodule k B) + finrank k U'
      ≤ finrank k (V * U' : Submodule k B) + finrank k U := by
    intro U' hU'
    have := hmax U' (hU'.trans hU)
    omega
  have h3 : ∀ s, finrank k (V ^ (s + 1) * U : Submodule k B) ≤ finrank k (V * U : Submodule k B) := by
    intro s
    induction s with
    | zero => rw [zero_add, pow_one]
    | succ s ih =>
      refine le_trans ?_ ih
      rw [pow_succ, mul_assoc]
      exact finrank_mul_mul_le h2 (V ^ (s + 1))
  have h4 := h U hU
  have h5 := h3 t
  omega

/-- If multiplication by `V` does not lower dimensions in degree `N`, it does not lower them in
smaller degrees `l`, provided nonzero elements of degree `l` have nonzero multiples. -/
lemma hall_descend {N l : ℕ} (hl : l ≤ N)
    (h : ∀ Y ≤ V ^ N, finrank k Y ≤ finrank k (V * Y : Submodule k B))
    (hmul : ∀ b ∈ V ^ l, b ≠ 0 → ∃ a ∈ V ^ (N - l), a * b ≠ 0) :
    ∀ Y ≤ V ^ l, finrank k Y ≤ finrank k (V * Y : Submodule k B) := by
  obtain ⟨U, hU, hmax, hmin⟩ := exists_extremal (V ^ l)
    (fun U ↦ finrank k U - finrank k (V * U : Submodule k B)) fun U ↦ Nat.sub_le _ _
  intro Y hY
  by_contra! hlt
  have h1 := hmax Y hY
  have hU0 : U ≠ ⊥ := by
    rintro rfl
    rw [finrank_bot] at h1
    omega
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff U).1 hU0
  obtain ⟨a, ha, hau⟩ := hmul u (hU hu) hu0
  let f := LinearMap.mulLeft k a
  let K := U ⊓ LinearMap.ker f
  have hK : K < U := lt_of_le_of_ne inf_le_left fun h' ↦ hau (h'.ge hu).2
  have h2 := finrank_lt_finrank_of_lt hK
  have h3 := finrank_map_add_inf U f
  have h4 := finrank_map_add_inf (V * U) f
  have h5 : V * K ≤ V * U ⊓ LinearMap.ker f := by
    rw [mul_le]
    intro v hv x hx
    refine ⟨mul_mem_mul hv hx.1, ?_⟩
    have h6 : a * x = 0 := hx.2
    change a * (v * x) = 0
    rw [mul_left_comm, h6, mul_zero]
  have h6 := finrank_mono (R := k) h5
  have h7 : (V * U).map f = V * U.map f := by
    rw [← span_singleton_mul_eq_map, ← span_singleton_mul_eq_map, mul_left_comm]
  have h8 := h (U.map f) (by
    rw [← span_singleton_mul_eq_map]
    refine (mul_le_mul' ((span_singleton_le_iff_mem _ _).2 ha) hU).trans ?_
    rw [← pow_add, Nat.sub_add_cancel hl])
  rw [h7] at h4
  have h9 := hmin K (inf_le_left.trans hU)
  have h10 := hmax K (inf_le_left.trans hU)
  change _ + finrank k K = _ at h3
  omega

end Multipliers

section Drop

variable {A : Type*} [CommRing A] [Algebra k A] [Module.Finite k A] {V : Submodule k A}

/-- The annihilator of a subspace. -/
def annIdeal (W : Submodule k A) : Ideal A where
  carrier := {a | ∀ w ∈ W, a * w = 0}
  zero_mem' := fun w _ ↦ zero_mul w
  add_mem' := fun ha hb w hw ↦ by rw [add_mul, ha w hw, hb w hw, add_zero]
  smul_mem' := fun c a ha w hw ↦ by rw [smul_eq_mul, mul_assoc, ha w hw, mul_zero]

/-- `φ` pairs `V ^ l` and `V ^ (e - l)` without a radical, for all `l ≤ e`. -/
def Nondeg (V : Submodule k A) (φ : A →ₗ[k] k) (e : ℕ) : Prop :=
  ∀ l ≤ e, ∀ a ∈ V ^ l, (∀ b ∈ V ^ (e - l), φ (a * b) = 0) → a = 0

omit [Module.Finite k A] in
lemma Nondeg.eq_zero {φ : A →ₗ[k] k} {e : ℕ} (h : Nondeg V φ e) {l p q : ℕ} (hl : l + p + q = e)
    {a : A} {X : Submodule k A}
    (hX : ∀ x ∈ X, a * x ∈ V ^ (l + p)) (h0 : ∀ x ∈ X, ∀ c ∈ V ^ q, φ (a * (c * x)) = 0) :
    ∀ x ∈ X, a * x = 0 := by
  intro x hx
  refine h (l + p) (by omega) _ (hX x hx) fun b hb ↦ ?_
  rw [show e - (l + p) = q by omega] at hb
  rw [mul_assoc, mul_comm x b]
  exact h0 x hx b hb

/-- **The numerical conditions for a drop** from degree `i` to degree `j`. -/
theorem exists_sequence_of_drop {φ : A →ₗ[k] k} {e i j : ℕ} (hφ : Nondeg V φ e) (hij : i < j)
    (hje : 2 * j ≤ e) (hdrop : finrank k ↥(V ^ j) < finrank k ↥(V ^ i)) :
    ∃ (x : ℕ → ℕ) (Δ : ℕ), (∀ l, shad l (x (l + 1)) ≤ x l) ∧
      ∑ l ∈ Finset.range (e - j + 1), x l + Δ ≤ ∑ l ∈ Finset.range (e - i + 1), x l ∧
      ∑ l ∈ Finset.range (e - j + 1), x l + Δ + ∑ l ∈ Finset.range (i + 1), x l
        ≤ finrank k ↥(V ^ i) ∧
      finrank k ↥(V ^ i) + ∑ l ∈ Finset.range (j + 1), x l
        ≤ finrank k ↥(V ^ j) + Δ + ∑ l ∈ Finset.range (i + 1), x l := by
  obtain ⟨t, rfl⟩ : ∃ t, j = i + (t + 1) := ⟨j - i - 1, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, e = i + (t + 1) + N := ⟨e - (i + (t + 1)), by omega⟩
  have hD : i + (t + 1) + N - i = N + (t + 1) := by omega
  rw [hD, Nat.add_sub_cancel_left]
  obtain ⟨W, hW, hmax, hmin⟩ := exists_extremal (V ^ i)
    (fun U ↦ finrank k U - finrank k (V ^ (t + 1) * U : Submodule k A)) fun U ↦ Nat.sub_le _ _
  have hpow : V ^ (i + (t + 1)) = V ^ (t + 1) * V ^ i := by rw [← pow_add, add_comm]
  have hWpos : finrank k (V ^ (t + 1) * W : Submodule k A) < finrank k W := by
    have := hmax (V ^ i) le_rfl
    rw [← hpow] at this
    omega
  have hmax' : ∀ U ≤ V ^ i, finrank k U + finrank k (V ^ (t + 1) * W : Submodule k A)
      ≤ finrank k W + finrank k (V ^ (t + 1) * U : Submodule k A) := by
    intro U hU
    have := hmax U hU
    omega
  have hmem : ∀ {a b : ℕ} {x y : A}, x ∈ V ^ a → y ∈ V ^ b → x * y ∈ V ^ (a + b) := by
    intro a b x y hx hy
    rw [pow_add]
    exact mul_mem_mul hx hy
  -- the products of members of `W` vanish
  have hsq : ∀ w ∈ W, ∀ w' ∈ W, w * w' = 0 := by
    have h1 : ∀ a ∈ V ^ (N - i), ∀ w ∈ W, ∀ v ∈ V ^ (t + 1) * W, φ (a * (w * v)) = 0 := by
      intro a ha
      let ψ := φ ∘ₗ LinearMap.mulLeft k a
      have h2 := finrank_rad ψ W (V ^ (t + 1) * W)
      have h3 : V ^ (t + 1) * rad ψ W (V ^ (t + 1) * W) ≤ rad ψ (V ^ (t + 1) * W) W := by
        rw [mul_le]
        intro x hx y hy
        refine ⟨mul_mem_mul hx hy.1, fun w hw ↦ ?_⟩
        rw [show x * y * w = y * (x * w) by ring]
        exact hy.2 _ (mul_mem_mul hx hw)
      have h4 := finrank_mono (R := k) h3
      have h5 := hmin (rad ψ W (V ^ (t + 1) * W)) ((rad_le _ _ _).trans hW) (by omega)
      have h6 : rad ψ W (V ^ (t + 1) * W) = W := eq_of_le_of_finrank_le (rad_le _ _ _) h5
      intro w hw v hv
      exact (h6.ge hw).2 v hv
    intro w hw w' hw'
    refine hφ (i + i) (by omega) _ (hmem (hW hw) (hW hw')) fun b hb ↦ ?_
    rw [show i + (t + 1) + N - (i + i) = N - i + (t + 1) by omega, pow_add] at hb
    induction hb using Submodule.mul_induction_on' with
    | mem_mul_mem a ha x hx =>
      rw [show w * w' * (a * x) = a * (w * (x * w')) by ring]
      exact h1 a ha w hw _ (mul_mem_mul hx hw')
    | add y _ z _ hy hz => rw [mul_add, map_add, hy, hz, add_zero]
  -- the quotient by the annihilator of `W`
  let J := annIdeal W
  let q : A →ₗ[k] A ⧸ J := (Ideal.Quotient.mkₐ k J).toLinearMap
  have hker : ∀ {X : Submodule k A} {x : A}, x ∈ X ⊓ LinearMap.ker q ↔ x ∈ X ∧ ∀ w ∈ W, x * w = 0 :=
    fun {X x} ↦ and_congr Iff.rfl (LinearMap.mem_ker.trans Ideal.Quotient.eq_zero_iff_mem)
  let V' := V.map q
  have hV' : ∀ l, V' ^ l = (V ^ l).map q := fun l ↦
    (Submodule.map_pow V (Ideal.Quotient.mkₐ k J) l).symm
  have hq : ∀ X Y : Submodule k A, (X * Y).map q = X.map q * Y.map q := fun X Y ↦
    Submodule.map_mul X Y (Ideal.Quotient.mkₐ k J)
  -- the dimensions of the quotient are those of multiples of `W`
  have hdual : ∀ l p, l + p = N + (t + 1) → ∀ Y ≤ V ^ l,
      finrank k (Y.map q) + finrank k (rad φ (V ^ p * W) Y) = finrank k (V ^ p * W : Submodule k A) := by
    intro l p hlp Y hY
    have h1 := finrank_map_add_inf Y q
    have h2 := finrank_rad φ Y (V ^ p * W)
    have h3 : Y ⊓ LinearMap.ker q = rad φ Y (V ^ p * W) := by
      ext a
      rw [hker, mem_rad]
      refine and_congr_right fun ha ↦ ⟨fun h y hy ↦ ?_, fun h ↦ ?_⟩
      · induction hy using Submodule.mul_induction_on' with
        | mem_mul_mem c hc w hw => rw [mul_left_comm, h w hw, mul_zero, map_zero]
        | add y _ z _ hy hz => rw [mul_add, map_add, hy, hz, add_zero]
      · exact hφ.eq_zero (l := l) (p := i) (q := p) (by omega)
          (fun w hw ↦ hmem (hY ha) (hW hw)) fun w hw c hc ↦ h _ (mul_mem_mul hc hw)
    rw [h3] at h1
    omega
  have hc : ∀ l p, l + p = N + (t + 1) →
      finrank k ↥(V' ^ l) = finrank k (V ^ p * W : Submodule k A) := by
    intro l p hlp
    have h1 := hdual l p hlp (V ^ l) le_rfl
    have h2 : rad φ (V ^ p * W) (V ^ l) = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      have hle : V ^ p * W ≤ V ^ (p + i) := by rw [pow_add]; exact mul_le_mul' le_rfl hW
      refine hφ (p + i) (by omega) y (hle hy.1) fun b hb ↦ hy.2 b ?_
      rwa [show i + (t + 1) + N - (p + i) = l by omega] at hb
    rw [h2, finrank_bot, add_zero] at h1
    rw [hV', h1]
  have hcD : finrank k ↥(V' ^ (N + (t + 1))) = finrank k W := by
    rw [hc _ 0 (add_zero _), pow_zero, one_mul]
  have hcN : finrank k ↥(V' ^ N) = finrank k (V ^ (t + 1) * W : Submodule k A) := hc _ _ rfl
  have hJ : ∀ l, finrank k ↥(V' ^ l) + finrank k (V ^ l ⊓ LinearMap.ker q : Submodule k A)
      = finrank k ↥(V ^ l) := fun l ↦ by rw [hV']; exact finrank_map_add_inf _ _
  have hWi : finrank k W ≤ finrank k (V ^ i ⊓ LinearMap.ker q : Submodule k A) :=
    finrank_mono fun w hw ↦ hker.2 ⟨hW hw, fun w' hw' ↦ hsq w hw w' hw'⟩
  have hJi : finrank k (V ^ (t + 1) * (V ^ i ⊓ LinearMap.ker q) : Submodule k A)
      ≤ finrank k (V ^ (i + (t + 1)) ⊓ LinearMap.ker q : Submodule k A) := by
    refine finrank_mono (mul_le.2 fun x hx y hy ↦ hker.2 ⟨?_, fun w hw ↦ ?_⟩)
    · rw [hpow]
      exact mul_mem_mul hx hy.1
    · rw [mul_assoc, (hker.1 hy).2 w hw, mul_zero]
  have h4 := hmax' _ (inf_le_left : V ^ i ⊓ LinearMap.ker q ≤ V ^ i)
  -- multiplication does not lower dimensions
  have hallN : ∀ Y ≤ V' ^ N, finrank k Y ≤ finrank k (V' ^ (t + 1) * Y : Submodule k (A ⧸ J)) := by
    intro Y hY
    let Y' := V ^ N ⊓ Y.comap q
    have hY' : Y'.map q = Y := by
      refine le_antisymm (map_le_iff_le_comap.2 inf_le_right) fun y hy ↦ ?_
      have h1 := hY hy
      rw [hV'] at h1
      obtain ⟨a, ha, rfl⟩ := h1
      exact mem_map_of_mem ⟨ha, hy⟩
    have h1 := hdual N (t + 1) rfl Y' inf_le_left
    have h2 := hdual (N + (t + 1)) 0 (add_zero _) (V ^ (t + 1) * Y') (by
      rw [add_comm N, pow_add (n := N)]
      exact mul_le_mul' le_rfl inf_le_left)
    rw [hq, hY', ← hV', pow_zero, one_mul] at h2
    rw [hY'] at h1
    have h3 : V ^ (t + 1) * rad φ W (V ^ (t + 1) * Y') ≤ rad φ (V ^ (t + 1) * W) Y' := by
      rw [mul_le]
      intro x hx w hw
      refine ⟨mul_mem_mul hx hw.1, fun y hy ↦ ?_⟩
      rw [show x * w * y = w * (x * y) by ring]
      exact hw.2 _ (mul_mem_mul hx hy)
    have h5 := finrank_mono (R := k) h3
    have h6 := hmax' _ ((rad_le φ W (V ^ (t + 1) * Y')).trans hW)
    omega
  have hall : ∀ l ≤ N, ∀ Y ≤ V' ^ l, finrank k Y ≤ finrank k (V' * Y : Submodule k (A ⧸ J)) := by
    intro l hl
    refine hall_descend hl (hall_of_pow hallN) fun b hb hb0 ↦ ?_
    rw [hV'] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    by_contra! h
    refine hb0 (Ideal.Quotient.eq_zero_iff_mem.2 ?_)
    refine hφ.eq_zero (l := l) (p := i) (q := N - l + (t + 1)) (by omega)
      (fun w hw ↦ hmem ha (hW hw)) fun w hw c hc ↦ ?_
    rw [pow_add] at hc
    induction hc using Submodule.mul_induction_on' with
    | mem_mul_mem c hc x hx =>
      have h1 : q c * q a = 0 := h _ (by rw [hV']; exact mem_map_of_mem hc)
      have h2 : c * a ∈ J := by
        refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
        rw [map_mul]
        exact h1
      rw [show a * (c * x * w) = x * (c * a * w) by ring, h2 w hw, mul_zero, map_zero]
    | add y _ z _ hy hz => rw [add_mul, mul_add, map_add, hy, hz, add_zero]
  obtain ⟨x, hx, hxe, hxg⟩ := exists_sequence V' N (N + (t + 1)) (by omega) hall
  refine ⟨x, finrank k W - finrank k (V ^ (t + 1) * W : Submodule k A), hx, ?_, ?_, ?_⟩
  · have h1 := hxe N (by omega)
    have h2 := hxg _ le_rfl
    omega
  · have h1 := hxe N (by omega)
    have h2 := hxe i (by omega)
    have h3 := hJ i
    omega
  · have h1 := hxe i (by omega)
    have h2 := hxe (i + (t + 1)) (by omega)
    have h3 := hJ i
    have h5 := hJ (i + (t + 1))
    omega

end Drop

end GorensteinHilbertMinima
