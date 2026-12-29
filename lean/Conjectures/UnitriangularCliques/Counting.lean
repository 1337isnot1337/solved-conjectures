import Conjectures.UnitriangularCliques.Rays
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Counting points of a partial ovoid in polar planes

For a set `I` of pairwise nonorthogonal vectors, `m(z)` is the number of points of `I` orthogonal
to `z`. We compute its first two moments over all vectors `z`, show `m(z) ≤ q + 1` off the cone
over `I`, and evaluate the sum of the squared deficits `(q + 1 - m(z))²` off the cone.
-/

namespace UnitriangularCliques

open Finset

universe u

variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]

/-! ### Kernels of linear functionals -/

/-- The form with a fixed second argument, as a linear functional. -/
def sympR (v : Fin 4 → F) : (Fin 4 → F) →ₗ[F] F where
  toFun z := symp z v
  map_add' a b := symp_add_left a b v
  map_smul' c y := by rw [symp_smul_left, RingHom.id_apply, smul_eq_mul]

omit [DecidableEq F] in
theorem card_filter_ker {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (f : (Fin 4 → F) →ₗ[F] W) (hf : Function.Surjective f) (P : (Fin 4 → F) → Prop)
    [DecidablePred P] (hP : ∀ z, P z ↔ f z = 0) :
    (univ.filter P).card = Fintype.card F ^ (4 - Module.finrank F W) := by
  classical
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.2 hf, finrank_top, Module.finrank_fin_fun] at h1
  have h2 := Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker f)
  rw [show 4 - Module.finrank F W = Module.finrank F (LinearMap.ker f) by omega, ← h2,
    ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun z => by
    rw [hP, LinearMap.mem_ker])

/-- The polar hyperplane of a nonzero vector has `q³` vectors. -/
theorem card_perp {v : Fin 4 → F} (hv : v ≠ 0) :
    (univ.filter fun z => symp z v = 0).card = Fintype.card F ^ 3 := by
  obtain ⟨y, hy⟩ := exists_symp_ne_zero hv
  have : symp y v ≠ 0 := by rw [symp_neg_swap]; exact neg_ne_zero.2 hy
  rw [card_filter_ker (sympR v) (fun c => ⟨(c / symp y v) • y, by
    change symp _ v = c
    rw [symp_smul_left, div_mul_cancel₀ _ this]⟩) (fun z => symp z v = 0) fun z => Iff.rfl,
    Module.finrank_self]

/-- The polar line of a nondegenerate line has `q²` vectors. -/
theorem card_perp_two {v w : Fin 4 → F} (h : symp v w ≠ 0) :
    (univ.filter fun z => symp z v = 0 ∧ symp z w = 0).card = Fintype.card F ^ 2 := by
  let f : (Fin 4 → F) →ₗ[F] F × F := LinearMap.prod (sympR v) (sympR w)
  have hwv : symp w v ≠ 0 := by rw [symp_neg_swap]; exact neg_ne_zero.2 h
  have hf : Function.Surjective f := by
    intro c
    refine ⟨(c.2 / symp v w) • v + (c.1 / symp w v) • w, ?_⟩
    change (symp _ v, symp _ w) = c
    simp only [symp_add_left, symp_smul_left, symp_self, mul_zero, zero_add, add_zero]
    rw [div_mul_cancel₀ _ hwv, div_mul_cancel₀ _ h]
  rw [card_filter_ker f hf (fun z => symp z v = 0 ∧ symp z w = 0) fun z => by
    change _ ↔ (symp z v, symp z w) = 0
    rw [Prod.mk_eq_zero], Module.finrank_prod, Module.finrank_self]

/-! ### Moments -/

/-- The number of points of `I` orthogonal to `z`. -/
def mult (I : Finset (Fin 4 → F)) (z : Fin 4 → F) : ℕ := (I.filter fun v => symp z v = 0).card

variable {I : Finset (Fin 4 → F)}

theorem sum_mult (hI0 : ∀ v ∈ I, v ≠ 0) :
    ∑ z, mult I z = I.card * Fintype.card F ^ 3 := by
  simp only [mult, card_filter]
  rw [sum_comm]
  simp only [← card_filter]
  rw [sum_congr rfl fun v hv => card_perp (hI0 v hv), sum_const, smul_eq_mul]

theorem sum_mult_sq (hI : (I : Set (Fin 4 → F)).Pairwise fun a b => symp a b ≠ 0)
    (hI0 : ∀ v ∈ I, v ≠ 0) :
    ∑ z, mult I z ^ 2 = I.card * Fintype.card F ^ 3 +
      (I.card * I.card - I.card) * Fintype.card F ^ 2 := by
  have h1 : ∀ z, mult I z ^ 2 = ((I ×ˢ I).filter fun x => symp z x.1 = 0 ∧ symp z x.2 = 0).card := by
    intro z
    rw [mult, sq, ← card_product]
    congr 1; ext x; simp only [mem_product, mem_filter]; tauto
  simp only [h1, card_filter]
  rw [sum_comm]
  simp only [← card_filter]
  rw [← diag_union_offDiag, sum_union (disjoint_diag_offDiag _)]
  have h2 : ∀ x ∈ I.diag, (univ.filter fun z => symp z x.1 = 0 ∧ symp z x.2 = 0).card =
      Fintype.card F ^ 3 := by
    intro x hx
    obtain ⟨hx, hx'⟩ := mem_diag.1 hx
    rw [← card_perp (hI0 _ hx)]
    congr 1; ext z; rw [hx']; simp
  have h3 : ∀ x ∈ I.offDiag, (univ.filter fun z => symp z x.1 = 0 ∧ symp z x.2 = 0).card =
      Fintype.card F ^ 2 := by
    intro x hx
    obtain ⟨h4, h5, h6⟩ := mem_offDiag.1 hx
    exact card_perp_two (hI h4 h5 h6)
  rw [sum_congr rfl h2, sum_congr rfl h3, sum_const, sum_const, diag_card, offDiag_card,
    smul_eq_mul, smul_eq_mul]

/-! ### The cone over `I` -/

/-- The nonzero multiples of points of `I`. -/
def cone (I : Finset (Fin 4 → F)) : Finset (Fin 4 → F) :=
  I.biUnion fun v => (univ.filter fun c : F => c ≠ 0).image (· • v)

theorem mem_cone {z : Fin 4 → F} : z ∈ cone I ↔ ∃ v ∈ I, ∃ c : F, c ≠ 0 ∧ c • v = z := by
  simp [cone]

theorem card_cone (hI : (I : Set (Fin 4 → F)).Pairwise fun a b => symp a b ≠ 0)
    (hI0 : ∀ v ∈ I, v ≠ 0) : (cone I).card = I.card * (Fintype.card F - 1) := by
  rw [cone, card_biUnion]
  · rw [sum_congr rfl fun v hv =>
      card_image_of_injective _ (smul_left_injective F (hI0 v hv) :
        Function.Injective fun c : F => c • v),
      sum_const, smul_eq_mul, filter_ne', card_erase_of_mem (mem_univ _), card_univ]
  · intro v hv w hw hvw
    rw [Function.onFun, disjoint_left]
    intro z hz hz'
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hz
    obtain ⟨d, hd, e⟩ := mem_image.1 hz'
    apply hI hv hw hvw
    have hc : c ≠ 0 := (mem_filter.1 hc).2
    have hd : d ≠ 0 := (mem_filter.1 hd).2
    have : v = (d / c) • w := by
      rw [div_eq_mul_inv, mul_comm, ← smul_smul, e, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [this, symp_smul_left, symp_self, mul_zero]

theorem mult_cone (hI : (I : Set (Fin 4 → F)).Pairwise fun a b => symp a b ≠ 0) {z : Fin 4 → F}
    (hz : z ∈ cone I) : mult I z = 1 := by
  obtain ⟨v, hv, c, hc, rfl⟩ := mem_cone.1 hz
  rw [mult, card_eq_one]
  refine ⟨v, ?_⟩
  ext w
  simp only [mem_filter, mem_singleton, symp_smul_left, mul_eq_zero, hc, false_or]
  constructor
  · rintro ⟨hw, h⟩
    by_contra hne
    exact hI hv hw (Ne.symm hne) h
  · intro e
    subst e
    exact ⟨hv, symp_self _⟩

/-- The points orthogonal to a nonzero `z` lie on distinct lines through `z` in its polar
plane, so there are at most `q + 1` of them. -/
theorem mult_le (hI : (I : Set (Fin 4 → F)).Pairwise fun a b => symp a b ≠ 0)
    {z : Fin 4 → F} (hz0 : z ≠ 0) :
    mult I z ≤ Fintype.card F + 1 := by
  -- a vector of the polar plane off the line of `z`
  obtain ⟨p, hp, hpz⟩ : ∃ p, symp z p = 0 ∧ ∀ c : F, p ≠ c • z := by
    by_contra! hcon
    have h1 : (univ.filter fun w => symp w z = 0) ⊆ (univ : Finset F).image fun c : F => c • z := by
      intro w hw
      have hw : symp w z = 0 := (mem_filter.1 hw).2
      obtain ⟨c, hc⟩ := hcon w (by rw [symp_neg_swap, hw, neg_zero])
      exact mem_image.2 ⟨c, mem_univ _, hc.symm⟩
    have h2 := (card_le_card h1).trans card_image_le
    rw [card_perp hz0, card_univ] at h2
    have h4 : Fintype.card F < Fintype.card F ^ 3 := lt_self_pow₀ Fintype.one_lt_card (by norm_num)
    omega
  have hp0 : p ≠ 0 := fun h => hpz 0 (by rw [h, zero_smul])
  obtain ⟨x, y, h⟩ := exists_frame hp0 (fun c hc => by
    have hc0 : c ≠ 0 := by rintro rfl; exact hz0 (by rw [hc, zero_smul])
    exact hpz c⁻¹ (by rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul])) hp
  let φ : (Fin 4 → F) → Option F := fun v =>
    if symp p v = 0 then none else some (symp v y / symp p v)
  have e2 : symp p z = 0 := by rw [symp_neg_swap, h.zp, neg_zero]
  have e3 : symp y z = 0 := by rw [symp_neg_swap, h.zy, neg_zero]
  have e5 : symp y p = -1 := by rw [symp_neg_swap, h.py]
  have hexp : ∀ v, symp z v = 0 →
      v = symp v x • z + symp v y • p + symp p v • y := fun v hv => by
    conv_lhs => rw [h.expand v, hv, zero_smul, add_zero]
  have hform : ∀ v w, symp z v = 0 → symp z w = 0 →
      symp v w = symp v y * symp p w - symp p v * symp w y := by
    intro v w hv hw
    conv_lhs => rw [hexp v hv, hexp w hw]
    simp only [symp_add_left, symp_add_right, symp_smul_left, symp_smul_right, symp_self, h.zp,
      h.zy, h.py, e2, e3, e5]
    ring
  have hinj : Set.InjOn φ (I.filter fun v => symp z v = 0 : Finset _) := by
    intro v hv w hw e
    obtain ⟨hvI, hv⟩ := mem_filter.1 (mem_coe.1 hv)
    obtain ⟨hwI, hw⟩ := mem_filter.1 (mem_coe.1 hw)
    by_contra hne
    apply hI hvI hwI hne
    rw [hform v w hv hw]
    simp only [φ] at e
    split_ifs at e with h1 h2 h2
    · -- both on the line through `z` and `y`
      rw [h1, h2]; ring
    · rw [Option.some_inj] at e
      field_simp at e
      linear_combination e
  rw [mult, ← card_image_of_injOn hinj]
  exact (card_le_univ _).trans (Fintype.card_option (α := F)).le

theorem zero_notMem_cone (hI0 : ∀ v ∈ I, v ≠ 0) : (0 : Fin 4 → F) ∉ cone I := by
  intro h
  obtain ⟨v, hv, c, hc, e⟩ := mem_cone.1 h
  exact hI0 v hv ((smul_eq_zero.1 e).resolve_left hc)

/-- **The squared deficits.** Off the cone, with `b = q² + 1 - |I|`,
`∑ (q + 1 - m(z))² = (q² - 1) b (2q + b)`. -/
theorem sum_deficit_sq (hI : (I : Set (Fin 4 → F)).Pairwise fun a b => symp a b ≠ 0)
    (hI0 : ∀ v ∈ I, v ≠ 0) :
    ∑ z ∈ (univ \ cone I).erase 0, ((Fintype.card F : ℤ) + 1 - mult I z) ^ 2 =
      ((Fintype.card F : ℤ) ^ 2 - 1) * ((Fintype.card F : ℤ) ^ 2 + 1 - I.card) *
        (2 * Fintype.card F + ((Fintype.card F : ℤ) ^ 2 + 1 - I.card)) := by
  let f : (Fin 4 → F) → ℤ := fun z => ((Fintype.card F : ℤ) + 1 - mult I z) ^ 2
  have h0 : (0 : Fin 4 → F) ∈ univ \ cone I := mem_sdiff.2 ⟨mem_univ _, zero_notMem_cone hI0⟩
  have hsplit : ∑ z, f z = ∑ z ∈ cone I, f z + (f 0 + ∑ z ∈ (univ \ cone I).erase 0, f z) := by
    rw [add_sum_erase _ _ h0, add_comm, sum_sdiff (subset_univ _)]
  have hf0 : f 0 = ((Fintype.card F : ℤ) + 1 - I.card) ^ 2 := by
    simp only [f, mult]
    congr
    rw [filter_true_of_mem fun v _ => by simp [symp]]
  have hcone : ∑ z ∈ cone I, f z = I.card * (Fintype.card F - 1) * (Fintype.card F : ℤ) ^ 2 := by
    rw [sum_congr rfl fun z hz => by simp only [f]; rw [mult_cone hI hz]]
    rw [sum_const, card_cone hI hI0, nsmul_eq_mul]
    have : 1 ≤ Fintype.card F := Fintype.card_pos
    push_cast [Nat.cast_sub this]
    ring
  have hall : ∑ z, f z = ((Fintype.card F : ℤ) + 1) ^ 2 * Fintype.card F ^ 4 - 2 * (Fintype.card F + 1) * (I.card * Fintype.card F ^ 3) +
      (I.card * Fintype.card F ^ 3 + (I.card * I.card - I.card) * Fintype.card F ^ 2) := by
    have e1 : ∀ z, f z = ((Fintype.card F : ℤ) + 1) ^ 2 - 2 * (Fintype.card F + 1) * mult I z + (mult I z : ℤ) ^ 2 :=
      fun z => by simp only [f]; ring
    simp only [e1, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, ← mul_sum]
    have e2 := sum_mult hI0
    have e3 := sum_mult_sq hI hI0
    have e4 : ((∑ z, mult I z : ℕ) : ℤ) = I.card * Fintype.card F ^ 3 := by rw [e2]; push_cast; ring
    have e5 : ((∑ z, mult I z ^ 2 : ℕ) : ℤ) = I.card * Fintype.card F ^ 3 + (I.card * I.card - I.card) * Fintype.card F ^ 2 := by
      rw [e3]; push_cast [Nat.cast_sub (Nat.le_mul_self I.card)]; ring
    push_cast at e4 e5
    rw [e4, e5, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have := hsplit
  rw [hall, hcone, hf0] at this
  change ∑ z ∈ (univ \ cone I).erase 0, f z = _
  linear_combination -this

end UnitriangularCliques
