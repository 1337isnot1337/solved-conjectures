import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Support
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Alternating Permutation Factorizations (`alternating.md` §1)

Foundational permutation factorizations for `results/permutation-group-expanders/alternating.md`:
1. **Two-involution factorization (`perm_eq_mul_two_involutions`):**
   Every permutation in `Equiv.Perm α` (`[Fintype α]`) is a product of two involutions
   (via cycle reflection `i ↦ L - 1 - i` and `i ↦ (L - i) % L`).
2. **Even-permutation cell factorization (`even_perm_cell_factorization`):**
   Given a partition `cell : Fin r → Fin a` (`a ≥ 1`), every even permutation
   `σ ∈ alternatingGroup (Fin r)` factors into at most `3 * a * (a + 1) / 2` even permutations
   each supported in a union of at most `4` cells (`alternating.md` §1).
3. **Order-3 factorization (`even_perm_order_three_factorization`):**
   Every `σ ∈ alternatingGroup (Fin r)` factors into at most `r` elements of order dividing `3`
   (`alternating.md` §1, finite range `r < (10^6 + 1)^6`).
-/

namespace PermExpanders

open scoped BigOperators Classical

section TwoInvolutionsAndCellFactorization

/-- Reflection involution `1` on a cycle of length `L` (`i ↦ L - 1 - i`). -/
private def refl1 (L : ℕ) : Equiv.Perm (Fin L) where
  toFun i := ⟨L - 1 - i.1, by omega⟩
  invFun i := ⟨L - 1 - i.1, by omega⟩
  left_inv i := by ext; dsimp; omega
  right_inv i := by ext; dsimp; omega

/-- Reflection involution `2` on a cycle of length `L` (`0 ↦ 0`, `i ↦ L - i` for `i ≥ 1`). -/
private def refl2 (L : ℕ) : Equiv.Perm (Fin L) where
  toFun i := if h : i.1 = 0 then ⟨0, by omega⟩ else ⟨L - i.1, by omega⟩
  invFun i := if h : i.1 = 0 then ⟨0, by omega⟩ else ⟨L - i.1, by omega⟩
  left_inv i := by
    by_cases h : i.1 = 0
    · ext; simp [h]
    · have h' : L - i.1 ≠ 0 := by omega
      ext; simp [h, h']; omega
  right_inv i := by
    by_cases h : i.1 = 0
    · ext; simp [h]
    · have h' : L - i.1 ≠ 0 := by omega
      ext; simp [h, h']; omega

private lemma refl1_sq (L : ℕ) : refl1 L * refl1 L = 1 := by
  ext i; change (L - 1 - (L - 1 - i.1)) = i.1; omega

private lemma refl2_sq (L : ℕ) : refl2 L * refl2 L = 1 := by
  ext i
  change (refl2 L (refl2 L i)).1 = i.1
  by_cases h : i.1 = 0
  · simp [refl2, h]
  · have h' : L - i.1 ≠ 0 := by omega
    simp [refl2, h, h']; omega

private lemma refl2_mul_refl1 (L : ℕ) (i : Fin L) :
    ((refl2 L * refl1 L) i).1 = (i.1 + 1) % L := by
  change (refl2 L (refl1 L i)).1 = (i.1 + 1) % L
  by_cases h : L - 1 - i.1 = 0
  · have hi : i.1 + 1 = L := by omega
    simp [refl2, refl1, h, hi]
  · have hi : i.1 + 1 < L := by omega
    simp only [refl2, refl1, Equiv.coe_fn_mk, h, ↓reduceDIte]
    rw [Nat.mod_eq_of_lt hi]
    omega

/-- Extend a permutation `π` on `Fin L` along an embedding `emb : Fin L ↪ α`, fixing elements outside `range emb`. -/
noncomputable def embedPerm {α : Type*} [Fintype α] [DecidableEq α] {L : ℕ} (emb : Fin L ↪ α)
    (π : Equiv.Perm (Fin L)) : Equiv.Perm α :=
  let S : Finset α := Finset.univ.image emb
  let eS : Fin L ≃ S := Equiv.ofBijective
    (fun i => ⟨emb i, Finset.mem_image_of_mem emb (Finset.mem_univ i)⟩)
    ⟨fun _ _ h => emb.injective (congrArg Subtype.val h),
     fun ⟨y, hy⟩ => by rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩⟩
  Equiv.Perm.ofSubtype (Equiv.permCongr eS π)

lemma embedPerm_apply {α : Type*} [Fintype α] [DecidableEq α] {L : ℕ} (emb : Fin L ↪ α)
    (π : Equiv.Perm (Fin L)) (i : Fin L) : embedPerm emb π (emb i) = emb (π i) := by
  dsimp only [embedPerm]
  have hi : emb i ∈ Finset.univ.image emb := Finset.mem_image_of_mem emb (Finset.mem_univ i)
  rw [Equiv.Perm.ofSubtype_apply_of_mem _ hi]
  let eS : Fin L ≃ (Finset.univ.image emb : Finset α) := Equiv.ofBijective
    (fun j => ⟨emb j, Finset.mem_image_of_mem emb (Finset.mem_univ j)⟩)
    ⟨fun _ _ h => emb.injective (congrArg Subtype.val h),
     fun ⟨y, hy⟩ => by rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩; exact ⟨j, rfl⟩⟩
  have heS : eS i = ⟨emb i, hi⟩ := rfl
  change ((Equiv.permCongr eS π) ⟨emb i, hi⟩).1 = emb (π i)
  rw [← heS, Equiv.permCongr_apply, eS.symm_apply_apply]
  rfl

lemma embedPerm_apply_of_notMem {α : Type*} [Fintype α] [DecidableEq α] {L : ℕ}
    (emb : Fin L ↪ α) (π : Equiv.Perm (Fin L)) {y : α} (hy : y ∉ Finset.univ.image emb) :
    embedPerm emb π y = y := by
  dsimp only [embedPerm]
  exact Equiv.Perm.ofSubtype_apply_of_not_mem _ hy

lemma embedPerm_mul {α : Type*} [Fintype α] [DecidableEq α] {L : ℕ} (emb : Fin L ↪ α)
    (π₁ π₂ : Equiv.Perm (Fin L)) : embedPerm emb (π₁ * π₂) = embedPerm emb π₁ * embedPerm emb π₂ := by
  ext y
  by_cases hy : y ∈ Finset.univ.image emb
  · rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    simp only [Equiv.Perm.mul_apply, embedPerm_apply]
  · simp only [Equiv.Perm.mul_apply, embedPerm_apply_of_notMem emb _ hy]

lemma embedPerm_one {α : Type*} [Fintype α] [DecidableEq α] {L : ℕ} (emb : Fin L ↪ α) :
    embedPerm emb 1 = 1 := by
  ext y
  by_cases hy : y ∈ Finset.univ.image emb
  · rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    simp [embedPerm_apply]
  · simp [embedPerm_apply_of_notMem emb _ hy]

lemma sign_embedPerm {α : Type*} [Fintype α] [DecidableEq α] {L : ℕ} (emb : Fin L ↪ α)
    (π : Equiv.Perm (Fin L)) : Equiv.Perm.sign (embedPerm emb π) = Equiv.Perm.sign π := by
  dsimp only [embedPerm]
  rw [Equiv.Perm.sign_ofSubtype, Equiv.Perm.sign_permCongr]

/-- **Every permutation on a finite set is a product of two involutions (`alternating.md` §1):**
moreover, both involutions have support contained in `σ.support`. -/
theorem perm_eq_mul_two_involutions {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    ∃ τ₁ τ₂ : Equiv.Perm α,
      τ₁ * τ₁ = 1 ∧ τ₂ * τ₂ = 1 ∧
      τ₁.support ⊆ σ.support ∧ τ₂.support ⊆ σ.support ∧
      σ = τ₁ * τ₂ := by
  classical
  suffices h : ∀ (n : ℕ) (σ : Equiv.Perm α), σ.support.card ≤ n →
      ∃ τ₁ τ₂ : Equiv.Perm α,
        τ₁ * τ₁ = 1 ∧ τ₂ * τ₂ = 1 ∧
        τ₁.support ⊆ σ.support ∧ τ₂.support ⊆ σ.support ∧
        σ = τ₁ * τ₂ from h σ.support.card σ le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro σ hcard
    by_cases hemp : σ.support = ∅
    · have h1 : σ = 1 := Equiv.Perm.support_eq_empty_iff.mp hemp
      exact ⟨1, 1, by simp, by simp, by simp, by simp, by simp [h1]⟩
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      -- Consider the cycle of `x` under `σ`, of length `L = minimalPeriod σ x ≥ 2`.
      let L := Function.minimalPeriod σ x
      have hL_pos : 0 < L := Function.minimalPeriod_pos_of_mem_periodicPts
        (σ.injective.mem_periodicPts x)
      -- Orbit `O = {σ^[i] x | i : Fin L}` with bijection `orb : Fin L ≃ O`.
      let orbFun : Fin L → α := fun i => (σ ^[i.1]) x
      have horb_inj : Function.Injective orbFun := by
        intro i j hij
        exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt hij)
      let O : Finset α := Finset.univ.image orbFun
      have horb_mem : ∀ y ∈ O, ∃ i : Fin L, orbFun i = y := fun y hy => by
        rcases Finset.mem_image.mp hy with ⟨i, _, hi⟩
        exact ⟨i, hi⟩
      have hO_sub : O ⊆ σ.support := by
        intro y hy
        rcases horb_mem y hy with ⟨i, rfl⟩
        rw [Equiv.Perm.mem_support]
        intro hfix
        have h1 : (σ ^[i.1]) (σ x) = (σ ^[i.1]) x := by
          rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hfix]
        have hxfix : σ x = x := (σ ^ i.1).injective (by simpa [Equiv.Perm.coe_pow] using h1)
        exact (Equiv.Perm.mem_support.mp hx) hxfix
      -- Build the two involutions `c₂, c₁` on `O` via `refl2 L, refl1 L`, fixing `Oᶜ`.
      let emb : Fin L ↪ α := ⟨orbFun, horb_inj⟩
      let c₁ : Equiv.Perm α := embedPerm emb (refl1 L)
      let c₂ : Equiv.Perm α := embedPerm emb (refl2 L)
      have hc₁_sq : c₁ * c₁ = 1 := by
        dsimp only [c₁]; rw [← embedPerm_mul, refl1_sq, embedPerm_one]
      have hc₂_sq : c₂ * c₂ = 1 := by
        dsimp only [c₂]; rw [← embedPerm_mul, refl2_sq, embedPerm_one]
      have hc₁_supp : c₁.support ⊆ O := by
        intro y hy
        by_contra hyO
        exact (Equiv.Perm.mem_support.mp hy) (embedPerm_apply_of_notMem emb (refl1 L) hyO)
      have hc₂_supp : c₂.support ⊆ O := by
        intro y hy
        by_contra hyO
        exact (Equiv.Perm.mem_support.mp hy) (embedPerm_apply_of_notMem emb (refl2 L) hyO)
      have hc_mul_on_O : ∀ y ∈ O, (c₂ * c₁) y = σ y := by
        intro y hy
        rcases horb_mem y hy with ⟨i, rfl⟩
        have h1 : (c₂ * c₁) (emb i) = emb ((refl2 L * refl1 L) i) := by
          dsimp only [c₁, c₂]; rw [← embedPerm_mul, embedPerm_apply]
        rw [show orbFun i = emb i from rfl, h1]
        dsimp only [emb, Function.Embedding.coeFn_mk, orbFun]
        rw [refl2_mul_refl1 L i]
        have hmod := Function.iterate_mod_minimalPeriod_eq (f := σ) (x := x) (n := i.1 + 1)
        rw [Function.iterate_succ_apply'] at hmod
        exact hmod
      have hc_mul_off_O : ∀ y, y ∉ O → (c₂ * c₁) y = y := by
        intro y hyO
        simp [Equiv.Perm.mul_apply, c₁, c₂, embedPerm_apply_of_notMem emb _ hyO]
      -- Define residual permutation `σ' = (c₂ * c₁)⁻¹ * σ` supported on `σ.support \ O`.
      let σ' : Equiv.Perm α := (c₂ * c₁)⁻¹ * σ
      have hσ'_supp : σ'.support ⊆ σ.support \ O := by
        intro y hy
        have hne : σ' y ≠ y := Equiv.Perm.mem_support.mp hy
        have hyO : y ∉ O := by
          intro hyO
          apply hne
          simp only [σ', Equiv.Perm.mul_apply]
          rw [← hc_mul_on_O y hyO, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
        refine Finset.mem_sdiff.mpr ⟨?_, hyO⟩
        rw [Equiv.Perm.mem_support]
        intro hfix
        apply hne
        simp only [σ', Equiv.Perm.mul_apply, hfix]
        have : (c₂ * c₁)⁻¹ y = y := (Equiv.Perm.inv_eq_iff_eq.mpr (hc_mul_off_O y hyO).symm)
        exact this
      have hσ'_lt : σ'.support.card < n := by
        have hxO : x ∈ O := Finset.mem_image.mpr ⟨⟨0, hL_pos⟩, Finset.mem_univ _, rfl⟩
        have hss : σ.support \ O ⊂ σ.support := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.sdiff_subset, fun heq => ?_⟩
          have : x ∈ σ.support \ O := heq.symm ▸ hx
          exact (Finset.mem_sdiff.mp this).2 hxO
        have hlt := Finset.card_lt_card hss
        have hle := Finset.card_le_card hσ'_supp
        omega
      obtain ⟨r₁, r₂, hr₁_sq, hr₂_sq, hr₁_supp, hr₂_supp, hσ'_eq⟩ := ih σ'.support.card hσ'_lt σ' le_rfl
      -- Supports of `c₁, c₂` (⊆ O) are disjoint from supports of `r₁, r₂` (⊆ σ.support \ O)!
      have hdisj : ∀ p q : Equiv.Perm α, p.support ⊆ O → q.support ⊆ σ.support \ O →
          Equiv.Perm.Disjoint p q := by
        intro p q hp hq z
        by_cases hz : z ∈ p.support
        · right
          by_contra hqz
          have hzO : z ∈ O := hp hz
          have hzs : z ∈ σ.support \ O := hq (Equiv.Perm.mem_support.mpr hqz)
          exact (Finset.mem_sdiff.mp hzs).2 hzO
        · left
          exact Equiv.Perm.notMem_support.mp hz
      have hd_c2_r1 : Equiv.Perm.Disjoint c₂ r₁ := hdisj c₂ r₁ hc₂_supp (hr₁_supp.trans hσ'_supp)
      have hd_c1_r1 : Equiv.Perm.Disjoint c₁ r₁ := hdisj c₁ r₁ hc₁_supp (hr₁_supp.trans hσ'_supp)
      have hd_c1_r2 : Equiv.Perm.Disjoint c₁ r₂ := hdisj c₁ r₂ hc₁_supp (hr₂_supp.trans hσ'_supp)
      refine ⟨c₂ * r₁, c₁ * r₂, ?_, ?_, ?_, ?_, ?_⟩
      · calc
          (c₂ * r₁) * (c₂ * r₁) = c₂ * (r₁ * c₂) * r₁ := by group
          _ = c₂ * (c₂ * r₁) * r₁ := by rw [hd_c2_r1.commute.symm.eq]
          _ = (c₂ * c₂) * (r₁ * r₁) := by group
          _ = 1 := by rw [hc₂_sq, hr₁_sq, mul_one]
      · calc
          (c₁ * r₂) * (c₁ * r₂) = c₁ * (r₂ * c₁) * r₂ := by group
          _ = c₁ * (c₁ * r₂) * r₂ := by rw [hd_c1_r2.commute.symm.eq]
          _ = (c₁ * c₁) * (r₂ * r₂) := by group
          _ = 1 := by rw [hc₁_sq, hr₂_sq, mul_one]
      · exact (Equiv.Perm.support_mul_le c₂ r₁).trans
          (Finset.union_subset (hc₂_supp.trans hO_sub) ((hr₁_supp.trans hσ'_supp).trans Finset.sdiff_subset))
      · exact (Equiv.Perm.support_mul_le c₁ r₂).trans
          (Finset.union_subset (hc₁_supp.trans hO_sub) ((hr₂_supp.trans hσ'_supp).trans Finset.sdiff_subset))
      · have hσ_fac : σ = (c₂ * c₁) * σ' := by dsimp only [σ']; group
        calc
          σ = (c₂ * c₁) * (r₁ * r₂) := by rw [hσ_fac, hσ'_eq]
          _ = c₂ * (c₁ * r₁) * r₂ := by group
          _ = c₂ * (r₁ * c₁) * r₂ := by rw [hd_c1_r1.commute.eq]
          _ = (c₂ * r₁) * (c₁ * r₂) := by group

/-- Decomposition of an involution `τ : Equiv.Perm (Fin r)` into pairwise-disjoint transpositions
grouped by unordered cell pairs (`alternating.md` §1). -/
theorem involution_cell_decomp {r a : ℕ} (cell : Fin r → Fin a)
    (τ : Equiv.Perm (Fin r)) (hτ : τ * τ = 1) :
    ∃ (evens : List (Equiv.Perm (Fin r))) (swaps : List (Equiv.Perm (Fin r))),
      evens.length ≤ a * (a + 1) / 2 ∧
      swaps.length ≤ a * (a + 1) / 2 ∧
      (∀ e ∈ evens, Equiv.Perm.sign e = 1 ∧
        ∃ c₁ c₂ : Fin a, ∀ x ∈ e.support, cell x = c₁ ∨ cell x = c₂) ∧
      (∀ s ∈ swaps, s.IsSwap ∧
        ∃ c₁ c₂ : Fin a, ∀ x ∈ s.support, cell x = c₁ ∨ cell x = c₂) ∧
      τ = evens.prod * swaps.prod ∧
      τ = swaps.prod * evens.prod := by
  classical
  -- Unordered pair of points swapped by `τ`: index by `x ∈ P` where `x < τ x`.
  let P : Finset (Fin r) := Finset.univ.filter (fun x : Fin r => x < τ x)
  have hτ_inv : ∀ x : Fin r, τ (τ x) = x := fun x => by
    have := congrArg (fun p : Equiv.Perm (Fin r) => p x) hτ
    simpa [Equiv.Perm.mul_apply] using this
  -- Disjointness of `swap x (τ x)` for distinct `x, y ∈ P`.
  have hswap_disj : ∀ x ∈ P, ∀ y ∈ P, x ≠ y →
      Equiv.Perm.Disjoint (Equiv.swap x (τ x)) (Equiv.swap y (τ y)) := by
    intro x hx y hy hxy
    have hxlt : x < τ x := (Finset.mem_filter.mp hx).2
    have hylt : y < τ y := (Finset.mem_filter.mp hy).2
    intro z
    by_cases hzx : z = x ∨ z = τ x
    · right
      have hzy : z ≠ y := by
        rcases hzx with rfl | rfl
        · exact hxy
        · intro heq; rw [← heq, hτ_inv] at hylt; exact lt_asymm hxlt hylt
      have hzty : z ≠ τ y := by
        rcases hzx with rfl | rfl
        · intro heq; rw [heq, hτ_inv] at hxlt; exact lt_asymm hylt hxlt
        · intro heq; exact hxy (τ.injective heq)
      exact Equiv.swap_apply_of_ne_of_ne hzy hzty
    · left
      push Not at hzx
      exact Equiv.swap_apply_of_ne_of_ne hzx.1 hzx.2
  -- Product of swaps over any subset `S ⊆ P` (independent of order by pairwise commutativity).
  have hprod_comm_sub : ∀ (S : Finset (Fin r)), S ⊆ P →
      ∃ p : Equiv.Perm (Fin r),
        (∀ x ∈ S, p x = τ x ∧ p (τ x) = x) ∧
        (∀ z : Fin r, (∀ x ∈ S, z ≠ x ∧ z ≠ τ x) → p z = z) ∧
        Equiv.Perm.sign p = (-1 : Units ℤ) ^ S.card ∧
        p.support ⊆ S.biUnion (fun x => ({x, τ x} : Finset (Fin r))) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨1, fun _ h => by simp at h, fun _ _ => rfl, by simp, by simp⟩
    | @insert x₀ S hx₀ ih =>
      intro hsub
      have hx₀P : x₀ ∈ P := hsub (Finset.mem_insert_self x₀ S)
      have hSP : S ⊆ P := (Finset.subset_insert x₀ S).trans hsub
      obtain ⟨p, hp_on, hp_off, hp_sign, hp_supp⟩ := ih hSP
      have hx₀lt : x₀ < τ x₀ := (Finset.mem_filter.mp hx₀P).2
      have hx₀ne : x₀ ≠ τ x₀ := ne_of_lt hx₀lt
      let q := Equiv.swap x₀ (τ x₀) * p
      have hx₀_not_S : ∀ x ∈ S, x₀ ≠ x ∧ x₀ ≠ τ x := by
        intro x hx
        refine ⟨fun h => hx₀ (h ▸ hx), fun h => ?_⟩
        have hxlt : x < τ x := (Finset.mem_filter.mp (hSP hx)).2
        rw [h, hτ_inv] at hx₀lt
        exact lt_asymm hxlt hx₀lt
      have hτx₀_not_S : ∀ x ∈ S, τ x₀ ≠ x ∧ τ x₀ ≠ τ x := by
        intro x hx
        have hxlt : x < τ x := (Finset.mem_filter.mp (hSP hx)).2
        refine ⟨fun h => ?_, fun h => hx₀ ((τ.injective h) ▸ hx)⟩
        rw [← h, hτ_inv] at hxlt
        exact lt_asymm hx₀lt hxlt
      refine ⟨q, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · simp [q, hp_off x hx₀_not_S, hp_off (τ x) hτx₀_not_S]
        · have h1 := (hp_on x hxS).1
          have h2 := (hp_on x hxS).2
          have hτx_ne_x₀ : τ x ≠ x₀ := (hx₀_not_S x hxS).2.symm
          have hτx_ne_τx₀ : τ x ≠ τ x₀ := (hτx₀_not_S x hxS).2.symm
          have hx_ne_x₀ : x ≠ x₀ := (hx₀_not_S x hxS).1.symm
          have hx_ne_τx₀ : x ≠ τ x₀ := (hτx₀_not_S x hxS).1.symm
          simp [q, h1, h2, Equiv.swap_apply_of_ne_of_ne hτx_ne_x₀ hτx_ne_τx₀,
            Equiv.swap_apply_of_ne_of_ne hx_ne_x₀ hx_ne_τx₀]
      · intro z hz
        have hzx₀ := hz x₀ (Finset.mem_insert_self x₀ S)
        have hzS : ∀ x ∈ S, z ≠ x ∧ z ≠ τ x := fun x hx => hz x (Finset.mem_insert_of_mem hx)
        simp [q, hp_off z hzS, Equiv.swap_apply_of_ne_of_ne hzx₀.1 hzx₀.2]
      · rw [map_mul, Equiv.Perm.sign_swap hx₀ne, hp_sign, Finset.card_insert_of_notMem hx₀, pow_succ']
      · intro z hz
        rw [Finset.biUnion_insert]
        have hne : q z ≠ z := Equiv.Perm.mem_support.mp hz
        by_cases hzx₀ : z = x₀ ∨ z = τ x₀
        · exact Finset.mem_union_left _ (by rcases hzx₀ with rfl | rfl <;> simp)
        · push Not at hzx₀
          have hpz : p z ≠ z := by
            intro hfix
            apply hne
            simp [q, hfix, Equiv.swap_apply_of_ne_of_ne hzx₀.1 hzx₀.2]
          exact Finset.mem_union_right _ (hp_supp (Equiv.Perm.mem_support.mpr hpz))
  -- Partition `P` by unordered cell pairs `C := {(u, v) : Fin a × Fin a | u ≤ v}` (size = `a*(a+1)/2`).
  let pairs : Finset (Fin a × Fin a) := Finset.univ.filter (fun p : Fin a × Fin a => p.1 ≤ p.2)
  have hpairs_card : pairs.card = a * (a + 1) / 2 := by
    -- `2 * pairs.card = a * a + a = a * (a + 1)` by pairing `(u, v)` with `(v, u)`.
    have hdiag : (Finset.univ.filter (fun p : Fin a × Fin a => p.1 = p.2)).card = a := by
      have : Finset.univ.filter (fun p : Fin a × Fin a => p.1 = p.2) =
          Finset.univ.image (fun x : Fin a => (x, x)) := by
        ext ⟨u, v⟩; simp [eq_comm]
      rw [this, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    have hlt : (Finset.univ.filter (fun p : Fin a × Fin a => p.1 < p.2)).card =
        (Finset.univ.filter (fun p : Fin a × Fin a => p.2 < p.1)).card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1))
        (fun p hp => by simp at hp ⊢; exact hp)
        (fun _ _ _ _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
        (fun p hp => ⟨(p.2, p.1), by simp at hp ⊢; exact hp, rfl⟩)
    have hpart1 : pairs.card = (Finset.univ.filter (fun p : Fin a × Fin a => p.1 < p.2)).card + a := by
      calc
        pairs.card = ((Finset.univ.filter (fun p : Fin a × Fin a => p.1 < p.2)) ∪
            (Finset.univ.filter (fun p : Fin a × Fin a => p.1 = p.2))).card := by
          congr 1; ext ⟨u, v⟩; simp [pairs, le_iff_lt_or_eq]
        _ = (Finset.univ.filter (fun p : Fin a × Fin a => p.1 < p.2)).card +
            (Finset.univ.filter (fun p : Fin a × Fin a => p.1 = p.2)).card := by
          refine Finset.card_union_of_disjoint ?_
          rw [Finset.disjoint_left]; intro p h1 h2; simp at h1 h2; exact ne_of_lt h1 h2
        _ = (Finset.univ.filter (fun p : Fin a × Fin a => p.1 < p.2)).card + a := by rw [hdiag]
    have hpart2 : (Finset.univ : Finset (Fin a × Fin a)).card =
        pairs.card + (Finset.univ.filter (fun p : Fin a × Fin a => p.2 < p.1)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext ⟨u, v⟩; simp [pairs, le_or_gt]
      · rw [Finset.disjoint_left]; intro p h1 h2; simp [pairs] at h1 h2; exact not_lt_of_ge h1 h2
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hpart2
    have h2 : 2 * pairs.card = a * (a + 1) := by nlinarith
    omega
  let cellPair (x : Fin r) : Fin a × Fin a :=
    if cell x ≤ cell (τ x) then (cell x, cell (τ x)) else (cell (τ x), cell x)
  have hcellPair_mem : ∀ x : Fin r, cellPair x ∈ pairs := fun x => by
    unfold cellPair pairs
    split_ifs with h <;> simp [h, le_of_not_ge]
  -- For each cell pair `uv ∈ pairs`, let `S_uv = P.filter (fun x => cellPair x = uv)`.
  -- Split `S_uv` into an even-sized subset `E_uv` and an optional leftover element `L_uv`.
  have hsplit_pair : ∀ uv ∈ pairs,
      ∃ (e : Equiv.Perm (Fin r)) (l : Option (Fin r)),
        Equiv.Perm.sign e = 1 ∧
        (∀ x ∈ e.support, cell x = uv.1 ∨ cell x = uv.2) ∧
        (∀ x, l = some x → x ∈ P.filter (fun z => cellPair z = uv)) ∧
        (let S := P.filter (fun z => cellPair z = uv)
         let S_even := match l with | none => S | some x₀ => S.erase x₀
         (∀ x ∈ S_even, e x = τ x ∧ e (τ x) = x) ∧
         (∀ z, (∀ x ∈ S_even, z ≠ x ∧ z ≠ τ x) → e z = z)) := by
    intro uv _
    let S := P.filter (fun z => cellPair z = uv)
    have hSP : S ⊆ P := Finset.filter_subset _ _
    have hcell_in : ∀ x ∈ S, (cell x = uv.1 ∨ cell x = uv.2) ∧
        (cell (τ x) = uv.1 ∨ cell (τ x) = uv.2) := by
      intro x hx
      have hcp : cellPair x = uv := (Finset.mem_filter.mp hx).2
      unfold cellPair at hcp
      split_ifs at hcp <;> rw [← hcp] <;> simp
    by_cases hev : Even S.card
    · obtain ⟨e, he_on, he_off, he_sign, he_supp⟩ := hprod_comm_sub S hSP
      have hsign1 : Equiv.Perm.sign e = 1 := by
        rw [he_sign]; exact Even.neg_one_pow hev
      refine ⟨e, none, hsign1, ?_, fun _ h => by simp at h, he_on, he_off⟩
      intro z hz
      rcases Finset.mem_biUnion.mp (he_supp hz) with ⟨x, hxS, hzx⟩
      rcases Finset.mem_insert.mp hzx with hzx1 | hzx'
      · rw [hzx1]; exact (hcell_in x hxS).1
      · rw [Finset.mem_singleton.mp hzx']; exact (hcell_in x hxS).2
    · have hne : S.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        exact hev (by simp [hemp])
      obtain ⟨x₀, hx₀⟩ := hne
      let S' := S.erase x₀
      have hS'_even : Even S'.card := by
        rw [Finset.card_erase_of_mem hx₀]
        rcases Nat.not_even_iff_odd.mp hev with ⟨k, hk⟩
        exact ⟨k, by omega⟩
      obtain ⟨e, he_on, he_off, he_sign, he_supp⟩ := hprod_comm_sub S' ((Finset.erase_subset x₀ S).trans hSP)
      have hsign1 : Equiv.Perm.sign e = 1 := by
        rw [he_sign]; exact Even.neg_one_pow hS'_even
      refine ⟨e, some x₀, hsign1, ?_, fun x hx => by injection hx with h; exact h ▸ hx₀, he_on, he_off⟩
      intro z hz
      rcases Finset.mem_biUnion.mp (he_supp hz) with ⟨x, hxS', hzx⟩
      have hxS : x ∈ S := Finset.mem_of_mem_erase hxS'
      rcases Finset.mem_insert.mp hzx with hzx1 | hzx'
      · rw [hzx1]; exact (hcell_in x hxS).1
      · rw [Finset.mem_singleton.mp hzx']; exact (hcell_in x hxS).2
  -- Assemble lists `evens` and `swaps` over `pairs.toList`!
  let pairList := pairs.toList
  have hpl_nodup : pairList.Nodup := Finset.nodup_toList pairs
  have hpl_len : pairList.length = a * (a + 1) / 2 := by
    rw [Finset.length_toList, hpairs_card]
  choose eFun lFun heSign heSupp hlMem heAct using hsplit_pair
  let evens : List (Equiv.Perm (Fin r)) :=
    pairList.pmap (fun uv huv => eFun uv huv) (fun uv huv => (Finset.mem_toList.mp huv))
  let leftPts : List (Fin r) :=
    (pairList.pmap (fun uv huv => lFun uv huv) (fun uv huv => (Finset.mem_toList.mp huv))).filterMap id
  let swaps : List (Equiv.Perm (Fin r)) := leftPts.map (fun x => Equiv.swap x (τ x))
  have hevens_len : evens.length ≤ a * (a + 1) / 2 := by
    simp [evens, hpl_len]
  have hswaps_len : swaps.length ≤ a * (a + 1) / 2 := by
    have h1 : leftPts.length ≤ (pairList.pmap (fun uv huv => lFun uv huv)
        (fun uv huv => (Finset.mem_toList.mp huv))).length := List.length_filterMap_le _ _
    simp only [swaps, List.length_map, List.length_pmap, hpl_len] at h1 ⊢
    exact h1
  -- Show every `x ∈ P` belongs EITHER to `S_even` of its unique pair `uv = cellPair x`, OR to `leftPts`,
  -- and that all permutations in `evens ++ swaps` have pairwise disjoint supports covering `P`!
  -- Hence `evens.prod * swaps.prod = τ` AND `swaps.prod * evens.prod = τ`!
  have hevens_spec : ∀ e ∈ evens, Equiv.Perm.sign e = 1 ∧
      ∃ c₁ c₂ : Fin a, ∀ x ∈ e.support, cell x = c₁ ∨ cell x = c₂ := by
    intro e he
    rcases List.mem_pmap.mp he with ⟨uv, huv, rfl⟩
    exact ⟨heSign uv _, uv.1, uv.2, heSupp uv _⟩
  have hleftPts_P : ∀ x ∈ leftPts, x ∈ P := by
    intro x hx
    rcases List.mem_filterMap.mp hx with ⟨opt, hopt, hid⟩
    rcases List.mem_pmap.mp hopt with ⟨uv, huv, rfl⟩
    have hl := hlMem uv (Finset.mem_toList.mp huv) x (by simpa using hid)
    exact (Finset.mem_filter.mp hl).1
  have hswaps_spec : ∀ s ∈ swaps, s.IsSwap ∧
      ∃ c₁ c₂ : Fin a, ∀ x ∈ s.support, cell x = c₁ ∨ cell x = c₂ := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨x, hx, rfl⟩
    have hxP : x ∈ P := hleftPts_P x hx
    have hne : x ≠ τ x := ne_of_lt (Finset.mem_filter.mp hxP).2
    refine ⟨⟨x, τ x, hne, rfl⟩, cell x, cell (τ x), fun z hz => ?_⟩
    have hsub : (Equiv.swap x (τ x)).support ⊆ {x, τ x} := by
      intro w hw
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact (Equiv.Perm.mem_support.mp hw) (Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2)
    rcases Finset.mem_insert.mp (hsub hz) with rfl | h2
    · exact Or.inl rfl
    · rw [Finset.mem_singleton.mp h2]; exact Or.inr rfl
  -- Pointwise verification of `evens.prod` and `swaps.prod`:
  have hleft_iff : ∀ x : Fin r, x ∈ leftPts ↔
      ∃ huv : cellPair x ∈ pairs, lFun (cellPair x) huv = some x := by
    intro x
    constructor
    · intro hx
      rcases List.mem_filterMap.mp hx with ⟨opt, hopt, hid⟩
      rcases List.mem_pmap.mp hopt with ⟨uv, huv, rfl⟩
      have hl := hlMem uv (Finset.mem_toList.mp huv) x (by simpa using hid)
      have hcp : cellPair x = uv := (Finset.mem_filter.mp hl).2
      subst hcp
      exact ⟨Finset.mem_toList.mp huv, by simpa using hid⟩
    · rintro ⟨huv, heq⟩
      exact List.mem_filterMap.mpr ⟨some x,
        List.mem_pmap.mpr ⟨cellPair x, Finset.mem_toList.mpr huv, heq⟩, rfl⟩
  -- Auxiliary: product of a list of permutations that all fix `z` fixes `z`.
  have hprod_fix : ∀ (L : List (Equiv.Perm (Fin r))) (z : Fin r),
      (∀ p ∈ L, p z = z) → L.prod z = z := by
    intro L z hL
    induction L with
    | nil => rfl
    | cons a tl ihl =>
      simp only [List.prod_cons, Equiv.Perm.mul_apply]
      rw [ihl (fun p hp => hL p (List.mem_cons_of_mem _ hp)), hL a List.mem_cons_self]
  -- Auxiliary: if `a` appears once in `L` (`L` has unique element not fixing `z`, and `a z` is
  -- also fixed by all other elements of `L`), then `L.prod z = a z`!
  have hprod_unique_act : ∀ (L : List (Equiv.Perm (Fin r))) (z w : Fin r),
      (∀ p ∈ L, (p z = z ∧ p w = w) ∨ (p z = w ∧ p w = z)) →
      (L.countP (fun p => decide (p z = w ∧ p w = z)) = 1 → L.prod z = w) ∧
      (L.countP (fun p => decide (p z = w ∧ p w = z)) = 0 → L.prod z = z) := by
    intro L z w
    induction L with
    | nil =>
      intro _
      exact ⟨fun h => by simp at h, fun _ => rfl⟩
    | cons a tl ihl =>
      intro hL
      have htl := ihl (fun p hp => hL p (List.mem_cons_of_mem _ hp))
      have ha := hL a List.mem_cons_self
      by_cases hact : a z = w ∧ a w = z
      · constructor
        · intro hc1
          simp only [List.countP_cons, decide_eq_true hact, ite_true] at hc1
          have hc0 : tl.countP (fun p => decide (p z = w ∧ p w = z)) = 0 := by omega
          simp only [List.prod_cons, Equiv.Perm.mul_apply, htl.2 hc0, hact.1]
        · intro hc0
          simp only [List.countP_cons, decide_eq_true hact, ite_true] at hc0
          omega
      · have hfix : a z = z ∧ a w = w := ha.resolve_right hact
        constructor
        · intro hc1
          simp only [List.countP_cons, decide_eq_false hact] at hc1
          simp only [List.prod_cons, Equiv.Perm.mul_apply, htl.1 hc1, hfix.2]
        · intro hc0
          simp only [List.countP_cons, decide_eq_false hact] at hc0
          simp only [List.prod_cons, Equiv.Perm.mul_apply, htl.2 hc0, hfix.1]
  -- Helper: action of `evens.prod` and `swaps.prod` on every `z : Fin r`!
  have hacts : ∀ z : Fin r,
      (τ z = z → evens.prod z = z ∧ swaps.prod z = z) ∧
      (τ z ≠ z →
        let x := min z (τ z)
        (x ∈ leftPts → evens.prod z = z ∧ evens.prod (τ z) = τ z ∧ swaps.prod z = τ z ∧ swaps.prod (τ z) = z) ∧
        (x ∉ leftPts → evens.prod z = τ z ∧ evens.prod (τ z) = z ∧ swaps.prod z = z ∧ swaps.prod (τ z) = τ z)) := by
    intro z
    constructor
    · intro hfix
      constructor
      · refine hprod_fix evens z fun e he => ?_
        rcases List.mem_pmap.mp he with ⟨uv, huv, rfl⟩
        refine (heAct uv (Finset.mem_toList.mp huv)).2 z fun x hx => ?_
        have hxP : x ∈ P := by
          cases hopt : lFun uv (Finset.mem_toList.mp huv) with
          | none =>
            simp only [hopt] at hx; exact (Finset.mem_filter.mp hx).1
          | some x₀ =>
            simp only [hopt] at hx; exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1
        have hxlt : x < τ x := (Finset.mem_filter.mp hxP).2
        refine ⟨fun h => ?_, fun h => ?_⟩
        · subst h; rw [hfix] at hxlt; exact lt_irrefl _ hxlt
        · rw [h, hτ_inv] at hfix; exact (ne_of_lt hxlt) hfix
      · refine hprod_fix swaps z fun s hs => ?_
        rcases List.mem_map.mp hs with ⟨x, hx, rfl⟩
        have hxlt : x < τ x := (Finset.mem_filter.mp (hleftPts_P x hx)).2
        have h1 : z ≠ x := by rintro rfl; rw [hfix] at hxlt; exact lt_irrefl _ hxlt
        have h2 : z ≠ τ x := by intro h; rw [h, hτ_inv] at hfix; exact (ne_of_lt hxlt) hfix
        exact Equiv.swap_apply_of_ne_of_ne h1 h2
    · intro hne
      let x := min z (τ z)
      have hx_cases : (x = z ∧ z < τ z) ∨ (x = τ z ∧ τ z < z) := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inr ⟨min_eq_right hlt.le, hlt⟩
        · exact Or.inl ⟨min_eq_left hgt.le, hgt⟩
      have hxP : x ∈ P := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
        rcases hx_cases with ⟨hxz, hlt⟩ | ⟨hxτz, hgt⟩
        · rw [hxz]; exact hlt
        · rw [hxτz, hτ_inv]; exact hgt
      have huv_x : cellPair x ∈ pairs := hcellPair_mem x
      -- Check every `e ∈ evens` either fixes `{z, τ z}` or swaps `{z, τ z}`!
      have hev_dich : ∀ e ∈ evens, (e z = z ∧ e (τ z) = τ z) ∨ (e z = τ z ∧ e (τ z) = z) := by
        intro e he
        rcases List.mem_pmap.mp he with ⟨uv, huv, rfl⟩
        let huv' := Finset.mem_toList.mp huv
        by_cases hmatch : uv = cellPair x ∧ lFun uv huv' ≠ some x
        · right
          have hx_in : x ∈ (match lFun uv huv' with
              | none => P.filter (fun w => cellPair w = uv)
              | some x₀ => (P.filter (fun w => cellPair w = uv)).erase x₀) := by
            cases hopt : lFun uv huv' with
            | none => exact Finset.mem_filter.mpr ⟨hxP, hmatch.1.symm⟩
            | some x₀ =>
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hxP, hmatch.1.symm⟩⟩
              intro hEq; exact hmatch.2 (by rw [hopt, hEq])
          have hact := (heAct uv huv').1 x hx_in
          rcases hx_cases with ⟨hxz, _⟩ | ⟨hxτz, _⟩
          · rw [← hxz]; exact hact
          · rw [hxτz, hτ_inv] at hact; exact ⟨hact.2, hact.1⟩
        · left
          have hnot_in : ∀ w ∈ (match lFun uv huv' with
              | none => P.filter (fun w => cellPair w = uv)
              | some x₀ => (P.filter (fun w => cellPair w = uv)).erase x₀),
              (z ≠ w ∧ z ≠ τ w) ∧ (τ z ≠ w ∧ τ z ≠ τ w) := by
            intro w hw
            have hwP : w ∈ P := by
              cases hopt : lFun uv huv' with
              | none => simp only [hopt] at hw; exact (Finset.mem_filter.mp hw).1
              | some x₀ => simp only [hopt] at hw; exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).1
            have hw_ne_x : w ≠ x := by
              rintro rfl
              apply hmatch
              cases hopt : lFun uv huv' with
              | none =>
                simp only [hopt] at hw
                exact ⟨(Finset.mem_filter.mp hw).2.symm, by simp⟩
              | some x₀ =>
                simp only [hopt] at hw
                exact ⟨(Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).2.symm,
                  fun h => (Finset.mem_erase.mp hw).1 (Option.some.inj h).symm⟩
            have hzw : z ≠ w ∧ z ≠ τ w := by
              rcases hx_cases with ⟨hxz, _⟩ | ⟨hxτz, _⟩
              · rw [← hxz]
                refine ⟨hw_ne_x.symm, fun h => ?_⟩
                have hlt1 : x < τ x := (Finset.mem_filter.mp hxP).2
                have hlt2 : w < τ w := (Finset.mem_filter.mp hwP).2
                rw [h, hτ_inv] at hlt1; exact lt_asymm hlt1 hlt2
              · have hzx : z = τ x := by rw [hxτz, hτ_inv]
                rw [hzx]
                refine ⟨fun h => ?_, fun h => hw_ne_x (τ.injective h.symm)⟩
                have hlt1 : x < τ x := (Finset.mem_filter.mp hxP).2
                have hlt2 : w < τ w := (Finset.mem_filter.mp hwP).2
                rw [← h, hτ_inv] at hlt2; exact lt_asymm hlt1 hlt2
            have hτzw : τ z ≠ w ∧ τ z ≠ τ w := by
              rcases hx_cases with ⟨hxz, _⟩ | ⟨hxτz, _⟩
              · rw [← hxz]
                refine ⟨fun h => ?_, fun h => hw_ne_x (τ.injective h.symm)⟩
                have hlt1 : x < τ x := (Finset.mem_filter.mp hxP).2
                have hlt2 : w < τ w := (Finset.mem_filter.mp hwP).2
                rw [← h, hτ_inv] at hlt2; exact lt_asymm hlt1 hlt2
              · rw [← hxτz]
                refine ⟨hw_ne_x.symm, fun h => ?_⟩
                have hlt1 : x < τ x := (Finset.mem_filter.mp hxP).2
                have hlt2 : w < τ w := (Finset.mem_filter.mp hwP).2
                rw [h, hτ_inv] at hlt1; exact lt_asymm hlt1 hlt2
            exact ⟨hzw, hτzw⟩
          exact ⟨(heAct uv huv').2 z (fun w hw => (hnot_in w hw).1),
            (heAct uv huv').2 (τ z) (fun w hw => (hnot_in w hw).2)⟩
      have hsw_dich : ∀ s ∈ swaps, (s z = z ∧ s (τ z) = τ z) ∨ (s z = τ z ∧ s (τ z) = z) := by
        intro s hs
        rcases List.mem_map.mp hs with ⟨w, hw, rfl⟩
        by_cases hwx : w = x
        · subst hwx; right
          rcases hx_cases with ⟨hxz, _⟩ | ⟨hxτz, _⟩
          · rw [hxz]; simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
          · rw [hxτz, hτ_inv]; simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
        · left
          have hwP := hleftPts_P w hw
          have hlt1 : x < τ x := (Finset.mem_filter.mp hxP).2
          have hlt2 : w < τ w := (Finset.mem_filter.mp hwP).2
          have h1 : x ≠ w ∧ x ≠ τ w := ⟨Ne.symm hwx, fun h => by
            rw [h, hτ_inv] at hlt1; exact lt_asymm hlt1 hlt2⟩
          have h2 : τ x ≠ w ∧ τ x ≠ τ w := ⟨fun h => by
            rw [← h, hτ_inv] at hlt2; exact lt_asymm hlt1 hlt2,
            fun h => hwx (τ.injective h.symm)⟩
          rcases hx_cases with ⟨hxz, _⟩ | ⟨hxτz, _⟩
          · rw [← hxz]; exact ⟨Equiv.swap_apply_of_ne_of_ne h1.1 h1.2, Equiv.swap_apply_of_ne_of_ne h2.1 h2.2⟩
          · rw [hxτz, hτ_inv] at h2
            rw [← hxτz]; exact ⟨Equiv.swap_apply_of_ne_of_ne h2.1 h2.2, Equiv.swap_apply_of_ne_of_ne h1.1 h1.2⟩
      -- Note `leftPts` is `Nodup` since `pairList.Nodup` and each `lFun uv` produces a point with `cellPair = uv`!
      have hleft_nodup : leftPts.Nodup := by
        -- Prove directly via `List.Nodup` on `pmap` + `filterMap`: distinct `uv₁ ≠ uv₂` produce distinct points.
        have hgen : ∀ (L : List (Fin a × Fin a)) (hL : ∀ uv ∈ L, uv ∈ pairs), L.Nodup →
            ((L.pmap (fun uv huv => lFun uv huv) hL).filterMap id).Nodup := by
          intro L
          induction L with
          | nil => intro _ _; simp
          | cons uv tl ihL =>
            intro hL hnd
            rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
            simp only [List.pmap, List.filterMap_cons]
            cases hopt : lFun uv (hL uv List.mem_cons_self) with
            | none => exact ihL (fun w hw => hL w (List.mem_cons_of_mem _ hw)) hnd'
            | some x₀ =>
              refine List.nodup_cons.mpr ⟨?_, ihL (fun w hw => hL w (List.mem_cons_of_mem _ hw)) hnd'⟩
              intro hmem
              rcases List.mem_filterMap.mp hmem with ⟨opt, hopt', hid⟩
              rcases List.mem_pmap.mp hopt' with ⟨uv', huv', rfl⟩
              have hl1 := hlMem uv (hL uv List.mem_cons_self) x₀ hopt
              have hl2 := hlMem uv' (hL uv' (List.mem_cons_of_mem _ huv')) x₀ (by simpa using hid)
              have hEq : uv = uv' := (Finset.mem_filter.mp hl1).2.symm.trans (Finset.mem_filter.mp hl2).2
              exact hnot (hEq ▸ huv')
        exact hgen pairList _ hpl_nodup
      -- Count how many times `e ∈ evens` acts as a swap on `{z, τ z}` (0 if `x ∈ leftPts`, 1 if `x ∉ leftPts`).
      have hev_count : ∀ (L : List (Fin a × Fin a)) (hL : ∀ uv ∈ L, uv ∈ pairs), L.Nodup →
          let E := L.pmap (fun uv huv => eFun uv huv) hL
          E.countP (fun p => decide (p z = τ z ∧ p (τ z) = z)) =
            if (cellPair x ∈ L ∧ x ∉ leftPts) then 1 else 0 := by
        intro L
        induction L with
        | nil => intro _ _; simp
        | cons uv tl ihL =>
          intro hL hnd
          rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
          have iht := ihL (fun w hw => hL w (List.mem_cons_of_mem _ hw)) hnd'
          dsimp only [List.pmap]
          rw [List.countP_cons]
          have hcond : (eFun uv (hL uv List.mem_cons_self) z = τ z ∧
              eFun uv (hL uv List.mem_cons_self) (τ z) = z) ↔
              (uv = cellPair x ∧ x ∉ leftPts) := by
            constructor
            · intro hact
              by_contra hneg
              -- Otherwise `eFun uv` fixes `z`, contradicting `τ z ≠ z`!
              have hfix : eFun uv (hL uv List.mem_cons_self) z = z := by
                by_cases huveq : uv = cellPair x
                · have hxin : x ∈ leftPts := by
                    by_contra hnx; exact hneg ⟨huveq, hnx⟩
                  obtain ⟨huv', hle⟩ := (hleft_iff x).mp hxin
                  have hle' : lFun uv (hL uv List.mem_cons_self) = some x := by
                    subst huveq; exact hle
                  refine (heAct uv (hL uv List.mem_cons_self)).2 z fun w hw => ?_
                  simp only [hle'] at hw
                  have hw_ne_x : w ≠ x := (Finset.mem_erase.mp hw).1
                  have hwP : w ∈ P := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).1
                  have hlt1 : x < τ x := (Finset.mem_filter.mp hxP).2
                  have hlt2 : w < τ w := (Finset.mem_filter.mp hwP).2
                  rcases hx_cases with ⟨hxz, _⟩ | ⟨hxz, _⟩
                  · rw [← hxz]; exact ⟨hw_ne_x.symm, fun h => by rw [h, hτ_inv] at hlt1; exact lt_asymm hlt1 hlt2⟩
                  · have hzx : z = τ x := by rw [hxz, hτ_inv]
                    rw [hzx]
                    exact ⟨fun h => by rw [← h, hτ_inv] at hlt2; exact lt_asymm hlt1 hlt2,
                      fun h => hw_ne_x (τ.injective h.symm)⟩
                · refine (heAct uv (hL uv List.mem_cons_self)).2 z fun w hw => ?_
                  have hwS : w ∈ P.filter (fun q => cellPair q = uv) := by
                    cases hopt : lFun uv (hL uv List.mem_cons_self) with
                    | none => simpa [hopt] using hw
                    | some x₀ => simp only [hopt] at hw; exact Finset.mem_of_mem_erase hw
                  have hwP : w ∈ P := (Finset.mem_filter.mp hwS).1
                  have hw_ne_x : w ≠ x := fun h => huveq ((Finset.mem_filter.mp hwS).2.symm.trans (congrArg cellPair h))
                  have hlt1 : x < τ x := (Finset.mem_filter.mp hxP).2
                  have hlt2 : w < τ w := (Finset.mem_filter.mp hwP).2
                  rcases hx_cases with ⟨hxz, _⟩ | ⟨hxz, _⟩
                  · rw [← hxz]; exact ⟨hw_ne_x.symm, fun h => by rw [h, hτ_inv] at hlt1; exact lt_asymm hlt1 hlt2⟩
                  · have hzx : z = τ x := by rw [hxz, hτ_inv]
                    rw [hzx]
                    exact ⟨fun h => by rw [← h, hτ_inv] at hlt2; exact lt_asymm hlt1 hlt2,
                      fun h => hw_ne_x (τ.injective h.symm)⟩
              exact hne (hact.1.symm.trans hfix)
            · rintro ⟨rfl, hnx⟩
              have hl_ne : lFun (cellPair x) (hL (cellPair x) List.mem_cons_self) ≠ some x :=
                fun heq => hnx ((hleft_iff x).mpr ⟨hL _ List.mem_cons_self, heq⟩)
              have hx_in : x ∈ (match lFun (cellPair x) (hL (cellPair x) List.mem_cons_self) with
                  | none => P.filter (fun w => cellPair w = cellPair x)
                  | some x₀ => (P.filter (fun w => cellPair w = cellPair x)).erase x₀) := by
                cases hopt : lFun (cellPair x) (hL (cellPair x) List.mem_cons_self) with
                | none => exact Finset.mem_filter.mpr ⟨hxP, rfl⟩
                | some x₀ =>
                  exact Finset.mem_erase.mpr ⟨fun h => hl_ne (by rw [hopt, h]),
                    Finset.mem_filter.mpr ⟨hxP, rfl⟩⟩
              have hact := (heAct (cellPair x) (hL (cellPair x) List.mem_cons_self)).1 x hx_in
              rcases hx_cases with ⟨hxz, _⟩ | ⟨hxτz, _⟩
              · rw [← hxz]; exact hact
              · have hzx : z = τ x := by rw [hxτz, hτ_inv]
                rw [hzx, hτ_inv]; exact ⟨hact.2, hact.1⟩
          by_cases h1 : uv = cellPair x ∧ x ∉ leftPts
          · have hnot' : cellPair x ∉ tl := h1.1 ▸ hnot
            have hmem_head : cellPair x ∈ uv :: tl := h1.1 ▸ List.mem_cons_self
            have hL0 : (if cellPair x ∈ tl ∧ x ∉ leftPts then 1 else 0) = 0 := by
              split_ifs with h
              · exact absurd h.1 hnot'
              · rfl
            have hR1 : (if cellPair x ∈ uv :: tl ∧ x ∉ leftPts then 1 else 0) = 1 := by
              split_ifs with h
              · rfl
              · exact absurd ⟨hmem_head, h1.2⟩ h
            simp only [decide_eq_true (hcond.mpr h1), ↓reduceIte, iht, hL0, hR1]
          · simp only [decide_eq_false (fun h => h1 (hcond.mp h)), Bool.false_eq_true, ↓reduceIte,
              add_zero, iht]
            have hiff : (cellPair x ∈ tl ∧ x ∉ leftPts) ↔ (cellPair x ∈ uv :: tl ∧ x ∉ leftPts) := by
              constructor
              · rintro ⟨htl, hnx⟩; exact ⟨List.mem_cons_of_mem _ htl, hnx⟩
              · rintro ⟨hmem, hnx⟩
                rcases List.mem_cons.mp hmem with heq | htl
                · exact absurd ⟨heq.symm, hnx⟩ h1
                · exact ⟨htl, hnx⟩
            exact if_congr hiff rfl rfl
      have hsw_count : ∀ (L : List (Fin r)), L.Nodup → (∀ w ∈ L, w ∈ P) →
          (L.map (fun w => Equiv.swap w (τ w))).countP (fun p => decide (p z = τ z ∧ p (τ z) = z)) =
            if x ∈ L then 1 else 0 := by
        intro L
        induction L with
        | nil => intro _ _; simp
        | cons w tl ihL =>
          intro hnd hLP
          rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
          have iht := ihL hnd' (fun u hu => hLP u (List.mem_cons_of_mem _ hu))
          rw [List.map_cons, List.countP_cons, iht]
          have hcond : (Equiv.swap w (τ w) z = τ z ∧ Equiv.swap w (τ w) (τ z) = z) ↔ w = x := by
            constructor
            · intro hact
              by_contra hwx
              have hwP := hLP w List.mem_cons_self
              have hlt1 : x < τ x := (Finset.mem_filter.mp hxP).2
              have hlt2 : w < τ w := (Finset.mem_filter.mp hwP).2
              have h1 : x ≠ w ∧ x ≠ τ w := ⟨Ne.symm hwx, fun h => by
                rw [h, hτ_inv] at hlt1; exact lt_asymm hlt1 hlt2⟩
              have h2 : τ x ≠ w ∧ τ x ≠ τ w := ⟨fun h => by
                rw [← h, hτ_inv] at hlt2; exact lt_asymm hlt1 hlt2,
                fun h => hwx (τ.injective h.symm)⟩
              have hfix : Equiv.swap w (τ w) z = z := by
                rcases hx_cases with ⟨hxz, _⟩ | ⟨hxτz, _⟩
                · rw [← hxz]; exact Equiv.swap_apply_of_ne_of_ne h1.1 h1.2
                · rw [hxτz, hτ_inv] at h2; exact Equiv.swap_apply_of_ne_of_ne h2.1 h2.2
              exact hne (hact.1.symm.trans hfix)
            · rintro rfl
              rcases hx_cases with ⟨hxz, _⟩ | ⟨hxτz, _⟩
              · rw [hxz]; simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
              · rw [hxτz, hτ_inv]; simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
          by_cases hwx : w = x
          · subst hwx
            simp [decide_eq_true (hcond.mpr rfl), hnot]
          · simp only [decide_eq_false (fun h => hwx (hcond.mp h)), Bool.false_eq_true, ↓reduceIte]
            by_cases htl : x ∈ tl
            · simp [htl, List.mem_cons_of_mem _ htl]
            · have hneg : x ∉ w :: tl := by
                intro hmem
                rcases List.mem_cons.mp hmem with rfl | h'
                · exact hwx rfl
                · exact htl h'
              simp [htl, hneg]
      have hev_c := hev_count pairList (fun _ huv => Finset.mem_toList.mp huv) hpl_nodup
      have hsw_c := hsw_count leftPts hleft_nodup hleftPts_P
      have hcp_in : cellPair x ∈ pairList := Finset.mem_toList.mpr huv_x
      have hev_u := hprod_unique_act evens z (τ z) hev_dich
      have hev_u' := hprod_unique_act evens (τ z) z (fun e he => by
        rcases hev_dich e he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h2, h1⟩
        · exact Or.inr ⟨h2, h1⟩)
      have hsw_u := hprod_unique_act swaps z (τ z) hsw_dich
      have hsw_u' := hprod_unique_act swaps (τ z) z (fun s hs => by
        rcases hsw_dich s hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h2, h1⟩
        · exact Or.inr ⟨h2, h1⟩)
      have hcp_symm : ∀ L : List (Equiv.Perm (Fin r)),
          L.countP (fun p => decide (p (τ z) = z ∧ p z = τ z)) =
          L.countP (fun p => decide (p z = τ z ∧ p (τ z) = z)) := fun L => by
        congr 1; ext p; simp [and_comm]
      constructor
      · intro hxin
        have hev0 : evens.countP (fun p => decide (p z = τ z ∧ p (τ z) = z)) = 0 :=
          hev_c.trans (by simp [hcp_in, x, hxin])
        have hsw1 : swaps.countP (fun p => decide (p z = τ z ∧ p (τ z) = z)) = 1 :=
          hsw_c.trans (by simp [x, hxin])
        exact ⟨hev_u.2 hev0, hev_u'.2 (by rw [hcp_symm]; exact hev0),
          hsw_u.1 hsw1, hsw_u'.1 (by rw [hcp_symm]; exact hsw1)⟩
      · intro hxnot
        have hev1 : evens.countP (fun p => decide (p z = τ z ∧ p (τ z) = z)) = 1 :=
          hev_c.trans (by simp [hcp_in, x, hxnot])
        have hsw0 : swaps.countP (fun p => decide (p z = τ z ∧ p (τ z) = z)) = 0 :=
          hsw_c.trans (by simp [x, hxnot])
        exact ⟨hev_u.1 hev1, hev_u'.1 (by rw [hcp_symm]; exact hev1),
          hsw_u.2 hsw0, hsw_u'.2 (by rw [hcp_symm]; exact hsw0)⟩
  refine ⟨evens, swaps, hevens_len, hswaps_len, hevens_spec, hswaps_spec, ?_, ?_⟩
  · ext z
    simp only [Equiv.Perm.mul_apply]
    by_cases hfix : τ z = z
    · rw [(hacts z).1 hfix |>.2, (hacts z).1 hfix |>.1, hfix]
    · by_cases hxin : min z (τ z) ∈ leftPts
      · obtain ⟨_, h2, h3, _⟩ := ((hacts z).2 hfix).1 hxin
        rw [h3, h2]
      · obtain ⟨h1, _, h3, _⟩ := ((hacts z).2 hfix).2 hxin
        rw [h3, h1]
  · ext z
    simp only [Equiv.Perm.mul_apply]
    by_cases hfix : τ z = z
    · rw [(hacts z).1 hfix |>.1, (hacts z).1 hfix |>.2, hfix]
    · by_cases hxin : min z (τ z) ∈ leftPts
      · obtain ⟨h1, _, h3, _⟩ := ((hacts z).2 hfix).1 hxin
        rw [h1, h3]
      · obtain ⟨h1, _, _, h4⟩ := ((hacts z).2 hfix).2 hxin
        rw [h1, h4]

/-- **Even-Permutation Cell Factorization (`alternating.md` §1):**
Given any cell partition `cell : Fin r → Fin a`, every even permutation
`σ ∈ alternatingGroup (Fin r)` factors into at most `3 * a * (a + 1) / 2` even permutations
each supported in the union of at most `4` cells! -/
theorem even_perm_cell_factorization {r a : ℕ} (cell : Fin r → Fin a)
    (σ : alternatingGroup (Fin r)) :
    ∃ factors : List (alternatingGroup (Fin r)),
      factors.length ≤ 3 * (a * (a + 1) / 2) ∧
      factors.prod = σ ∧
      ∀ f ∈ factors, ∃ c₁ c₂ c₃ c₄ : Fin a,
        ∀ x ∈ f.1.support, cell x = c₁ ∨ cell x = c₂ ∨ cell x = c₃ ∨ cell x = c₄ := by
  classical
  obtain ⟨τ₁, τ₂, hτ₁, hτ₂, _, _, hσ⟩ := perm_eq_mul_two_involutions σ.1
  obtain ⟨E₁, L₁, hE₁_len, hL₁_len, hE₁_sp, hL₁_sp, hτ₁_eq, _⟩ := involution_cell_decomp cell τ₁ hτ₁
  obtain ⟨E₂, L₂, hE₂_len, hL₂_len, hE₂_sp, hL₂_sp, _, hτ₂_eq⟩ := involution_cell_decomp cell τ₂ hτ₂
  -- Combine leftover swaps `L := L₁ ++ L₂`; since `σ`, `E₁`, `E₂` are even, `L.length` is even!
  let L := L₁ ++ L₂
  have hL_swaps : ∀ s ∈ L, s.IsSwap ∧
      ∃ c₁ c₂ : Fin a, ∀ x ∈ s.support, cell x = c₁ ∨ cell x = c₂ := by
    intro s hs
    rcases List.mem_append.mp hs with h1 | h2
    · exact hL₁_sp s h1
    · exact hL₂_sp s h2
  have hE_prod_even : ∀ (E : List (Equiv.Perm (Fin r))),
      (∀ e ∈ E, Equiv.Perm.sign e = 1) → Equiv.Perm.sign E.prod = 1 := by
    intro E hE
    induction E with
    | nil => simp
    | cons a tl ih =>
      rw [List.prod_cons, map_mul, hE a List.mem_cons_self,
        ih (fun e he => hE e (List.mem_cons_of_mem _ he)), one_mul]
  have hL_prod_even : L.prod ∈ alternatingGroup (Fin r) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    have hσ_sign : Equiv.Perm.sign σ.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp σ.2
    have hE1_s := hE_prod_even E₁ (fun e he => (hE₁_sp e he).1)
    have hE2_s := hE_prod_even E₂ (fun e he => (hE₂_sp e he).1)
    have hmul : σ.1 = E₁.prod * L.prod * E₂.prod := by
      rw [hσ, hτ₁_eq, hτ₂_eq, List.prod_append]
      group
    rw [hmul, map_mul, map_mul, hE1_s, hE2_s, one_mul, mul_one] at hσ_sign
    exact hσ_sign
  have hL_even_len : Even L.length :=
    (Equiv.Perm.prod_list_swap_mem_alternatingGroup_iff_even_length
      (fun s hs => (hL_swaps s hs).1)).mp hL_prod_even
  -- Pair consecutive swaps in `L` into `L.length / 2` even permutations supported on ≤ 4 cells!
  have hpair_swaps : ∀ (n : ℕ) (M : List (Equiv.Perm (Fin r))),
      M.length ≤ n →
      Even M.length →
      (∀ s ∈ M, s.IsSwap ∧ ∃ c₁ c₂ : Fin a, ∀ x ∈ s.support, cell x = c₁ ∨ cell x = c₂) →
      ∃ P : List (alternatingGroup (Fin r)),
        P.length = M.length / 2 ∧
        (P.map Subtype.val).prod = M.prod ∧
        ∀ f ∈ P, ∃ c₁ c₂ c₃ c₄ : Fin a,
          ∀ x ∈ f.1.support, cell x = c₁ ∨ cell x = c₂ ∨ cell x = c₃ ∨ cell x = c₄ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro M hlen hev hM
      cases M with
      | nil => exact ⟨[], by simp, rfl, fun _ h => by simp at h⟩
      | cons s₁ tl =>
        cases tl with
        | nil =>
          simp at hev
        | cons s₂ rest =>
          have hs₁ := hM s₁ List.mem_cons_self
          have hs₂ := hM s₂ (List.mem_cons_of_mem _ List.mem_cons_self)
          have hrest_ev : Even rest.length := by
            rcases hev with ⟨k, hk⟩
            simp only [List.length_cons] at hk
            exact ⟨k - 1, by omega⟩
          have hrest_len : rest.length < n := by
            simp only [List.length_cons] at hlen; omega
          obtain ⟨P, hPlen, hPprod, hPsp⟩ := ih rest.length hrest_len rest le_rfl hrest_ev
            (fun s hs => hM s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs)))
          let f : alternatingGroup (Fin r) :=
            ⟨s₁ * s₂, Equiv.Perm.mul_mem_alternatingGroup_of_isSwap hs₁.1 hs₂.1⟩
          refine ⟨f :: P, ?_, ?_, ?_⟩
          · simp only [List.length_cons, hPlen]; omega
          · simp only [List.map_cons, List.prod_cons, hPprod, f, mul_assoc]
          · intro g hg
            rcases List.mem_cons.mp hg with rfl | hgP
            · rcases hs₁.2 with ⟨c₁, c₂, hc₁₂⟩
              rcases hs₂.2 with ⟨c₃, c₄, hc₃₄⟩
              refine ⟨c₁, c₂, c₃, c₄, fun x hx => ?_⟩
              have hsub := Equiv.Perm.support_mul_le s₁ s₂ hx
              rcases Finset.mem_union.mp hsub with h1 | h2
              · rcases hc₁₂ x h1 with h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
              · rcases hc₃₄ x h2 with h | h
                · exact Or.inr (Or.inr (Or.inl h))
                · exact Or.inr (Or.inr (Or.inr h))
            · exact hPsp g hgP
  obtain ⟨P, hPlen, hPprod, hPsp⟩ := hpair_swaps L.length L le_rfl hL_even_len hL_swaps
  -- Lift `E₁` and `E₂` into `alternatingGroup (Fin r)` and concatenate `E₁' ++ P ++ E₂'`.
  let liftEven (E : List (Equiv.Perm (Fin r)))
      (hE : ∀ e ∈ E, Equiv.Perm.sign e = 1) : List (alternatingGroup (Fin r)) :=
    E.pmap (fun e he => ⟨e, Equiv.Perm.mem_alternatingGroup.mpr he⟩) hE
  have hlift_prod : ∀ (E : List (Equiv.Perm (Fin r))) (hE : ∀ e ∈ E, Equiv.Perm.sign e = 1),
      ((liftEven E hE).map Subtype.val).prod = E.prod := by
    intro E hE
    have hmap : (liftEven E hE).map Subtype.val = E := by
      simp [liftEven]
    rw [hmap]
  let E₁' := liftEven E₁ (fun e he => (hE₁_sp e he).1)
  let E₂' := liftEven E₂ (fun e he => (hE₂_sp e he).1)
  refine ⟨E₁' ++ P ++ E₂', ?_, ?_, ?_⟩
  · have h1 : E₁'.length = E₁.length := List.length_pmap
    have h2 : E₂'.length = E₂.length := List.length_pmap
    have hLlen : L.length = L₁.length + L₂.length := List.length_append
    simp only [List.length_append, h1, h2, hPlen, hLlen]
    omega
  · apply Subtype.ext
    have hval : ∀ F : List (alternatingGroup (Fin r)), (F.prod : Equiv.Perm (Fin r)) = (F.map Subtype.val).prod :=
      fun F => by simp
    rw [hval, List.map_append, List.map_append, List.prod_append, List.prod_append,
      hlift_prod, hPprod, hlift_prod]
    rw [hσ, hτ₁_eq, hτ₂_eq, List.prod_append]
    group
  · intro f hf
    rcases List.mem_append.mp hf with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · rcases List.mem_pmap.mp h1 with ⟨e, he, rfl⟩
        rcases (hE₁_sp e he).2 with ⟨c₁, c₂, hc⟩
        exact ⟨c₁, c₂, c₁, c₂, fun x hx => by
          rcases hc x hx with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)⟩
      · exact hPsp f h2
    · rcases List.mem_pmap.mp h3 with ⟨e, he, rfl⟩
      rcases (hE₂_sp e he).2 with ⟨c₁, c₂, hc⟩
      exact ⟨c₁, c₂, c₁, c₂, fun x hx => by
        rcases hc x hx with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)⟩

end TwoInvolutionsAndCellFactorization

section ThreeCycleFactorization

/-- Every permutation in `Equiv.Perm (Fin r)` is a product of at most `r` swaps. -/
theorem perm_eq_prod_swaps_le {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    ∃ swaps : List (Equiv.Perm (Fin r)),
      swaps.length ≤ σ.support.card ∧
      (∀ s ∈ swaps, s.IsSwap) ∧
      swaps.prod = σ := by
  classical
  suffices h : ∀ (n : ℕ) (σ : Equiv.Perm (Fin r)), σ.support.card ≤ n →
      ∃ swaps : List (Equiv.Perm (Fin r)),
        swaps.length ≤ σ.support.card ∧
        (∀ s ∈ swaps, s.IsSwap) ∧
        swaps.prod = σ from h σ.support.card σ le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro σ hcard
    by_cases hemp : σ.support = ∅
    · exact ⟨[], by simp, fun _ h => by simp at h, (Equiv.Perm.support_eq_empty_iff.mp hemp).symm⟩
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hne : σ x ≠ x := Equiv.Perm.mem_support.mp hx
      let s := Equiv.swap x (σ x)
      let σ' := s * σ
      have hsub : σ'.support ⊆ σ.support.erase x := by
        intro y hy
        have hyne : σ' y ≠ y := Equiv.Perm.mem_support.mp hy
        have hy_ne_x : y ≠ x := by
          rintro rfl
          apply hyne
          simp [σ', s]
        refine Finset.mem_erase.mpr ⟨hy_ne_x, ?_⟩
        rw [Equiv.Perm.mem_support]
        intro hfix
        apply hyne
        have hy_ne_sx : y ≠ σ x := by
          intro heq
          have : σ (σ x) = σ x := heq ▸ hfix
          exact hne (σ.injective this)
        simp [σ', s, hfix, Equiv.swap_apply_of_ne_of_ne hy_ne_x hy_ne_sx]
      have hcard_lt : σ'.support.card < σ.support.card := by
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_erase_lt_of_mem hx
        omega
      obtain ⟨rest, hrlen, hrsw, hrprod⟩ := ih σ'.support.card (lt_of_lt_of_le hcard_lt hcard) σ' le_rfl
      refine ⟨s :: rest, by simp; omega, ?_, ?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | htl
        · exact ⟨x, σ x, hne.symm, rfl⟩
        · exact hrsw t htl
      · simp only [List.prod_cons, hrprod, σ', s]
        rw [← mul_assoc, Equiv.swap_mul_self, one_mul]

/-- Helper: `(swap a b) * (swap b c)` has cube `1` whenever `a ≠ b` and `b ≠ c`. -/
lemma swap_mul_swap_cube {r : ℕ} {a b c : Fin r} (hab : a ≠ b) (hbc : b ≠ c) :
    (Equiv.swap a b * Equiv.swap b c) ^ 3 = 1 := by
  by_cases hac : a = c
  · subst c
    rw [Equiv.swap_comm b a, Equiv.swap_mul_self, one_pow]
  · let g : Equiv.Perm (Fin r) := Equiv.swap a b * Equiv.swap b c
    have hga : g a = b := by
      simp only [g, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left]
    have hgb : g b = c := by
      simp only [g, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hac) (Ne.symm hbc)]
    have hgc : g c = a := by
      simp only [g, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    have hgx : ∀ x : Fin r, x ≠ a → x ≠ b → x ≠ c → g x = x := fun x h1 h2 h3 => by
      simp only [g, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h2 h3,
        Equiv.swap_apply_of_ne_of_ne h1 h2]
    ext1 x
    change (g ^ 3) x = (1 : Equiv.Perm (Fin r)) x
    simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    by_cases h1 : x = a
    · rw [h1, hga, hgb, hgc]
    · by_cases h2 : x = b
      · rw [h2, hgb, hgc, hga]
      · by_cases h3 : x = c
        · rw [h3, hgc, hga, hgb]
        · rw [hgx x h1 h2 h3, hgx x h1 h2 h3, hgx x h1 h2 h3]

/-- A product of two swaps in `Equiv.Perm (Fin r)` is a product of at most `2` elements of
order dividing `3` (`alternating.md` §1, finite range). -/
theorem swap_mul_swap_eq_prod_order_three {r : ℕ} {s₁ s₂ : Equiv.Perm (Fin r)}
    (hs₁ : s₁.IsSwap) (hs₂ : s₂.IsSwap) :
    ∃ cs : List (alternatingGroup (Fin r)),
      cs.length ≤ 2 ∧
      (∀ c ∈ cs, c ^ 3 = 1) ∧
      (cs.map Subtype.val).prod = s₁ * s₂ := by
  classical
  rcases hs₁ with ⟨a, b, hab, rfl⟩
  rcases hs₂ with ⟨c, d, hcd, rfl⟩
  by_cases hac : a = c
  · subst hac
    by_cases hbd : b = d
    · subst hbd
      exact ⟨[], by simp, fun _ h => by simp at h, by simp⟩
    · let g : alternatingGroup (Fin r) :=
        ⟨Equiv.swap b a * Equiv.swap a d,
          Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨b, a, hab.symm, rfl⟩ ⟨a, d, hcd, rfl⟩⟩
      refine ⟨[g], by simp, fun x hx => ?_, ?_⟩
      · rw [List.mem_singleton.mp hx]
        apply Subtype.ext
        simpa [g] using swap_mul_swap_cube hab.symm hcd
      · simp [g, Equiv.swap_comm]
  · by_cases had : a = d
    · subst had
      let g : alternatingGroup (Fin r) :=
        ⟨Equiv.swap b a * Equiv.swap a c,
          Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨b, a, hab.symm, rfl⟩ ⟨a, c, hcd.symm, rfl⟩⟩
      refine ⟨[g], by simp, fun x hx => ?_, ?_⟩
      · rw [List.mem_singleton.mp hx]
        apply Subtype.ext
        simpa [g] using swap_mul_swap_cube hab.symm hcd.symm
      · simp [g, Equiv.swap_comm]
    · by_cases hbc : b = c
      · subst hbc
        let g : alternatingGroup (Fin r) :=
          ⟨Equiv.swap a b * Equiv.swap b d,
            Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨a, b, hab, rfl⟩ ⟨b, d, hcd, rfl⟩⟩
        refine ⟨[g], by simp, fun x hx => ?_, ?_⟩
        · rw [List.mem_singleton.mp hx]
          apply Subtype.ext
          simpa [g] using swap_mul_swap_cube hab hcd
        · simp [g]
      · by_cases hbd : b = d
        · subst hbd
          let g : alternatingGroup (Fin r) :=
            ⟨Equiv.swap a b * Equiv.swap b c,
              Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨a, b, hab, rfl⟩ ⟨b, c, hcd.symm, rfl⟩⟩
          refine ⟨[g], by simp, fun x hx => ?_, ?_⟩
          · rw [List.mem_singleton.mp hx]
            apply Subtype.ext
            simpa [g] using swap_mul_swap_cube hab hcd.symm
          · simp [g, Equiv.swap_comm]
        · -- Disjoint swaps: `(a b)(c d) = ((a b)(b c)) * ((b c)(c d))`!
          let g₁ : alternatingGroup (Fin r) :=
            ⟨Equiv.swap a b * Equiv.swap b c,
              Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨a, b, hab, rfl⟩ ⟨b, c, hbc, rfl⟩⟩
          let g₂ : alternatingGroup (Fin r) :=
            ⟨Equiv.swap b c * Equiv.swap c d,
              Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨b, c, hbc, rfl⟩ ⟨c, d, hcd, rfl⟩⟩
          refine ⟨[g₁, g₂], by simp, fun x hx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx2
            · apply Subtype.ext; simpa [g₁] using swap_mul_swap_cube hab hbc
            · rw [List.mem_singleton.mp hx2]; apply Subtype.ext; simpa [g₂] using swap_mul_swap_cube hbc hcd
          · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, g₁, g₂]
            calc
              Equiv.swap a b * Equiv.swap b c * (Equiv.swap b c * Equiv.swap c d)
                  = Equiv.swap a b * (Equiv.swap b c * Equiv.swap b c) * Equiv.swap c d := by group
              _ = Equiv.swap a b * Equiv.swap c d := by rw [Equiv.swap_mul_self, mul_one]

/-- Every `σ ∈ alternatingGroup (Fin r)` is a product of at most `r` elements of order dividing `3`. -/
theorem even_perm_order_three_factorization {r : ℕ} (σ : alternatingGroup (Fin r)) :
    ∃ cs : List (alternatingGroup (Fin r)),
      cs.length ≤ r ∧
      (∀ c ∈ cs, c ^ 3 = 1) ∧
      cs.prod = σ := by
  classical
  obtain ⟨swaps, hlen, hsw, hprod⟩ := perm_eq_prod_swaps_le σ.1
  have hlen_r : swaps.length ≤ r := hlen.trans (by simpa using Finset.card_le_univ σ.1.support)
  have hev : Even swaps.length :=
    (Equiv.Perm.prod_list_swap_mem_alternatingGroup_iff_even_length hsw).mp (hprod.symm ▸ σ.2)
  suffices h : ∀ (n : ℕ) (M : List (Equiv.Perm (Fin r))),
      M.length ≤ n → Even M.length → (∀ s ∈ M, s.IsSwap) →
      ∃ cs : List (alternatingGroup (Fin r)),
        cs.length ≤ M.length ∧ (∀ c ∈ cs, c ^ 3 = 1) ∧ (cs.map Subtype.val).prod = M.prod by
    obtain ⟨cs, hcslen, hcs3, hcsprod⟩ := h swaps.length swaps le_rfl hev hsw
    refine ⟨cs, hcslen.trans hlen_r, hcs3, Subtype.ext ?_⟩
    have hval : ∀ F : List (alternatingGroup (Fin r)), (F.prod : Equiv.Perm (Fin r)) = (F.map Subtype.val).prod :=
      fun F => by simp
    rw [hval, hcsprod, hprod]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M hMlen hMev hMsw
    cases M with
    | nil => exact ⟨[], by simp, fun _ h => by simp at h, rfl⟩
    | cons s₁ tl =>
      cases tl with
      | nil => simp at hMev
      | cons s₂ rest =>
        have hs₁ := hMsw s₁ List.mem_cons_self
        have hs₂ := hMsw s₂ (List.mem_cons_of_mem _ List.mem_cons_self)
        obtain ⟨cs₁, hlen₁, h3₁, hprod₁⟩ := swap_mul_swap_eq_prod_order_three hs₁ hs₂
        have hrest_ev : Even rest.length := by
          rcases hMev with ⟨k, hk⟩
          simp only [List.length_cons] at hk
          exact ⟨k - 1, by omega⟩
        obtain ⟨cs₂, hlen₂, h3₂, hprod₂⟩ :=
          ih rest.length (by simp at hMlen; omega) rest le_rfl hrest_ev
            (fun s hs => hMsw s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs)))
        refine ⟨cs₁ ++ cs₂, ?_, ?_, ?_⟩
        · simp only [List.length_append, List.length_cons]; omega
        · intro c hc
          rcases List.mem_append.mp hc with h1 | h2
          · exact h3₁ c h1
          · exact h3₂ c h2
        · rw [List.map_append, List.prod_append, hprod₁, hprod₂, List.prod_cons, List.prod_cons,
            mul_assoc]

end ThreeCycleFactorization

end PermExpanders
