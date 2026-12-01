import Conjectures.NemethSeberryShuPermanentExpansion
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Powerset

/-! Finite rook coefficients for real matrices. -/

open Finset
open scoped BigOperators

namespace NemethSeberryShu

noncomputable section

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- The coefficient of degree `m` in the rook polynomial, parametrized by
ordered pairs of injections. The factorial forgets their common ordering. -/
def rookCoefficient (B : Matrix ι ι ℝ) (m : ℕ) : ℝ :=
  (∑ x : Fin m ↪ ι, ∑ y : Fin m ↪ ι, ∏ t, B (x t) (y t)) / (m.factorial : ℝ)

private def partialRook (B : Matrix ι ι ℝ) (s : Finset ι) : ℝ :=
  ∑ x : s ↪ ι, ∏ t : s, B (x t) t

private def permEmbeddingEquiv : Equiv.Perm ι ≃ (ι ↪ ι) where
  toFun σ := σ.toEmbedding
  invFun f := Equiv.ofBijective f ⟨f.injective, Finite.surjective_of_injective f.injective⟩
  left_inv _ := Equiv.ext fun _ => rfl
  right_inv _ := DFunLike.ext _ _ fun _ => rfl

private def permRestrictionEquiv (s : Finset ι) :
    Equiv.Perm ι ≃ Σ f : s ↪ ι, ({i // i ∉ s} ↪ ↥(Set.range f)ᶜ) :=
  permEmbeddingEquiv.trans
    (((Equiv.sumCompl (· ∈ s)).symm.embeddingCongr (Equiv.refl _)).trans
      Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted)

private theorem permRestrictionEquiv_fst (s : Finset ι) (σ : Equiv.Perm ι) (t : s) :
    (permRestrictionEquiv s σ).1 t = σ t := rfl

private theorem card_permRestrictionComplement (s : Finset ι) (f : s ↪ ι) :
    Fintype.card ({i // i ∉ s} ↪ ↥(Set.range f)ᶜ) =
      (Fintype.card ι - s.card).factorial := by
  classical
  have hs : Fintype.card {i // i ∉ s} = Fintype.card ι - s.card := by
    rw [← Fintype.card_coe s]
    exact Fintype.card_compl_set (s : Set ι)
  have hf : Fintype.card ↥(Set.range f)ᶜ = Fintype.card ι - s.card := by
    rw [Fintype.card_compl_set, Fintype.card_range, Fintype.card_coe]
  rw [Fintype.card_embedding_eq, hs, hf, Nat.descFactorial_self]

private theorem sum_perm_eq_factorial_mul_partialRook (B : Matrix ι ι ℝ) (s : Finset ι) :
    (∑ σ : Equiv.Perm ι, ∏ t ∈ s, B (σ t) t) =
      ((Fintype.card ι - s.card).factorial : ℝ) * partialRook B s := by
  classical
  calc
    _ = ∑ p : (Σ f : s ↪ ι, {i // i ∉ s} ↪ ↥(Set.range f)ᶜ),
          ∏ t : s, B (p.1 t) t := by
      apply Fintype.sum_equiv (permRestrictionEquiv s)
      intro σ
      rw [Finset.prod_subtype (F := inferInstanceAs (Fintype s))
        s (fun _ => Iff.rfl) (fun t => B (σ t) t)]
      simp only [permRestrictionEquiv_fst]
    _ = _ := by
      rw [Fintype.sum_sigma, partialRook, mul_sum]
      simp only [sum_const, card_univ, nsmul_eq_mul, card_permRestrictionComplement]

omit [DecidableEq ι] [Fintype ι] in
private theorem finsetEquiv_heq {m : ℕ} {s t : Finset ι} (h : s = t)
    {e : Fin m ≃ s} {f : Fin m ≃ t} (happly : ∀ k, (e k : ι) = f k) : HEq e f := by
  subst t
  exact heq_of_eq (Equiv.ext fun k => Subtype.ext (happly k))

private def embeddingFinEquiv (m : ℕ) :
    (Fin m ↪ ι) ≃ Σ s : {s : Finset ι // s.card = m}, Fin m ≃ ↥s.val where
  toFun f :=
    let s := univ.map f
    let e : Fin m ≃ s := Equiv.ofBijective
      (fun t => ⟨f t, mem_map.mpr ⟨t, mem_univ _, rfl⟩⟩)
      ⟨fun x y h => f.injective (congrArg Subtype.val h), by
        rintro ⟨i, hi⟩
        obtain ⟨t, _, rfl⟩ := mem_map.mp hi
        exact ⟨t, rfl⟩⟩
    ⟨⟨s, by simp [s]⟩, e⟩
  invFun p := p.2.toEmbedding.trans (Function.Embedding.subtype (· ∈ p.1.val))
  left_inv f := DFunLike.ext _ _ fun _ => rfl
  right_inv := by
    rintro ⟨⟨s, hs⟩, e⟩
    have h : univ.map (e.toEmbedding.trans (Function.Embedding.subtype (· ∈ s))) = s := by
      ext i
      constructor
      · rintro hi
        obtain ⟨t, _, rfl⟩ := mem_map.mp hi
        exact (e t).property
      · intro hi
        exact mem_map.mpr ⟨e.symm ⟨i, hi⟩, mem_univ _, by simp⟩
    have hs' : (⟨univ.map (e.toEmbedding.trans (Function.Embedding.subtype (· ∈ s))),
          by simp⟩ : {s : Finset ι // s.card = m}) = ⟨s, hs⟩ := Subtype.ext h
    apply Sigma.ext hs'
    exact finsetEquiv_heq h (fun _ => rfl)

omit [DecidableEq ι] [Fintype ι] in
private theorem embeddingFinEquiv_apply (m : ℕ) (f : Fin m ↪ ι) (t : Fin m) :
    ((embeddingFinEquiv m f).2 t : ι) = f t := rfl

private theorem sum_embedding_eq_factorial_mul_partialRook (B : Matrix ι ι ℝ) (m : ℕ) :
    (∑ y : Fin m ↪ ι, ∑ x : Fin m ↪ ι, ∏ t, B (x t) (y t)) =
      (m.factorial : ℝ) * ∑ s : {s : Finset ι // s.card = m}, partialRook B s.val := by
  classical
  calc
    _ = ∑ p : (Σ s : {s : Finset ι // s.card = m}, Fin m ≃ ↥s.val), partialRook B p.1.val := by
      apply Fintype.sum_equiv (embeddingFinEquiv m)
      intro y
      let e := (embeddingFinEquiv m y).2
      apply Fintype.sum_equiv (e.embeddingCongr (Equiv.refl ι))
      intro x
      change (∏ t : Fin m, B (x t) (y t)) =
        ∏ t : ↥(embeddingFinEquiv m y).1.val, B (x (e.symm t)) t
      apply Fintype.prod_equiv e
      intro t
      simp only [Equiv.symm_apply_apply]
      rw [embeddingFinEquiv_apply m y]
    _ = _ := by
      rw [Fintype.sum_sigma, mul_sum]
      apply sum_congr rfl
      rintro ⟨s, hs⟩ -
      simp only [sum_const, card_univ, nsmul_eq_mul]
      rw [Fintype.card_equiv (s.equivFinOfCardEq hs).symm, Fintype.card_fin]

private theorem rookCoefficient_eq_sum_partialRook (B : Matrix ι ι ℝ) (m : ℕ) :
    rookCoefficient B m = ∑ s : {s : Finset ι // s.card = m}, partialRook B s.val := by
  unfold rookCoefficient
  rw [sum_comm, sum_embedding_eq_factorial_mul_partialRook, mul_comm, mul_div_cancel_right₀]
  positivity

private theorem sum_by_card (B : Matrix ι ι ℝ) (w : ℕ → ℝ) :
    (∑ s : Finset ι, w s.card * partialRook B s) =
      ∑ m ∈ range (Fintype.card ι + 1), w m * rookCoefficient B m := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := Finset.card)
    (t := range (Fintype.card ι + 1))
    (fun s _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ s)))]
  apply sum_congr rfl
  intro m _
  rw [Finset.sum_subtype (p := fun s : Finset ι => s.card = m) _ (fun s => by simp),
    rookCoefficient_eq_sum_partialRook, mul_sum]
  apply sum_congr rfl
  intro s _
  rw [s.property]

/-- The rook polynomial expressed as a sum in its degree. -/
theorem permanentExpansion_eq_sum_rookCoefficient (B : Matrix ι ι ℝ) (z : ℝ) :
    permanentExpansion B z =
      ∑ m ∈ range (Fintype.card ι + 1), z ^ m * rookCoefficient B m := by
  have h (s : Finset ι) :
      partialPermanentSum B s / ((Fintype.card ι - s.card).factorial : ℝ) = partialRook B s := by
    rw [partialPermanentSum, sum_perm_eq_factorial_mul_partialRook, mul_comm, mul_div_cancel_right₀]
    positivity
  simp_rw [permanentExpansion, h]
  exact sum_by_card B (z ^ ·)

omit [DecidableEq ι] in
private theorem sum_abs_prod_embedding_le (B : Matrix ι ι ℝ) (m : ℕ) (x : Fin m ↪ ι)
    {ε : ℝ} (hrow : ∀ i, ∑ j, |B i j| ≤ ε) :
    (∑ y : Fin m ↪ ι, ∏ t, |B (x t) (y t)|) ≤ ε ^ m := by
  classical
  let e : (Fin m ↪ ι) ↪ (Fin m → ι) := ⟨fun y => y, DFunLike.coe_injective⟩
  have hmap := Finset.sum_map univ e (fun y => ∏ t, |B (x t) (y t)|)
  change (∑ y ∈ univ.map e, ∏ t, |B (x t) (y t)|) =
    (∑ y : Fin m ↪ ι, ∏ t, |B (x t) (y t)|) at hmap
  rw [← hmap]
  calc
    _ ≤ ∑ y : Fin m → ι, ∏ t, |B (x t) (y t)| := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro y _ _
      positivity
    _ = ∏ t, ∑ j, |B (x t) j| := (Fintype.prod_sum (fun (t : Fin m) (j : ι) => |B (x t) j|)).symm
    _ ≤ ε ^ m := by
      have hconst : (∏ _ : Fin m, ε) = ε ^ m := by simp
      rw [← hconst]
      apply prod_le_prod₀ (fun t _ => sum_nonneg (fun j _ => abs_nonneg _))
      intro t _
      exact hrow (x t)

omit [DecidableEq ι] in
/-- A uniform bound on the absolute row sums bounds each rook coefficient. -/
theorem abs_rookCoefficient_le (B : Matrix ι ι ℝ) (m : ℕ) {ε : ℝ}
    (hrow : ∀ i, ∑ j, |B i j| ≤ ε) :
    |rookCoefficient B m| ≤ ((Fintype.card ι).choose m : ℝ) * ε ^ m := by
  classical
  unfold rookCoefficient
  have hm : 0 < (m.factorial : ℝ) := by positivity
  rw [abs_div, abs_of_pos hm, div_le_iff₀ hm]
  calc
    _ ≤ ∑ x : Fin m ↪ ι, ∑ y : Fin m ↪ ι, ∏ t, |B (x t) (y t)| := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      apply sum_le_sum
      intro x _
      simpa only [Finset.abs_prod] using
        abs_sum_le_sum_abs (fun y : Fin m ↪ ι => ∏ t, B (x t) (y t)) univ
    _ ≤ ∑ _ : Fin m ↪ ι, ε ^ m := by
      exact sum_le_sum fun x _ => sum_abs_prod_embedding_le B m x hrow
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_embedding_eq,
        Fintype.card_fin, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      ring

/-- The normalized permanent of a constant matrix plus a perturbation, expanded
in the rook coefficients of the perturbation. -/
theorem normalized_permanent_eq_sum_rookCoefficient (B : Matrix ι ι ℝ)
    (hn : 0 < Fintype.card ι) :
    let n := Fintype.card ι
    (n : ℝ) ^ n * (B + Matrix.of (fun _ _ => (n : ℝ)⁻¹)).permanent / (n.factorial : ℝ) =
      ∑ m ∈ range (n + 1),
        ((n : ℝ) ^ m * ((n - m).factorial : ℝ) / (n.factorial : ℝ)) * rookCoefficient B m := by
  let n := Fintype.card ι
  change (n : ℝ) ^ n * _ / _ = _
  rw [permanent_add_constant, mul_sum, Finset.sum_div]
  rw [← sum_by_card B (fun m => (n : ℝ) ^ m * ((n - m).factorial : ℝ) / (n.factorial : ℝ))]
  apply sum_congr rfl
  intro s _
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpower : (n : ℝ) ^ n * ((n : ℝ)⁻¹) ^ (n - s.card) = (n : ℝ) ^ s.card := by
    have hsplit : (n : ℝ) ^ n = (n : ℝ) ^ (n - s.card) * (n : ℝ) ^ s.card := by
      rw [← pow_add, Nat.sub_add_cancel (card_le_univ s)]
    rw [hsplit, inv_pow]
    field_simp
  rw [partialPermanentSum, sum_perm_eq_factorial_mul_partialRook, ← mul_assoc, hpower]
  ring

/-- Summation over injections can be expressed by an indicator on the full
function space. -/
theorem sum_embedding_eq_sum_ite_injective {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (f : (α → β) → ℝ) :
    (∑ x : α ↪ β, f x) = ∑ x : α → β, if Function.Injective x then f x else 0 := by
  classical
  rw [← sum_filter]
  exact (Fintype.sum_equiv (Equiv.subtypeInjectiveEquivEmbedding α β).symm
      _ (fun x => f x.val) (fun _ => rfl)).trans
    (sum_subtype (p := Function.Injective) _ (fun x => by simp) f).symm

/-- Each rook coefficient is a sum over functions with the two injectivity
indicators inside the summand. -/
theorem rookCoefficient_eq_sum_ite_injective (B : Matrix ι ι ℝ) (m : ℕ) :
    rookCoefficient B m =
      (∑ x : Fin m → ι, ∑ y : Fin m → ι,
        if Function.Injective x ∧ Function.Injective y then ∏ t, B (x t) (y t) else 0) /
          (m.factorial : ℝ) := by
  classical
  unfold rookCoefficient
  congr 1
  rw [sum_embedding_eq_sum_ite_injective (fun x => ∑ y : Fin m ↪ ι, ∏ t, B (x t) (y t))]
  apply sum_congr rfl
  intro x _
  split_ifs with hx
  · rw [sum_embedding_eq_sum_ite_injective (fun y => ∏ t, B (x t) (y t))]
    apply sum_congr rfl
    intro y _
    simp [hx]
  · simp [hx]

omit [DecidableEq ι] in
/-- The degree weights in the normalized permanent cancel the binomial
coefficient in the absolute rook bound. -/
theorem abs_normalized_rookCoefficient_le (B : Matrix ι ι ℝ) {m : ℕ}
    (hm : m ≤ Fintype.card ι) {ε : ℝ} (hrow : ∀ i, ∑ j, |B i j| ≤ ε) :
    let n := Fintype.card ι
    |((n : ℝ) ^ m * ((n - m).factorial : ℝ) / (n.factorial : ℝ)) * rookCoefficient B m| ≤
      ((n : ℝ) * ε) ^ m / (m.factorial : ℝ) := by
  let n := Fintype.card ι
  change |((n : ℝ) ^ m * ((n - m).factorial : ℝ) / (n.factorial : ℝ)) * _| ≤ _
  rw [abs_mul, abs_of_nonneg (by positivity :
    0 ≤ (n : ℝ) ^ m * ((n - m).factorial : ℝ) / (n.factorial : ℝ))]
  refine (mul_le_mul_of_nonneg_left (abs_rookCoefficient_le B m hrow) (by positivity)).trans_eq ?_
  have hchoose : (n.choose m : ℝ) * (m.factorial : ℝ) * ((n - m).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm
  rw [mul_pow]
  field_simp
  linear_combination ((n : ℝ) ^ m * ε ^ m) * hchoose

private theorem pow_div_factorial_le_of_four_mul_le {a q : ℝ} {m : ℕ}
    (ha : 0 ≤ a) (hm : 0 < m) (hsmall : 4 * a ≤ q * (m : ℝ)) :
    a ^ m / (m.factorial : ℝ) ≤ q ^ m := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hexp : Real.exp 1 ≤ 4 := by
    have h := Real.exp_bound_div_one_sub_of_interval
      (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
    norm_num at h
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 2)]
  have hseries : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ (4 : ℝ) ^ m := by
    refine (Real.pow_div_factorial_le_exp _ hmR.le m).trans ?_
    simpa only [← Real.exp_nat_mul, mul_one] using
      (pow_le_pow_left₀ (Real.exp_nonneg 1) hexp m)
  calc
    _ = (a / (m : ℝ)) ^ m * ((m : ℝ) ^ m / (m.factorial : ℝ)) := by
      rw [div_pow]
      field_simp
    _ ≤ (a / (m : ℝ)) ^ m * (4 : ℝ) ^ m :=
      mul_le_mul_of_nonneg_left hseries (by positivity)
    _ = (4 * a / (m : ℝ)) ^ m := by rw [← mul_pow]; ring
    _ ≤ q ^ m := pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hmR).mpr hsmall) m

omit [DecidableEq ι] in
/-- Above degree `n / 64`, a sufficiently small absolute row sum gives
a geometric majorant for the normalized rook terms. -/
theorem abs_normalized_rookCoefficient_le_geometric (B : Matrix ι ι ℝ) {m : ℕ}
    (hm : m ≤ Fintype.card ι) (hlarge : Fintype.card ι / 64 < m)
    (hrow : ∀ i, ∑ j, |B i j| ≤ 1 / 4096) :
    let n := Fintype.card ι
    |((n : ℝ) ^ m * ((n - m).factorial : ℝ) / (n.factorial : ℝ)) * rookCoefficient B m| ≤
      (1 / 16 : ℝ) ^ m := by
  refine (abs_normalized_rookCoefficient_le B hm hrow).trans ?_
  have hlarge' : Fintype.card ι < m * 64 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 64)).mp hlarge
  have hlargeR : (Fintype.card ι : ℝ) < (m : ℝ) * 64 := by exact_mod_cast hlarge'
  apply pow_div_factorial_le_of_four_mul_le (by positivity) (by omega)
  linarith

private theorem sum_Ioc_half_pow_le (L n : ℕ) :
    (∑ m ∈ Ioc L n, (1 / 2 : ℝ) ^ m) ≤ 1 / ((L : ℝ) + 1) := by
  have hIoc : Ioc L n = Ico (L + 1) (n + 1) := by
    ext m
    simp only [mem_Ioc, mem_Ico]
    omega
  have hpow : (L : ℝ) + 1 ≤ (2 : ℝ) ^ L := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := L))
  rw [hIoc, sum_Ico_eq_sum_range]
  simp_rw [pow_add (1 / 2 : ℝ) (L + 1), ← mul_sum]
  calc
    _ ≤ (1 / 2 : ℝ) ^ (L + 1) * 2 :=
      mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
    _ = 1 / (2 : ℝ) ^ L := by rw [pow_succ, div_pow]; ring
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) hpow

omit [DecidableEq ι] in
/-- The sum of the high-degree absolute normalized rook terms is at most
`64 / n` when the absolute row sums are bounded by `1 / 4096`. -/
theorem normalized_rook_tail_le (B : Matrix ι ι ℝ) (hn : 0 < Fintype.card ι)
    (hrow : ∀ i, ∑ j, |B i j| ≤ 1 / 4096) :
    let n := Fintype.card ι
    (∑ m ∈ Ioc (n / 64) n,
        |((n : ℝ) ^ m * ((n - m).factorial : ℝ) / (n.factorial : ℝ)) * rookCoefficient B m|) ≤
      64 / (n : ℝ) := by
  let n := Fintype.card ι
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hcut : n < (n / 64 + 1) * 64 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 64)).mp (Nat.lt_succ_self _)
  have hcutR : (n : ℝ) < ((n / 64 : ℕ) + 1 : ℝ) * 64 := by exact_mod_cast hcut
  calc
    _ ≤ ∑ m ∈ Ioc (n / 64) n, (1 / 2 : ℝ) ^ m := by
      apply sum_le_sum
      intro m hm
      obtain ⟨hlarge, hupper⟩ := mem_Ioc.mp hm
      exact (abs_normalized_rookCoefficient_le_geometric B hupper hlarge hrow).trans
        (pow_le_pow_left₀ (by norm_num) (by norm_num) m)
    _ ≤ 1 / ((n / 64 : ℕ) + 1 : ℝ) := sum_Ioc_half_pow_le (n / 64) n
    _ ≤ _ := (div_le_div_iff₀ (by positivity) hnR).mpr (by linarith)

end

end NemethSeberryShu
