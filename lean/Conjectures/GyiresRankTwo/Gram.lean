import Conjectures.GyiresRankTwo.Bernoulli
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Fintype.Perm

/-!
# The upper bound for the Gram permanent

For a centred real vector `z` of squared length `n ≥ 16` and `0 ≤ Q < 1`,
`per (J + Q z zᵀ / n) / d_n ≤ 31 / (25 √(1 - Q²))`.
-/

namespace GyiresRankTwo

open Real Finset Polynomial
open scoped Nat

section Count

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The permutations taking `S` onto `T` are a pair of bijections. -/
def mapsEquiv (S T : Finset ι) :
    {σ : Equiv.Perm ι // S.image σ = T} ≃ (S ≃ T) × ({x // x ∉ S} ≃ {x // x ∉ T}) where
  toFun σ :=
    have h : ∀ x, x ∈ S ↔ (σ.1 x) ∈ T := fun x => by
      have key : σ.1 x ∈ S.image σ.1 ↔ x ∈ S := σ.1.injective.mem_finset_image
      rw [σ.2] at key
      exact key.symm
    (σ.1.subtypeEquiv h, σ.1.subtypeEquiv fun x => not_congr (h x))
  invFun e :=
    ⟨(Equiv.sumCompl (· ∈ S)).symm.trans
      ((Equiv.sumCongr e.1 e.2).trans (Equiv.sumCompl (· ∈ T))), by
      refine eq_of_subset_of_card_le (fun y hy => ?_) ?_
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
        simp [Equiv.sumCompl_symm_apply_of_pos hx]
      · rw [card_image_of_injective _ (Equiv.injective _)]
        have := Fintype.card_congr e.1
        simp only [Fintype.card_coe] at this
        omega⟩
  left_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    by_cases hx : x ∈ S
    · simp [Equiv.sumCompl_symm_apply_of_pos hx]
    · simp [Equiv.sumCompl_symm_apply_of_neg hx]
  right_inv e := by
    refine Prod.ext (Equiv.ext fun x => Subtype.ext ?_) (Equiv.ext fun x => Subtype.ext ?_)
    · simp [Equiv.sumCompl_symm_apply_of_pos x.2]
    · simp [Equiv.sumCompl_symm_apply_of_neg x.2]

lemma card_maps {S T : Finset ι} (h : S.card = T.card) :
    (univ.filter fun σ : Equiv.Perm ι => S.image σ = T).card
      = S.card ! * (Fintype.card ι - S.card) ! := by
  rw [← Fintype.card_subtype, Fintype.card_congr (mapsEquiv S T), Fintype.card_prod]
  have a : Fintype.card S = Fintype.card T := by simpa using h
  have b : Fintype.card {x // x ∉ S} = Fintype.card {x // x ∉ T} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
    simp only [Fintype.card_coe, h]
  rw [Fintype.card_equiv (Fintype.equivOfCardEq a),
    Fintype.card_equiv (Fintype.equivOfCardEq b), Fintype.card_coe,
    Fintype.card_subtype_compl, Fintype.card_coe]

/-- Summing a function of the image of `S` over all permutations. -/
lemma sum_perm_image (S : Finset ι) (f : Finset ι → ℝ) :
    ∑ σ : Equiv.Perm ι, f (S.image σ)
      = (S.card ! * (Fintype.card ι - S.card) ! : ℕ) * ∑ T ∈ univ.powersetCard S.card, f T := by
  rw [mul_sum, ← sum_fiberwise_of_maps_to (t := univ.powersetCard S.card)
    (g := fun σ : Equiv.Perm ι => S.image σ)]
  · refine sum_congr rfl fun T hT => ?_
    rw [sum_congr rfl fun σ hσ => by rw [(mem_filter.mp hσ).2], sum_const, nsmul_eq_mul,
      card_maps (mem_powersetCard.mp hT).2.symm]
  · intro σ _
    exact mem_powersetCard.mpr ⟨subset_univ _, card_image_of_injective _ σ.injective⟩

/-- `per (J + Q z zᵀ / n) / d_n` for `‖z‖² = n`. -/
noncomputable def gram (z : ι → ℝ) (Q : ℝ) : ℝ :=
  (∑ σ : Equiv.Perm ι, ∏ i, (1 + Q * z i * z (σ i))) / (Fintype.card ι) !

/-- The elementary symmetric functions of `z`. -/
def esym (z : ι → ℝ) (j : ℕ) : ℝ := ∑ S ∈ univ.powersetCard j, ∏ i ∈ S, z i

lemma gram_eq (z : ι → ℝ) (Q : ℝ) :
    gram z Q = ∑ j ∈ range (Fintype.card ι + 1),
      esym z j ^ 2 * Q ^ j / (Fintype.card ι).choose j := by
  have expand : ∑ σ : Equiv.Perm ι, ∏ i, (1 + Q * z i * z (σ i))
      = ∑ S : Finset ι, Q ^ S.card * (∏ i ∈ S, z i)
        * ∑ σ : Equiv.Perm ι, ∏ i ∈ S.image σ, z i := by
    have e : ∀ σ : Equiv.Perm ι, ∏ i, (1 + Q * z i * z (σ i))
        = ∑ S : Finset ι, Q ^ S.card * (∏ i ∈ S, z i) * ∏ i ∈ S.image σ, z i := by
      intro σ
      rw [prod_one_add, powerset_univ]
      refine sum_congr rfl fun S _ => ?_
      rw [prod_image σ.injective.injOn, prod_mul_distrib, prod_mul_distrib, prod_const]
    simp_rw [e]
    rw [sum_comm]
    simp_rw [mul_sum]
  rw [gram, expand, ← powerset_univ, sum_powerset, card_univ, sum_div]
  refine sum_congr rfl fun j hj => ?_
  have jn : j ≤ Fintype.card ι := by
    have := mem_range.mp hj
    omega
  have term : ∀ S ∈ (univ : Finset ι).powersetCard j,
      Q ^ S.card * (∏ i ∈ S, z i) * ∑ σ : Equiv.Perm ι, ∏ i ∈ S.image σ, z i
        = (∏ i ∈ S, z i) * (Q ^ j * (j ! * (Fintype.card ι - j) ! : ℕ) * esym z j) := by
    intro S hS
    have c := (mem_powersetCard.mp hS).2
    rw [sum_perm_image S fun T => ∏ i ∈ T, z i, c, esym]
    ring
  rw [sum_congr rfl term, ← sum_mul, ← esym]
  have ch : ((Fintype.card ι).choose j : ℝ) * (j ! * (Fintype.card ι - j) !)
      = (Fintype.card ι) ! := by
    have := Nat.choose_mul_factorial_mul_factorial jn
    rw [mul_assoc] at this
    exact_mod_cast this
  have a : ((Fintype.card ι).choose j : ℝ) ≠ 0 := by
    have := Nat.choose_pos jn
    positivity
  have b : ((Fintype.card ι) ! : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff b a, ← ch]
  push_cast
  ring

lemma gram_neg (z : ι → ℝ) (Q : ℝ) : gram (-z) Q = gram z Q := by
  unfold gram
  congr 1
  refine sum_congr rfl fun σ _ => prod_congr rfl fun i _ => ?_
  simp only [Pi.neg_apply]
  ring

lemma gram_zero (z : ι → ℝ) : gram z 0 = 1 := by
  unfold gram
  simp [Fintype.card_perm, Nat.factorial_ne_zero]

end Count

/-! ## Perturbing the root list -/

lemma esymm_zero_eq (s : Multiset ℝ) : s.esymm 0 = 1 := by
  simp [Multiset.esymm]

lemma esymm_cons (a : ℝ) (s : Multiset ℝ) (k : ℕ) :
    (a ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + a * s.esymm k := by
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_def, Multiset.prod_cons]
  rw [Multiset.sum_map_mul_left]

lemma sum_sq_eq (s : Multiset ℝ) : (s.map fun x => x ^ 2).sum = s.sum ^ 2 - 2 * s.esymm 2 := by
  have one : ∀ t : Multiset ℝ, t.esymm 1 = t.sum := by
    intro t
    induction t using Multiset.induction with
    | empty => rfl
    | cons a t ih =>
      rw [esymm_cons, ih, esymm_zero_eq, Multiset.sum_cons]
      ring
  induction s using Multiset.induction with
  | empty => simp [Multiset.esymm, Multiset.powersetCard_zero_right]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, esymm_cons, one, ih]
    ring

/-- A monic polynomial with distinct real roots still splits after a small constant change. -/
lemma splits_perturb (V : Finset ℝ) (hV : V.Nonempty) :
    ∃ δ > 0, ∀ c : ℝ, |c| < δ → ∃ W : Finset ℝ, W.card = V.card ∧
      (∏ v ∈ V, (X - C v)) + C c = ∏ w ∈ W, (X - C w) := by
  set r := V.card with hr
  have r0 : 0 < r := card_pos.mpr hV
  set v := V.orderEmbOfFin hr.symm with hv
  set R : ℝ[X] := ∏ a ∈ V, (X - C a) with hR
  have Rv : R = ∏ i : Fin r, (X - C (v i)) := by
    have : V = univ.image v := (V.image_orderEmbOfFin_univ hr.symm).symm
    rw [hR]
    conv_lhs => rw [this]
    rw [prod_image v.injective.injOn]
  -- test points separating the roots
  let pt : ℕ → ℝ := fun i =>
    if h0 : i = 0 then v ⟨0, r0⟩ - 1
    else if h : i < r then (v ⟨i - 1, by omega⟩ + v ⟨i, h⟩) / 2
    else v ⟨r - 1, by omega⟩ + 1
  have below : ∀ (i : ℕ) (j : Fin r), i ≤ j.val → pt i < v j := by
    intro i j ij
    simp only [pt]
    split
    · have : v ⟨0, r0⟩ ≤ v j := v.monotone (Fin.mk_le_of_le_val (Nat.zero_le _))
      linarith
    split
    · next h0 h =>
      have a : v ⟨i - 1, by omega⟩ < v j := v.strictMono (Fin.lt_def.mpr (by simp; omega))
      have b : v ⟨i, h⟩ ≤ v j := v.monotone (Fin.le_def.mpr (by simpa))
      linarith
    · have := j.isLt
      omega
  have above : ∀ (i : ℕ) (j : Fin r), j.val < i → i ≤ r → v j < pt i := by
    intro i j ji ir
    simp only [pt]
    split
    · omega
    split
    · next h0 h =>
      have a : v j ≤ v ⟨i - 1, by omega⟩ := v.monotone (Fin.le_def.mpr (by simp; omega))
      have b : v j < v ⟨i, h⟩ := v.strictMono (Fin.lt_def.mpr (by simpa))
      linarith
    · have : v j ≤ v ⟨r - 1, by omega⟩ := v.monotone (Fin.le_def.mpr (by simp; omega))
      linarith
  have sgn : ∀ i ≤ r, 0 < (-1 : ℝ) ^ (r - i) * R.eval (pt i) := by
    intro i ir
    have : (-1 : ℝ) ^ (r - i) * R.eval (pt i)
        = ∏ j : Fin r, (if i ≤ j.val then -(pt i - v j) else pt i - v j) := by
      have card : (univ.filter fun j : Fin r => i ≤ j.val).card = r - i := by
        have : (univ.filter fun j : Fin r => i ≤ j.val).image Fin.val = Ico i r := by
          ext x
          simp only [mem_image, mem_filter, mem_univ, true_and, mem_Ico]
          constructor
          · rintro ⟨j, hj, rfl⟩
            exact ⟨hj, j.isLt⟩
          · rintro ⟨a, b⟩
            exact ⟨⟨x, b⟩, a, rfl⟩
        have c := congrArg Finset.card this
        rwa [card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at c
      rw [prod_ite, Rv, eval_prod, prod_neg, card, mul_assoc,
        prod_filter_mul_prod_filter_not]
      simp only [eval_sub, eval_X, eval_C]
    rw [this]
    refine prod_pos fun j _ => ?_
    split
    · next h => linarith [below i j h]
    · next h => linarith [above i j (by omega) ir]
  have pos : ∃ δ > 0, ∀ i ≤ r, δ ≤ |R.eval (pt i)| := by
    have ne : (range (r + 1)).Nonempty := ⟨0, by simp⟩
    refine ⟨(range (r + 1)).inf' ne fun i => |R.eval (pt i)|, ?_, fun i ir =>
      inf'_le _ (mem_range.mpr (by omega))⟩
    rw [gt_iff_lt, lt_inf'_iff]
    intro i hi
    have := sgn i (by have := mem_range.mp hi; omega)
    rw [abs_pos]
    intro c
    rw [c, mul_zero] at this
    exact lt_irrefl _ this
  obtain ⟨δ, δ0, hδ⟩ := pos
  refine ⟨δ, δ0, fun c hc => ?_⟩
  set P := R + C c with hP
  have sgnP : ∀ i ≤ r, 0 < (-1 : ℝ) ^ (r - i) * P.eval (pt i) := by
    intro i ir
    have a := sgn i ir
    have b := hδ i ir
    rw [hP, eval_add, eval_C, mul_add]
    have one : |(-1 : ℝ) ^ (r - i)| = 1 := by simp
    have e1 : |R.eval (pt i)| = (-1 : ℝ) ^ (r - i) * R.eval (pt i) := by
      rw [← abs_of_pos a, abs_mul, one, one_mul]
    have e2 : |(-1 : ℝ) ^ (r - i) * c| = |c| := by rw [abs_mul, one, one_mul]
    have := neg_abs_le ((-1 : ℝ) ^ (r - i) * c)
    linarith
  have mono : ∀ i < r, pt i < pt (i + 1) := by
    intro i ir
    exact (below i ⟨i, ir⟩ le_rfl).trans (above (i + 1) ⟨i, ir⟩ (by simp) (by omega))
  have root : ∀ i : Fin r, ∃ x ∈ Set.Ioo (pt i) (pt (i + 1)), P.eval x = 0 := by
    intro i
    have i1 : i.val + 1 ≤ r := i.isLt
    have a := sgnP i (by omega)
    have b := sgnP (i + 1) i1
    have e : r - i.val = (r - (i.val + 1)) + 1 := by omega
    rw [e, pow_succ] at a
    have cont : ContinuousOn (fun x => (-1 : ℝ) ^ (r - (i.val + 1)) * P.eval x)
        (Set.Icc (pt i) (pt (i + 1))) := by fun_prop
    have lt := mono i i.isLt
    obtain ⟨x, hx, ex⟩ := intermediate_value_Ioo lt.le cont
      (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨by linarith, b⟩)
    refine ⟨x, hx, ?_⟩
    have : (-1 : ℝ) ^ (r - (i.val + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact (mul_eq_zero.mp ex).resolve_left this
  choose x hx ex using root
  have xmono : StrictMono x := by
    intro i j ij
    have a := (hx i).2
    have b := (hx j).1
    have : pt (i.val + 1) ≤ pt j.val := by
      have : ∀ m n : ℕ, m ≤ n → n ≤ r → pt m ≤ pt n := by
        intro m n mn
        induction mn with
        | refl => intro _; exact le_rfl
        | step _ ih => intro h; exact (ih (by omega)).trans (mono _ (by omega)).le
      exact this _ _ ij j.isLt.le
    linarith
  set W := univ.image x with hW
  have Wc : W.card = r := by rw [card_image_of_injective _ xmono.injective, card_fin]
  refine ⟨W, Wc, ?_⟩
  have Rm : R.Monic := monic_prod_of_monic _ _ fun a _ => monic_X_sub_C a
  have Rd : R.natDegree = r := by rw [hR, natDegree_finsetProd_X_sub_C_eq_card]
  have Pd : (C c).degree < R.degree := by
    refine lt_of_le_of_lt degree_C_le ?_
    rw [degree_eq_natDegree Rm.ne_zero, Rd]
    exact_mod_cast r0
  have Pm : P.Monic := Rm.add_of_left Pd
  have PD : P.natDegree = r := by
    rw [hP, natDegree_add_C, Rd]
  have Wm : (∏ w ∈ W, (X - C w)).Monic := monic_prod_of_monic _ _ fun a _ => monic_X_sub_C a
  have Wd : (∏ w ∈ W, (X - C w)).degree = P.degree := by
    rw [degree_eq_natDegree Wm.ne_zero, degree_eq_natDegree Pm.ne_zero,
      natDegree_finsetProd_X_sub_C_eq_card, Wc, PD]
  have zero : P - ∏ w ∈ W, (X - C w) = 0 := by
    refine eq_zero_of_degree_lt_of_eval_finset_eq_zero W ?_ fun y hy => ?_
    · have := degree_sub_lt_left Wd.symm Pm.ne_zero (by rw [Pm.leadingCoeff, Wm.leadingCoeff])
      rwa [degree_eq_natDegree Pm.ne_zero, PD, ← Wc] at this
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      rw [eval_sub, ex, eval_prod, prod_eq_zero hy (by simp), sub_zero]
  exact sub_eq_zero.mp zero

/-! ## The maximum takes two values -/

lemma exists_fin_map {n : ℕ} (s : Multiset ℝ) (h : s.card = n) :
    ∃ f : Fin n → ℝ, univ.val.map f = s := by
  obtain ⟨l, rfl⟩ : ∃ l : List ℝ, (l : Multiset ℝ) = s := Quot.exists_rep s
  rw [Multiset.coe_card] at h
  subst h
  exact ⟨fun i => l.get i, by rw [Fin.univ_val_map, List.ofFn_get]⟩

lemma esym_eq {n : ℕ} (z : Fin n → ℝ) (j : ℕ) : esym z j = (univ.val.map z).esymm j :=
  (Finset.esymm_map_val z univ j).symm

/-- The centred sphere. -/
def sphere (n : ℕ) : Set (Fin n → ℝ) := {z | ∑ i, z i = 0 ∧ ∑ i, z i ^ 2 = n}

lemma two_values {n : ℕ} {Q : ℝ} (Q0 : 0 < Q) {z : Fin n → ℝ} (hz : z ∈ sphere n)
    (max : ∀ y ∈ sphere n, gram y Q ≤ gram z Q) : (univ.image z).card ≤ 2 := by
  by_contra big
  push Not at big
  set V := univ.image z with hV
  set M := univ.val.map z with hM
  have Mc : M.card = n := by simp [hM]
  have sub : V.val ≤ M := by
    refine (Multiset.le_iff_subset V.nodup).mpr fun a ha => ?_
    have : a ∈ V := ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp this
    exact Multiset.mem_map_of_mem _ (mem_univ_val i)
  set D := M - V.val with hD
  have split : M = D + V.val := (tsub_add_cancel_of_le sub).symm
  obtain ⟨δ, δ0, hδ⟩ := splits_perturb V (card_pos.mp (by omega))
  set prodX : Multiset ℝ → ℝ[X] := fun s => (s.map fun a => X - C a).prod with hprodX
  have Dcard : D.card + V.card = n := by
    have := congrArg Multiset.card split
    rw [Multiset.card_add, Mc] at this
    exact this.symm
  -- the two perturbed root lists
  have pert : ∀ c : ℝ, |c| < δ → ∃ y : Fin n → ℝ, prodX (univ.val.map y)
      = prodX M + C c * prodX D := by
    intro c hc
    obtain ⟨W, Wc, e⟩ := hδ c hc
    obtain ⟨y, hy⟩ := exists_fin_map (n := n) (D + W.val) (by
      rw [Multiset.card_add, card_val, Wc]
      exact Dcard)
    refine ⟨y, ?_⟩
    have a : prodX (D + W.val) = prodX D * ∏ w ∈ W, (X - C w) := by
      simp only [hprodX, Multiset.map_add, Multiset.prod_add]
      rfl
    have b : prodX M = prodX D * ∏ v ∈ V, (X - C v) := by
      rw [split]
      simp only [hprodX, Multiset.map_add, Multiset.prod_add]
      rfl
    rw [hy, a, b, ← e]
    ring
  have half : |δ / 2| < δ := by
    rw [abs_of_pos (by positivity)]
    linarith
  obtain ⟨y1, e1⟩ := pert (δ / 2) half
  obtain ⟨y2, e2⟩ := pert (-(δ / 2)) (by rwa [abs_neg])
  have Dm : (prodX D).Monic := monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a
  have Dd : (prodX D).natDegree = D.card := natDegree_multiset_prod_X_sub_C_eq_card D
  have coeff : ∀ (y : Fin n → ℝ) (j : ℕ), j ≤ n →
      (prodX (univ.val.map y)).coeff (n - j) = (-1) ^ j * esym y j := by
    intro y j jn
    have := Multiset.prod_X_sub_C_coeff (univ.val.map y) (k := n - j) (by simp)
    simp only [Multiset.card_map, card_val, card_univ, Fintype.card_fin] at this
    rw [hprodX, this, esym_eq, Nat.sub_sub_self jn]
  -- the two perturbations move the coefficients symmetrically
  have sym : ∀ j ≤ n, esym y1 j
        = esym z j + (-1) ^ j * (δ / 2) * (prodX D).coeff (n - j) ∧
      esym y2 j = esym z j - (-1) ^ j * (δ / 2) * (prodX D).coeff (n - j) := by
    intro j jn
    have s : ((-1 : ℝ) ^ j) * (-1) ^ j = 1 := by
      rw [← mul_pow]
      norm_num
    constructor
    · have a := coeff y1 j jn
      rw [e1, coeff_add, coeff_C_mul, coeff z j jn] at a
      linear_combination (-1 : ℝ) ^ j * -a + (esym z j - esym y1 j) * s
    · have a := coeff y2 j jn
      rw [e2, coeff_add, coeff_C_mul, coeff z j jn] at a
      linear_combination (-1 : ℝ) ^ j * -a + (esym z j - esym y2 j) * s
  have low : ∀ j ≤ 2, j ≤ n → (prodX D).coeff (n - j) = 0 := by
    intro j j2 jn
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have Vn : 3 ≤ n := by omega
  have mem : ∀ y : Fin n → ℝ, (∀ j ≤ 2, esym y j = esym z j) → y ∈ sphere n := by
    intro y h
    have one : ∀ w : Fin n → ℝ, esym w 1 = ∑ i, w i := by
      intro w
      simp [esym, powersetCard_one]
    have sq : ∀ w : Fin n → ℝ, ∑ i, w i ^ 2 = (∑ i, w i) ^ 2 - 2 * esym w 2 := by
      intro w
      have := sum_sq_eq (univ.val.map w)
      rw [Multiset.map_map, ← esym_eq] at this
      exact this
    have a := h 1 (by norm_num)
    rw [one, one] at a
    refine ⟨a.trans hz.1, ?_⟩
    rw [sq, a, h 2 le_rfl, ← sq]
    exact hz.2
  have m1 : y1 ∈ sphere n := mem y1 fun j j2 => by
    rw [(sym j (by omega)).1, low j j2 (by omega), mul_zero, add_zero]
  have m2 : y2 ∈ sphere n := mem y2 fun j j2 => by
    rw [(sym j (by omega)).2, low j j2 (by omega), mul_zero, sub_zero]
  have strict : gram z Q + gram z Q < gram y1 Q + gram y2 Q := by
    simp only [gram_eq, Fintype.card_fin]
    rw [← sum_add_distrib, ← sum_add_distrib]
    have term : ∀ j ∈ range (n + 1),
        esym y1 j ^ 2 * Q ^ j / n.choose j + esym y2 j ^ 2 * Q ^ j / n.choose j
          = (esym z j ^ 2 * Q ^ j / n.choose j + esym z j ^ 2 * Q ^ j / n.choose j)
            + 2 * ((δ / 2) * (prodX D).coeff (n - j)) ^ 2 * Q ^ j / n.choose j := by
      intro j hj
      have jn : j ≤ n := by
        have := mem_range.mp hj
        omega
      have s : ((-1 : ℝ) ^ j) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [(sym j jn).1, (sym j jn).2]
      have : ∀ a b : ℝ, (a + (-1) ^ j * (δ / 2) * b) ^ 2 + (a - (-1) ^ j * (δ / 2) * b) ^ 2
          = 2 * a ^ 2 + 2 * ((δ / 2) * b) ^ 2 := by
        intro a b
        linear_combination (2 * (δ / 2) ^ 2 * b ^ 2) * s
      rw [← add_div, ← add_mul, this]
      ring
    rw [sum_congr rfl term]
    have nn : ∀ j : ℕ, (0 : ℝ)
        ≤ 2 * ((δ / 2) * (prodX D).coeff (n - j)) ^ 2 * Q ^ j / n.choose j := by
      intro j
      have := Q0.le
      positivity
    have last : (0 : ℝ)
        < 2 * ((δ / 2) * (prodX D).coeff (n - V.card)) ^ 2 * Q ^ V.card / n.choose V.card := by
      have e : n - V.card = D.card := by omega
      have : (prodX D).coeff (n - V.card) = 1 := by
        rw [e, ← Dd]
        exact Dm
      rw [this, mul_one]
      have c : (0 : ℝ) < n.choose V.card := by
        exact_mod_cast Nat.choose_pos (by omega)
      have := pow_pos Q0 V.card
      positivity
    exact sum_lt_sum (fun j _ => le_add_of_nonneg_right (nn j))
      ⟨V.card, mem_range.mpr (by omega), lt_add_of_pos_right _ last⟩
  linarith [max y1 m1, max y2 m2]

/-! ## The two-valued case -/

section Blocks

variable {n : ℕ}

/-- The chance that each row of the two-block matrix goes to a different column. -/
noncomputable def agree (K : Finset (Fin n)) (a b : ℝ) : ℝ :=
  ∑ S : Finset K, ∑ T : Finset ↥Kᶜ,
    (if S.card = T.card then wt (fun _ => a) S * wt (fun _ => b) T else 0)

lemma wt_const {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ℝ) (S : Finset ι) :
    wt (fun _ => a) S = a ^ S.card * (1 - a) ^ (Fintype.card ι - S.card) := by
  rw [wt, prod_const, prod_const, card_compl]

lemma agree_eq (K : Finset (Fin n)) (a b : ℝ) :
    agree K a b = ∑ R ∈ univ.powersetCard K.card,
      a ^ (K \ R).card * (1 - a) ^ (K.card - (K \ R).card)
        * (b ^ (R \ K).card * (1 - b) ^ (n - K.card - (R \ K).card)) := by
  have Kc : Fintype.card ↥Kᶜ = n - K.card := by
    rw [Fintype.card_coe, card_compl, Fintype.card_fin]
  unfold agree
  rw [← Fintype.sum_prod_type', ← sum_filter]
  refine sum_bij'
    (fun P _ => (K \ P.1.map (Function.Embedding.subtype _)) ∪
      P.2.map (Function.Embedding.subtype _))
    (fun R _ => ((K \ R).subtype _, (R \ K).subtype _)) ?_ ?_ ?_ ?_ ?_
  all_goals
    have sp : ∀ P : Finset K × Finset ↥Kᶜ,
        K \ ((K \ P.1.map (Function.Embedding.subtype _)) ∪
            P.2.map (Function.Embedding.subtype _)) = P.1.map (Function.Embedding.subtype _) ∧
          ((K \ P.1.map (Function.Embedding.subtype _)) ∪
            P.2.map (Function.Embedding.subtype _)) \ K
              = P.2.map (Function.Embedding.subtype _) := by
      intro P
      have a1 : ∀ x ∈ P.1.map (Function.Embedding.subtype _), x ∈ K := by
        intro x hx
        obtain ⟨y, _, rfl⟩ := mem_map.mp hx
        exact y.2
      have a2 : ∀ x ∈ P.2.map (Function.Embedding.subtype _), x ∉ K := by
        intro x hx
        obtain ⟨y, _, rfl⟩ := mem_map.mp hx
        exact mem_compl.mp y.2
      constructor <;>
      · ext x
        have := a1 x
        have := a2 x
        simp only [mem_sdiff, mem_union]
        tauto
    have back : ∀ R : Finset (Fin n),
        ((K \ R).subtype (· ∈ K)).map (Function.Embedding.subtype _) = K \ R ∧
          ((R \ K).subtype (· ∈ Kᶜ)).map (Function.Embedding.subtype _) = R \ K := by
      intro R
      constructor
      · exact subtype_map_of_mem fun x hx => (mem_sdiff.mp hx).1
      · exact subtype_map_of_mem fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2
  · intro P hP
    rw [mem_powersetCard]
    refine ⟨subset_univ _, ?_⟩
    have c := (mem_filter.mp hP).2
    have le : P.1.card ≤ K.card := by
      have := card_le_univ P.1
      rwa [Fintype.card_coe] at this
    rw [card_union_of_disjoint, card_sdiff_of_subset, card_map, card_map, ← c]
    · omega
    · intro x hx
      obtain ⟨y, _, rfl⟩ := mem_map.mp hx
      exact y.2
    · refine disjoint_left.mpr fun x hx hy => ?_
      obtain ⟨y, _, rfl⟩ := mem_map.mp hy
      exact mem_compl.mp y.2 (mem_sdiff.mp hx).1
  · intro R hR
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have c := (mem_powersetCard.mp hR).2
    have h1 := congrArg Finset.card (back R).1
    have h2 := congrArg Finset.card (back R).2
    rw [card_map] at h1 h2
    rw [h1, h2]
    have u := card_sdiff_add_card_inter K R
    have v := card_sdiff_add_card_inter R K
    rw [inter_comm] at v
    omega
  · intro P _
    refine Prod.ext ?_ ?_
    · apply map_injective (Function.Embedding.subtype _)
      rw [(back _).1, (sp P).1]
    · apply map_injective (Function.Embedding.subtype _)
      rw [(back _).2, (sp P).2]
  · intro R _
    simp only [(back R).1, (back R).2]
    ext x
    simp only [mem_union, mem_sdiff]
    tauto
  · intro P _
    rw [wt_const, wt_const, Fintype.card_coe, Kc, (sp P).1, (sp P).2, card_map, card_map]

lemma gram_blocks (K : Finset (Fin n)) {k l : ℕ} (hk : K.card = k) (hl : n - k = l)
    (k0 : 0 < k) (l0 : 0 < l) (Q : ℝ) (z : Fin n → ℝ)
    (hz : ∀ i, z i = if i ∈ K then √(l / k) else -√(k / l)) :
    gram z Q * (n.choose k * (k / n : ℝ) ^ k * (l / n : ℝ) ^ l)
      = agree K ((l / n) * (1 - Q)) ((k / n) * (1 - Q)) := by
  have kn : k ≤ n := by
    rw [← hk]
    have := card_le_univ K
    rwa [Fintype.card_fin] at this
  have nkl : n = k + l := by omega
  have kR : (0 : ℝ) < k := by exact_mod_cast k0
  have lR : (0 : ℝ) < l := by exact_mod_cast l0
  have nR : (n : ℝ) = k + l := by exact_mod_cast nkl
  have n0 : (0 : ℝ) < n := by rw [nR]; positivity
  set a := (l / n : ℝ) * (1 - Q) with ha
  set b := (k / n : ℝ) * (1 - Q) with hb
  -- the entry of `n (J + Q z zᵀ / n)` in terms of the two block probabilities
  have entry : ∀ i j : Fin n, 1 + Q * z i * z j
      = (n : ℝ) * (if i ∈ K then (if j ∈ K then (1 - a) / k else a / l)
        else (if j ∈ K then b / k else (1 - b) / l)) := by
    intro i j
    have p : √(l / k : ℝ) * √(l / k) = l / k := mul_self_sqrt (by positivity)
    have q : √(k / l : ℝ) * √(k / l) = k / l := mul_self_sqrt (by positivity)
    have m : √(l / k : ℝ) * √(k / l) = 1 := by
      rw [← sqrt_mul (by positivity), div_mul_div_comm, mul_comm (l : ℝ),
        div_self (by positivity), sqrt_one]
    rw [hz, hz, ha, hb]
    split <;> split
    · rw [mul_assoc, p, nR]
      field_simp
      ring
    · rw [mul_assoc, mul_neg, m, nR]
      field_simp
      ring
    · rw [mul_assoc, neg_mul, mul_comm √(k / l : ℝ), m, nR]
      field_simp
      ring
    · rw [mul_assoc, neg_mul_neg, q, nR]
      field_simp
      ring
  -- group the permutations by the set of rows sent into `K`
  set F : Finset (Fin n) → ℝ := fun R =>
    ∏ i, (if i ∈ K then (if i ∈ R then (1 - a) / k else a / l)
      else (if i ∈ R then b / k else (1 - b) / l)) with hF
  have perm : ∑ σ : Equiv.Perm (Fin n), ∏ i, (1 + Q * z i * z (σ i))
      = (n : ℝ) ^ n * ((k ! * l ! : ℕ) * ∑ R ∈ univ.powersetCard k, F R) := by
    have e : ∀ σ : Equiv.Perm (Fin n), ∏ i, (1 + Q * z i * z (σ i))
        = (n : ℝ) ^ n * F (K.image σ.symm) := by
      intro σ
      simp only [hF]
      rw [show (n : ℝ) ^ n = ∏ _i : Fin n, (n : ℝ) by simp, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      have : i ∈ K.image σ.symm ↔ σ i ∈ K := by
        rw [mem_image]
        exact ⟨fun ⟨x, hx, e⟩ => by rw [← e, σ.apply_symm_apply]; exact hx,
          fun h => ⟨σ i, h, σ.symm_apply_apply i⟩⟩
      rw [entry]
      simp only [this]
    simp_rw [e]
    rw [← mul_sum]
    congr 1
    have := sum_perm_image (ι := Fin n) K F
    rw [Fintype.card_fin, hk, hl] at this
    rw [← this]
    exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n))) fun σ => F (K.image σ)
  have value : ∀ R ∈ (univ : Finset (Fin n)).powersetCard k,
      F R * ((k : ℝ) ^ k * (l : ℝ) ^ l)
        = a ^ (K \ R).card * (1 - a) ^ (K.card - (K \ R).card)
          * (b ^ (R \ K).card * (1 - b) ^ (n - K.card - (R \ K).card)) := by
    intro R hR
    have Rc := (mem_powersetCard.mp hR).2
    set m := (K \ R).card with hm
    have u := card_sdiff_add_card_inter K R
    have v := card_sdiff_add_card_inter R K
    rw [inter_comm] at v
    have m' : (R \ K).card = m := by omega
    have KR : (K ∩ R).card = k - m := by omega
    have rest : (Kᶜ \ R).card = l - m := by
      have w := card_sdiff_add_card_inter Kᶜ R
      have : Kᶜ ∩ R = R \ K := by
        ext x
        simp only [mem_inter, mem_compl, mem_sdiff]
        tauto
      rw [this, m', card_compl, Fintype.card_fin, hk, hl] at w
      omega
    have mk : m ≤ k := by omega
    have ml : m ≤ l := by
      have c : (R \ K).card ≤ (Kᶜ).card := card_le_card fun x hx =>
        mem_compl.mpr (mem_sdiff.mp hx).2
      rw [card_compl, Fintype.card_fin, hk, hl, m'] at c
      exact c
    have prodF : F R = ((1 - a) / k) ^ (k - m) * (a / l) ^ m
        * ((b / k) ^ m * ((1 - b) / l) ^ (l - m)) := by
      simp only [hF]
      rw [← prod_mul_prod_compl K]
      congr 1
      · rw [prod_congr rfl fun i hi => ite_eq_left hi, prod_ite, prod_const, prod_const,
          filter_mem_eq_inter, filter_notMem_eq_sdiff, KR]
      · rw [prod_congr rfl fun i hi => ite_eq_right (mem_compl.mp hi), prod_ite, prod_const,
          prod_const, filter_mem_eq_inter, filter_notMem_eq_sdiff, rest]
        have : Kᶜ ∩ R = R \ K := by
          ext x
          simp only [mem_inter, mem_compl, mem_sdiff]
          tauto
        rw [this, m']
    have ek : (k : ℝ) ^ k = k ^ (k - m) * k ^ m := by
      rw [← pow_add, Nat.sub_add_cancel mk]
    have el : (l : ℝ) ^ l = l ^ (l - m) * l ^ m := by
      rw [← pow_add, Nat.sub_add_cancel ml]
    rw [prodF, m', hk, hl, ek, el]
    simp only [div_pow]
    field_simp
  simp only [hk] at value
  rw [agree_eq, hk, ← sum_congr rfl value, ← sum_mul, gram, perm, Fintype.card_fin]
  have ch : (n.choose k : ℝ) * (k ! * l !) = n ! := by
    have := Nat.choose_mul_factorial_mul_factorial kn
    rw [mul_assoc, hl] at this
    exact_mod_cast this
  have f : (n ! : ℝ) ≠ 0 := by positivity
  have np : (n : ℝ) ^ n = n ^ k * n ^ l := by rw [← pow_add, ← nkl]
  rw [np]
  push_cast
  simp only [div_pow]
  field_simp
  rw [← ch]
  ring

end Blocks

/-! ## The bound -/

section Bound

variable {n : ℕ}

lemma agree_one (K : Finset (Fin n)) (hK : K.card = 1) (a b : ℝ) :
    agree K a b = (1 - a) * (1 - b) ^ (n - 1)
      + ((n - 1 : ℕ) : ℝ) * (a * (b * (1 - b) ^ (n - 2))) := by
  obtain ⟨x0, rfl⟩ := card_eq_one.mp hK
  rw [agree_eq, card_singleton, powersetCard_one, sum_map, ← add_sum_erase _ _ (mem_univ x0)]
  congr 1
  · simp only [Function.Embedding.coeFn_mk]
    rw [sdiff_self, Finset.bot_eq_empty, card_empty]
    simp
  · have : ∀ x ∈ univ.erase x0, a ^ (({x0} : Finset (Fin n)) \ {x}).card * (1 - a)
          ^ (1 - (({x0} : Finset (Fin n)) \ {x}).card)
        * (b ^ (({x} : Finset (Fin n)) \ {x0}).card
          * (1 - b) ^ (n - 1 - (({x} : Finset (Fin n)) \ {x0}).card))
        = a * (b * (1 - b) ^ (n - 2)) := by
      intro x hx
      have ne := (mem_erase.mp hx).1
      have d1 : ({x0} : Finset (Fin n)) \ {x} = {x0} :=
        sdiff_eq_self_of_disjoint (disjoint_singleton.mpr ne.symm)
      have d2 : ({x} : Finset (Fin n)) \ {x0} = {x} :=
        sdiff_eq_self_of_disjoint (disjoint_singleton.mpr ne)
      rw [d1, d2, card_singleton, card_singleton, show n - 1 - 1 = n - 2 by omega]
      simp
    simp only [Function.Embedding.coeFn_mk]
    rw [sum_congr rfl this, sum_const, card_erase_of_mem (mem_univ x0), card_univ,
      Fintype.card_fin, nsmul_eq_mul]

lemma exp_sq_le {x : ℝ} (x0 : 0 ≤ x) (x1 : x < 1) : exp (x ^ 2) ≤ (31 / 25) / √(1 - x ^ 2) := by
  set y := x ^ 2 with hy
  have y0 : 0 ≤ y := by positivity
  have y1 : y < 1 := by
    rw [hy]
    nlinarith
  have d : 0 < 1 - y := by linarith
  rw [le_div_iff₀ (sqrt_pos.mpr d)]
  have sq : (exp y * √(1 - y)) ^ 2 ≤ (31 / 25) ^ 2 := by
    have e : (exp y) ^ 2 = exp 1 * exp (2 * y - 1) := by
      rw [← exp_nat_mul, ← exp_add]
      congr 1
      push_cast
      ring
    have c := exp_bound_div_one_sub_of_interval' (x := 2 * y - 1)
    have le : exp (2 * y - 1) ≤ 1 / (2 * (1 - y)) := by
      rcases lt_trichotomy (2 * y - 1) 0 with h | h | h
      · have a := add_one_le_exp (-(2 * y - 1))
        rw [exp_neg] at a
        have p := exp_pos (2 * y - 1)
        rw [le_div_iff₀ (by linarith)]
        have := mul_le_mul_of_nonneg_left a p.le
        rw [mul_inv_cancel₀ p.ne'] at this
        linarith
      · rw [h, exp_zero, le_div_iff₀ (by linarith)]
        linarith
      · have a := (c h (by linarith)).le
        rwa [show 1 - (2 * y - 1) = 2 * (1 - y) by ring] at a
    rw [mul_pow, sq_sqrt d.le, e]
    have e1 := exp_one_lt_d9
    have p := exp_pos (1 : ℝ)
    calc exp 1 * exp (2 * y - 1) * (1 - y)
        ≤ exp 1 * (1 / (2 * (1 - y))) * (1 - y) := by gcongr
      _ = exp 1 / 2 := by field_simp
      _ ≤ (31 / 25) ^ 2 := by norm_num; linarith
  have p : 0 ≤ exp y * √(1 - y) := mul_nonneg (exp_pos _).le (sqrt_nonneg _)
  exact (sq_le_sq₀ p (by norm_num)).mp sq

lemma bound_one (hn : 16 ≤ n) (K : Finset (Fin n)) (hK : K.card = 1) {Q : ℝ} (Q0 : 0 ≤ Q)
    (Q1 : Q < 1) (z : Fin n → ℝ)
    (hz : ∀ i, z i = if i ∈ K then √(((n - 1 : ℕ) : ℝ) / (1 : ℕ))
      else -√(((1 : ℕ) : ℝ) / (n - 1 : ℕ))) :
    gram z Q ≤ (31 / 25) / √(1 - Q ^ 2) := by
  have eq := gram_blocks K (k := 1) (l := n - 1) hK rfl one_pos (by omega) Q z hz
  rw [agree_one K hK, Nat.choose_one_right] at eq
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [show m + 2 - 1 = m + 1 from rfl, show m + 2 - 2 = m from rfl] at eq
  set t : ℝ := (m : ℝ) + 1 with ht
  have t0 : 0 < t := by positivity
  have c1 : ((m + 1 : ℕ) : ℝ) = t := by rw [ht]; push_cast; ring
  have c2 : ((m + 2 : ℕ) : ℝ) = t + 1 := by rw [ht]; push_cast; ring
  rw [c1, c2, Nat.cast_one] at eq
  set r : ℝ := (t - 1) / t with hr
  have b1 : 1 - 1 / (t + 1) * (1 - Q) = t / (t + 1) * (1 + Q / t) := by
    field_simp
    ring
  have form : gram z Q = (1 + Q / t) ^ m * (1 - r * Q + Q ^ 2) := by
    have u : (0 : ℝ) < (t / (t + 1)) ^ (m + 1) := by positivity
    have lhs : (t + 1) * (1 / (t + 1)) ^ 1 * (t / (t + 1)) ^ (m + 1) = (t / (t + 1)) ^ (m + 1) := by
      rw [pow_one, mul_one_div_cancel (by positivity), one_mul]
    rw [lhs] at eq
    have br : (1 - t / (t + 1) * (1 - Q)) * (1 - 1 / (t + 1) * (1 - Q))
        + t * (t / (t + 1) * (1 - Q) * (1 / (t + 1) * (1 - Q)))
          = t / (t + 1) * (1 - r * Q + Q ^ 2) := by
      rw [hr]
      field_simp
      ring
    have fac : (1 - t / (t + 1) * (1 - Q)) * (1 - 1 / (t + 1) * (1 - Q)) ^ (m + 1)
        + t * (t / (t + 1) * (1 - Q)
          * (1 / (t + 1) * (1 - Q) * (1 - 1 / (t + 1) * (1 - Q)) ^ m))
        = (1 - 1 / (t + 1) * (1 - Q)) ^ m
          * ((1 - t / (t + 1) * (1 - Q)) * (1 - 1 / (t + 1) * (1 - Q))
            + t * (t / (t + 1) * (1 - Q) * (1 / (t + 1) * (1 - Q)))) := by
      rw [pow_succ]
      ring
    refine mul_right_cancel₀ u.ne' (eq.trans ?_)
    rw [fac, br, b1, mul_pow, pow_succ]
    ring
  have base : 0 ≤ 1 + Q / t := by
    have := div_nonneg Q0 t0.le
    linarith
  have pw : (1 + Q / t) ^ m ≤ exp (r * Q) := by
    have a : 1 + Q / t ≤ exp (Q / t) := by rw [add_comm]; exact add_one_le_exp _
    refine (pow_le_pow_left₀ base a m).trans_eq ?_
    rw [← exp_nat_mul, hr, ht]
    congr 1
    ring
  have q : 1 - r * Q + Q ^ 2 ≤ exp (Q ^ 2 - r * Q) := by
    have := add_one_le_exp (Q ^ 2 - r * Q)
    linarith
  have r1 : r ≤ 1 := by
    rw [hr, div_le_one t0]
    linarith
  have pos : 0 ≤ 1 - r * Q + Q ^ 2 := by
    have := mul_le_mul_of_nonneg_right r1 Q0
    nlinarith
  calc gram z Q = (1 + Q / t) ^ m * (1 - r * Q + Q ^ 2) := form
    _ ≤ exp (r * Q) * exp (Q ^ 2 - r * Q) := mul_le_mul pw q pos (exp_pos _).le
    _ = exp (Q ^ 2) := by rw [← exp_add]; ring_nf
    _ ≤ _ := exp_sq_le Q0 Q1

lemma bound_many (hn : 16 ≤ n) (K : Finset (Fin n)) {k l : ℕ} (hK : K.card = k) (hl : n - k = l)
    (k2 : 2 ≤ k) (kl : k ≤ l) {Q : ℝ} (Q0 : 0 ≤ Q) (Q1 : Q < 1) (z : Fin n → ℝ)
    (hz : ∀ i, z i = if i ∈ K then √(l / k) else -√(k / l)) :
    gram z Q ≤ (31 / 25) / √(1 - Q ^ 2) := by
  have nkl : n = k + l := by omega
  have k0 : 0 < k := by omega
  have l0 : 0 < l := by omega
  have eq := gram_blocks K hK hl k0 l0 Q z hz
  have kR : (0 : ℝ) < k := by exact_mod_cast k0
  have lR : (0 : ℝ) < l := by exact_mod_cast l0
  have nR : (n : ℝ) = k + l := by exact_mod_cast nkl
  have n0 : (0 : ℝ) < n := by rw [nR]; positivity
  set v : ℝ := k * l / n with hv
  have v0 : 0 < v := by positivity
  set a := (l / n : ℝ) * (1 - Q) with ha
  set b := (k / n : ℝ) * (1 - Q) with hb
  have Q2 : 0 < 1 - Q ^ 2 := by nlinarith
  have unit : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x * (1 - Q) ∈ Set.Icc (0 : ℝ) 1 := by
    intro x x0 x1
    exact ⟨mul_nonneg x0 (by linarith), (mul_le_mul x1 (by linarith) (by linarith) zero_le_one).trans_eq (one_mul 1)⟩
  have ai : a ∈ Set.Icc (0 : ℝ) 1 := unit _ (by positivity) (by
    rw [div_le_one n0, nR]
    linarith)
  have bi : b ∈ Set.Icc (0 : ℝ) 1 := unit _ (by positivity) (by
    rw [div_le_one n0, nR]
    linarith)
  set s := v * (1 - Q ^ 2) with hs
  have s0 : 0 < s := mul_pos v0 Q2
  have var : ∑ _i : K, a * (1 - a) + ∑ _i : ↥Kᶜ, b * (1 - b) = s := by
    rw [sum_const, sum_const, card_univ, card_univ, Fintype.card_coe, Fintype.card_coe,
      card_compl, Fintype.card_fin, hK, hl, nsmul_eq_mul, nsmul_eq_mul, hs, hv, ha, hb, nR]
    field_simp
    ring
  have ag : agree K a b ≤ exp (-s) * I0 s := by
    have := agree_le (a := fun _ : K => a) (b := fun _ : ↥Kᶜ => b) (fun _ => ai) (fun _ => bi)
    rwa [var] at this
  set D := (n.choose k : ℝ) * (k / n : ℝ) ^ k * (l / n : ℝ) ^ l with hD
  have Dform : D = (√(2 * π * v))⁻¹ * exp (stir n - stir k - stir l) := by
    have ch : (n.choose k : ℝ) = n ! / (k ! * l !) := by
      have := Nat.choose_mul_factorial_mul_factorial (show k ≤ n by omega)
      rw [mul_assoc, hl] at this
      rw [eq_div_iff (by positivity)]
      exact_mod_cast this
    have root : √(2 * π * n) / (√(2 * π * k) * √(2 * π * l)) = (√(2 * π * v))⁻¹ := by
      have x : 0 ≤ 2 * π * (k : ℝ) := by positivity
      rw [← sqrt_mul x, ← sqrt_div (by positivity), ← sqrt_inv]
      congr 1
      rw [hv]
      have := pi_pos
      field_simp
    have pw : (n : ℝ) ^ n = n ^ k * n ^ l := by rw [← pow_add, ← nkl]
    have ee : exp 1 ^ n = exp 1 ^ k * exp 1 ^ l := by rw [← pow_add, ← nkl]
    rw [hD, ch, factorial_eq (show n ≠ 0 by omega), factorial_eq k0.ne',
      factorial_eq l0.ne', exp_sub, exp_sub, ← root]
    have r1 : √(2 * π * k) ≠ 0 := by have := pi_pos; positivity
    have r2 : √(2 * π * l) ≠ 0 := by have := pi_pos; positivity
    simp only [div_pow]
    rw [pw, ee]
    field_simp
  have vlow : 7 / 4 ≤ v := by
    have n16 : (16 : ℝ) ≤ n := by exact_mod_cast hn
    have k2R : (2 : ℝ) ≤ k := by exact_mod_cast k2
    have l2R : (2 : ℝ) ≤ l := by exact_mod_cast (le_trans k2 kl)
    rw [hv, le_div_iff₀ n0, nR]
    nlinarith [mul_nonneg (sub_nonneg.mpr k2R) (sub_nonneg.mpr l2R)]
  have rem : stir k + stir l - stir n ≤ 1 / 21 := by
    have a1 := stir_le k0.ne'
    have a2 := stir_le l0.ne'
    have a3 := stir_nonneg (show n ≠ 0 by omega)
    have e : 1 / (12 * (k : ℝ)) + 1 / (12 * l) = 1 / (12 * v) := by
      rw [hv, nR]
      field_simp
      ring
    have c : 1 / (12 * v) ≤ 1 / 21 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have D0 : 0 < D := by
    rw [Dform]
    have := pi_pos
    have : 0 < √(2 * π * v) := sqrt_pos.mpr (by positivity)
    positivity
  have key : gram z Q ≤ exp (-s) * I0 s / D := (le_div_iff₀ D0).mpr (eq.le.trans ag)
  have sq : √(2 * π * v) = √(2 * π * s) / √(1 - Q ^ 2) := by
    rw [eq_div_iff (sqrt_pos.mpr Q2).ne', ← sqrt_mul (by have := pi_pos; positivity), hs]
    ring_nf
  have last : exp (-s) * I0 s / D
      = (√(2 * π * s) * exp (-s) * I0 s) * exp (stir k + stir l - stir n) / √(1 - Q ^ 2) := by
    have ex : exp (stir k + stir l - stir n) = (exp (stir n - stir k - stir l))⁻¹ := by
      rw [← exp_neg]
      congr 1
      ring
    rw [Dform, ex, sq]
    have : √(1 - Q ^ 2) ≠ 0 := (sqrt_pos.mpr Q2).ne'
    have : √(2 * π * s) ≠ 0 := by
      have := pi_pos
      exact (sqrt_pos.mpr (by positivity)).ne'
    field_simp
  rw [last] at key
  refine key.trans (div_le_div_of_nonneg_right ?_ (sqrt_nonneg _))
  have e21 : exp (1 / 21) ≤ 21 / 20 := by
    have := exp_bound_div_one_sub_of_interval (x := 1 / 21) (by norm_num) (by norm_num)
    norm_num at this ⊢
    exact this
  calc (√(2 * π * s) * exp (-s) * I0 s) * exp (stir k + stir l - stir n)
      ≤ (59 / 50) * (21 / 20) := mul_le_mul (hI_bound s0.le).le
        ((exp_le_exp.mpr rem).trans e21) (exp_pos _).le (by norm_num)
    _ ≤ 31 / 25 := by norm_num

/-- The centred sphere is compact. -/
lemma isCompact_sphere : IsCompact (sphere n) := by
  have closed : IsClosed (sphere n) :=
    (isClosed_eq (f := fun z : Fin n → ℝ => ∑ i, z i) (by fun_prop) continuous_const).inter
      (isClosed_eq (f := fun z : Fin n → ℝ => ∑ i, z i ^ 2) (by fun_prop) continuous_const)
  refine (isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := -√n) (b := √n))
    |>.of_isClosed_subset closed fun z hz i _ => ?_
  have : z i ^ 2 ≤ n :=
    hz.2 ▸ single_le_sum (f := fun j => z j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
  exact abs_le.mp (abs_le_sqrt this)

/-- **The Gram permanent bound.** -/
theorem gram_bound (hn : 16 ≤ n) {z : Fin n → ℝ} (hz : z ∈ sphere n) {Q : ℝ} (Q0 : 0 ≤ Q)
    (Q1 : Q < 1) : gram z Q ≤ (31 / 25) / √(1 - Q ^ 2) := by
  rcases Q0.eq_or_lt with rfl | Qpos
  · rw [gram_zero]
    norm_num
  have cont : Continuous fun y : Fin n → ℝ => gram y Q := by
    unfold gram
    fun_prop
  obtain ⟨y, hy, ym⟩ := isCompact_sphere.exists_isMaxOn ⟨z, hz⟩ cont.continuousOn
  refine (ym hz).trans ?_
  have two := two_values Qpos hy fun w hw => ym hw
  have n0 : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have ne : (univ.image y).Nonempty :=
    (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩).image y
  have not_one : (univ.image y).card ≠ 1 := by
    intro h
    obtain ⟨c, hc⟩ := card_eq_one.mp h
    have all : ∀ i, y i = c := fun i => by
      have := mem_image_of_mem y (mem_univ i)
      rwa [hc, mem_singleton] at this
    have s1 := hy.1
    have s2 := hy.2
    simp only [all, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at s1 s2
    have : c = 0 := (mul_eq_zero.mp s1).resolve_left n0.ne'
    rw [this, zero_pow two_ne_zero, mul_zero] at s2
    linarith
  have card2 : (univ.image y).card = 2 := by
    have := card_pos.mpr ne
    omega
  obtain ⟨α, β, αβ, img⟩ := card_eq_two.mp card2
  have vals : ∀ i, y i = α ∨ y i = β := fun i => by
    have := mem_image_of_mem y (mem_univ i)
    rwa [img, mem_insert, mem_singleton] at this
  -- put the positive value first
  obtain ⟨α, β, αpos, αβ, vals⟩ : ∃ α β : ℝ, 0 < α ∧ α ≠ β ∧ ∀ i, y i = α ∨ y i = β := by
    rcases lt_trichotomy α 0 with h | h | h
    · refine ⟨β, α, ?_, αβ.symm, fun i => (vals i).symm⟩
      by_contra c
      push Not at c
      have neg : ∑ i, y i < 0 := by
        refine sum_neg (fun i _ => ?_) (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        rcases vals i with e | e
        · rw [e]; exact h
        · rw [e]
          refine lt_of_le_of_ne c fun b0 => ?_
          have : α ∈ univ.image y := by rw [img]; simp
          have s1 := hy.1
          have np : ∑ i, y i < 0 := by
            obtain ⟨j, _, ej⟩ := mem_image.mp this
            refine sum_neg' (fun i _ => ?_) ⟨j, mem_univ _, ej ▸ h⟩
            rcases vals i with e' | e'
            · rw [e']; exact h.le
            · rw [e', b0]
          linarith
      linarith [hy.1]
    · refine ⟨β, α, ?_, αβ.symm, fun i => (vals i).symm⟩
      by_contra c
      push Not at c
      have bneg : β < 0 := lt_of_le_of_ne c fun e => αβ (h.trans e.symm)
      have : β ∈ univ.image y := by rw [img]; simp
      obtain ⟨j, _, ej⟩ := mem_image.mp this
      have : ∑ i, y i < 0 := by
        refine sum_neg' (fun i _ => ?_) ⟨j, mem_univ _, ej ▸ bneg⟩
        rcases vals i with e | e
        · rw [e, h]
        · rw [e]; exact bneg.le
      linarith [hy.1]
    · exact ⟨α, β, h, αβ, vals⟩
  set K := univ.filter fun i => y i = α with hK
  set k := K.card with hk
  set l := n - k with hl
  have kn : k ≤ n := by
    have := card_le_univ K
    rwa [Fintype.card_fin] at this
  have form : ∀ i, y i = if i ∈ K then α else β := by
    intro i
    split
    · next h => exact (mem_filter.mp h).2
    · next h => exact (vals i).resolve_left fun e => h (mem_filter.mpr ⟨mem_univ _, e⟩)
  have Kc : Kᶜ.card = l := by rw [card_compl, Fintype.card_fin]
  have sums : ∀ f : ℝ → ℝ, ∑ i, f (y i) = k * f α + l * f β := by
    intro f
    rw [← sum_add_sum_compl K, sum_congr rfl fun i hi => by rw [form i, ite_eq_left hi],
      sum_congr (s₂ := Kᶜ) rfl fun i hi => by rw [form i, ite_eq_right (mem_compl.mp hi)],
      sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, Kc]
  have s1 : k * α + l * β = 0 := by
    have := sums id
    simp only [id] at this
    rw [← this]
    exact hy.1
  have s2 : k * α ^ 2 + l * β ^ 2 = n := by
    rw [← sums fun x => x ^ 2]
    exact hy.2
  have nkl : (n : ℝ) = k + l := by
    have : n = k + l := by omega
    exact_mod_cast this
  have k0 : 0 < k := by
    refine Nat.pos_of_ne_zero fun h => ?_
    have kz : (k : ℝ) = 0 := by rw [h, Nat.cast_zero]
    rw [kz, zero_mul, zero_add] at s1 s2
    rw [kz, zero_add] at nkl
    have : β = 0 := (mul_eq_zero.mp s1).resolve_left (by rw [← nkl]; exact n0.ne')
    rw [this, zero_pow two_ne_zero, mul_zero] at s2
    linarith
  have kR : (0 : ℝ) < k := by exact_mod_cast k0
  have l0 : 0 < l := by
    refine Nat.pos_of_ne_zero fun h => ?_
    rw [h, Nat.cast_zero, zero_mul, add_zero] at s1
    exact (mul_pos kR αpos).ne' s1
  have lR : (0 : ℝ) < l := by exact_mod_cast l0
  have βv : β = -(k * α / l) := by
    field_simp
    linear_combination s1
  have α2 : α ^ 2 = l / k := by
    rw [βv, nkl] at s2
    rw [eq_div_iff kR.ne']
    have h : (k : ℝ) + l ≠ 0 := by linarith
    apply mul_right_cancel₀ h
    field_simp at s2
    linear_combination s2
  have αv : α = √(l / k) := by rw [← α2, sqrt_sq αpos.le]
  have βv' : β = -√(k / l) := by
    have : (k * α / l : ℝ) = √(k / l) := by
      have p : 0 ≤ (k * α / l : ℝ) := div_nonneg (mul_nonneg kR.le αpos.le) lR.le
      rw [← sqrt_sq p]
      congr 1
      rw [div_pow, mul_pow, α2]
      field_simp
    rw [βv, this]
  rcases le_or_gt k l with kl | lk
  · rcases (show k = 1 ∨ 2 ≤ k by omega) with k1 | k2
    · refine bound_one hn K (hk.symm.trans k1) Q0 Q1 y fun i => ?_
      have l1 : l = n - 1 := by omega
      rw [form i, αv, βv', k1, l1]
    · exact bound_many hn K hk.symm hl.symm k2 kl Q0 Q1 y fun i => by
        rw [form i, αv, βv']
  · show gram y Q ≤ _
    rw [← gram_neg]
    have Kcl : n - l = k := by omega
    have neg : ∀ i, (-y) i = if i ∈ Kᶜ then √(k / l) else -√(l / k) := by
      intro i
      rw [Pi.neg_apply, form i, αv, βv']
      by_cases h : i ∈ K
      · simp [h]
      · simp [h]
    rcases (show l = 1 ∨ 2 ≤ l by omega) with l1 | l2
    · refine bound_one hn Kᶜ (Kc.trans l1) Q0 Q1 (-y) fun i => ?_
      have k1 : k = n - 1 := by omega
      rw [neg i, l1, k1]
    · exact bound_many hn Kᶜ Kc Kcl l2 lk.le Q0 Q1 (-y) neg

end Bound

end GyiresRankTwo
