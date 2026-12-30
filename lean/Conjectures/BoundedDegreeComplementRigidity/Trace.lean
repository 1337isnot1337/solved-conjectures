import Conjectures.BoundedDegreeComplementRigidity.Balance
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Sym.Sym2

/-!
# Leading parts and the trace bound

* `finrank_lead_le` is the claim of Step 2: replacing products by their leading parts does not
  increase the dimension.
* `sum_le_finrank` is the inequality (4.5) between trace and rank, in the form of Bessel's
  inequality.
* `exists_witness` computes the diagonal entries (4.6).
-/

open Finset Module Matrix
open scoped InnerProductSpace

namespace BoundedDegreeComplementRigidity

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Symmetric products and their leading parts -/

/-- The symmetric product of `x` and `y` (twice the product in the text), as a function on
unordered pairs. -/
def sy (x y : V → ℂ) : Sym2 V → ℂ :=
  Sym2.lift ⟨fun i l => x i * y l + x l * y i, fun _ _ => by ring⟩

@[simp] theorem sy_mk (x y : V → ℂ) (i l : V) : sy x y s(i, l) = x i * y l + x l * y i := rfl

/-- The weight of a pair. -/
def wt (a : V → ℕ) : Sym2 V → ℕ := Sym2.lift ⟨fun i l => a i + a l, fun _ _ => add_comm _ _⟩

@[simp] theorem wt_mk (a : V → ℕ) (i l : V) : wt a s(i, l) = a i + a l := rfl

/-- `z'` is the part of weight `w` of `z`, and `z` has no parts of larger weight. -/
def IsLead (a : V → ℕ) (w : ℕ) (z z' : Sym2 V → ℂ) : Prop :=
  (∀ e, w < wt a e → z e = 0) ∧ (∀ e, wt a e = w → z e = z' e) ∧ ∀ e, wt a e ≠ w → z' e = 0

theorem isLead_sy (a : V → ℕ) {p q : ℕ} {x y : V → ℂ} (hx : x ∈ Csub ℂ (below a p ∪ block a p))
    (hy : y ∈ Csub ℂ (below a q ∪ block a q)) :
    IsLead a (p + q) (sy x y) (sy (res ℂ (block a p) x) (res ℂ (block a q) y)) := by
  rw [← below_succ] at hx hy
  have hx' : ∀ i, p < a i → x i = 0 := fun i hi => hx i (by rw [mem_below]; omega)
  have hy' : ∀ i, q < a i → y i = 0 := fun i hi => hy i (by rw [mem_below]; omega)
  have h1 : ∀ i l, p + q < a i + a l → x i * y l = 0 := fun i l h => by
    by_cases hi : p < a i
    · rw [hx' i hi, zero_mul]
    · rw [hy' l (by omega), mul_zero]
  refine ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_⟩
  · induction e using Sym2.ind with
    | _ i l =>
      rw [wt_mk] at he
      rw [sy_mk, h1 i l he, h1 l i (by omega), add_zero]
  · induction e using Sym2.ind with
    | _ i l =>
      rw [wt_mk] at he
      have h2 : ∀ i l, a i + a l = p + q →
          x i * y l = res ℂ (block a p) x i * res ℂ (block a q) y l := fun i l h => by
        simp only [res_apply, mem_block]
        by_cases hi : a i = p
        · rw [ite_eq_left hi, ite_eq_left (by omega)]
        · rw [ite_eq_right hi, zero_mul]
          by_cases hi' : p < a i
          · rw [hx' i hi', zero_mul]
          · rw [hy' l (by omega), mul_zero]
      rw [sy_mk, sy_mk, h2 i l he, h2 l i (by omega)]
  · induction e using Sym2.ind with
    | _ i l =>
      rw [wt_mk] at he
      have h2 : ∀ i l, a i + a l ≠ p + q →
          res ℂ (block a p) x i * res ℂ (block a q) y l = 0 := fun i l h => by
        simp only [res_apply, mem_block]
        by_cases hi : a i = p
        · rw [ite_eq_right (show ¬ a l = q by omega), mul_zero]
        · rw [ite_eq_right hi, zero_mul]
      rw [sy_mk, h2 i l he, h2 l i (by omega), add_zero]

/-- The restriction of functions to the pairs in `E`. -/
def resE (E : Finset (Sym2 V)) : (Sym2 V → ℂ) →ₗ[ℂ] (E → ℂ) := LinearMap.funLeft ℂ ℂ (↑)

/-- **The claim of Step 2.** -/
theorem finrank_lead_le (a : V → ℕ) (E : Finset (Sym2 V)) (C : Submodule ℂ (Sym2 V → ℂ))
    (S : Set (Sym2 V → ℂ)) (h : ∀ z' ∈ S, ∃ z ∈ C, ∃ w, IsLead a w z z') :
    finrank ℂ ((Submodule.span ℂ S).map (resE E)) ≤ finrank ℂ (C.map (resE E)) := by
  rw [Submodule.map_span]
  obtain ⟨f, hf, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (resE E '' S)
  choose z' hz' hfz using hf
  choose z hz w hw using fun ν => h (z' ν) (hz' ν)
  have hli' : LinearIndependent ℂ fun ν => (⟨resE E (z ν), z ν, hz ν, rfl⟩ : C.map (resE E)) := by
    refine LinearIndependent.of_comp (C.map (resE E)).subtype ?_
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hcon
    push Not at hcon
    obtain ⟨ν₀, hν₀, hmax⟩ := exists_max_image (univ.filter fun ν => c ν ≠ 0) w
      (by obtain ⟨ν, hν⟩ := hcon; exact ⟨ν, by simpa using hν⟩)
    have hmax' : ∀ ν, w ν₀ < w ν → c ν = 0 := fun ν hν => by
      by_contra h0
      exact absurd (hmax ν (by simpa using h0)) (by omega)
    have h1 : ∑ ν, (if w ν = w ν₀ then c ν else 0) • f ν = 0 := by
      funext e
      have h2 := congrFun hc e
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Function.comp,
        Submodule.subtype_apply] at h2 ⊢
      by_cases he : wt a e = w ν₀
      · refine Eq.trans ?_ h2
        refine sum_congr rfl fun ν _ => ?_
        rw [← hfz ν]
        change _ * z' ν e = c ν * z ν e
        rcases lt_trichotomy (w ν) (w ν₀) with h3 | h3 | h3
        · rw [ite_eq_right h3.ne, zero_mul, (hw ν).1 e (by omega), mul_zero]
        · rw [ite_eq_left h3, (hw ν).2.1 e (by omega)]
        · rw [ite_eq_right h3.ne', zero_mul, hmax' ν h3, zero_mul]
      · refine sum_eq_zero fun ν _ => ?_
        rw [← hfz ν]
        change _ * z' ν e = 0
        by_cases h3 : w ν = w ν₀
        · rw [(hw ν).2.2 e (by omega), mul_zero]
        · rw [ite_eq_right h3, zero_mul]
    have h2 := Fintype.linearIndependent_iff.1 hli _ h1 ν₀
    rw [ite_eq_left rfl] at h2
    exact (mem_filter.1 hν₀).2 h2
  have := hli'.fintype_card_le_finrank
  rwa [Fintype.card_fin] at this

/-! ## Rank and trace -/

/-- The rank of the coordinate map on `C` is at least the trace of the projection. -/
theorem sum_le_finrank {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]
    (C : Submodule ℂ H) [FiniteDimensional ℂ C] {ε : ι → H} (hε : Orthonormal ℂ ε)
    (L : H →ₗ[ℂ] (ι → ℂ)) (hL : ∀ z f, L z f = ⟪ε f, z⟫_ℂ) (v : ι → H) (hv : ∀ f, v f ∈ C)
    (h : ∀ f, ⟪ε f, v f⟫_ℂ = ((‖v f‖ ^ 2 : ℝ) : ℂ)) :
    ∑ f, ‖v f‖ ^ 2 ≤ finrank ℂ (C.map L) := by
  let p : ι → C := fun f => C.orthogonalProjectionOnto (ε f)
  have hp : ∀ f (c : C), ⟪p f, c⟫_ℂ = ⟪ε f, (c : H)⟫_ℂ := fun f c =>
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right c (ε f)
  have h1 : ∀ f, ‖v f‖ ^ 2 ≤ ‖p f‖ ^ 2 := by
    intro f
    have h2 := norm_inner_le_norm (𝕜 := ℂ) (p f) (⟨v f, hv f⟩ : C)
    rw [hp, h f, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
    change ‖v f‖ ^ 2 ≤ ‖p f‖ * ‖v f‖ at h2
    rcases (norm_nonneg (v f)).eq_or_lt with h3 | h3
    · rw [← h3, zero_pow two_ne_zero]; positivity
    · have h4 : ‖v f‖ ≤ ‖p f‖ := le_of_mul_le_mul_right (by rwa [← sq]) h3
      gcongr
  let S : Submodule ℂ C := Submodule.span ℂ (Set.range p)
  have hS : finrank ℂ S ≤ finrank ℂ (C.map L) := by
    let L' := L.domRestrict C
    have h2 := LinearMap.finrank_range_add_finrank_ker L'
    have h3 := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker L')
    have h4 : S ≤ (LinearMap.ker L')ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨f, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal']
      intro c hc
      rw [hp, ← hL]
      exact congrFun (LinearMap.mem_ker.1 hc) f
    have h5 := Submodule.finrank_mono h4
    rw [LinearMap.range_domRestrict] at h2
    omega
  let ν := stdOrthonormalBasis ℂ S
  have h2 : ∀ f, ‖p f‖ ^ 2 = ∑ j, ‖⟪((ν j : S) : C).1, ε f⟫_ℂ‖ ^ 2 := by
    intro f
    have h3 := ν.sum_sq_norm_inner_right (⟨p f, Submodule.subset_span ⟨f, rfl⟩⟩ : S)
    have h4 : ‖(⟨p f, Submodule.subset_span ⟨f, rfl⟩⟩ : S)‖ = ‖p f‖ := rfl
    rw [← h4, ← h3]
    refine sum_congr rfl fun j _ => ?_
    congr 1
    change ‖⟪((ν j : S) : C), p f⟫_ℂ‖ = _
    rw [norm_inner_symm, hp, norm_inner_symm]
  calc ∑ f, ‖v f‖ ^ 2 ≤ ∑ f, ‖p f‖ ^ 2 := sum_le_sum fun f _ => h1 f
    _ = ∑ j, ∑ f, ‖⟪ε f, ((ν j : S) : C).1⟫_ℂ‖ ^ 2 := by
        simp only [h2]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun f _ => by rw [norm_inner_symm]
    _ ≤ ∑ j : Fin (finrank ℂ S), (1 : ℝ) := by
        refine sum_le_sum fun j _ => ?_
        refine (hε.sum_inner_products_le (s := univ) _).trans ?_
        have : ‖((ν j : S) : C).1‖ = 1 := ν.orthonormal.1 j
        rw [this, one_pow]
    _ = finrank ℂ S := by simp
    _ ≤ _ := by exact_mod_cast hS

/-! ## The witnesses for (4.6) -/

/-- A function on unordered pairs as a symmetric matrix, in the space with the Frobenius norm. -/
noncomputable def frob : (Sym2 V → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (V × V) :=
  (WithLp.linearEquiv 2 ℂ (V × V → ℂ)).symm.toLinearMap ∘ₗ
    LinearMap.funLeft ℂ ℂ fun x : V × V => s(x.1, x.2)

theorem inner_frob (z z' : Sym2 V → ℂ) :
    ⟪frob z, frob z'⟫_ℂ = ∑ i, ∑ l, star (z s(i, l)) * z' s(i, l) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  rw [RCLike.inner_apply, mul_comm]
  rfl

theorem inner_frob_sy (x y x' y' : V → ℂ) : ⟪frob (sy x y), frob (sy x' y')⟫_ℂ =
    2 * ((star x ⬝ᵥ x') * (star y ⬝ᵥ y') + (star x ⬝ᵥ y') * (star y ⬝ᵥ x')) := by
  have h : ∀ a b c d : V → ℂ, (star a ⬝ᵥ b) * (star c ⬝ᵥ d) =
      ∑ i, ∑ l, star (a i) * b i * (star (c l) * d l) := fun a b c d => by
    simp only [dotProduct, sum_mul_sum]; rfl
  have h1 : ∑ i, ∑ l, star (x l) * x' l * (star (y i) * y' i) =
      ∑ i, ∑ l, star (x i) * x' i * (star (y l) * y' l) := sum_comm
  have h2 : ∑ i, ∑ l, star (x l) * y' l * (star (y i) * x' i) =
      ∑ i, ∑ l, star (x i) * y' i * (star (y l) * x' l) := sum_comm
  rw [inner_frob, h, h, two_mul]
  nth_rewrite 1 [← h1, ← h2]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  simp only [sy_mk, star_add, star_mul']
  ring

/-- The orthonormal vectors `e_{il}` of Step 4. -/
noncomputable def unitE (e : Sym2 V) : EuclideanSpace ℂ (V × V) :=
  (((√2)⁻¹ : ℝ) : ℂ) • frob (Pi.single e 1)

theorem inner_single_frob {e : Sym2 V} (he : ¬ e.IsDiag) (z : Sym2 V → ℂ) :
    ⟪frob (Pi.single e 1), frob z⟫_ℂ = 2 * z e := by
  rw [inner_frob]
  induction e using Sym2.ind with
  | _ p q =>
    have hpq : p ≠ q := fun h => he (by simp [h])
    have h1 : ∀ x : V × V, star ((Pi.single s(p, q) 1 : Sym2 V → ℂ) s(x.1, x.2)) * z s(x.1, x.2) =
        if x ∈ ({(p, q), (q, p)} : Finset (V × V)) then z s(p, q) else 0 := by
      rintro ⟨i, l⟩
      by_cases h : s(i, l) = s(p, q)
      · rw [h, Pi.single_eq_same, star_one, one_mul, ite_eq_left]
        simpa using h
      · rw [Pi.single_eq_of_ne h, star_zero, zero_mul, ite_eq_right]
        simpa using h
    rw [← Fintype.sum_prod_type (f := fun x : V × V =>
      star ((Pi.single s(p, q) 1 : Sym2 V → ℂ) s(x.1, x.2)) * z s(x.1, x.2))]
    simp only [h1]
    rw [sum_ite_mem, univ_inter, sum_const, card_pair (by simp [hpq]), nsmul_eq_mul]
    norm_num

theorem sqrt_two_inv_mul : (((√2)⁻¹ : ℝ) : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem inner_unitE {e : Sym2 V} (he : ¬ e.IsDiag) (z : Sym2 V → ℂ) :
    ⟪unitE e, frob z⟫_ℂ = ((√2 : ℝ) : ℂ) * z e := by
  rw [unitE, inner_smul_left, inner_single_frob he, Complex.conj_ofReal]
  have h : (√2 : ℝ)⁻¹ * 2 = √2 := by
    rw [inv_mul_eq_div, div_eq_iff (by positivity), Real.mul_self_sqrt (by norm_num)]
  rw [← mul_assoc]
  congr 1
  exact_mod_cast h

theorem orthonormal_unitE (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    Orthonormal ℂ fun e : E => unitE (e : Sym2 V) := by
  rw [orthonormal_iff_ite]
  intro e e'
  have h1 : ⟪unitE (e : Sym2 V), unitE (e' : Sym2 V)⟫_ℂ =
      if (e : Sym2 V) = e' then 1 else 0 := by
    rw [unitE, unitE, inner_smul_left, inner_smul_right, inner_single_frob (hE _ e.2),
      Complex.conj_ofReal, ← mul_assoc, sqrt_two_inv_mul, Pi.single_apply]
    split_ifs <;> norm_num
  rw [h1]
  simp only [Subtype.ext_iff]

/-- The products of Step 2, for the graded pieces of a space `K` and of spaces `N c`. -/
def leadSet (a : V → ℕ) (K : Submodule ℂ (V → ℂ)) (N : ℕ → Submodule ℂ (V → ℂ)) :
    Set (Sym2 V → ℂ) :=
  {z | ∃ (p q : ℕ) (x y : V → ℂ), z = sy x y ∧
    ((x ∈ gr K (below a p) (block a p) ∧ y ∈ gr (N (p + 1)) (below a q) (block a q)) ∨
      p = q ∧ x ∈ gr (N (p + 1)) (below a p) (block a p) ∧
        y ∈ gr (N (p + 1)) (below a p) (block a p))}

/-- A column of the projection. -/
noncomputable def col (U : Submodule ℂ (V → ℂ)) (i : V) : V → ℂ := fun x => proj U x i

theorem col_mem (U : Submodule ℂ (V → ℂ)) (i : V) : col U i ∈ U := by
  have := (isProj_proj U).mem (Pi.single i 1)
  rwa [mulVec_single_one] at this

theorem col_dot {U U' : Submodule ℂ (V → ℂ)} (h : U ≤ U') (i : V) :
    star (col U i) ⬝ᵥ col U' i = dia U i := by rw [coe_dia]; exact proj_sum h i i

theorem col_dot' {U U' : Submodule ℂ (V → ℂ)} (h : U ≤ U') (i : V) :
    star (col U' i) ⬝ᵥ col U i = dia U i := by rw [coe_dia]; exact proj_sum' h i i

theorem dot_eq_zero {S T : Finset V} (h : Disjoint S T) {x y : V → ℂ} (hx : x ∈ Csub ℂ S)
    (hy : y ∈ Csub ℂ T) : star x ⬝ᵥ y = 0 :=
  Finset.sum_eq_zero fun i _ => by
    by_cases hi : i ∈ S
    · rw [hy i (Finset.disjoint_left.1 h hi), mul_zero]
    · rw [Pi.star_apply, hx i hi, star_zero, zero_mul]

theorem sy_comm (x y : V → ℂ) : sy x y = sy y x := by
  funext e
  induction e using Sym2.ind with
  | _ i l => simp only [sy_mk]; ring

/-- **The claim (4.6)**, with an explicit element of the span whose product with `e_{il}` is its
squared norm. -/
theorem exists_witness (a : V → ℕ) {K : Submodule ℂ (V → ℂ)} {N : ℕ → Submodule ℂ (V → ℂ)}
    (hN : ∀ c, K ≤ N c) {i l : V} (hil : i ≠ l) :
    ∃ v ∈ Submodule.span ℂ (leadSet a K N),
      ⟪unitE s(i, l), frob v⟫_ℂ = ((‖frob v‖ ^ 2 : ℝ) : ℂ) ∧
      dia (gr K (below a (a i)) (block a (a i))) i *
          dia (gr (N (a i + 1)) (below a (a l)) (block a (a l))) l +
        dia (gr K (below a (a l)) (block a (a l))) l *
          dia (gr (N (a l + 1)) (below a (a i)) (block a (a i))) i -
        dia (gr K (below a (a i)) (block a (a i))) i *
          dia (gr K (below a (a l)) (block a (a l))) l ≤ ‖frob v‖ ^ 2 := by
  have hdiag : ¬ (s(i, l) : Sym2 V).IsDiag := by simpa using hil
  set r : ℂ := (((√2)⁻¹ : ℝ) : ℂ) with hr
  have hr2 : r * r = 1 / 2 := sqrt_two_inv_mul
  have hrc : (starRingEnd ℂ) r = r := Complex.conj_ofReal _
  have hrs : ((√2 : ℝ) : ℂ) * r = 1 := by
    rw [hr, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one]
  -- it is enough to compute one real number in two ways
  have key : ∀ (v₀ : Sym2 V → ℂ) (t : ℝ), v₀ s(i, l) = t → ⟪frob v₀, frob v₀⟫_ℂ = 2 * t →
      ⟪unitE s(i, l), frob (r • v₀)⟫_ℂ = ((‖frob (r • v₀)‖ ^ 2 : ℝ) : ℂ) ∧
        ‖frob (r • v₀)‖ ^ 2 = t := by
    intro v₀ t h1 h2
    have h3 : ((‖frob (r • v₀)‖ ^ 2 : ℝ) : ℂ) = t := by
      have h4 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (frob (r • v₀))
      rw [map_smul, inner_smul_left, inner_smul_right, h2, hrc] at h4
      rw [map_smul]
      push_cast
      refine h4.symm.trans ?_
      linear_combination (2 * (t : ℂ)) * hr2
    refine ⟨?_, by exact_mod_cast h3⟩
    rw [h3, inner_unitE hdiag, Pi.smul_apply, smul_eq_mul, h1, ← mul_assoc, hrs, one_mul]
  by_cases hal : a i = a l
  · -- both vertices in one block
    rw [← hal]
    set A := gr K (below a (a i)) (block a (a i)) with hA
    set B := gr (N (a i + 1)) (below a (a i)) (block a (a i)) with hB
    have hAB : A ≤ B := gr_mono (hN _) _ _
    let t : ℝ := dia B i * dia B l + ‖proj B i l‖ ^ 2
    have hcc : proj B l i * proj B i l = ((‖proj B i l‖ ^ 2 : ℝ) : ℂ) := by
      rw [← star_proj B i l]; push_cast; exact Complex.conj_mul' _
    obtain ⟨h1, h2⟩ := key (sy (col B i) (col B l)) t (by
        simp only [sy_mk, col, t]
        rw [← coe_dia, ← coe_dia, hcc]; push_cast; ring) (by
        rw [inner_frob_sy, col_dot le_rfl, col_dot le_rfl]
        have h3 : star (col B i) ⬝ᵥ col B l = proj B i l := proj_sum le_rfl i l
        have h4 : star (col B l) ⬝ᵥ col B i = proj B l i := proj_sum le_rfl l i
        rw [h3, h4, mul_comm (proj B i l), hcc]
        simp only [t]; push_cast; ring)
    refine ⟨r • sy (col B i) (col B l), Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨a i, a i, _, _, rfl, Or.inr ⟨rfl, col_mem B i, col_mem B l⟩⟩), h1, ?_⟩
    rw [h2]
    have h3 := dia_mono hAB i
    have h4 := dia_mono hAB l
    have h5 := mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h4)
    have h6 : 0 ≤ ‖proj B i l‖ ^ 2 := by positivity
    simp only [t]
    nlinarith
  · -- different blocks
    have hdis : Disjoint (block a (a i)) (block a (a l)) := by
      rw [Finset.disjoint_left]; intro x; simp only [mem_block]; exact fun h1 h2 => hal (h1 ▸ h2)
    set A := gr K (below a (a i)) (block a (a i)) with hA
    set A' := gr (N (a l + 1)) (below a (a i)) (block a (a i)) with hA'
    set B := gr K (below a (a l)) (block a (a l)) with hB
    set B' := gr (N (a i + 1)) (below a (a l)) (block a (a l)) with hB'
    have hAA : A ≤ A' := gr_mono (hN _) _ _
    have hBB : B ≤ B' := gr_mono (hN _) _ _
    have cA : A ≤ Csub ℂ (block a (a i)) := gr_le _ _ _
    have cA' : A' ≤ Csub ℂ (block a (a i)) := gr_le _ _ _
    have cB : B ≤ Csub ℂ (block a (a l)) := gr_le _ _ _
    have cB' : B' ≤ Csub ℂ (block a (a l)) := gr_le _ _ _
    have z1 : ∀ {x y}, x ∈ Csub ℂ (block a (a i)) → y ∈ Csub ℂ (block a (a l)) →
        star x ⬝ᵥ y = 0 := fun hx hy => dot_eq_zero hdis hx hy
    have z2 : ∀ {x y}, x ∈ Csub ℂ (block a (a l)) → y ∈ Csub ℂ (block a (a i)) →
        star x ⬝ᵥ y = 0 := fun hx hy => dot_eq_zero hdis.symm hx hy
    let p := col A i
    let p' := col A' i
    let q := col B l
    let q' := col B' l
    have mp : p ∈ Csub ℂ (block a (a i)) := cA (col_mem A i)
    have mp' : p' ∈ Csub ℂ (block a (a i)) := cA' (col_mem A' i)
    have mq : q ∈ Csub ℂ (block a (a l)) := cB (col_mem B l)
    have mq' : q' ∈ Csub ℂ (block a (a l)) := cB' (col_mem B' l)
    let t : ℝ := dia A i * dia B' l + dia B l * dia A' i - dia A i * dia B l
    obtain ⟨h1, h2⟩ := key (sy p q' + sy p' q - sy p q) t (by
        have e1 : p l = 0 := mp l (by simpa using Ne.symm hal)
        have e2 : p' l = 0 := mp' l (by simpa using Ne.symm hal)
        have e3 : p i = dia A i := (coe_dia A i).symm
        have e4 : p' i = dia A' i := (coe_dia A' i).symm
        have e5 : q l = dia B l := (coe_dia B l).symm
        have e6 : q' l = dia B' l := (coe_dia B' l).symm
        simp only [Pi.add_apply, Pi.sub_apply, sy_mk, e1, e2, e3, e4, e5, e6, t]
        push_cast; ring) (by
        simp only [map_sub, map_add, inner_add_left, inner_add_right, inner_sub_left,
          inner_sub_right, inner_frob_sy, z1 mp mq, z1 mp mq', z1 mp' mq, z1 mp' mq', z2 mq mp,
          z2 mq mp', z2 mq' mp, z2 mq' mp']
        rw [show star p ⬝ᵥ p = dia A i from col_dot le_rfl i,
          show star p ⬝ᵥ p' = dia A i from col_dot hAA i,
          show star p' ⬝ᵥ p = dia A i from col_dot' hAA i,
          show star p' ⬝ᵥ p' = dia A' i from col_dot le_rfl i,
          show star q ⬝ᵥ q = dia B l from col_dot le_rfl l,
          show star q ⬝ᵥ q' = dia B l from col_dot hBB l,
          show star q' ⬝ᵥ q = dia B l from col_dot' hBB l,
          show star q' ⬝ᵥ q' = dia B' l from col_dot le_rfl l]
        simp only [t]; push_cast; ring)
    refine ⟨r • (sy p q' + sy p' q - sy p q), Submodule.smul_mem _ _
      (Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) ?_), h1, h2.ge⟩
    · exact Submodule.subset_span ⟨a i, a l, p, q', rfl, Or.inl ⟨col_mem A i, col_mem B' l⟩⟩
    · exact Submodule.subset_span ⟨a l, a i, q, p', sy_comm _ _,
        Or.inl ⟨col_mem B l, col_mem A' i⟩⟩
    · exact Submodule.subset_span ⟨a i, a l, p, q, rfl, Or.inl ⟨col_mem A i, hBB (col_mem B l)⟩⟩

end BoundedDegreeComplementRigidity
