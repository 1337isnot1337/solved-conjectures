import Conjectures.Erdos609ShortOddCycles.Tensor
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Erdős 609: the dimension bound with nonuniform costs

Section 1 of `results/erdos-609-short-odd-cycles/PROOF.md`, in coordinates.  For each
coordinate `i : ι` (a colour) and vertex `x : V` we are given a symmetric idempotent
matrix `P i x` whose range has half the dimension of the coordinate space spanned by `Ωs`,
and maps `α i x`, `β i x` with `P i x αᵀ β P i y = P i x P i y` on the edges of colour `i`.
If the costs at every vertex sum to at most `1/8` then `|V| ≤ 2^|ι|`
(`card_le_of_factorization`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Erdos609ShortOddCycles

open Matrix Finset

section Dim

variable {ι I V : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
  [Fintype V] [DecidableEq V]

/-- `Q_S(x) = ⊗ᵢ (1 if i ∈ S, P i x otherwise)`. -/
def Qs (P : ι → V → Matrix I I ℝ) (S : Finset ι) (x : V) : Matrix (ι → I) (ι → I) ℝ :=
  kron (fun i => if i ∈ S then 1 else P i x)

/-- `A_S(x) = ⊗ᵢ (α i x if i ∈ S, 1 otherwise)`. -/
def As (α : ι → V → Matrix I I ℝ) (S : Finset ι) (x : V) : Matrix (ι → I) (ι → I) ℝ :=
  kron (fun i => if i ∈ S then α i x else 1)

/-- The tensor product projection `⊗ᵢ P i x`. -/
def Pk (P : ι → V → Matrix I I ℝ) (x : V) : Matrix (ι → I) (ι → I) ℝ := kron (fun i => P i x)

/-- The blocks of the corrected Gram matrix `L`. -/
def Lf (P α β : ι → V → Matrix I I ℝ) (x y : V) : Matrix (ι → I) (ι → I) ℝ :=
  kron (fun i => P i x * (α i x)ᵀ * β i y * P i y + P i x * P i y)

/-- `c` bounds the frame operator `∑ₓ Pk x`. -/
def Valid (P : ι → V → Matrix I I ℝ) (c : ℝ) : Prop :=
  ∀ v : (ι → I) → ℝ, ∑ x, v ⬝ᵥ (Pk P x *ᵥ v) ≤ c * (v ⬝ᵥ v)

theorem Valid.mono {P : ι → V → Matrix I I ℝ} {c c' : ℝ} (h : Valid P c) (hc : c ≤ c') :
    Valid P c' :=
  fun v => (h v).trans (mul_le_mul_of_nonneg_right hc (dot_self_nonneg v))

variable (P : ι → V → Matrix I I ℝ) (hPs : ∀ i x, (P i x)ᵀ = P i x)
  (hPi : ∀ i x, P i x * P i x = P i x)

include hPs hPi

theorem Pk_symm (x : V) : (Pk P x)ᵀ = Pk P x := kron_symm (fun i => hPs i x)

theorem Pk_idem (x : V) : Pk P x * Pk P x = Pk P x := kron_idem (fun i => hPi i x)

theorem Qs_symm (S : Finset ι) (x : V) : (Qs P S x)ᵀ = Qs P S x :=
  kron_symm (fun i => by split_ifs <;> simp [hPs])

theorem Qs_idem (S : Finset ι) (x : V) : Qs P S x * Qs P S x = Qs P S x :=
  kron_idem (fun i => by split_ifs <;> simp [hPi])

theorem Qs_bnd (S : Finset ι) (x : V) : Bnd (Qs P S x) 1 := by
  have := bnd_kron (Finset.univ : Finset ι) (fun i => if i ∈ S then 1 else P i x) (fun _ => 1)
    (fun i hi => absurd (Finset.mem_univ i) hi)
    (fun i _ => by split_ifs; exacts [bnd_one, bnd_proj (hPs i x) (hPi i x)])
    (fun _ _ => zero_le_one)
  simpa [Qs] using this

theorem Qs_empty (x : V) : Qs P ∅ x = Pk P x := by simp [Qs, Pk]

omit hPs hPi in
theorem As_empty (α : ι → V → Matrix I I ℝ) (x : V) : As α ∅ x = 1 := by
  simp [As, kron_one]

omit hPs hPi in
theorem As_bnd (α : ι → V → Matrix I I ℝ) (r : ι → V → ℝ) (hα : ∀ i x, Bnd (α i x) (r i x))
    (hr : ∀ i x, 0 ≤ r i x) (S : Finset ι) (x : V) :
    Bnd (As α S x) (∏ i ∈ S, r i x) :=
  bnd_kron S (fun i => if i ∈ S then α i x else 1) (fun i => r i x)
    (fun i hi => by simp [hi]) (fun i hi => by simpa [hi] using hα i x) (fun i _ => hr i x)

/-- Factorization of each term of the expansion of `L`. -/
theorem Lf_term (α β : ι → V → Matrix I I ℝ) (S : Finset ι) (x y : V) :
    kron (fun i => if i ∈ S then P i x * (α i x)ᵀ * β i y * P i y else P i x * P i y) =
      (Qs P S x * As α S x * Pk P x)ᵀ * (Qs P S y * As β S y * Pk P y) := by
  simp only [Qs, As, Pk, kron_mul, kron_transpose]
  refine kron_congr fun i => ?_
  by_cases h : i ∈ S
  · simp only [h, ite_true, Matrix.one_mul, transpose_mul, hPs, Matrix.mul_assoc]
  · simp only [h, ite_false, Matrix.mul_one, hPi, hPs]

theorem pair_expand (α β : ι → V → Matrix I I ℝ) (x y : V) (u w : (ι → I) → ℝ)
    (hu : Pk P x *ᵥ u = u) (hw : Pk P y *ᵥ w = w) :
    u ⬝ᵥ (Lf P α β x y *ᵥ w) =
      ∑ S : Finset ι, (Qs P S x *ᵥ (As α S x *ᵥ u)) ⬝ᵥ (Qs P S y *ᵥ (As β S y *ᵥ w)) := by
  rw [Lf, kron_add, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Lf_term P hPs hPi, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp only [← mulVec_mulVec, hu, hw]

omit hPs hPi in
/-- `∑_{S ≠ ∅} ∏_{i ∈ S} f i = ∏ (1 + f i) - 1`. -/
theorem sum_ne_empty_prod (f : ι → ℝ) :
    ∑ S ∈ ({∅}ᶜ : Finset (Finset ι)), ∏ i ∈ S, f i = ∏ i, (1 + f i) - 1 := by
  have h := Finset.prod_one_add (f := f) (Finset.univ : Finset ι)
  rw [Finset.powerset_univ, Fintype.sum_eq_add_sum_compl (∅ : Finset ι)] at h
  rw [h, Finset.prod_empty]
  ring

theorem QA_bnd (α : ι → V → Matrix I I ℝ) (r : ι → V → ℝ)
    (hα : ∀ i x, Bnd (α i x) (r i x)) (hr : ∀ i x, 0 ≤ r i x) (S : Finset ι) (x : V)
    (z : (ι → I) → ℝ) :
    (Qs P S x *ᵥ (As α S x *ᵥ z)) ⬝ᵥ (Qs P S x *ᵥ (As α S x *ᵥ z)) ≤
      (∏ i ∈ S, r i x) * (z ⬝ᵥ z) := by
  have h1 := Qs_bnd P hPs hPi S x (As α S x *ᵥ z)
  have h2 := As_bnd α r hα hr S x z
  linarith

/-- Diagonal blocks of `L` are close to the identity on the range of `Pk x`. -/
theorem diag_bound (α β : ι → V → Matrix I I ℝ) (r : ι → V → ℝ)
    (hα : ∀ i x, Bnd (α i x) (r i x)) (hβ : ∀ i x, Bnd (β i x) (r i x))
    (hr : ∀ i x, 0 ≤ r i x) (x : V) (z : (ι → I) → ℝ) (hz : Pk P x *ᵥ z = z) :
    |z ⬝ᵥ (Lf P α β x x *ᵥ z) - z ⬝ᵥ z| ≤ (∏ i, (1 + r i x) - 1) * (z ⬝ᵥ z) := by
  rw [pair_expand P hPs hPi α β x x z z hz hz, Fintype.sum_eq_add_sum_compl (∅ : Finset ι)]
  rw [Qs_empty P hPs hPi, As_empty, As_empty, one_mulVec, hz, add_sub_cancel_left,
    ← sum_ne_empty_prod (fun i => r i x), Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  refine (abs_dot_le_one _ _).trans ?_
  have hA := QA_bnd P hPs hPi α r hα hr S x z
  have hB := QA_bnd P hPs hPi β r hβ hr S x z
  linarith

/-- The sum estimate for `∑ₓ Q_S(x) γₓ`, from a quadratic-form bound on `∑ₓ Q_S(x)`. -/
theorem sum_proj_bound (S : Finset ι) {C : ℝ} (hC : 0 < C)
    (hQ : ∀ v, ∑ x, v ⬝ᵥ (Qs P S x *ᵥ v) ≤ C * (v ⬝ᵥ v)) (γ : V → (ι → I) → ℝ) :
    (∑ x, Qs P S x *ᵥ γ x) ⬝ᵥ (∑ x, Qs P S x *ᵥ γ x) ≤ C * ∑ x, γ x ⬝ᵥ γ x := by
  set u := ∑ x, Qs P S x *ᵥ γ x with hu
  have h1 : u ⬝ᵥ u = ∑ x, (Qs P S x *ᵥ u) ⬝ᵥ γ x := by
    conv_lhs => rw [hu, dotProduct_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [dotProduct_mulVec, ← Qs_symm P hPs hPi S x, vecMul_transpose, Qs_symm P hPs hPi S x]
  have h2 : ∀ x, 2 * ((Qs P S x *ᵥ u) ⬝ᵥ γ x) ≤
      (1 / C) * (u ⬝ᵥ (Qs P S x *ᵥ u)) + (γ x ⬝ᵥ γ x) / (1 / C) := by
    intro x
    have := two_mul_dot_le (Qs P S x *ᵥ u) (γ x) (one_div_pos.mpr hC)
    rwa [proj_dot (Qs_symm P hPs hPi S x) (Qs_idem P hPs hPi S x)] at this
  have h3 := Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset V)) => h2 x
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← h1,
    ← Finset.sum_div] at h3
  have h4 := hQ u
  have h5 : (1 / C) * ∑ x, u ⬝ᵥ (Qs P S x *ᵥ u) ≤ u ⬝ᵥ u := by
    calc (1 / C) * ∑ x, u ⬝ᵥ (Qs P S x *ᵥ u) ≤ (1 / C) * (C * (u ⬝ᵥ u)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = u ⬝ᵥ u := by field_simp
  have h6 : (∑ x, γ x ⬝ᵥ γ x) / (1 / C) = C * ∑ x, γ x ⬝ᵥ γ x := by field_simp
  linarith

/-- The total contribution of the nonempty subsets in the expansion of `L`. -/
theorem offdiag_bound (α β : ι → V → Matrix I I ℝ) (r : ι → V → ℝ)
    (hα : ∀ i x, Bnd (α i x) (r i x)) (hβ : ∀ i x, Bnd (β i x) (r i x))
    (hr : ∀ i x, 0 ≤ r i x) (Ωs : Finset I) (hΩ : 0 < Ωs.card)
    (htr : ∀ i x, ∑ a ∈ Ωs, P i x a a = (Ωs.card : ℝ) / 2) {c ε : ℝ} (hc : 0 < c)
    (hval : Valid P c) (hε : ∀ x, ∏ i, (1 + 2 * r i x) - 1 ≤ ε) (w : V → (ι → I) → ℝ) :
    |∑ S ∈ ({∅}ᶜ : Finset (Finset ι)), (∑ x, Qs P S x *ᵥ (As α S x *ᵥ w x)) ⬝ᵥ
        (∑ x, Qs P S x *ᵥ (As β S x *ᵥ w x))| ≤ c * ε * ∑ x, w x ⬝ᵥ w x := by
  have hS : ∀ S : Finset ι, |(∑ x, Qs P S x *ᵥ (As α S x *ᵥ w x)) ⬝ᵥ
        (∑ x, Qs P S x *ᵥ (As β S x *ᵥ w x))| ≤
      c * ∑ x, (∏ i ∈ S, (2 * r i x)) * (w x ⬝ᵥ w x) := by
    intro S
    have hpt : ∀ v, ∑ x, v ⬝ᵥ (Qs P S x *ᵥ v) ≤ (2 ^ S.card * c) * (v ⬝ᵥ v) :=
      partial_trace P Ωs hΩ htr c hval S
    have hC : 0 < 2 ^ S.card * c := by positivity
    have hU := sum_proj_bound P hPs hPi S hC hpt (fun x => As α S x *ᵥ w x)
    have hW := sum_proj_bound P hPs hPi S hC hpt (fun x => As β S x *ᵥ w x)
    have hA : ∀ x, (As α S x *ᵥ w x) ⬝ᵥ (As α S x *ᵥ w x) ≤ (∏ i ∈ S, r i x) * (w x ⬝ᵥ w x) :=
      fun x => As_bnd α r hα hr S x (w x)
    have hB : ∀ x, (As β S x *ᵥ w x) ⬝ᵥ (As β S x *ᵥ w x) ≤ (∏ i ∈ S, r i x) * (w x ⬝ᵥ w x) :=
      fun x => As_bnd β r hβ hr S x (w x)
    have hA' := Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset V)) => hA x
    have hB' := Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset V)) => hB x
    have h2 : ∀ x, (∏ i ∈ S, (2 * r i x)) = 2 ^ S.card * ∏ i ∈ S, r i x := by
      intro x; rw [Finset.prod_mul_distrib, Finset.prod_const]
    simp only [h2]
    refine (abs_dot_le_one _ _).trans ?_
    have e1 : c * ∑ x, 2 ^ S.card * (∏ i ∈ S, r i x) * (w x ⬝ᵥ w x) =
        (2 ^ S.card * c) * ∑ x, (∏ i ∈ S, r i x) * (w x ⬝ᵥ w x) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e1]
    have := mul_le_mul_of_nonneg_left hA' hC.le
    have := mul_le_mul_of_nonneg_left hB' hC.le
    linarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun S _ => hS S).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_mul, sum_ne_empty_prod (fun i => 2 * r i x)]
  exact mul_le_mul_of_nonneg_right (hε x) (dot_self_nonneg _)

/-- Summing the expansion over all pairs; off-diagonal blocks vanish. -/
theorem sum_expand (α β : ι → V → Matrix I I ℝ) (hoff : ∀ x y, x ≠ y → Lf P α β x y = 0)
    (w : V → (ι → I) → ℝ) (hw : ∀ x, Pk P x *ᵥ w x = w x) :
    ∑ x, w x ⬝ᵥ (Lf P α β x x *ᵥ w x) =
      ∑ S : Finset ι, (∑ x, Qs P S x *ᵥ (As α S x *ᵥ w x)) ⬝ᵥ
        (∑ x, Qs P S x *ᵥ (As β S x *ᵥ w x)) := by
  have h : ∀ x, w x ⬝ᵥ (Lf P α β x x *ᵥ w x) = ∑ y, w x ⬝ᵥ (Lf P α β x y *ᵥ w y) := by
    intro x
    rw [Finset.sum_eq_single x (fun y _ hy => by rw [hoff x y (Ne.symm hy)]; simp) (by simp)]
  simp only [h, pair_expand P hPs hPi α β _ _ _ _ (hw _) (hw _)]
  set F : Finset ι → V → V → ℝ := fun S x y =>
    (Qs P S x *ᵥ (As α S x *ᵥ w x)) ⬝ᵥ (Qs P S y *ᵥ (As β S y *ᵥ w y)) with hF
  have hR : ∀ S : Finset ι, (∑ x, Qs P S x *ᵥ (As α S x *ᵥ w x)) ⬝ᵥ
      (∑ x, Qs P S x *ᵥ (As β S x *ᵥ w x)) = ∑ x, ∑ y, F S x y := by
    intro S
    simp only [hF, sum_dotProduct, dotProduct_sum]
    exact Finset.sum_comm
  simp only [hR]
  change ∑ x, ∑ y, ∑ S, F S x y = ∑ S, ∑ x, ∑ y, F S x y
  calc ∑ x, ∑ y, ∑ S, F S x y = ∑ x, ∑ S, ∑ y, F S x y :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ S, ∑ x, ∑ y, F S x y := Finset.sum_comm

/-- One improvement step for the frame bound. -/
theorem bootstrap (α β : ι → V → Matrix I I ℝ) (r : ι → V → ℝ)
    (hα : ∀ i x, Bnd (α i x) (r i x)) (hβ : ∀ i x, Bnd (β i x) (r i x))
    (hr : ∀ i x, 0 ≤ r i x) (Ωs : Finset I) (hΩ : 0 < Ωs.card)
    (htr : ∀ i x, ∑ a ∈ Ωs, P i x a a = (Ωs.card : ℝ) / 2)
    (hoff : ∀ x y, x ≠ y → Lf P α β x y = 0) {c δ ε : ℝ} (hc : 0 < c) (hval : Valid P c)
    (hδ0 : 0 ≤ δ) (hε0 : 0 ≤ ε) (hδ : ∀ x, ∏ i, (1 + r i x) - 1 ≤ δ)
    (hε : ∀ x, ∏ i, (1 + 2 * r i x) - 1 ≤ ε) : Valid P (1 + δ + c * ε) := by
  intro v
  set z : V → (ι → I) → ℝ := fun x => Pk P x *ᵥ v with hzdef
  have hz : ∀ x, Pk P x *ᵥ z x = z x := by
    intro x; simp only [hzdef, mulVec_mulVec, Pk_idem P hPs hPi]
  set Z := ∑ x, z x ⬝ᵥ z x with hZ
  set u := ∑ x, z x with hu
  have hZv : ∑ x, v ⬝ᵥ (Pk P x *ᵥ v) = Z := by
    simp only [hZ, hzdef, proj_dot (Pk_symm P hPs hPi _) (Pk_idem P hPs hPi _)]
  have hZu : Z = v ⬝ᵥ u := by
    rw [← hZv, hu, dotProduct_sum]
  have hexp := sum_expand P hPs hPi α β hoff z hz
  rw [Fintype.sum_eq_add_sum_compl (∅ : Finset ι)] at hexp
  simp only [Qs_empty P hPs hPi, As_empty, one_mulVec, hz] at hexp
  have hoffb := offdiag_bound P hPs hPi α β r hα hβ hr Ωs hΩ htr hc hval hε z
  have hdiag : ∀ x, z x ⬝ᵥ (Lf P α β x x *ᵥ z x) ≤ (1 + δ) * (z x ⬝ᵥ z x) := by
    intro x
    have h1 := diag_bound P hPs hPi α β r hα hβ hr x (z x) (hz x)
    have h2 := mul_le_mul_of_nonneg_right (hδ x) (dot_self_nonneg (z x))
    have h3 := le_abs_self (z x ⬝ᵥ (Lf P α β x x *ᵥ z x) - z x ⬝ᵥ z x)
    nlinarith
  have hsumd := Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset V)) => hdiag x
  rw [← Finset.mul_sum] at hsumd
  have hrest := neg_abs_le (∑ S ∈ ({∅}ᶜ : Finset (Finset ι)),
    (∑ x, Qs P S x *ᵥ (As α S x *ᵥ z x)) ⬝ᵥ (∑ x, Qs P S x *ᵥ (As β S x *ᵥ z x)))
  have huu : u ⬝ᵥ u ≤ (1 + δ + c * ε) * Z := by
    have : u ⬝ᵥ u = ∑ x, z x ⬝ᵥ (Lf P α β x x *ᵥ z x) -
        ∑ S ∈ ({∅}ᶜ : Finset (Finset ι)),
          (∑ x, Qs P S x *ᵥ (As α S x *ᵥ z x)) ⬝ᵥ (∑ x, Qs P S x *ᵥ (As β S x *ᵥ z x)) := by
      rw [hexp]; ring
    rw [this]
    nlinarith
  have hC : 0 < 1 + δ + c * ε := by positivity
  have h2 := two_mul_dot_le v u hC
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun x _ => dot_self_nonneg (z x)
  have h3 : u ⬝ᵥ u / (1 + δ + c * ε) ≤ Z := by
    rw [div_le_iff₀ hC]; linarith
  rw [hZv]
  linarith

/-- On the range of the projections, `∑ₓ wₓ = 0` forces `w = 0`. -/
theorem kernel_zero (α β : ι → V → Matrix I I ℝ) (r : ι → V → ℝ)
    (hα : ∀ i x, Bnd (α i x) (r i x)) (hβ : ∀ i x, Bnd (β i x) (r i x))
    (hr : ∀ i x, 0 ≤ r i x) (Ωs : Finset I) (hΩ : 0 < Ωs.card)
    (htr : ∀ i x, ∑ a ∈ Ωs, P i x a a = (Ωs.card : ℝ) / 2)
    (hoff : ∀ x y, x ≠ y → Lf P α β x y = 0) {c δ ε : ℝ} (hc : 0 < c) (hval : Valid P c)
    (hδ : ∀ x, ∏ i, (1 + r i x) - 1 ≤ δ)
    (hε : ∀ x, ∏ i, (1 + 2 * r i x) - 1 ≤ ε) (hlt : c * ε < 1 - δ)
    (w : V → (ι → I) → ℝ) (hw : ∀ x, Pk P x *ᵥ w x = w x) (hsum : ∑ x, w x = 0) :
    ∀ x, w x = 0 := by
  have hexp := sum_expand P hPs hPi α β hoff w hw
  rw [Fintype.sum_eq_add_sum_compl (∅ : Finset ι)] at hexp
  simp only [Qs_empty P hPs hPi, As_empty, one_mulVec, hw, hsum, zero_dotProduct,
    zero_add] at hexp
  have hoffb := offdiag_bound P hPs hPi α β r hα hβ hr Ωs hΩ htr hc hval hε w
  rw [← hexp] at hoffb
  have hdiag : ∀ x, (1 - δ) * (w x ⬝ᵥ w x) ≤ w x ⬝ᵥ (Lf P α β x x *ᵥ w x) := by
    intro x
    have h1 := diag_bound P hPs hPi α β r hα hβ hr x (w x) (hw x)
    have h2 := mul_le_mul_of_nonneg_right (hδ x) (dot_self_nonneg (w x))
    have h3 := neg_abs_le (w x ⬝ᵥ (Lf P α β x x *ᵥ w x) - w x ⬝ᵥ w x)
    nlinarith
  have hsumd := Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset V)) => hdiag x
  rw [← Finset.mul_sum] at hsumd
  have hW0 : 0 ≤ ∑ x, w x ⬝ᵥ w x := Finset.sum_nonneg fun x _ => dot_self_nonneg (w x)
  have h4 := le_abs_self (∑ x, w x ⬝ᵥ (Lf P α β x x *ᵥ w x))
  have hW : ∑ x, w x ⬝ᵥ w x = 0 := by nlinarith
  intro x
  have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => dot_self_nonneg (w x)).mp hW x
    (Finset.mem_univ x)
  exact dotProduct_self_eq_zero.mp this

end Dim

theorem prod_one_add_le {α : Type*} (s : Finset α) (f : α → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hs : ∑ i ∈ s, f i < 1) : ∏ i ∈ s, (1 + f i) ≤ 1 / (1 - ∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hs ⊢
    rw [Finset.prod_insert ha]
    have hs' : ∑ i ∈ s, f i < 1 := by linarith [hf a]
    have h1 := ih hs'
    have hpos : 0 < 1 - ∑ i ∈ s, f i := by linarith
    have hpos' : 0 < 1 - (f a + ∑ i ∈ s, f i) := by linarith
    calc (1 + f a) * ∏ i ∈ s, (1 + f i) ≤ (1 + f a) * (1 / (1 - ∑ i ∈ s, f i)) :=
          mul_le_mul_of_nonneg_left h1 (by linarith [hf a])
      _ ≤ 1 / (1 - (f a + ∑ i ∈ s, f i)) := by
          rw [mul_one_div, div_le_div_iff₀ hpos hpos']
          have := hf a
          have : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i _ => hf i
          nlinarith

section Final

variable {ι I V : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
  [Fintype V] [DecidableEq V]

theorem blockDiagonal_mulVec_apply (M : V → Matrix (ι → I) (ι → I) ℝ)
    (u : (ι → I) × V → ℝ) (f : ι → I) (x : V) :
    (blockDiagonal M *ᵥ u) (f, x) = (M x *ᵥ fun g => u (g, x)) f := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single x (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
  simp

/-- **Section 1 of the proof.** A factorization on the edges with small total cost at each
vertex forces `|V| ≤ 2^|ι|`. -/
theorem card_le_of_factorization (adj : ι → V → V → Prop)
    (hcover : ∀ x y, x ≠ y → ∃ i, adj i x y) (Ωs : Finset I) (hΩ : 0 < Ωs.card)
    (P α β : ι → V → Matrix I I ℝ) (r : ι → V → ℝ)
    (hPs : ∀ i x, (P i x)ᵀ = P i x) (hPi : ∀ i x, P i x * P i x = P i x)
    (hPsupp : ∀ i x a b, a ∉ Ωs → P i x a b = 0)
    (htr : ∀ i x, ∑ a ∈ Ωs, P i x a a = (Ωs.card : ℝ) / 2)
    (hedge : ∀ i x y, adj i x y → P i x * (α i x)ᵀ * β i y * P i y = P i x * P i y)
    (hα : ∀ i x, Bnd (α i x) (r i x)) (hβ : ∀ i x, Bnd (β i x) (r i x))
    (hr0 : ∀ i x, 0 ≤ r i x) (hr : ∀ x, ∑ i, r i x ≤ 1 / 8) :
    Fintype.card V ≤ 2 ^ Fintype.card ι := by
  classical
  set α' : ι → V → Matrix I I ℝ := fun i x => -α i x with hα'def
  have hα' : ∀ i x, Bnd (α' i x) (r i x) := fun i x => (hα i x).neg
  have hoff : ∀ x y, x ≠ y → Lf P α' β x y = 0 := by
    intro x y hxy
    obtain ⟨i, hi⟩ := hcover x y hxy
    refine kron_eq_zero i ?_
    simp only [hα'def, transpose_neg, Matrix.mul_neg, Matrix.neg_mul, hedge i x y hi,
      neg_add_cancel]
  have hδ : ∀ x, ∏ i, (1 + r i x) - 1 ≤ 1 / 7 := by
    intro x
    have h1 := prod_one_add_le Finset.univ (fun i => r i x) (fun i => hr0 i x)
      (by linarith [hr x])
    have h2 : 1 / (1 - ∑ i, r i x) ≤ 8 / 7 := by
      rw [div_le_div_iff₀ (by linarith [hr x]) (by norm_num)]; linarith [hr x]
    linarith
  have hε : ∀ x, ∏ i, (1 + 2 * r i x) - 1 ≤ 1 / 3 := by
    intro x
    have hs : ∑ i, 2 * r i x ≤ 1 / 4 := by rw [← Finset.mul_sum]; linarith [hr x]
    have h1 := prod_one_add_le Finset.univ (fun i => 2 * r i x) (fun i => by linarith [hr0 i x])
      (by linarith)
    have h2 : 1 / (1 - ∑ i, 2 * r i x) ≤ 4 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  -- an initial frame bound
  set K : ℝ := Fintype.card V + 1 with hK
  have hK0 : 0 < K := by positivity
  have hval0 : Valid P K := by
    intro v
    have : ∀ x, v ⬝ᵥ (Pk P x *ᵥ v) ≤ v ⬝ᵥ v := by
      intro x
      rw [← proj_dot (Pk_symm P hPs hPi x) (Pk_idem P hPs hPi x)]
      simpa using bnd_proj (Pk_symm P hPs hPi x) (Pk_idem P hPs hPi x) v
    refine (Finset.sum_le_sum fun x _ => this x).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hK]
    nlinarith [dot_self_nonneg v]
  have hiter : ∀ m : ℕ, Valid P (12 / 7 + K / 3 ^ m) := by
    intro m
    induction m with
    | zero => exact hval0.mono (by norm_num)
    | succ m ih =>
      have hpos : 0 < 12 / 7 + K / 3 ^ m := by positivity
      have := bootstrap P hPs hPi α' β r hα' hβ hr0 Ωs hΩ htr hoff hpos ih (by norm_num)
        (by norm_num) hδ hε
      refine this.mono (le_of_eq ?_)
      rw [pow_succ]; field_simp; ring
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (4 * K) (by norm_num : (1 : ℝ) < 3)
  have hm' : K / 3 ^ m < 1 / 4 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  set c := 12 / 7 + K / 3 ^ m with hc
  have hcpos : 0 < c := by positivity
  have hlt : c * (1 / 3) < 1 - 1 / 7 := by rw [hc]; nlinarith
  have hker := kernel_zero P hPs hPi α' β r hα' hβ hr0 Ωs hΩ htr hoff hcpos (hiter m) hδ hε hlt
  -- dimension count
  by_contra hN
  rw [not_le] at hN
  set BD : Matrix ((ι → I) × V) ((ι → I) × V) ℝ := blockDiagonal (fun x => Pk P x) with hBD
  set Sm : Matrix (ι → I) ((ι → I) × V) ℝ := Matrix.of fun f p => if p.1 = f then 1 else 0
    with hSm
  set E : Matrix (ι → I) (ι → I) ℝ :=
    kron (fun _ => diagonal (fun a => if a ∈ Ωs then (1 : ℝ) else 0)) with hEdef
  have hBDi : BD * BD = BD := by
    rw [hBD, ← blockDiagonal_mul]
    exact congrArg blockDiagonal (funext fun x => Pk_idem P hPs hPi x)
  have hEi : E * E = E := by
    rw [hEdef]
    refine kron_idem fun _ => ?_
    rw [diagonal_mul_diagonal]
    congr 1; funext a; split_ifs <;> simp
  have htrP : ∀ i x, (P i x).trace = (Ωs.card : ℝ) / 2 := by
    intro i x
    rw [← htr i x, trace]
    exact (Finset.sum_subset (Finset.subset_univ Ωs) fun a _ ha => by
      simp [Matrix.diag, hPsupp i x a a ha]).symm
  have htrBD : BD.trace = Fintype.card V * ((Ωs.card : ℝ) / 2) ^ Fintype.card ι := by
    rw [hBD, trace_blockDiagonal]
    simp only [Pk, trace_kron, htrP, Finset.prod_const, Finset.card_univ, Finset.sum_const,
      nsmul_eq_mul]
  have htrE : E.trace = (Ωs.card : ℝ) ^ Fintype.card ι := by
    rw [hEdef, trace_kron]
    simp [trace_diagonal, Finset.sum_boole, Finset.prod_const]
  have hSB : Sm * BD = Matrix.of fun f q => Pk P q.2 f q.1 := by
    ext f ⟨h, y⟩
    simp only [hSm, hBD, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
      blockDiagonal_apply]
    rw [Finset.sum_eq_single f (fun g _ hg => by simp [hg]) (by simp)]
    rw [Finset.sum_eq_single y (fun x _ hx => by simp [hx]) (by simp)]
    simp
  have hEP : ∀ x, E * Pk P x = Pk P x := by
    intro x
    rw [hEdef, Pk, kron_mul]
    refine kron_congr fun i => ?_
    ext a b
    rw [diagonal_mul]
    by_cases ha : a ∈ Ωs
    · simp [ha]
    · simp [ha, hPsupp i x a b ha]
  have hESB : E * (Sm * BD) = Sm * BD := by
    rw [hSB]
    ext f ⟨h, y⟩
    have := congrFun (congrFun (hEP y) f) h
    rw [Matrix.mul_apply] at this
    simpa only [Matrix.mul_apply, Matrix.of_apply] using this
  -- ranks
  set R := LinearMap.range (Matrix.toLin' BD) with hR
  have hfR : (Module.finrank ℝ R : ℝ) = Fintype.card V * ((Ωs.card : ℝ) / 2) ^ Fintype.card ι := by
    rw [hR, finrank_range_eq_trace BD hBDi, htrBD]
  have hfE : (Module.finrank ℝ (LinearMap.range (Matrix.toLin' E)) : ℝ) =
      (Ωs.card : ℝ) ^ Fintype.card ι := by
    rw [finrank_range_eq_trace E hEi, htrE]
  have hle : LinearMap.range (Matrix.toLin' (Sm * BD)) ≤ LinearMap.range (Matrix.toLin' E) := by
    rintro y ⟨v, rfl⟩
    refine ⟨Matrix.toLin' (Sm * BD) v, ?_⟩
    rw [← Matrix.toLin'_mul_apply, hESB]
  have hfle := Submodule.finrank_mono hle
  set A := Matrix.toLin' Sm with hA
  have hrange : LinearMap.range (A.domRestrict R) = LinearMap.range (Matrix.toLin' (Sm * BD)) := by
    rw [LinearMap.range_domRestrict, hR, ← LinearMap.range_comp, hA, Matrix.toLin'_mul]
  have hrn := LinearMap.finrank_range_add_finrank_ker (A.domRestrict R)
  rw [hrange] at hrn
  have hlt2 : (Module.finrank ℝ (LinearMap.range (Matrix.toLin' E)) : ℝ) <
      (Module.finrank ℝ R : ℝ) := by
    rw [hfR, hfE, div_pow]
    have hcpos : (0 : ℝ) < (Ωs.card : ℝ) ^ Fintype.card ι := by positivity
    have h2 : (2 : ℝ) ^ Fintype.card ι < Fintype.card V := by exact_mod_cast hN
    rw [mul_div_assoc', lt_div_iff₀ (by positivity)]
    nlinarith
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker (A.domRestrict R)) := by
    have : Module.finrank ℝ (LinearMap.range (Matrix.toLin' E)) < Module.finrank ℝ R := by
      exact_mod_cast hlt2
    omega
  have hne : LinearMap.ker (A.domRestrict R) ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hker_pos
    exact lt_irrefl _ hker_pos
  obtain ⟨xk, hxkmem, hxk⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  set u : (ι → I) × V → ℝ := xk.1 with hu
  have huR : BD *ᵥ u = u := by
    obtain ⟨v, hv⟩ := xk.2
    have hv' : BD *ᵥ v = u := by rw [hu, ← hv]; rfl
    rw [← hv', mulVec_mulVec, hBDi]
  have hAu : Sm *ᵥ u = 0 := by
    rw [LinearMap.mem_ker] at hxkmem
    simpa [hA] using hxkmem
  set w : V → (ι → I) → ℝ := fun x f => u (f, x) with hwdef
  have hw : ∀ x, Pk P x *ᵥ w x = w x := by
    intro x
    funext f
    have := congrFun huR (f, x)
    rw [hBD, blockDiagonal_mulVec_apply] at this
    exact this
  have hsum : ∑ x, w x = 0 := by
    funext f
    have := congrFun hAu f
    simp only [hSm, mulVec, dotProduct, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul] at this
    rw [Finset.sum_eq_single f (fun g _ hg => by simp [hg]) (by simp)] at this
    simpa [hwdef, Finset.sum_apply] using this
  have hw0 := hker w hw hsum
  apply hxk
  have : u = 0 := by
    funext ⟨f, x⟩
    exact congrFun (hw0 x) f
  ext1
  exact this

end Final

end Erdos609ShortOddCycles
