import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Order.WellFounded

/-!
# Kusner's problem in Manhattan space under commuting symmetries

Formalization of `results/kusner-l1/symmetry.md`. Let `m ≥ 2` points of `ℝ^d` be at pairwise
Manhattan distance one, and let signed coordinate permutations preserving the points act
transitively on them, with commuting invariant matrices. Then `m ≤ 2d`, with equality only for
the points `± e_j / 2`; for ordinary coordinate permutations `m ≤ d`.

The proof follows the written argument: the integrals over thresholds are finite weighted sums
of threshold matrices (`thr`, `wt`), their integrated Gram matrix is `I/2 + (R - 1/2) J`
(`gram_thr`), and a rank-maximal linear combination of intertwiners is injective
(`observation`, via the perturbation step `perturb`). The equality case compares the two
integrated Gram matrices through the injective intertwiner (`eq_case_core`).

The axis-pairs theorem of `axis-pairs.md` and the asymptotic bound of `reflection.md` are not
formalized here.
-/

set_option linter.unusedSectionVars false

namespace KusnerL1Symmetry

open Matrix

section Core

variable {ι Y Γ : Type*} [Fintype ι] [Fintype Y]

/-- A square matrix on the points is invariant under the permutations `π γ`. -/
def IsInvSq (π : Γ → Equiv.Perm ι) (A : Matrix ι ι ℝ) : Prop :=
  ∀ γ i j, A (π γ i) (π γ j) = A i j

/-- A matrix from `ℝ^ι` to `ℝ^Y` intertwines the permutation actions `π` and `τ`. -/
def IsInter (π : Γ → Equiv.Perm ι) (τ : Γ → Equiv.Perm Y) (L : Matrix Y ι ℝ) : Prop :=
  ∀ γ y i, L (τ γ y) (π γ i) = L y i

lemma IsInter.transpose_mul {π : Γ → Equiv.Perm ι} {τ : Γ → Equiv.Perm Y}
    {L T : Matrix Y ι ℝ} (hL : IsInter π τ L) (hT : IsInter π τ T) :
    IsInvSq π (Lᵀ * T) := by
  intro γ i j
  simp only [mul_apply, transpose_apply]
  rw [← Equiv.sum_comp (τ γ)]
  simp [hL γ, hT γ]

lemma IsInter.add {π : Γ → Equiv.Perm ι} {τ : Γ → Equiv.Perm Y}
    {L T : Matrix Y ι ℝ} (hL : IsInter π τ L) (hT : IsInter π τ T) :
    IsInter π τ (L + T) := by
  intro γ y i; simp [hL γ, hT γ]

lemma IsInter.smul {π : Γ → Equiv.Perm ι} {τ : Γ → Equiv.Perm Y}
    {L : Matrix Y ι ℝ} (hL : IsInter π τ L) (c : ℝ) :
    IsInter π τ (c • L) := by
  intro γ y i; simp [hL γ]

lemma IsInter.sum {π : Γ → Equiv.Perm ι} {τ : Γ → Equiv.Perm Y} {κ : Type*} (s : Finset κ)
    {T : κ → Matrix Y ι ℝ} (hT : ∀ k, IsInter π τ (T k)) :
    IsInter π τ (∑ k ∈ s, T k) := by
  intro γ y i; simp [Matrix.sum_apply, hT _ γ]

lemma dot_self_mulVec (L : Matrix Y ι ℝ) (v : ι → ℝ) :
    v ⬝ᵥ ((Lᵀ * L) *ᵥ v) = (L *ᵥ v) ⬝ᵥ (L *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- The perturbation step of the rank-maximal argument. -/
lemma perturb {π : Γ → Equiv.Perm ι} {τ : Γ → Equiv.Perm Y}
    (hcomm : ∀ A B, IsInvSq π A → IsInvSq π B → A * B = B * A)
    {L T : Matrix Y ι ℝ} (hL : IsInter π τ L) (hT : IsInter π τ T) :
    ∃ t : ℝ, t ≠ 0 ∧ ∀ u, (L + t • T) *ᵥ u = 0 → L *ᵥ u = 0 ∧ T *ᵥ u = 0 := by
  set M := Lᵀ * L with hMdef
  have hM : IsInvSq π M := hL.transpose_mul hL
  have hMsymm : Mᵀ = M := by simp [M, transpose_mul]
  have hkerML : ∀ v, M *ᵥ v = 0 ↔ L *ᵥ v = 0 := by
    intro v; constructor
    · intro h
      have := dot_self_mulVec L v
      rw [← hMdef, h, dotProduct_zero] at this
      exact dotProduct_self_eq_zero.mp this.symm
    · intro h; rw [hMdef, ← mulVec_mulVec, h, mulVec_zero]
  -- invariant matrices preserve the kernel of `L`
  have hKinv : ∀ A, IsInvSq π A → ∀ a, L *ᵥ a = 0 → L *ᵥ (A *ᵥ a) = 0 := by
    intro A hA a ha
    rw [← hkerML, mulVec_mulVec, hcomm M A hM hA, ← mulVec_mulVec, (hkerML a).mpr ha,
      mulVec_zero]
  -- the range of `M` is orthogonal to the kernel of `L`
  have horth : ∀ w a, L *ᵥ a = 0 → (M *ᵥ w) ⬝ᵥ a = 0 := by
    intro w a ha
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hMsymm, (hkerML a).mpr ha,
      zero_dotProduct]
  have hinjR : ∀ w, L *ᵥ (M *ᵥ w) = 0 → M *ᵥ w = 0 := by
    intro w h
    exact dotProduct_self_eq_zero.mp (horth w _ h)
  -- decomposition of every vector
  have hdecomp : ∀ u, ∃ a w, L *ᵥ a = 0 ∧ u = a + M *ᵥ w := by
    let K := LinearMap.ker (mulVecLin L)
    let R := LinearMap.range (mulVecLin M)
    have hKM : LinearMap.ker (mulVecLin M) = K := by
      ext v; simp [K, hkerML]
    have hinf : K ⊓ R = ⊥ := by
      rw [eq_bot_iff]
      rintro v ⟨hvK, hvR⟩
      obtain ⟨w, rfl⟩ := hvR
      simp only [Submodule.mem_bot]
      exact hinjR w hvK
    have hdim : Module.finrank ℝ R + Module.finrank ℝ K = Module.finrank ℝ (ι → ℝ) := by
      rw [← hKM]; exact LinearMap.finrank_range_add_finrank_ker (mulVecLin M)
    have hsup : Module.finrank ℝ ↥(K ⊔ R) = Module.finrank ℝ K + Module.finrank ℝ R := by
      have := Submodule.finrank_sup_add_finrank_inf_eq K R
      rw [hinf, finrank_bot, add_zero] at this
      exact this
    have htop : K ⊔ R = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      omega
    intro u
    have hu : u ∈ K ⊔ R := by rw [htop]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨w, rfl⟩ := hb
    exact ⟨a, w, ha, rfl⟩
  -- small perturbations stay injective on the range of `M`
  have hsmall : ∃ t : ℝ, 0 < t ∧ ∀ w, (L + t • T) *ᵥ (M *ᵥ w) = 0 → M *ᵥ w = 0 := by
    let R := LinearMap.range (mulVecLin M)
    let f : R →ₗ[ℝ] (Y → ℝ) := (mulVecLin L).domRestrict R
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      rintro ⟨b, w, rfl⟩ hb
      simp only [LinearMap.mem_ker, f, LinearMap.domRestrict_apply, mulVecLin_apply] at hb
      simp only [Submodule.mem_bot]
      ext1
      exact hinjR w hb
    obtain ⟨K₀, hK₀, hanti⟩ := f.injective_iff_antilipschitz.mp hf
    let g := LinearMap.toContinuousLinearMap (mulVecLin T)
    set C := ‖g‖
    have hC : 0 ≤ C := norm_nonneg _
    refine ⟨1 / ((K₀ : ℝ) * C + 1), by positivity, ?_⟩
    intro w hw
    set t := 1 / ((K₀ : ℝ) * C + 1)
    set b := M *ᵥ w
    have hLb : L *ᵥ b = -(t • (T *ᵥ b)) := by
      rw [add_mulVec, smul_mulVec] at hw
      exact eq_neg_of_add_eq_zero_left hw
    have h1 : ‖b‖ ≤ K₀ * ‖L *ᵥ b‖ := by
      have := ZeroHomClass.bound_of_antilipschitz f hanti ⟨b, w, rfl⟩
      simpa [f] using this
    have h2 : ‖T *ᵥ b‖ ≤ C * ‖b‖ := g.le_opNorm b
    rw [hLb, norm_neg, norm_smul] at h1
    have ht0 : 0 < t := by positivity
    have hKt : (K₀ : ℝ) * t * C < 1 := by
      have : (K₀ : ℝ) * C * t < 1 := by
        rw [show t = 1 / ((K₀ : ℝ) * C + 1) from rfl, mul_one_div,
          div_lt_one (by positivity)]
        linarith
      linarith [mul_comm ((K₀ : ℝ) * C) t, mul_right_comm (K₀ : ℝ) C t]
    have h3 : ‖b‖ ≤ (K₀ : ℝ) * t * C * ‖b‖ := by
      calc ‖b‖ ≤ K₀ * (‖t‖ * ‖T *ᵥ b‖) := h1
        _ = K₀ * t * ‖T *ᵥ b‖ := by rw [Real.norm_of_nonneg ht0.le]; ring
        _ ≤ K₀ * t * (C * ‖b‖) := by gcongr
        _ = (K₀ : ℝ) * t * C * ‖b‖ := by ring
    have hb0 : ‖b‖ = 0 := by
      have hnn := norm_nonneg b
      nlinarith
    exact norm_eq_zero.mp hb0
  obtain ⟨t, ht, hsm⟩ := hsmall
  refine ⟨t, ht.ne', ?_⟩
  intro u hu
  obtain ⟨a, w, ha, rfl⟩ := hdecomp u
  have hC1 : IsInvSq π (Lᵀ * T) := hL.transpose_mul hT
  have hC2 : IsInvSq π (Tᵀ * T) := hT.transpose_mul hT
  -- the cross terms vanish
  have hcross : ((L + t • T) *ᵥ (M *ᵥ w)) ⬝ᵥ (T *ᵥ a) = 0 := by
    rw [add_mulVec, add_dotProduct, smul_mulVec, smul_dotProduct,
      dotProduct_comm (L *ᵥ _), dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
      dotProduct_comm (T *ᵥ _), dotProduct_mulVec (T *ᵥ a), ← mulVec_transpose, mulVec_mulVec,
      dotProduct_comm, horth w _ (hKinv _ hC1 a ha), dotProduct_comm, horth w _ (hKinv _ hC2 a ha),
      smul_zero, add_zero]
  have hsplit : (L + t • T) *ᵥ (a + M *ᵥ w) = (L + t • T) *ᵥ (M *ᵥ w) + t • (T *ᵥ a) := by
    rw [mulVec_add, add_comm]
    congr 1
    rw [add_mulVec, ha, zero_add, smul_mulVec]
  rw [hsplit] at hu
  have hTa : T *ᵥ a = 0 := by
    have := congrArg (fun v => v ⬝ᵥ (T *ᵥ a)) hu
    simp only [add_dotProduct, hcross, zero_add, smul_dotProduct, zero_dotProduct,
      smul_eq_mul] at this
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h ht.ne'
    · exact dotProduct_self_eq_zero.mp h
  rw [hTa, smul_zero, add_zero] at hu
  have hb := hsm w hu
  rw [hb, add_zero]
  exact ⟨ha, hTa⟩

/-- The linear algebra observation: when all invariant matrices on the points commute, a finite
family of intertwiners with zero common kernel has an injective linear combination. -/
theorem observation {κ : Type*} [Fintype κ] {π : Γ → Equiv.Perm ι} {τ : Γ → Equiv.Perm Y}
    (hcomm : ∀ A B, IsInvSq π A → IsInvSq π B → A * B = B * A)
    (T : κ → Matrix Y ι ℝ) (hT : ∀ k, IsInter π τ (T k))
    (hker : ∀ v, (∀ k, T k *ᵥ v = 0) → v = 0) :
    ∃ L : Matrix Y ι ℝ, IsInter π τ L ∧ (∃ c : κ → ℝ, L = ∑ k, c k • T k) ∧
      Function.Injective L.mulVec := by
  classical
  let comb : (κ → ℝ) → Matrix Y ι ℝ := fun c => ∑ k, c k • T k
  have hcombI : ∀ c, IsInter π τ (comb c) := fun c => IsInter.sum _ (fun k => (hT k).smul (c k))
  let f : (κ → ℝ) → ℕ := fun c => Module.finrank ℝ (LinearMap.ker (mulVecLin (comb c)))
  let c₀ := Function.argmin f
  have hmin : ∀ c, f c₀ ≤ f c := fun c => Function.argmin_le f c
  refine ⟨comb c₀, hcombI c₀, ⟨c₀, rfl⟩, ?_⟩
  have hbot : LinearMap.ker (mulVecLin (comb c₀)) = ⊥ := by
    by_contra hne
    obtain ⟨a, ha, ha0⟩ := Submodule.ne_bot_iff _ |>.mp hne
    rw [LinearMap.mem_ker, mulVecLin_apply] at ha
    obtain ⟨k, hk⟩ : ∃ k, T k *ᵥ a ≠ 0 := by
      by_contra h
      push Not at h
      exact ha0 (hker a h)
    obtain ⟨t, ht, hpert⟩ := perturb hcomm (hcombI c₀) (hT k)
    let c' : κ → ℝ := c₀ + t • Pi.single k 1
    have hc' : comb c' = comb c₀ + t • T k := by
      simp only [comb, c', Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul,
        Finset.sum_add_distrib, mul_smul]
      congr 1
      rw [← Finset.smul_sum]
      congr 1
      simp [Pi.single_apply, ite_smul]
    have hlt : LinearMap.ker (mulVecLin (comb c')) < LinearMap.ker (mulVecLin (comb c₀)) := by
      rw [lt_iff_le_and_ne]
      constructor
      · intro u hu
        rw [LinearMap.mem_ker, mulVecLin_apply, hc'] at hu
        rw [LinearMap.mem_ker, mulVecLin_apply]
        exact (hpert u hu).1
      · intro heq
        have : a ∈ LinearMap.ker (mulVecLin (comb c')) := by
          rw [heq, LinearMap.mem_ker, mulVecLin_apply]; exact ha
        rw [LinearMap.mem_ker, mulVecLin_apply, hc'] at this
        exact hk (hpert a this).2
    have := Submodule.finrank_lt_finrank_of_lt hlt
    exact absurd (hmin c') (not_le.mpr this)
  exact LinearMap.ker_eq_bot.mp hbot

theorem card_le_of_injective {L : Matrix Y ι ℝ} (hL : Function.Injective L.mulVec) :
    Fintype.card ι ≤ Fintype.card Y := by
  have := LinearMap.finrank_le_finrank_of_injective (f := mulVecLin L) hL
  simpa using this

/-- The equality argument: an injective intertwiner between spaces of equal dimension makes the
two integrated Gram matrices similar, which forces the coefficient of the all-ones matrix to
vanish when some off-diagonal entry on the target side is zero in every row. -/
theorem eq_case_core {κ : Type*} [Fintype κ] [Nonempty ι] [DecidableEq ι] [DecidableEq Y]
    {π : Γ → Equiv.Perm ι}
    {τ : Γ → Equiv.Perm Y}
    (hcomm : ∀ A B, IsInvSq π A → IsInvSq π B → A * B = B * A)
    (htrans : ∀ i j, ∃ γ, π γ i = j)
    (hcard : Fintype.card ι = Fintype.card Y)
    {L : Matrix Y ι ℝ} (hL : IsInter π τ L) (hLinj : Function.Injective L.mulVec)
    (T : κ → Matrix Y ι ℝ) (hT : ∀ k, IsInter π τ (T k)) (w : κ → ℝ) (r : ℝ)
    (hGX : ∑ k, w k • ((T k)ᵀ * T k) =
      (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ) + r • Matrix.of (fun _ _ => 1))
    (hzero : ∀ y, ∃ y', y' ≠ y ∧ (∑ k, w k • (T k * (T k)ᵀ)) y y' = 0) :
    r = 0 := by
  classical
  -- surjectivity
  have hsurj : Function.Surjective L.mulVec := by
    have h := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := mulVecLin L) (by simp [hcard])).mp hLinj
    exact h
  have hrow : ∀ q : Y → ℝ, q ᵥ* L = 0 → q = 0 := by
    intro q hq
    obtain ⟨v, hv⟩ := hsurj q
    have : q ⬝ᵥ q = 0 := by
      calc q ⬝ᵥ q = q ⬝ᵥ (L *ᵥ v) := by rw [hv]
        _ = (q ᵥ* L) ⬝ᵥ v := dotProduct_mulVec _ _ _
        _ = 0 := by rw [hq, zero_dotProduct]
    exact dotProduct_self_eq_zero.mp this
  have hPL : ∀ P : Matrix Y Y ℝ, P * L = 0 → P = 0 := by
    intro P hP
    ext y y'
    have : P y ᵥ* L = 0 := by
      ext i
      have := congrFun (congrFun hP y) i
      simpa [mul_apply, vecMul, dotProduct] using this
    simp [hrow _ this]
  -- the factorizations `T k = L * N k`
  let sInv := Function.surjInv hsurj
  let N : κ → Matrix ι ι ℝ := fun k => Matrix.of fun i j => sInv (fun y => T k y j) i
  have hLN : ∀ k, L * N k = T k := by
    intro k; ext y j
    have := congrFun (Function.surjInv_eq hsurj (fun y => T k y j)) y
    simpa [N, sInv, mul_apply, mulVec, dotProduct] using this
  have hNinv : ∀ k, IsInvSq π (N k) := by
    intro k γ i j
    have key : L *ᵥ (fun i => N k (π γ i) (π γ j)) = L *ᵥ (fun i => N k i j) := by
      ext y
      have e1 : (L *ᵥ fun i => N k (π γ i) (π γ j)) y = (L * N k) (τ γ y) (π γ j) := by
        simp only [mulVec, dotProduct, mul_apply]
        rw [← Equiv.sum_comp (π γ) (fun i => L (τ γ y) i * N k i (π γ j))]
        simp [hL γ]
      have e2 : (L *ᵥ fun i => N k i j) y = (L * N k) y j := by
        simp [mulVec, dotProduct, mul_apply]
      rw [e1, e2, hLN, hT k γ]
    exact congrFun (hLinj key) i
  have hNTinv : ∀ k, IsInvSq π (N k)ᵀ := by
    intro k γ i j; simp [hNinv k γ]
  have hMinv : IsInvSq π (Lᵀ * L) := hL.transpose_mul hL
  -- the two Gram matrices are intertwined by `L`
  have hterm : ∀ k, T k * (T k)ᵀ * L = L * ((T k)ᵀ * T k) := by
    intro k
    rw [← hLN k]
    have c1 : (Lᵀ * L) * N k = N k * (Lᵀ * L) := hcomm _ _ hMinv (hNinv k)
    have c2 : (N k)ᵀ * N k = N k * (N k)ᵀ := hcomm _ _ (hNTinv k) (hNinv k)
    rw [transpose_mul]
    calc L * N k * ((N k)ᵀ * Lᵀ) * L = L * (N k * (N k)ᵀ * (Lᵀ * L)) := by
          simp only [Matrix.mul_assoc]
      _ = L * ((N k)ᵀ * N k * (Lᵀ * L)) := by rw [c2]
      _ = L * ((N k)ᵀ * (Lᵀ * L * N k)) := by rw [c1, Matrix.mul_assoc]
      _ = L * ((N k)ᵀ * Lᵀ * (L * N k)) := by simp only [Matrix.mul_assoc]
  set GY := ∑ k, w k • (T k * (T k)ᵀ) with hGYdef
  have hGYL : GY * L = L * ((1 / 2 : ℝ) • (1 : Matrix ι ι ℝ) + r • Matrix.of (fun _ _ => 1)) := by
    rw [← hGX, hGYdef, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, hterm]
  -- column sums of `L` are constant
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set δ := ∑ y, L y i₀ with hδ
  have hcol : ∀ i, ∑ y, L y i = δ := by
    intro i
    obtain ⟨γ, hγ⟩ := htrans i₀ i
    rw [← hγ, hδ, ← Equiv.sum_comp (τ γ)]
    simp [hL γ]
  have hY : Nonempty Y := by
    rw [← Fintype.card_pos_iff, ← hcard]; exact Fintype.card_pos
  have hδ0 : δ ≠ 0 := by
    intro h0
    have : (fun _ => (1 : ℝ)) ᵥ* L = 0 := by
      ext i; simp [vecMul, dotProduct, hcol i, h0]
    obtain ⟨y⟩ := hY
    have := congrFun (hrow _ this) y
    simp at this
  set ℓ := L *ᵥ (fun _ => (1 : ℝ)) with hℓ
  let D : Matrix Y Y ℝ := Matrix.of fun y _ => δ⁻¹ * ℓ y
  have hJ : L * Matrix.of (fun _ _ => (1 : ℝ)) = D * L := by
    ext y i
    simp only [mul_apply, of_apply, mul_one, D]
    rw [← Finset.mul_sum, hcol i]
    simp only [hℓ, mulVec, dotProduct, mul_one]
    field_simp
  have hGY : GY = (1 / 2 : ℝ) • (1 : Matrix Y Y ℝ) + r • D := by
    have : (GY - ((1 / 2 : ℝ) • (1 : Matrix Y Y ℝ) + r • D)) * L = 0 := by
      rw [Matrix.sub_mul, hGYL, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.mul_smul, hJ, Matrix.mul_one, Matrix.one_mul, sub_self]
    exact sub_eq_zero.mp (hPL _ this)
  by_contra hr
  have hℓ0 : ℓ = 0 := by
    ext y
    obtain ⟨y', hy', hz⟩ := hzero y
    rw [hGY] at hz
    have hne : y ≠ y' := hy'.symm
    simp only [Matrix.add_apply, Matrix.smul_apply, one_apply_ne hne, of_apply, D,
      smul_eq_mul, mul_zero, zero_add] at hz
    rcases mul_eq_zero.mp hz with h | h
    · exact absurd h hr
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (inv_ne_zero hδ0)
      · simpa using h
  have : (fun _ => (1 : ℝ)) = (0 : ι → ℝ) := hLinj (by rw [← hℓ, hℓ0, mulVec_zero])
  have := congrFun this i₀
  simp at this

end Core

section Thresholds

/-! ### Finite threshold weights

The integrals over thresholds in the written proof are finite sums: the integrand is constant
between consecutive elements of a finite set `S` of breakpoints. The weight of a breakpoint is the
length of the interval up to the next one. -/

/-- The least element of `S` above `t`, or `t` itself if there is none. -/
noncomputable def nextAbove (S : Finset ℝ) (t : ℝ) : ℝ :=
  if h : (S.filter (t < ·)).Nonempty then (S.filter (t < ·)).min' h else t

/-- The length of the interval from `t` to the next breakpoint. -/
noncomputable def wt (S : Finset ℝ) (t : ℝ) : ℝ := nextAbove S t - t

lemma wt_nonneg (S : Finset ℝ) (t : ℝ) : 0 ≤ wt S t := by
  unfold wt nextAbove
  split_ifs with h
  · have := Finset.min'_mem _ h
    simp only [Finset.mem_filter] at this
    linarith [this.2]
  · simp

lemma sum_wt_filter (S : Finset ℝ) (hS : S.Nonempty) :
    ∀ n, ∀ c ∈ S, (S.filter (· < c)).card = n →
      ∑ t ∈ S.filter (· < c), wt S t = c - S.min' hS := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c hc hn
  by_cases he : (S.filter (· < c)).Nonempty
  · set b := (S.filter (· < c)).max' he with hbdef
    have hbmem : b ∈ S ∧ b < c := by
      have := Finset.max'_mem _ he
      simpa only [Finset.mem_filter] using this
    have hsplit : S.filter (· < c) = insert b (S.filter (· < b)) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨htS, htc⟩
        rcases lt_trichotomy t b with h | h | h
        · right; exact ⟨htS, h⟩
        · left; exact h
        · exfalso
          have : t ≤ b := Finset.le_max' _ t (by simp [htS, htc])
          linarith
      · rintro (rfl | ⟨htS, htb⟩)
        · exact hbmem
        · exact ⟨htS, htb.trans hbmem.2⟩
    have hbnot : b ∉ S.filter (· < b) := by simp
    have hcard : (S.filter (· < b)).card < n := by
      rw [← hn, hsplit, Finset.card_insert_of_notMem hbnot]; omega
    rw [hsplit, Finset.sum_insert hbnot, ih _ hcard b hbmem.1 rfl]
    have hnext : nextAbove S b = c := by
      unfold nextAbove
      have hne : (S.filter (b < ·)).Nonempty := ⟨c, by simp [hc, hbmem.2]⟩
      simp only [hne, dite_true]
      apply le_antisymm
      · exact Finset.min'_le _ _ (by simp [hc, hbmem.2])
      · apply Finset.le_min'
        intro y hy
        simp only [Finset.mem_filter] at hy
        by_contra hlt
        push Not at hlt
        have : y ≤ b := Finset.le_max' _ y (by simp [hy.1, hlt])
        linarith [hy.2]
    rw [wt, hnext]; ring
  · rw [Finset.not_nonempty_iff_eq_empty] at he
    rw [he, Finset.sum_empty]
    have : S.min' hS = c := by
      apply le_antisymm (Finset.min'_le _ _ hc)
      apply Finset.le_min'
      intro y hy
      by_contra hlt
      push Not at hlt
      have : y ∈ S.filter (· < c) := by simp [hy, hlt]
      rw [he] at this; simp at this
    rw [this]; ring

/-- The integral of the indicator of `t < c` over the breakpoints. -/
lemma sum_wt_indicator (S : Finset ℝ) (hS : S.Nonempty) {c : ℝ} (hc : c ∈ S) :
    ∑ t ∈ S, wt S t * (if t < c then 1 else 0) = c - S.min' hS := by
  rw [← sum_wt_filter S hS _ c hc rfl, Finset.sum_filter]
  simp [mul_ite]

/-- With nonnegative breakpoints containing zero, the integral of `t < a` over `t ≥ 0` is the
positive part of `a`, provided `a ≤ 0` or `a` is a breakpoint. -/
lemma sum_wt_pos (S : Finset ℝ) (h0 : (0 : ℝ) ∈ S) (hnn : ∀ t ∈ S, 0 ≤ t) {a : ℝ}
    (ha : a ≤ 0 ∨ a ∈ S) :
    ∑ t ∈ S, wt S t * (if t < a then 1 else 0) = max a 0 := by
  rcases ha with ha | ha
  · rw [max_eq_right ha]
    apply Finset.sum_eq_zero
    intro t ht
    have := hnn t ht
    simp [show ¬ t < a by linarith]
  · rw [sum_wt_indicator S ⟨0, h0⟩ ha]
    have hmin : S.min' ⟨0, h0⟩ = 0 :=
      le_antisymm (Finset.min'_le _ _ h0) (Finset.le_min' _ _ _ hnn)
    rw [hmin, sub_zero, max_eq_left (hnn a ha)]

lemma ind_mul_ind (t a b : ℝ) :
    (if t < a then (1 : ℝ) else 0) * (if t < b then 1 else 0) = if t < min a b then 1 else 0 := by
  by_cases ha : t < a <;> by_cases hb : t < b <;> simp [ha, hb, lt_min_iff]

lemma posPart_min_add (a b : ℝ) :
    max (min a b) 0 + max (min (-a) (-b)) 0 = (|a| + |b| - |a - b|) / 2 := by
  simp only [abs_eq_max_neg, max_def, min_def]
  split_ifs <;> linarith

end Thresholds

section Geometry

/-! ### Manhattan space and signed coordinate permutations -/

variable {d : ℕ}

/-- The Manhattan (`ℓ₁`) distance on `ℝ^d`. -/
def l1dist (x y : Fin d → ℝ) : ℝ := ∑ k, |x k - y k|

/-- The Manhattan (`ℓ₁`) norm on `ℝ^d`. -/
def l1norm (x : Fin d → ℝ) : ℝ := ∑ k, |x k|

/-- `g` is a signed coordinate permutation of `ℝ^d`: `(g x)_k = ε_k x_{σ k}` with `ε_k = ±1`. -/
def IsSignedCoordPerm (g : (Fin d → ℝ) → Fin d → ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin d), ∃ ε : Fin d → ℝ, (∀ k, ε k = 1 ∨ ε k = -1) ∧
    ∀ x k, g x k = ε k * x (σ k)

/-- `g` is an ordinary (unsigned) coordinate permutation of `ℝ^d`: `(g x)_k = x_{σ k}`. -/
def IsCoordPerm (g : (Fin d → ℝ) → Fin d → ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin d), ∀ x k, g x k = x (σ k)

lemma IsCoordPerm.isSignedCoordPerm {g : (Fin d → ℝ) → Fin d → ℝ} (hg : IsCoordPerm g) :
    IsSignedCoordPerm g := by
  obtain ⟨σ, hσ⟩ := hg
  exact ⟨σ, fun _ => 1, fun _ => Or.inl rfl, fun x k => by simp [hσ]⟩

/-- The coordinate of `x` along an oriented axis `u = (j, b)`: `x_j` if `b`, else `-x_j`. -/
def ax (u : Fin d × Bool) (x : Fin d → ℝ) : ℝ := if u.2 then x u.1 else -x u.1

lemma IsSignedCoordPerm.injective {g : (Fin d → ℝ) → Fin d → ℝ} (hg : IsSignedCoordPerm g) :
    Function.Injective g := by
  obtain ⟨σ, ε, hε, hgx⟩ := hg
  intro x y hxy
  ext k
  have h := congrFun hxy (σ.symm k)
  rw [hgx, hgx, Equiv.apply_symm_apply] at h
  rcases hε (σ.symm k) with he | he <;> rw [he] at h <;> linarith

lemma IsSignedCoordPerm.l1norm_eq {g : (Fin d → ℝ) → Fin d → ℝ} (hg : IsSignedCoordPerm g)
    (x : Fin d → ℝ) : l1norm (g x) = l1norm x := by
  obtain ⟨σ, ε, hε, hgx⟩ := hg
  unfold l1norm
  have : ∀ k, |g x k| = |x (σ k)| := by
    intro k; rw [hgx, abs_mul]
    rcases hε k with he | he <;> simp [he]
  simp only [this]
  exact Equiv.sum_comp σ (fun k => |x k|)

lemma IsSignedCoordPerm.exists_axisPerm {g : (Fin d → ℝ) → Fin d → ℝ}
    (hg : IsSignedCoordPerm g) :
    ∃ τ : Equiv.Perm (Fin d × Bool), ∀ u x, ax (τ u) (g x) = ax u x := by
  classical
  obtain ⟨σ, ε, hε, hgx⟩ := hg
  let fl : Fin d → Bool → Bool := fun k b => if ε k = 1 then b else !b
  have hfl : ∀ k b, fl k (fl k b) = b := by
    intro k b; by_cases h : ε k = 1 <;> simp [fl, h]
  let τ : Equiv.Perm (Fin d × Bool) :=
    { toFun := fun u => (σ.symm u.1, fl (σ.symm u.1) u.2)
      invFun := fun u => (σ u.1, fl u.1 u.2)
      left_inv := by intro u; simp [hfl]
      right_inv := by intro u; simp [hfl] }
  refine ⟨τ, ?_⟩
  rintro ⟨j, b⟩ x
  simp only [τ, Equiv.coe_fn_mk, ax, hgx, Equiv.apply_symm_apply, fl]
  rcases hε (σ.symm j) with he | he
  · simp [he]
  · have : ¬ (-1 : ℝ) = 1 := by norm_num
    cases b <;> simp [he, this]

lemma exists_pointPerm {ι V : Type*} [Finite ι] (p : ι → V) (hp : Function.Injective p)
    (g : V → V) (hg : Function.Injective g) (hpres : ∀ i, ∃ j, g (p i) = p j) :
    ∃ π : Equiv.Perm ι, ∀ i, p (π i) = g (p i) := by
  choose f hf using hpres
  have hfinj : Function.Injective f := by
    intro i i' h
    apply hp; apply hg
    rw [hf, hf, h]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), fun i => (hf i).symm⟩

lemma l1dist_self (x : Fin d → ℝ) : l1dist x x = 0 := by simp [l1dist]

lemma injective_of_equilateral {ι : Type*} (p : ι → Fin d → ℝ)
    (hequi : ∀ i j, i ≠ j → l1dist (p i) (p j) = 1) : Function.Injective p := by
  intro i j h
  by_contra hne
  have := hequi i j hne
  rw [h, l1dist_self] at this
  norm_num at this

lemma l1dist_le (x y : Fin d → ℝ) : l1dist x y ≤ l1norm x + l1norm y := by
  unfold l1dist l1norm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => abs_sub _ _

end Geometry

section SignedThresholds

/-! ### The threshold maps for signed coordinate permutations -/

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- The breakpoints: zero and all absolute values of coordinates of the points. -/
noncomputable def thrSet (p : ι → Fin d → ℝ) : Finset ℝ :=
  insert 0 (Finset.univ.image fun q : ι × Fin d => |p q.1 q.2|)

/-- The threshold matrix `(T_t)_{u,x} = 1_{⟨u,x⟩ > t}` on oriented axes `u`. -/
noncomputable def thr (p : ι → Fin d → ℝ) (t : ℝ) : Matrix (Fin d × Bool) ι ℝ :=
  Matrix.of fun u i => if t < ax u (p i) then 1 else 0

lemma zero_mem_thrSet (p : ι → Fin d → ℝ) : (0 : ℝ) ∈ thrSet p := Finset.mem_insert_self _ _

lemma nonneg_of_mem_thrSet (p : ι → Fin d → ℝ) {t : ℝ} (ht : t ∈ thrSet p) : 0 ≤ t := by
  simp only [thrSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at ht
  rcases ht with rfl | ⟨q, rfl⟩
  · exact le_rfl
  · exact abs_nonneg _

lemma ax_good (p : ι → Fin d → ℝ) (u : Fin d × Bool) (i : ι) :
    ax u (p i) ≤ 0 ∨ ax u (p i) ∈ thrSet p := by
  by_cases h : ax u (p i) ≤ 0
  · exact Or.inl h
  · right
    push Not at h
    have habs : |p i u.1| = ax u (p i) := by
      unfold ax at h ⊢
      split_ifs at h ⊢ with hb
      · exact abs_of_pos h
      · rw [abs_of_neg (by linarith)]
    simp only [thrSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr ⟨(i, u.1), habs⟩

lemma gram_thr_entry (p : ι → Fin d → ℝ) (i i' : ι) :
    (∑ t ∈ thrSet p, wt (thrSet p) t • ((thr p t)ᵀ * thr p t)) i i' =
      (l1norm (p i) + l1norm (p i') - l1dist (p i) (p i')) / 2 := by
  set S := thrSet p
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, mul_apply, transpose_apply, thr, of_apply, smul_eq_mul,
    ind_mul_ind, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hgood : ∀ u, ∑ t ∈ S, wt S t * (if t < min (ax u (p i)) (ax u (p i')) then 1 else 0) =
      max (min (ax u (p i)) (ax u (p i'))) 0 := by
    intro u
    apply sum_wt_pos S (zero_mem_thrSet p) (fun t ht => nonneg_of_mem_thrSet p ht)
    rcases min_choice (ax u (p i)) (ax u (p i')) with h | h <;> rw [h]
    · exact ax_good p u i
    · exact ax_good p u i'
  simp only [hgood]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ax, ite_true, Bool.false_eq_true, ite_false]
  simp only [posPart_min_add, l1norm, l1dist]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]

lemma gram_thr (p : ι → Fin d → ℝ) [DecidableEq ι] (R : ℝ) (hR : ∀ i, l1norm (p i) = R)
    (hequi : ∀ i j, i ≠ j → l1dist (p i) (p j) = 1) :
    ∑ t ∈ thrSet p, wt (thrSet p) t • ((thr p t)ᵀ * thr p t) =
      (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ) + (R - 1 / 2) • Matrix.of (fun _ _ => 1) := by
  ext i i'
  rw [gram_thr_entry, hR, hR]
  by_cases h : i = i'
  · subst h; simp [l1dist_self]
  · rw [hequi i i' h]; simp [one_apply_ne h]; ring

lemma quad_form [DecidableEq ι] (c : ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (((1 / 2 : ℝ) • (1 : Matrix ι ι ℝ) + c • Matrix.of (fun _ _ => 1)) *ᵥ v) =
      (1 / 2) * (v ⬝ᵥ v) + c * (∑ i, v i) ^ 2 := by
  rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul]
  simp only [smul_eq_mul]
  congr 1
  congr 1
  simp only [dotProduct, mulVec, of_apply, one_mul, sq, Finset.sum_mul]

lemma dot_self_nonneg' (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- If all threshold maps kill `v`, then `v = 0`: the integrated Gram identity is positive
definite. -/
lemma common_kernel_thr [DecidableEq ι] (p : ι → Fin d → ℝ) (R : ℝ) (hR : ∀ i, l1norm (p i) = R)
    (hR2 : 1 / 2 ≤ R) (hequi : ∀ i j, i ≠ j → l1dist (p i) (p j) = 1) (v : ι → ℝ)
    (hv : ∀ t ∈ thrSet p, thr p t *ᵥ v = 0) : v = 0 := by
  have key : ∑ t ∈ thrSet p, wt (thrSet p) t * ((thr p t *ᵥ v) ⬝ᵥ (thr p t *ᵥ v)) =
      v ⬝ᵥ ((∑ t ∈ thrSet p, wt (thrSet p) t • ((thr p t)ᵀ * thr p t)) *ᵥ v) := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, dot_self_mulVec]
  rw [gram_thr p R hR hequi, quad_form] at key
  have h0 : ∑ t ∈ thrSet p, wt (thrSet p) t * ((thr p t *ᵥ v) ⬝ᵥ (thr p t *ᵥ v)) = 0 :=
    Finset.sum_eq_zero fun t ht => by rw [hv t ht]; simp
  rw [h0] at key
  have h1 := dot_self_nonneg' v
  have h2 : 0 ≤ (R - 1 / 2) * (∑ i, v i) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have : v ⬝ᵥ v = 0 := by linarith
  exact dotProduct_self_eq_zero.mp this

/-- Opposite oriented axes have disjoint supports in every threshold matrix with `t ≥ 0`. -/
lemma gram_thr_opposite (p : ι → Fin d → ℝ) (j : Fin d) (b : Bool) :
    (∑ t ∈ thrSet p, wt (thrSet p) t • (thr p t * (thr p t)ᵀ)) (j, b) (j, !b) = 0 := by
  rw [Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro t ht
  have h0 := nonneg_of_mem_thrSet p ht
  simp only [Matrix.smul_apply, mul_apply, transpose_apply, thr, of_apply, smul_eq_mul]
  rw [Finset.sum_eq_zero, mul_zero]
  intro i _
  by_cases h1 : t < ax (j, b) (p i)
  · have h2 : ¬ t < ax (j, !b) (p i) := by
      cases b <;> simp only [ax, Bool.not_true, Bool.not_false] at h1 ⊢ <;> simp at h1 ⊢ <;>
        linarith
    simp [h2]
  · simp [h1]

end SignedThresholds

section EqualityStructure

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- The cross-polytope `{± e_j / 2}`, the extremal configuration. -/
def crossPolytope (d : ℕ) : Set (Fin d → ℝ) :=
  {v | ∃ j : Fin d, ∃ s : ℝ, (s = 1 / 2 ∨ s = -1 / 2) ∧ v = Pi.single j s}

/-- If `2d` points at pairwise Manhattan distance one all have Manhattan norm `1/2`, they are
exactly the points `± e_j / 2`. -/
theorem range_eq_crossPolytope_of_norm_half (p : ι → Fin d → ℝ)
    (hequi : ∀ i j, i ≠ j → l1dist (p i) (p j) = 1) (hcard : Fintype.card ι = 2 * d)
    (hR : ∀ i, l1norm (p i) = 1 / 2) :
    Set.range p = crossPolytope d := by
  classical
  -- no two points share a positive oriented coordinate
  have hdisj : ∀ i i', i ≠ i' → ∀ u, ¬ (0 < ax u (p i) ∧ 0 < ax u (p i')) := by
    intro i i' hne u ⟨h1, h2⟩
    have hsum : ∑ k, (|p i k| + |p i' k| - |p i k - p i' k|) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have := hequi i i' hne
      have h1' := hR i; have h2' := hR i'
      unfold l1dist at this; unfold l1norm at h1' h2'
      linarith
    have hnn : ∀ k ∈ Finset.univ, 0 ≤ |p i k| + |p i' k| - |p i k - p i' k| :=
      fun k _ => by linarith [abs_sub (p i k) (p i' k)]
    have hk := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum u.1 (Finset.mem_univ _)
    obtain ⟨j, b⟩ := u
    cases b
    · simp only [ax, Bool.false_eq_true, ite_false] at h1 h2
      rw [abs_of_neg (by linarith : p i j < 0), abs_of_neg (by linarith : p i' j < 0)] at hk
      have : |p i j - p i' j| < -p i j + -p i' j := by
        rw [abs_lt]; constructor <;> linarith
      linarith
    · simp only [ax, ite_true] at h1 h2
      rw [abs_of_pos h1, abs_of_pos h2] at hk
      have : |p i j - p i' j| < p i j + p i' j := by
        rw [abs_lt]; constructor <;> linarith
      linarith
  let supp : ι → Finset (Fin d × Bool) := fun i => Finset.univ.filter fun u => 0 < ax u (p i)
  have hsuppne : ∀ i, (supp i).Nonempty := by
    intro i
    obtain ⟨j, hj⟩ : ∃ j, p i j ≠ 0 := by
      by_contra h
      push Not at h
      have := hR i
      simp [l1norm, h] at this
    refine ⟨(j, decide (0 < p i j)), ?_⟩
    simp only [supp]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_cases hpos : 0 < p i j
    · simp [ax, hpos]
    · have : p i j < 0 := lt_of_le_of_ne (not_lt.mp hpos) hj
      simp only [ax, hpos, decide_false, Bool.false_eq_true, ite_false]
      linarith
  have hpd : (Set.univ : Set ι).PairwiseDisjoint supp := by
    intro i _ i' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu hu'
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hu hu'
    exact hdisj i i' hne u ⟨hu, hu'⟩
  have hcardU : (Finset.univ.biUnion supp).card = ∑ i, (supp i).card :=
    Finset.card_biUnion (fun i _ i' _ hne => hpd (Set.mem_univ i) (Set.mem_univ i') hne)
  have hle : ∑ i, (supp i).card ≤ Fintype.card ι := by
    rw [← hcardU, hcard]
    calc (Finset.univ.biUnion supp).card ≤ (Finset.univ : Finset (Fin d × Bool)).card :=
          Finset.card_le_univ _
      _ = 2 * d := by simp [mul_comm]
  have hone : ∀ i, (supp i).card = 1 := by
    intro i
    have h1 : 1 ≤ (supp i).card := Finset.one_le_card.mpr (hsuppne i)
    by_contra hne
    have h2 : 1 < (supp i).card := lt_of_le_of_ne h1 (Ne.symm hne)
    have : ∑ _i : ι, 1 < ∑ i, (supp i).card :=
      Finset.sum_lt_sum (fun i _ => Finset.one_le_card.mpr (hsuppne i)) ⟨i, Finset.mem_univ _, h2⟩
    simp at this
    omega
  have hunion : Finset.univ.biUnion supp = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [hcardU, Finset.sum_congr rfl (fun i _ => hone i)]
    simp [hcard, mul_comm]
  -- the shape of a point with a single positive oriented coordinate
  have hshape : ∀ i u, supp i = {u} → p i = Pi.single u.1 (if u.2 then 1 / 2 else -1 / 2) := by
    intro i u hu
    obtain ⟨j₀, b₀⟩ := u
    have hnot : ∀ v, v ≠ (j₀, b₀) → ¬ 0 < ax v (p i) := by
      intro v hv hpos
      have : v ∈ supp i := by simp [supp, hpos]
      rw [hu, Finset.mem_singleton] at this
      exact hv this
    have hmem : 0 < ax (j₀, b₀) (p i) := by
      have : (j₀, b₀) ∈ supp i := by rw [hu]; exact Finset.mem_singleton_self _
      simpa [supp] using this
    have hzero : ∀ k, k ≠ j₀ → p i k = 0 := by
      intro k hk
      have a1 := hnot (k, true) (by simp [hk])
      have a2 := hnot (k, false) (by simp [hk])
      simp only [ax, ite_true, Bool.false_eq_true, ite_false] at a1 a2
      linarith
    have hval : |p i j₀| = 1 / 2 := by
      have := hR i
      unfold l1norm at this
      rw [Finset.sum_eq_single j₀ (fun k _ hk => by rw [hzero k hk, abs_zero])
        (fun h => absurd (Finset.mem_univ j₀) h)] at this
      exact this
    ext k
    by_cases hk : k = j₀
    · subst hk
      rw [Pi.single_eq_same]
      cases b₀
      · simp only [ax, Bool.false_eq_true, ite_false] at hmem ⊢
        rw [abs_of_neg (by linarith)] at hval; linarith
      · simp only [ax, ite_true] at hmem ⊢
        rw [abs_of_pos hmem] at hval; exact hval
    · rw [Pi.single_eq_of_ne hk, hzero k hk]
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (hone i)
    refine ⟨u.1, if u.2 then 1 / 2 else -1 / 2, ?_, hshape i u hu⟩
    by_cases h : u.2 <;> simp [h]
  · rintro ⟨j, s, hs, rfl⟩
    let u : Fin d × Bool := (j, decide (s = 1 / 2))
    have : u ∈ Finset.univ.biUnion supp := by rw [hunion]; exact Finset.mem_univ _
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp this
    obtain ⟨u', hu'⟩ := Finset.card_eq_one.mp (hone i)
    rw [hu', Finset.mem_singleton] at hi
    rw [← hi] at hu'
    refine ⟨i, ?_⟩
    rw [hshape i u hu']
    rcases hs with rfl | rfl
    · simp [u]
    · norm_num [u]

end EqualityStructure

section MainSigned

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- A real matrix on the points is invariant under simultaneous application of the symmetries in
`G` to its row and column labels. -/
def IsInvariantMatrix (G : Set ((Fin d → ℝ) → Fin d → ℝ)) (p : ι → Fin d → ℝ)
    (A : Matrix ι ι ℝ) : Prop :=
  ∀ g ∈ G, ∀ i j i' j', g (p i) = p i' → g (p j) = p j' → A i' j' = A i j

/-- The common setup: point permutations induced by `G`, and the commuting hypothesis transferred
to them. -/
lemma exists_pointPerms (p : ι → Fin d → ℝ) (hp : Function.Injective p)
    (G : Set ((Fin d → ℝ) → Fin d → ℝ)) (hG : ∀ g ∈ G, IsSignedCoordPerm g)
    (hpres : ∀ g ∈ G, ∀ i, ∃ j, g (p i) = p j) :
    ∃ π : G → Equiv.Perm ι, (∀ γ i, p (π γ i) = γ.1 (p i)) ∧
      (∀ A, IsInvSq π A → IsInvariantMatrix G p A) ∧
      (∀ A, IsInvariantMatrix G p A → IsInvSq π A) := by
  have hπ : ∀ γ : G, ∃ π : Equiv.Perm ι, ∀ i, p (π i) = γ.1 (p i) := fun γ =>
    exists_pointPerm p hp γ.1 (hG γ.1 γ.2).injective (hpres γ.1 γ.2)
  choose π hπ using hπ
  refine ⟨π, hπ, ?_, ?_⟩
  · intro A hA g hg i j i' j' hi hj
    have e1 : π ⟨g, hg⟩ i = i' := hp (by rw [hπ]; exact hi)
    have e2 : π ⟨g, hg⟩ j = j' := hp (by rw [hπ]; exact hj)
    rw [← e1, ← e2]; exact hA _ i j
  · intro A hA γ i j
    exact hA γ.1 γ.2 i j _ _ (hπ γ i).symm (hπ γ j).symm

/-- **The sharp Manhattan bound with commuting symmetries** (`symmetry.md`).

Let `p` index `m ≥ 2` points of `ℝ^d` at pairwise Manhattan distance one. Let `G` be a set of
signed coordinate permutations mapping the points to points, acting transitively on them, and
such that the real matrices on the points invariant under `G` commute with one another. Then
`m ≤ 2d`, and if `m = 2d` the points are exactly `{± e_j / 2}`.

The written statement first translates the centroid to zero; that normalization is not needed
here (it is a consequence in the equality case). Taking `G` to be a group is a special case. -/
theorem kusner_l1_commuting_symmetry (p : ι → Fin d → ℝ) (h2 : 2 ≤ Fintype.card ι)
    (hequi : ∀ i j, i ≠ j → l1dist (p i) (p j) = 1)
    (G : Set ((Fin d → ℝ) → Fin d → ℝ)) (hG : ∀ g ∈ G, IsSignedCoordPerm g)
    (hpres : ∀ g ∈ G, ∀ i, ∃ j, g (p i) = p j)
    (htrans : ∀ i j, ∃ g ∈ G, g (p i) = p j)
    (hcomm : ∀ A B : Matrix ι ι ℝ, IsInvariantMatrix G p A → IsInvariantMatrix G p B →
      A * B = B * A) :
    Fintype.card ι ≤ 2 * d ∧ (Fintype.card ι = 2 * d → Set.range p = crossPolytope d) := by
  classical
  have hp := injective_of_equilateral p hequi
  obtain ⟨π, hπ, hinv, -⟩ := exists_pointPerms p hp G hG hpres
  have hτ : ∀ γ : G, ∃ τ : Equiv.Perm (Fin d × Bool), ∀ u x, ax (τ u) (γ.1 x) = ax u x :=
    fun γ => (hG γ.1 γ.2).exists_axisPerm
  choose τ hτ using hτ
  have hcomm' : ∀ A B, IsInvSq π A → IsInvSq π B → A * B = B * A :=
    fun A B hA hB => hcomm A B (hinv A hA) (hinv B hB)
  have htrans' : ∀ i j, ∃ γ, π γ i = j := by
    intro i j
    obtain ⟨g, hg, h⟩ := htrans i j
    exact ⟨⟨g, hg⟩, hp (by rw [hπ]; exact h)⟩
  have hthrI : ∀ t, IsInter π τ (thr p t) := by
    intro t γ u i
    simp only [thr, of_apply, hπ, hτ]
  obtain ⟨i₀, i₁, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  set R := l1norm (p i₀) with hRdef
  have hR : ∀ i, l1norm (p i) = R := by
    intro i
    obtain ⟨g, hg, h⟩ := htrans i₀ i
    rw [← h, (hG g hg).l1norm_eq]
  have hR2 : 1 / 2 ≤ R := by
    have := l1dist_le (p i₀) (p i₁)
    rw [hequi _ _ hne, hR, hR] at this
    linarith
  let T : {t // t ∈ thrSet p} → Matrix (Fin d × Bool) ι ℝ := fun t => thr p t.1
  have hker : ∀ v, (∀ k, T k *ᵥ v = 0) → v = 0 := fun v hv =>
    common_kernel_thr p R hR hR2 hequi v (fun t ht => hv ⟨t, ht⟩)
  obtain ⟨L, hL, -, hLinj⟩ := observation hcomm' T (fun k => hthrI k.1) hker
  have hbound : Fintype.card ι ≤ 2 * d := by
    have := card_le_of_injective hLinj
    simpa [Fintype.card_prod, mul_comm] using this
  refine ⟨hbound, fun heq => ?_⟩
  have : Nonempty ι := ⟨i₀⟩
  have hr := eq_case_core hcomm' htrans' (by simp [heq, Fintype.card_prod, mul_comm]) hL hLinj
    T (fun k => hthrI k.1) (fun k => wt (thrSet p) k.1) (R - 1 / 2) ?_ ?_
  · apply range_eq_crossPolytope_of_norm_half p hequi heq
    intro i; rw [hR]; linarith
  · rw [← gram_thr p R hR hequi]
    exact Finset.sum_coe_sort (thrSet p) (fun t => wt (thrSet p) t • ((thr p t)ᵀ * thr p t))
  · rintro ⟨j, b⟩
    refine ⟨(j, !b), by simp, ?_⟩
    have := gram_thr_opposite p j b
    rw [← Finset.sum_coe_sort] at this
    exact this

end MainSigned

section Unsigned

/-! ### Ordinary coordinate permutations: the bound `m ≤ d` -/

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- A breakpoint strictly below every coordinate value. -/
noncomputable def lowThr (p : ι → Fin d → ℝ) : ℝ := -1 - ∑ q : ι × Fin d, |p q.1 q.2|

/-- The breakpoints for ordinary permutations: all coordinate values and `lowThr p`. -/
noncomputable def thrSetU (p : ι → Fin d → ℝ) : Finset ℝ :=
  insert (lowThr p) (Finset.univ.image fun q : ι × Fin d => p q.1 q.2)

/-- The threshold matrix `(S_t)_{j,x} = 1_{x_j > t}`. -/
noncomputable def thrU (p : ι → Fin d → ℝ) (t : ℝ) : Matrix (Fin d) ι ℝ :=
  Matrix.of fun j i => if t < p i j then 1 else 0

lemma lowThr_lt (p : ι → Fin d → ℝ) (i : ι) (j : Fin d) : lowThr p < p i j := by
  unfold lowThr
  have h1 : |p i j| ≤ ∑ q : ι × Fin d, |p q.1 q.2| :=
    Finset.single_le_sum (f := fun q : ι × Fin d => |p q.1 q.2|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (i, j))
  have h2 := neg_abs_le (p i j)
  linarith

lemma min_thrSetU (p : ι → Fin d → ℝ) :
    (thrSetU p).min' ⟨_, Finset.mem_insert_self _ _⟩ = lowThr p := by
  apply le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
  apply Finset.le_min'
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at ht
  rcases ht with rfl | ⟨q, rfl⟩
  · exact le_rfl
  · exact (lowThr_lt p q.1 q.2).le

lemma mem_thrSetU (p : ι → Fin d → ℝ) (i : ι) (j : Fin d) : p i j ∈ thrSetU p := by
  simp only [thrSetU, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inr ⟨(i, j), rfl⟩

lemma gram_thrU_entry (p : ι → Fin d → ℝ) (i i' : ι) :
    (∑ t ∈ thrSetU p, wt (thrSetU p) t • ((thrU p t)ᵀ * thrU p t)) i i' =
      ∑ j, (min (p i j) (p i' j) - lowThr p) := by
  set S := thrSetU p
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, mul_apply, transpose_apply, thrU, of_apply, smul_eq_mul,
    ind_mul_ind, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hmem : min (p i j) (p i' j) ∈ S := by
    rcases min_choice (p i j) (p i' j) with h | h <;> rw [h]
    · exact mem_thrSetU p i j
    · exact mem_thrSetU p i' j
  rw [sum_wt_indicator S ⟨_, Finset.mem_insert_self _ _⟩ hmem, min_thrSetU]

lemma common_kernel_thrU [DecidableEq ι] (p : ι → Fin d → ℝ) (hd : 0 < d)
    (hequi : ∀ i j, i ≠ j → l1dist (p i) (p j) = 1) (v : ι → ℝ)
    (hv : ∀ t ∈ thrSetU p, thrU p t *ᵥ v = 0) : v = 0 := by
  -- the coordinate sum vanishes, from the lowest threshold
  have hsum : ∑ i, v i = 0 := by
    have := congrFun (hv (lowThr p) (Finset.mem_insert_self _ _)) ⟨0, hd⟩
    simpa [thrU, mulVec, dotProduct, lowThr_lt] using this
  set f : ι → ℝ := fun i => ∑ j, (p i j / 2 - lowThr p / 2)
  have hentry : ∀ i i', (∑ t ∈ thrSetU p, wt (thrSetU p) t • ((thrU p t)ᵀ * thrU p t)) i i' =
      f i + f i' - 1 / 2 + 1 / 2 * (1 : Matrix ι ι ℝ) i i' := by
    intro i i'
    rw [gram_thrU_entry]
    have hmin : ∀ j, min (p i j) (p i' j) - lowThr p =
        (p i j / 2 - lowThr p / 2) + (p i' j / 2 - lowThr p / 2) - |p i j - p i' j| / 2 := by
      intro j
      rcases le_total (p i j) (p i' j) with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
    simp only [hmin, Finset.sum_sub_distrib, Finset.sum_add_distrib, f]
    have hd' : ∑ j, |p i j - p i' j| / 2 = l1dist (p i) (p i') / 2 := by
      rw [l1dist]; simp only [div_eq_mul_inv, Finset.sum_mul]
    rw [hd']
    by_cases h : i = i'
    · subst h; simp [l1dist_self]
    · rw [hequi i i' h, one_apply_ne h]; ring
  have key : ∑ t ∈ thrSetU p, wt (thrSetU p) t * ((thrU p t *ᵥ v) ⬝ᵥ (thrU p t *ᵥ v)) =
      v ⬝ᵥ ((∑ t ∈ thrSetU p, wt (thrSetU p) t • ((thrU p t)ᵀ * thrU p t)) *ᵥ v) := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, dot_self_mulVec]
  have hquad : v ⬝ᵥ ((∑ t ∈ thrSetU p, wt (thrSetU p) t • ((thrU p t)ᵀ * thrU p t)) *ᵥ v) =
      1 / 2 * (v ⬝ᵥ v) := by
    simp only [dotProduct, mulVec, hentry]
    have : ∀ i, ∑ i', (f i + f i' - 1 / 2 + 1 / 2 * (1 : Matrix ι ι ℝ) i i') * v i' =
        f i * ∑ i', v i' + ∑ i', f i' * v i' - 1 / 2 * ∑ i', v i' + 1 / 2 * v i := by
      intro i
      simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.mul_sum, mul_assoc, one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [this, hsum, mul_zero, zero_add, sub_zero, mul_add, Finset.sum_add_distrib,
      ← Finset.sum_mul, zero_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have h0 : ∑ t ∈ thrSetU p, wt (thrSetU p) t * ((thrU p t *ᵥ v) ⬝ᵥ (thrU p t *ᵥ v)) = 0 :=
    Finset.sum_eq_zero fun t ht => by rw [hv t ht]; simp
  rw [h0, hquad] at key
  have : v ⬝ᵥ v = 0 := by linarith
  exact dotProduct_self_eq_zero.mp this

/-- **Ordinary coordinate permutations** (`symmetry.md`, last part). If the symmetries are
ordinary (unsigned) coordinate permutations, then `m ≤ d`. -/
theorem kusner_l1_commuting_symmetry_unsigned (p : ι → Fin d → ℝ) (h2 : 2 ≤ Fintype.card ι)
    (hequi : ∀ i j, i ≠ j → l1dist (p i) (p j) = 1)
    (G : Set ((Fin d → ℝ) → Fin d → ℝ)) (hG : ∀ g ∈ G, IsCoordPerm g)
    (hpres : ∀ g ∈ G, ∀ i, ∃ j, g (p i) = p j)
    (htrans : ∀ i j, ∃ g ∈ G, g (p i) = p j)
    (hcomm : ∀ A B : Matrix ι ι ℝ, IsInvariantMatrix G p A → IsInvariantMatrix G p B →
      A * B = B * A) :
    Fintype.card ι ≤ d := by
  classical
  have hp := injective_of_equilateral p hequi
  obtain ⟨π, hπ, hinv, -⟩ :=
    exists_pointPerms p hp G (fun g hg => (hG g hg).isSignedCoordPerm) hpres
  have hτ : ∀ γ : G, ∃ τ : Equiv.Perm (Fin d), ∀ j x, γ.1 x (τ j) = x j := by
    intro γ
    obtain ⟨σ, hσ⟩ := hG γ.1 γ.2
    exact ⟨σ.symm, fun j x => by rw [hσ, Equiv.apply_symm_apply]⟩
  choose τ hτ using hτ
  have hcomm' : ∀ A B, IsInvSq π A → IsInvSq π B → A * B = B * A :=
    fun A B hA hB => hcomm A B (hinv A hA) (hinv B hB)
  have hthrI : ∀ t, IsInter π τ (thrU p t) := by
    intro t γ j i
    simp only [thrU, of_apply, hπ, hτ]
  obtain ⟨i₀, i₁, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h
      have := hequi i₀ i₁ hne
      simp [l1dist] at this
    · exact h
  let T : {t // t ∈ thrSetU p} → Matrix (Fin d) ι ℝ := fun t => thrU p t.1
  have hker : ∀ v, (∀ k, T k *ᵥ v = 0) → v = 0 := fun v hv =>
    common_kernel_thrU p hd hequi v (fun t ht => hv ⟨t, ht⟩)
  obtain ⟨L, -, -, hLinj⟩ := observation hcomm' T (fun k => hthrI k.1) hker
  simpa using card_le_of_injective hLinj

end Unsigned

section SufficientConditions

/-! ### The two sufficient conditions for the commutation hypothesis -/

variable {d : ℕ} {ι : Type*} [Fintype ι]

lemma IsInvSq.mul {Γ : Type*} {π : Γ → Equiv.Perm ι} {A B : Matrix ι ι ℝ} (hA : IsInvSq π A)
    (hB : IsInvSq π B) : IsInvSq π (A * B) := by
  intro γ i j
  simp only [mul_apply]
  rw [← Equiv.sum_comp (π γ)]
  simp [hA γ, hB γ]

/-- **Every pair can be interchanged.** If for every two points some symmetry interchanges them,
then all invariant matrices are symmetric and hence commute. -/
theorem commute_of_pair_swaps (p : ι → Fin d → ℝ) (hp : Function.Injective p)
    (G : Set ((Fin d → ℝ) → Fin d → ℝ)) (hG : ∀ g ∈ G, IsSignedCoordPerm g)
    (hpres : ∀ g ∈ G, ∀ i, ∃ j, g (p i) = p j)
    (hswap : ∀ i j, ∃ g ∈ G, g (p i) = p j ∧ g (p j) = p i) :
    ∀ A B : Matrix ι ι ℝ, IsInvariantMatrix G p A → IsInvariantMatrix G p B →
      A * B = B * A := by
  obtain ⟨π, -, hinv, hinv'⟩ := exists_pointPerms p hp G hG hpres
  have hsymm : ∀ A, IsInvariantMatrix G p A → ∀ i j, A j i = A i j := by
    intro A hA i j
    obtain ⟨g, hg, h1, h2⟩ := hswap i j
    exact hA g hg i j j i h1 h2
  intro A B hA hB
  have hAB : IsInvariantMatrix G p (A * B) := hinv _ ((hinv' A hA).mul (hinv' B hB))
  ext i j
  rw [← hsymm _ hAB i j]
  simp only [mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hsymm A hA, hsymm B hB, mul_comm]

/-- **Transitive abelian action.** If the symmetries commute with one another on the points
(so the permutation group they induce on the points is abelian) and act transitively on the
points, then all invariant matrices commute. -/
theorem commute_of_commuting_transitive (p : ι → Fin d → ℝ) (hp : Function.Injective p)
    (G : Set ((Fin d → ℝ) → Fin d → ℝ)) (hG : ∀ g ∈ G, IsSignedCoordPerm g)
    (hpres : ∀ g ∈ G, ∀ i, ∃ j, g (p i) = p j)
    (htrans : ∀ i j, ∃ g ∈ G, g (p i) = p j)
    (hab : ∀ g ∈ G, ∀ h ∈ G, ∀ i, g (h (p i)) = h (g (p i))) :
    ∀ A B : Matrix ι ι ℝ, IsInvariantMatrix G p A → IsInvariantMatrix G p B →
      A * B = B * A := by
  classical
  obtain ⟨π, hπ, -, hinv'⟩ := exists_pointPerms p hp G hG hpres
  have hπc : ∀ γ δ i, π γ (π δ i) = π δ (π γ i) := by
    intro γ δ i
    apply hp
    rw [hπ, hπ, hπ, hπ, hab γ.1 γ.2 δ.1 δ.2]
  have htr : ∀ i j, ∃ γ, π γ i = j := by
    intro i j
    obtain ⟨g, hg, h⟩ := htrans i j
    exact ⟨⟨g, hg⟩, hp (by rw [hπ]; exact h)⟩
  -- two of the permutations agreeing at one point agree everywhere
  have hagree : ∀ γ₁ γ₂ w, π γ₁ w = π γ₂ w → ∀ v, π γ₁ v = π γ₂ v := by
    intro γ₁ γ₂ w hw v
    obtain ⟨δ, rfl⟩ := htr w v
    rw [hπc γ₁ δ, hπc γ₂ δ, hw]
  intro A B hA hB
  have hA' := hinv' A hA
  have hB' := hinv' B hB
  -- `A w (π γ w)` does not depend on `w`
  have hconst : ∀ γ w x, A w (π γ w) = A x (π γ x) := by
    intro γ w x
    obtain ⟨δ, rfl⟩ := htr x w
    rw [hπc γ δ, hA' δ]
  ext x y
  choose γf hγf using htr x
  let φ : ι → ι := fun z => (π (γf z)).symm y
  have hφinj : Function.Injective φ := by
    intro z₁ z₂ h
    have h1 : π (γf z₁) (φ z₁) = y := by simp [φ]
    have h2 : π (γf z₂) (φ z₂) = y := by simp [φ]
    rw [h] at h1
    have := hagree (γf z₁) (γf z₂) (φ z₂) (h1.trans h2.symm) x
    rw [hγf, hγf] at this
    exact this
  let e : ι ≃ ι := Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hφinj)
  simp only [mul_apply]
  rw [← Equiv.sum_comp e (fun w => B x w * A w y)]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hy : π (γf z) (φ z) = y := by simp [φ]
  have e1 : B x (φ z) = B z y := by
    rw [← hB' (γf z) x (φ z), hγf, hy]
  have e2 : A (φ z) y = A x z := by
    conv_lhs => rw [← hy]
    rw [hconst (γf z) (φ z) x, hγf]
  simp only [e, Equiv.ofBijective_apply]
  rw [e1, e2, mul_comm]

end SufficientConditions

section Corollaries

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- The sharp bound for a **transitive abelian action** by signed coordinate permutations
(here: any transitive set of signed coordinate permutations preserving the points whose
restrictions to the points commute pairwise, i.e. the induced permutation group is abelian). -/
theorem kusner_l1_transitive_abelian (p : ι → Fin d → ℝ) (h2 : 2 ≤ Fintype.card ι)
    (hequi : ∀ i j, i ≠ j → l1dist (p i) (p j) = 1)
    (G : Set ((Fin d → ℝ) → Fin d → ℝ)) (hG : ∀ g ∈ G, IsSignedCoordPerm g)
    (hpres : ∀ g ∈ G, ∀ i, ∃ j, g (p i) = p j)
    (htrans : ∀ i j, ∃ g ∈ G, g (p i) = p j)
    (hab : ∀ g ∈ G, ∀ h ∈ G, ∀ i, g (h (p i)) = h (g (p i))) :
    Fintype.card ι ≤ 2 * d ∧ (Fintype.card ι = 2 * d → Set.range p = crossPolytope d) :=
  kusner_l1_commuting_symmetry p h2 hequi G hG hpres htrans
    (commute_of_commuting_transitive p (injective_of_equilateral p hequi) G hG hpres htrans hab)

/-- The sharp bound when **every pair of points can be interchanged** by a signed coordinate
permutation preserving the points. -/
theorem kusner_l1_pair_swaps (p : ι → Fin d → ℝ) (h2 : 2 ≤ Fintype.card ι)
    (hequi : ∀ i j, i ≠ j → l1dist (p i) (p j) = 1)
    (G : Set ((Fin d → ℝ) → Fin d → ℝ)) (hG : ∀ g ∈ G, IsSignedCoordPerm g)
    (hpres : ∀ g ∈ G, ∀ i, ∃ j, g (p i) = p j)
    (hswap : ∀ i j, ∃ g ∈ G, g (p i) = p j ∧ g (p j) = p i) :
    Fintype.card ι ≤ 2 * d ∧ (Fintype.card ι = 2 * d → Set.range p = crossPolytope d) := by
  have hp := injective_of_equilateral p hequi
  refine kusner_l1_commuting_symmetry p h2 hequi G hG hpres ?_
    (commute_of_pair_swaps p hp G hG hpres hswap)
  intro i j
  obtain ⟨g, hg, h, -⟩ := hswap i j
  exact ⟨g, hg, h⟩

/-- The unsigned bound `m ≤ d` for a transitive abelian action by ordinary coordinate
permutations. -/
theorem kusner_l1_transitive_abelian_unsigned (p : ι → Fin d → ℝ) (h2 : 2 ≤ Fintype.card ι)
    (hequi : ∀ i j, i ≠ j → l1dist (p i) (p j) = 1)
    (G : Set ((Fin d → ℝ) → Fin d → ℝ)) (hG : ∀ g ∈ G, IsCoordPerm g)
    (hpres : ∀ g ∈ G, ∀ i, ∃ j, g (p i) = p j)
    (htrans : ∀ i j, ∃ g ∈ G, g (p i) = p j)
    (hab : ∀ g ∈ G, ∀ h ∈ G, ∀ i, g (h (p i)) = h (g (p i))) :
    Fintype.card ι ≤ d :=
  kusner_l1_commuting_symmetry_unsigned p h2 hequi G hG hpres htrans
    (commute_of_commuting_transitive p (injective_of_equilateral p hequi) G
      (fun g hg => (hG g hg).isSignedCoordPerm) hpres htrans hab)

/-- The centroid of the points. -/
noncomputable def centroid (q : ι → Fin d → ℝ) : Fin d → ℝ := (Fintype.card ι : ℝ)⁻¹ • ∑ i, q i

/-- The group form of the main theorem, with the centroid translated to zero as in the written
statement: `q` indexes the original points, and a subgroup `H` of permutations of `ℝ^d`, all of
them signed coordinate permutations, preserves the centred set and acts transitively on it. -/
theorem kusner_l1_commuting_symmetry_group (q : ι → Fin d → ℝ) (h2 : 2 ≤ Fintype.card ι)
    (hequi : ∀ i j, i ≠ j → l1dist (q i) (q j) = 1)
    (H : Subgroup (Equiv.Perm (Fin d → ℝ))) (hH : ∀ g ∈ H, IsSignedCoordPerm ⇑g)
    (hpres : ∀ g ∈ H, ∀ i, ∃ j, g (q i - centroid q) = q j - centroid q)
    (htrans : ∀ i j, ∃ g ∈ H, g (q i - centroid q) = q j - centroid q)
    (hcomm : ∀ A B : Matrix ι ι ℝ,
      IsInvariantMatrix {f | ∃ g ∈ H, ⇑g = f} (fun i => q i - centroid q) A →
      IsInvariantMatrix {f | ∃ g ∈ H, ⇑g = f} (fun i => q i - centroid q) B → A * B = B * A) :
    Fintype.card ι ≤ 2 * d ∧
      (Fintype.card ι = 2 * d → Set.range (fun i => q i - centroid q) = crossPolytope d) := by
  have hequi' : ∀ i j, i ≠ j → l1dist (q i - centroid q) (q j - centroid q) = 1 := by
    intro i j hij
    rw [← hequi i j hij]
    simp [l1dist]
  refine kusner_l1_commuting_symmetry (fun i => q i - centroid q) h2 hequi'
    {f | ∃ g ∈ H, ⇑g = f} ?_ ?_ ?_ hcomm
  · rintro f ⟨g, hg, rfl⟩; exact hH g hg
  · rintro f ⟨g, hg, rfl⟩; exact hpres g hg
  · intro i j
    obtain ⟨g, hg, h⟩ := htrans i j
    exact ⟨g, ⟨g, hg, rfl⟩, h⟩

end Corollaries

section Example

/-! ### The hypotheses are satisfiable

A sanity check that the hypotheses of the sufficient-condition theorems can all hold: the
two points `±e₀/2` of `ℝ¹` with `G = {id, -id}`. Here `m = 2 = 2d`, and the theorem's equality
case recovers the cross-polytope. -/

/-- The two points `±e₀/2` in `ℝ¹`. -/
noncomputable def exPts : Fin 2 → Fin 1 → ℝ := fun i => if i = 0 then fun _ => 1 / 2
  else fun _ => -(1 / 2)

/-- The symmetry set `{id, -id}`. -/
def exG : Set ((Fin 1 → ℝ) → Fin 1 → ℝ) := {id, fun x => -x}

theorem example_hypotheses_hold :
    2 ≤ Fintype.card (Fin 2) ∧
    (∀ i j, i ≠ j → l1dist (exPts i) (exPts j) = 1) ∧
    (∀ g ∈ exG, IsSignedCoordPerm g) ∧
    (∀ g ∈ exG, ∀ i, ∃ j, g (exPts i) = exPts j) ∧
    (∀ i j, ∃ g ∈ exG, g (exPts i) = exPts j) ∧
    (∀ g ∈ exG, ∀ h ∈ exG, ∀ i, g (h (exPts i)) = h (g (exPts i))) := by
  have hG : ∀ g ∈ exG, g = id ∨ g = fun x => -x := fun g hg => hg
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [l1dist, exPts] <;> norm_num
  · intro g hg
    rcases hG g hg with rfl | rfl
    · exact ⟨1, fun _ => 1, fun _ => Or.inl rfl, fun x k => by simp⟩
    · exact ⟨1, fun _ => -1, fun _ => Or.inr rfl, fun x k => by simp⟩
  · intro g hg i
    rcases hG g hg with rfl | rfl
    · exact ⟨i, rfl⟩
    · refine ⟨if i = 0 then 1 else 0, ?_⟩
      fin_cases i <;> funext k <;> simp [exPts]
  · intro i j
    by_cases hij : i = j
    · exact ⟨id, Or.inl rfl, by simp [hij]⟩
    · refine ⟨fun x => -x, Or.inr rfl, ?_⟩
      fin_cases i <;> fin_cases j <;> simp_all <;> funext k <;> simp [exPts]
  · intro g hg h hh i
    rcases hG g hg with rfl | rfl <;> rcases hG h hh with rfl | rfl <;> rfl

/-- Applying `kusner_l1_transitive_abelian` to the example: it meets the bound `m ≤ 2d` with
equality, and its point set is the cross-polytope. -/
theorem example_conclusion :
    Fintype.card (Fin 2) ≤ 2 * 1 ∧
      (Fintype.card (Fin 2) = 2 * 1 → Set.range exPts = crossPolytope 1) := by
  obtain ⟨h2, hequi, hG, hpres, htrans, hab⟩ := example_hypotheses_hold
  exact kusner_l1_transitive_abelian exPts h2 hequi exG hG hpres htrans hab

end Example

end KusnerL1Symmetry

