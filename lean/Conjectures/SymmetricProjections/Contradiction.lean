import Conjectures.SymmetricProjections.Simplex
import Conjectures.SymmetricProjections.Scalar
import Conjectures.SymmetricProjections.Variation
import Conjectures.SymmetricProjections.Tournament

/-!
# Orbits on pairs of vertices

An irreducible group that is transitive on the vertices of a regular simplex is transitive on the
ordered pairs of vertices, or it is transitive only on the unordered pairs (`exists_pairs`). The two
cases are described by the function `ε` in `Pairs`. This is Step 3 in Section 5 of the written
proof.
-/

set_option linter.unusedSectionVars false

open Set
open scoped RealInnerProductSpace

namespace SymmetricProjections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Simplex

variable {H : Subgroup (Q E)} {u : E} {x : ι → E} {s : ℝ} (hS : Simplex H u x s)
include hS

lemma inj : Function.Injective x := by
  intro i j hij
  by_contra h
  have h1 := hS.inner i j h
  rw [hij, real_inner_self_eq_norm_sq, hS.norm] at h1
  have := hS.lt
  norm_num at h1
  linarith

lemma inner_eq (i j : ι) : ⟪x i, x j⟫ = s + if i = j then 1 - s else 0 := by
  split_ifs with h
  · rw [h, real_inner_self_eq_norm_sq, hS.norm]; ring
  · rw [hS.inner i j h, add_zero]

lemma sum_inner_zero (z : E) : ∑ i, ⟪x i, z⟫ = 0 := by
  rw [← sum_inner, hS.sum, inner_zero_left]

/-- The inner product of a combination of the vertices with a vertex. -/
lemma inner_comb (ν : ι → ℝ) (i : ι) :
    ⟪∑ l, ν l • x l, x i⟫ = s * ∑ l, ν l + (1 - s) * ν i := by
  simp_rw [sum_inner, inner_smul_left, conj_trivial, hS.inner_eq, mul_add, mul_ite, mul_zero]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i, ← Finset.sum_mul]
  simp only [Finset.mem_univ, ite_true]
  ring

lemma comb_orth (ν : ι → ℝ) : ⟪u, ∑ l, ν l • x l⟫ = 0 := by
  rw [inner_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [inner_smul_right, hS.orth, mul_zero]

/-- The vertices are a tight frame. -/
lemma frame {z : E} (hz : ⟪u, z⟫ = 0) : z = (1 - s)⁻¹ • ∑ l, ⟪x l, z⟫ • x l := by
  have h1 : (1 - s) ≠ 0 := by linarith [hS.lt]
  rw [← sub_eq_zero]
  refine hS.span _ ?_ fun i => ?_
  · rw [inner_sub_right, inner_smul_right, hS.comb_orth, hz]; ring
  · rw [inner_sub_right, inner_smul_right, real_inner_comm (∑ l, ⟪x l, z⟫ • x l) (x i), hS.inner_comb,
      hS.sum_inner_zero]
    field_simp; ring

variable (hH : Irr H u)
include hH

/-- An invariant symmetric kernel is constant off the diagonal. -/
lemma kernel_const (hE : 3 ≤ Module.finrank ℝ E) {K : ι → ι → ℝ} (hK : ∀ i j, K i j = K j i)
    (hinv : ∀ (σ : Equiv.Perm ι), (∃ φ ∈ H, ∀ i, φ (x i) = x (σ i)) → ∀ i j,
      K (σ i) (σ j) = K i j) {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    K a b = K a c := by
  -- the operator defined by the kernel is a multiple of the identity
  let A : E →ₗ[ℝ] E := ∑ i, ∑ j, K i j • (innerSL ℝ (x j)).toLinearMap.smulRight (x i)
  have hA : ∀ z, A z = ∑ i, ∑ j, (K i j * ⟪x j, z⟫) • x i := by
    intro z
    simp only [A, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, smul_smul]
    rfl
  have hAi : ∀ z z', ⟪A z, z'⟫ = ∑ i, ∑ j, K i j * ⟪x j, z⟫ * ⟪x i, z'⟫ := by
    intro z z'
    rw [hA, sum_inner]
    simp_rw [sum_inner, inner_smul_left, conj_trivial]
  have hAsymm : ∀ z z', ⟪A z, z'⟫ = ⟪z, A z'⟫ := by
    intro z z'
    rw [real_inner_comm (A z') z, hAi, hAi, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hK]; ring
  have hAinv : ∀ φ ∈ H, ∀ z, A (φ z) = φ (A z) := by
    intro φ hφ z
    obtain ⟨σ, hσ⟩ := hS.act φ hφ
    rw [hA, hA, map_sum, ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hσ, ← hσ j, Q_inner, hinv σ ⟨φ, hφ, hσ⟩]
  have hAu : ∀ z, ⟪u, A z⟫ = 0 := by
    intro z
    rw [hA, inner_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [inner_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [inner_smul_right, hS.orth, mul_zero]
  obtain ⟨l, hl⟩ := hH.scalar hE hAsymm hAu hAinv
  -- evaluation on differences of vertices
  have hs := hS.lt
  have key : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      (1 - s) * (K a a - K a b - K c a + K c b) = l := by
    intro a b c hab hac hbc
    have h1 : ⟪A (x a - x b), x a - x c⟫ = l * (1 - s) := by
      rw [hl _ (by rw [inner_sub_right, hS.orth, hS.orth, sub_zero]), inner_smul_left,
        inner_sub_left, inner_sub_right, inner_sub_right, hS.inner_eq, hS.inner a c hac,
        hS.inner b a hab.symm, hS.inner b c hbc, ite_eq_left rfl, conj_trivial]
      ring
    have h2 : ∀ i j k, ⟪x k, x i - x j⟫ =
        (1 - s) * ((if k = i then 1 else 0) - if k = j then 1 else 0) := by
      intro i j k
      rw [inner_sub_right, hS.inner_eq, hS.inner_eq]
      split_ifs <;> ring
    rw [hAi] at h1
    simp_rw [h2] at h1
    have h3 : ∑ i, ∑ j, K i j * ((1 - s) * ((if j = a then 1 else 0) - if j = b then 1 else 0)) *
        ((1 - s) * ((if i = a then 1 else 0) - if i = c then 1 else 0)) =
        (1 - s) * (1 - s) * (K a a - K a b - K c a + K c b) := by
      have h4 : ∀ i, ∑ j, K i j * ((1 - s) * ((if j = a then 1 else 0) - if j = b then 1 else 0)) *
          ((1 - s) * ((if i = a then 1 else 0) - if i = c then 1 else 0)) =
          (1 - s) * (1 - s) * ((if i = a then 1 else 0) - if i = c then 1 else 0) *
            (K i a - K i b) := by
        intro i
        rw [← Finset.sum_mul]
        have : ∑ j, K i j * ((1 - s) * ((if j = a then 1 else 0) - if j = b then 1 else 0)) =
            (1 - s) * (K i a - K i b) := by
          simp_rw [mul_left_comm (K i _), ← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq' Finset.univ, Finset.mem_univ, ite_true]
          ring
        rw [this]; ring
      simp_rw [h4, mul_assoc, ← Finset.mul_sum, sub_mul, ite_mul, one_mul, zero_mul,
        Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ, Finset.mem_univ, ite_true]
      ring
    rw [h3] at h1
    have h5 : (1 - s) ≠ 0 := by linarith
    refine mul_left_cancel₀ h5 ?_
    linarith
  have diag : ∀ a b, K a a = K b b := by
    intro a b
    obtain ⟨φ, hφ, h1⟩ := hS.trans a b
    obtain ⟨σ, hσ⟩ := hS.act φ hφ
    have h2 : σ a = b := hS.inj (by rw [← hσ, h1])
    rw [← hinv σ ⟨φ, hφ, hσ⟩ a a, h2]
  have k1 := key b a c hab.symm hbc hac
  have k2 := key c a b hac.symm hbc.symm hab
  have h5 : 0 < (1 - s) := by linarith
  have k3 := mul_left_cancel₀ h5.ne' (k1.trans k2.symm)
  have := diag b c
  have := hK a b
  have := hK a c
  have := hK b c
  linarith

/-- The group is transitive on the unordered pairs of vertices. -/
lemma pair_trans (hE : 3 ≤ Module.finrank ℝ E) {a b c d : ι} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ φ ∈ H, (φ (x a) = x c ∧ φ (x b) = x d) ∨ (φ (x a) = x d ∧ φ (x b) = x c) := by
  classical
  let K : ι → ι → ℝ := fun c d => if ∃ φ ∈ H,
    (φ (x a) = x c ∧ φ (x b) = x d) ∨ (φ (x a) = x d ∧ φ (x b) = x c) then 1 else 0
  have hK : ∀ i j, K i j = K j i := by
    intro i j
    refine if_congr ⟨?_, ?_⟩ rfl rfl <;> rintro ⟨φ, hφ, h⟩ <;> exact ⟨φ, hφ, h.symm⟩
  have hinv : ∀ (σ : Equiv.Perm ι), (∃ φ ∈ H, ∀ i, φ (x i) = x (σ i)) → ∀ i j,
      K (σ i) (σ j) = K i j := by
    rintro σ ⟨ψ, hψ, hσ⟩ i j
    refine if_congr ⟨?_, ?_⟩ rfl rfl <;> rintro ⟨φ, hφ, h⟩
    · refine ⟨ψ⁻¹ * φ, H.mul_mem (H.inv_mem hψ) hφ, ?_⟩
      simp only [Q_mul]
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, ← hσ, ← hσ, Q_inv_apply, Q_inv_apply]
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · refine ⟨ψ * φ, H.mul_mem hψ hφ, ?_⟩
      simp only [Q_mul]
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, hσ, hσ]
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
  have hconst := fun {a b c} => hS.kernel_const hH hE hK hinv (a := a) (b := b) (c := c)
  have h1 : K a b = 1 := ite_eq_left ⟨1, H.one_mem, Or.inl ⟨Q_one _, Q_one _⟩⟩
  have h2 : K c d = 1 := by
    rcases eq_or_ne a c with rfl | hac
    · rcases eq_or_ne b d with rfl | hbd
      · exact h1
      · rw [← hconst hab hcd hbd, h1]
    · rcases eq_or_ne a d with rfl | had
      · rcases eq_or_ne b c with rfl | hbc
        · rw [hK]; exact h1
        · rw [hK c a, ← hconst hab hac hbc, h1]
      · have h3 : K a c = 1 := by
          rcases eq_or_ne b c with rfl | hbc
          · exact h1
          · rw [← hconst hab hac hbc, h1]
        rw [← hconst hac.symm hcd had, hK, h3]
  by_contra hcon
  have : K c d = 0 := ite_eq_right hcon
  rw [this] at h2
  norm_num at h2

end Simplex

/-- The orientation of the pairs of vertices. In the first case the group is transitive on the
ordered pairs. In the second case it preserves a tournament. -/
structure Pairs (H : Subgroup (Q E)) (x : ι → E) (ε : ι → ι → ℝ) : Prop where
  anti : ∀ i l, ε i l = -ε l i
  inv : ∀ φ ∈ H, ∀ σ : Equiv.Perm ι, (∀ i, φ (x i) = x (σ i)) → ∀ i j, ε (σ i) (σ j) = ε i j
  trans : ∀ i j l, i ≠ j → i ≠ l → ε i j = ε i l → ∃ φ ∈ H, φ (x i) = x i ∧ φ (x j) = x l
  alt : (∀ i l, ε i l = 0) ∨ Tour ε

/-- The row sums of an invariant antisymmetric function are zero. -/
lemma row_sum {ε : ι → ι → ℝ} (h1 : ∀ i l, ε i l = -ε l i)
    (h2 : ∀ i j, ∃ σ : Equiv.Perm ι, σ i = j ∧ ∀ l, ε j (σ l) = ε i l) (i : ι) :
    ∑ l, ε i l = 0 := by
  have h3 : ∀ j, ∑ l, ε j l = ∑ l, ε i l := by
    intro j
    obtain ⟨σ, -, h⟩ := h2 i j
    rw [← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun l _ => h l
  have h4 : ∑ j, ∑ l, ε j l = 0 := by
    have : ∑ j, ∑ l, ε j l = -∑ j, ∑ l, ε j l := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => h1 l j
    linarith
  simp_rw [h3] at h4
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h4
  exact (mul_eq_zero.1 h4).resolve_left (by
    have : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
    positivity)

namespace Simplex

variable {H : Subgroup (Q E)} {u : E} {x : ι → E} {s : ℝ} (hS : Simplex H u x s)
include hS

lemma exists_pairs (hH : Irr H u) (hE : 3 ≤ Module.finrank ℝ E) : ∃ ε, Pairs H x ε := by
  classical
  have hperm : ∀ {φ : Q E} {σ : Equiv.Perm ι}, (∀ i, φ (x i) = x (σ i)) →
      ∀ {i j}, φ (x i) = x j → σ i = j := by
    intro φ σ h i j h1
    exact hS.inj (by rw [← h, h1])
  obtain ⟨a, b, hab⟩ : ∃ a b : ι, a ≠ b := by
    have := hS.card
    exact Fintype.one_lt_card_iff.1 (by omega)
  by_cases hsw : ∃ φ ∈ H, φ (x a) = x b ∧ φ (x b) = x a
  · -- a symmetry that exchanges two vertices
    obtain ⟨θ, hθ, h1, h2⟩ := hsw
    have ord : ∀ c d, c ≠ d → ∃ φ ∈ H, φ (x a) = x c ∧ φ (x b) = x d := by
      intro c d hcd
      obtain ⟨φ, hφ, h | h⟩ := hS.pair_trans hH hE hab hcd
      · exact ⟨φ, hφ, h⟩
      · exact ⟨φ * θ, H.mul_mem hφ hθ, by rw [Q_mul, h1, h.2], by rw [Q_mul, h2, h.1]⟩
    refine ⟨fun _ _ => 0, by simp, by simp, fun i j l hij hil _ => ?_, Or.inl fun _ _ => rfl⟩
    obtain ⟨φ, hφ, h3, h4⟩ := ord i j hij
    obtain ⟨ψ, hψ, h5, h6⟩ := ord i l hil
    exact ⟨ψ * φ⁻¹, H.mul_mem hψ (H.inv_mem hφ), by rw [Q_mul, ← h3, Q_inv_apply, h5, h3],
      by rw [Q_mul, ← h4, Q_inv_apply, h6]⟩
  · -- the group preserves an orientation
    let R : ι → ι → Prop := fun c d => ∃ φ ∈ H, φ (x a) = x c ∧ φ (x b) = x d
    have hRirr : ∀ c, ¬ R c c := by
      rintro c ⟨φ, -, h1, h2⟩
      have := Q_inv_apply φ (x a)
      rw [h1, ← h2, Q_inv_apply] at this
      exact hab (hS.inj this).symm
    have hRasymm : ∀ c d, R c d → ¬ R d c := by
      rintro c d ⟨φ, hφ, h1, h2⟩ ⟨ψ, hψ, h3, h4⟩
      exact hsw ⟨φ⁻¹ * ψ, H.mul_mem (H.inv_mem hφ) hψ, by rw [Q_mul, h3, ← h2, Q_inv_apply],
        by rw [Q_mul, h4, ← h1, Q_inv_apply]⟩
    have hRtot : ∀ c d, c ≠ d → R c d ∨ R d c := by
      intro c d hcd
      obtain ⟨φ, hφ, h | h⟩ := hS.pair_trans hH hE hab hcd
      · exact Or.inl ⟨φ, hφ, h⟩
      · exact Or.inr ⟨φ, hφ, h⟩
    have hRinv : ∀ φ ∈ H, ∀ σ : Equiv.Perm ι, (∀ i, φ (x i) = x (σ i)) → ∀ i j,
        R (σ i) (σ j) ↔ R i j := by
      intro φ hφ σ hσ i j
      constructor
      · rintro ⟨ψ, hψ, h1, h2⟩
        exact ⟨φ⁻¹ * ψ, H.mul_mem (H.inv_mem hφ) hψ, by rw [Q_mul, h1, ← hσ, Q_inv_apply],
          by rw [Q_mul, h2, ← hσ, Q_inv_apply]⟩
      · rintro ⟨ψ, hψ, h1, h2⟩
        exact ⟨φ * ψ, H.mul_mem hφ hψ, by rw [Q_mul, h1, hσ], by rw [Q_mul, h2, hσ]⟩
    let ε : ι → ι → ℝ := fun i j => if R i j then 1 else if R j i then -1 else 0
    have e1 : ∀ {i j}, R i j → ε i j = 1 := fun h => ite_eq_left h
    have e2 : ∀ {i j}, R j i → ε i j = -1 := fun {i j} h => by
      change (if R i j then _ else _) = _
      rw [ite_eq_right (hRasymm _ _ h), ite_eq_left h]
    have e0 : ∀ i, ε i i = 0 := fun i => by
      change (if R i i then _ else _) = _
      rw [ite_eq_right (hRirr i), ite_eq_right (hRirr i)]
    have hval : ∀ i l, i ≠ l → ε i l = 1 ∨ ε i l = -1 := fun i l h =>
      (hRtot i l h).imp e1 e2
    have hanti : ∀ i l, ε i l = -ε l i := by
      intro i l
      rcases eq_or_ne i l with rfl | h
      · rw [e0, neg_zero]
      · rcases hRtot i l h with h1 | h1
        · rw [e1 h1, e2 h1, neg_neg]
        · rw [e1 h1, e2 h1]
    have hεR : ∀ {i l}, ε i l = 1 → R i l := by
      intro i l h
      by_contra hR
      change (if R i l then (1 : ℝ) else if R l i then -1 else 0) = 1 at h
      rw [ite_eq_right hR] at h
      split_ifs at h <;> norm_num at h
    have hinv : ∀ φ ∈ H, ∀ σ : Equiv.Perm ι, (∀ i, φ (x i) = x (σ i)) → ∀ i j,
        ε (σ i) (σ j) = ε i j := by
      intro φ hφ σ hσ i j
      change (if R (σ i) (σ j) then (1 : ℝ) else if R (σ j) (σ i) then -1 else 0) = _
      rw [if_congr (hRinv φ hφ σ hσ i j) rfl (if_congr (hRinv φ hφ σ hσ j i) rfl rfl)]
    have hRtrans : ∀ {i j k l}, R i j → R k l → ∃ φ ∈ H, φ (x i) = x k ∧ φ (x j) = x l := by
      rintro i j k l ⟨φ, hφ, h1, h2⟩ ⟨ψ, hψ, h3, h4⟩
      exact ⟨ψ * φ⁻¹, H.mul_mem hψ (H.inv_mem hφ), by rw [Q_mul, ← h1, Q_inv_apply, h3],
        by rw [Q_mul, ← h2, Q_inv_apply, h4]⟩
    have htrans : ∀ i j l, i ≠ j → i ≠ l → ε i j = ε i l →
        ∃ φ ∈ H, φ (x i) = x i ∧ φ (x j) = x l := by
      intro i j l hij hil h
      rcases hRtot i j hij with h1 | h1
      · rw [e1 h1] at h
        exact hRtrans h1 (hεR h.symm)
      · rw [e2 h1] at h
        have h2 : R l i := hεR (by rw [hanti, ← h, neg_neg])
        obtain ⟨φ, hφ, h3, h4⟩ := hRtrans h1 h2
        exact ⟨φ, hφ, h4, h3⟩
    -- the number of edges
    have hrow : ∀ i, ∑ l, ε i l = 0 := row_sum hanti fun i j => by
      obtain ⟨φ, hφ, h1⟩ := hS.trans i j
      obtain ⟨σ, hσ⟩ := hS.act φ hφ
      have h2 := hperm hσ h1
      exact ⟨σ, h2, fun l => by rw [← h2]; exact hinv φ hφ σ hσ i l⟩
    set Out : ι → Finset ι := fun j => Finset.univ.filter fun l => ε j l = 1
    set In : ι → Finset ι := fun j => Finset.univ.filter fun l => ε l j = 1
    have hdisj : ∀ j, Disjoint (Out j) (In j) := fun j => by
      rw [Finset.disjoint_filter]
      intro l _ h1 h2
      rw [hanti, h2] at h1; norm_num at h1
    have hunion : ∀ j, Out j ∪ In j = Finset.univ.erase j := by
      intro j
      ext l
      simp only [Out, In, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true]
      constructor
      · rintro (h | h) rfl <;> rw [e0] at h <;> norm_num at h
      · intro h
        rcases hval j l h.symm with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (by rw [hanti, h1, neg_neg])
    have hcards : ∀ j, (Out j).card + (In j).card + 1 = Fintype.card ι := by
      intro j
      rw [← Finset.card_union_of_disjoint (hdisj j), hunion,
        Finset.card_erase_add_one (Finset.mem_univ j), Finset.card_univ]
    have heq : ∀ j, (Out j).card = (In j).card := by
      intro j
      have h1 := hrow j
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), e0, zero_add, ← hunion,
        Finset.sum_union (hdisj j), Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) (s₂ := Out j)
          (fun l hl => (Finset.mem_filter.1 hl).2),
        Finset.sum_congr rfl (g := fun _ => (-1 : ℝ)) (s₂ := In j)
          (fun l hl => by rw [hanti, (Finset.mem_filter.1 hl).2])] at h1
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg] at h1
      exact_mod_cast (by linarith : ((Out j).card : ℝ) = (In j).card)
    -- two vertices cannot be exchanged
    have hne2 : ∀ j, (Out j).card ≠ 2 := by
      intro j h2
      obtain ⟨c, d, hcd, hO⟩ := Finset.card_eq_two.1 h2
      have hc : ε j c = 1 := (Finset.mem_filter.1 (by rw [hO]; simp : c ∈ Out j)).2
      have hd : ε j d = 1 := (Finset.mem_filter.1 (by rw [hO]; simp : d ∈ Out j)).2
      have hjc : j ≠ c := by rintro rfl; rw [e0] at hc; norm_num at hc
      have hjd : j ≠ d := by rintro rfl; rw [e0] at hd; norm_num at hd
      obtain ⟨φ, hφ, h3, h4⟩ := htrans j c d hjc hjd (hc.trans hd.symm)
      obtain ⟨σ, hσ⟩ := hS.act φ hφ
      have s1 := hperm hσ h3
      have s2 := hperm hσ h4
      have s3 : σ d ∈ Out j := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        nth_rw 1 [← s1]
        rw [hinv φ hφ σ hσ, hd]
      rw [hO, Finset.mem_insert, Finset.mem_singleton] at s3
      have s4 : σ d = c := s3.resolve_right fun h => hcd (σ.injective (s2.trans h.symm))
      have s5 := hinv φ hφ σ hσ c d
      rw [s2, s4, hanti] at s5
      rcases hval c d hcd with h6 | h6 <;> rw [h6] at s5 <;> norm_num at s5
    have hc4 := hS.card
    have hout : ∀ j, 2 < (Out j).card := fun j => by
      have := hcards j; have := heq j; have := hne2 j; omega
    exact ⟨ε, hanti, hinv, htrans, Or.inr ⟨hval, fun j => by
      have := hout j; rw [heq j] at this; exact this, hout⟩⟩

end Simplex

end SymmetricProjections
