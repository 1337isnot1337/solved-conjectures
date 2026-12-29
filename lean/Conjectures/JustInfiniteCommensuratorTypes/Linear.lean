import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.Topology.Instances.Matrix

/-!
# Linear groups over local fields

If `K` is a nonarchimedean local field with residue characteristic `p`, then `GL_n(K)` has a
neighbourhood of 1 in which every element `g` satisfies `g ^ (p ^ k) → 1`.  So compact subgroups of
`GL_n(K)`, and in particular the groups of Lie type, are virtually pro-`p`.
-/

namespace JustInfiniteCommensuratorTypes

open Topology Filter ValuativeRel IsNonarchimedeanLocalField

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The power `𝓂 ^ k` of the maximal ideal, as an additive subgroup of `K`. -/
noncomputable def ballK (k : ℕ) : AddSubgroup K :=
  (𝓂[K] ^ k : Ideal 𝒪[K]).toAddSubgroup.map (algebraMap 𝒪[K] K).toAddMonoidHom

variable {K}

theorem mul_mem_ballK {j k : ℕ} {x y : K} (hx : x ∈ ballK K j) (hy : y ∈ ballK K k) :
    x * y ∈ ballK K (j + k) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a * b, by rw [pow_add]; exact Ideal.mul_mem_mul ha hb, rfl⟩

theorem ballK_succ_le (k : ℕ) : ballK K (k + 1) ≤ ballK K k := by
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨a, Ideal.pow_le_pow_right (Nat.le_succ k) ha, rfl⟩

theorem isOpen_ballK_one : IsOpen (ballK K 1 : Set K) := by
  have h1 : IsOpen ((𝓂[K] ^ 1 : Ideal 𝒪[K]) : Set 𝒪[K]) := IsLocalRing.isOpen_maximalIdeal_pow _ 1
  have h2 : IsOpen (𝒪[K] : Set K) := (valuation K).isOpen_integer
  exact h2.isOpenMap_subtype_val _ h1

/-- The sets `ballK K k` are arbitrarily small. -/
theorem exists_ballK_subset {U : Set K} (hU : U ∈ 𝓝 (0 : K)) : ∃ k, (ballK K k : Set K) ⊆ U := by
  have hV : ∀ k, IsClosed ((𝓂[K] ^ k : Ideal 𝒪[K]) : Set 𝒪[K]) := fun k =>
    IsNoetherianRing.isClosed_ideal _
  have hinf : (⨅ k : ℕ, 𝓂[K] ^ k) = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing _ (Ideal.IsPrime.ne_top inferInstance)
  obtain ⟨k, hk⟩ := exists_subset_nhds_of_isCompact'
    (V := fun k => ((𝓂[K] ^ k : Ideal 𝒪[K]) : Set 𝒪[K])) (U := Subtype.val ⁻¹' U)
    (directed_of_isDirected_le fun i j h => Ideal.pow_le_pow_right h)
    (fun k => (hV k).isCompact) hV (by
      have h0 : ⋂ k, ((𝓂[K] ^ k : Ideal 𝒪[K]) : Set 𝒪[K]) = {0} := by
        rw [← Submodule.coe_iInf, hinf]; rfl
      rw [h0, nhdsSet_singleton]
      exact continuous_subtype_val.continuousAt hU)
  refine ⟨k, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hk hx

variable (K) in
/-- The residue characteristic. -/
theorem exists_residue_prime : ∃ p : ℕ, p.Prime ∧ (p : K) ∈ ballK K 1 := by
  obtain ⟨p, hp⟩ := CharP.exists 𝓀[K]
  refine ⟨p, CharP.char_is_prime 𝓀[K] p, (p : 𝒪[K]), ?_, by simp⟩
  rw [pow_one]
  exact Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_natCast]; exact CharP.cast_eq_zero 𝓀[K] p)

section Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `A` is congruent to 1 modulo `𝓂 ^ k`. -/
def Near (k : ℕ) (A : Matrix n n K) : Prop := ∀ i j, (A - 1) i j ∈ ballK K k

omit [Fintype n] in
theorem near_one (k : ℕ) : Near k (1 : Matrix n n K) := fun i j => by
  rw [sub_self]; exact zero_mem _

omit [DecidableEq n] in
theorem mul_entry_mem {j k : ℕ} {A B : Matrix n n K} (hA : ∀ i i', A i i' ∈ ballK K j)
    (hB : ∀ i i', B i i' ∈ ballK K k) (i i' : n) : (A * B) i i' ∈ ballK K (j + k) := by
  rw [Matrix.mul_apply]
  exact sum_mem fun l _ => mul_mem_ballK (hA i l) (hB l i')

theorem Near.mul {k : ℕ} {A B : Matrix n n K} (hA : Near (k + 1) A) (hB : Near (k + 1) B) :
    Near (k + 1) (A * B) := by
  have h1 : A * B - 1 = (A - 1) * (B - 1) + (A - 1) + (B - 1) := by noncomm_ring
  intro i j
  rw [h1]
  refine add_mem (add_mem ?_ (hA i j)) (hB i j)
  have h2 : ∀ m, ballK K (k + 1 + m) ≤ ballK K (k + 1) := fun m => by
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact (ballK_succ_le _).trans ih
  exact h2 _ (mul_entry_mem hA hB i j)

theorem Near.pow {k : ℕ} {A : Matrix n n K} (hA : Near (k + 1) A) (m : ℕ) :
    Near (k + 1) (A ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact near_one _
  | succ m ih => rw [pow_succ]; exact ih.mul hA

/-- If `A ≡ 1` modulo `𝓂 ^ (k + 1)`, then `A ^ p ≡ 1` modulo `𝓂 ^ (k + 2)`. -/
theorem Near.pow_prime {p : ℕ} (hp : (p : K) ∈ ballK K 1) {k : ℕ} {A : Matrix n n K}
    (h1 : Near 1 A) (hA : Near (k + 1) A) : Near (k + 1 + 1) (A ^ p) := by
  intro i j
  rw [← mul_geom_sum]
  refine mul_entry_mem hA (fun i i' => ?_) i j
  have h2 : ∑ l ∈ Finset.range p, A ^ l = ∑ l ∈ Finset.range p, (A ^ l - 1) + (p : Matrix n n K) := by
    simp
  rw [h2, Matrix.add_apply, Matrix.sum_apply]
  refine add_mem (sum_mem fun l _ => h1.pow l i i') ?_
  rw [Matrix.natCast_apply]
  split_ifs
  · exact hp
  · simp [(ballK K 1).zero_mem]

theorem Near.pow_prime_pow {p : ℕ} (hp : (p : K) ∈ ballK K 1) {A : Matrix n n K} (h1 : Near 1 A)
    (k : ℕ) : Near (k + 1) (A ^ p ^ k) := by
  induction k with
  | zero => rwa [pow_zero, pow_one]
  | succ k ih =>
    rw [pow_succ, pow_mul]
    exact Near.pow_prime hp (h1.pow (k := 0) _) ih

theorem tendsto_pow {p : ℕ} (hp : (p : K) ∈ ballK K 1) {A : Matrix n n K} (h1 : Near 1 A) :
    Tendsto (fun k : ℕ => A ^ p ^ k) atTop (𝓝 1) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  intro U hU
  have hU' : (fun x : K => x + (1 : Matrix n n K) i j) ⁻¹' U ∈ 𝓝 (0 : K) :=
    (continuous_add_const _).continuousAt (by simpa using hU)
  obtain ⟨m, hm⟩ := exists_ballK_subset hU'
  have h2 : ∀ k ≥ m, ballK K k ≤ ballK K m := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact (ballK_succ_le _).trans ih
  refine mem_map.2 (mem_atTop_sets.2 ⟨m, fun k hk => ?_⟩)
  have h3 := hm (h2 (k + 1) (by omega) (h1.pow_prime_pow hp k i j))
  simpa using h3

theorem isOpen_near : IsOpen {A : Matrix n n K | Near 1 A} := by
  have : {A : Matrix n n K | Near 1 A} = ⋂ i, ⋂ j, (fun A => (A - 1) i j) ⁻¹' (ballK K 1) := by
    ext A; simp [Near]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_ballK_one.preimage (((continuous_id.sub continuous_const)).matrix_elem i j)

variable (K n) in
/-- Let `K` be a nonarchimedean local field with residue characteristic `p`.  The elements `g` of
some neighbourhood of 1 in `GL_n(K)` satisfy `g ^ (p ^ k) → 1`. -/
theorem exists_nhds_tendsto_pow : ∃ p : ℕ, p.Prime ∧ ∃ U ∈ 𝓝 (1 : GL n K), ∀ g ∈ U,
    Tendsto (fun k : ℕ => g ^ p ^ k) atTop (𝓝 1) := by
  obtain ⟨p, hp, hpK⟩ := exists_residue_prime K
  refine ⟨p, hp, {g | Near 1 g.val ∧ Near 1 (g⁻¹).val}, ?_, fun g ⟨h1, h2⟩ => ?_⟩
  · refine IsOpen.mem_nhds ?_ ⟨near_one 1, by rw [inv_one]; exact near_one 1⟩
    exact (isOpen_near.preimage Units.continuous_val).inter
      (isOpen_near.preimage Units.continuous_coe_inv)
  · refine Units.isEmbedding_embedProduct.isInducing.tendsto_nhds_iff.2 ?_
    refine Tendsto.prodMk_nhds ?_ ?_
    · refine (tendsto_pow hpK h1).congr fun k => ?_
      simp
    · refine (MulOpposite.continuous_op.tendsto _).comp ((tendsto_pow hpK h2).congr fun k => ?_)
      rw [← Units.val_pow_eq_pow_val, inv_pow]

end Matrix

end JustInfiniteCommensuratorTypes
