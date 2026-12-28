import Conjectures.WreathCycleIndex.Cycles
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Cycle numbers of a permutation

`cyc σ` is the sequence `(c_1, c_2, …)` of the numbers of `k`-cycles of a permutation `σ` of a finite
set, fixed points included. It is a finitely supported function on the positive integers. Two
permutations are conjugate exactly if their sequences agree, and then the number of conjugating
bijections is `z m = ∏ k, k ^ m_k * m_k!`.
-/

open Equiv Function Finset

noncomputable section

namespace WreathCycleIndex

attribute [local instance] Fintype.ofFinite

variable {N N' : Type*}

instance finite_cyc [Finite N] (σ : Perm N) : Finite (Cyc σ) := Quotient.finite _

instance (priority := high) fintypeCyc [Finite N] (σ : Perm N) : Fintype (Cyc σ) := Fintype.ofFinite _

theorem sameCycle_map {σ : Perm N} {σ' : Perm N'} (f : N ↪ N') (hf : ∀ x, f (σ x) = σ' (f x))
    (x : N) (n : ℤ) : f ((σ ^ n) x) = (σ' ^ n) (f x) := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ n ih => rw [add_comm, zpow_add, zpow_add, Perm.mul_apply, Perm.mul_apply, zpow_one, hf, ih,
      zpow_one]
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_add, Perm.mul_apply, Perm.mul_apply, zpow_neg_one,
      zpow_neg_one, Perm.eq_inv_iff_eq, ← hf, ← ih]
    exact congrArg f (σ.apply_symm_apply _)

theorem sameCycle_iff {σ : Perm N} {σ' : Perm N'} (f : N ↪ N') (hf : ∀ x, f (σ x) = σ' (f x))
    (x y : N) : σ'.SameCycle (f x) (f y) ↔ σ.SameCycle x y := by
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, f.injective (by rw [sameCycle_map f hf, hn])⟩
  · rintro ⟨n, rfl⟩; exact ⟨n, (sameCycle_map f hf x n).symm⟩

theorem cycSize_map {σ : Perm N} {σ' : Perm N'} (f : N ↪ N') (hf : ∀ x, f (σ x) = σ' (f x))
    (x : N) : cycSize σ' (f x) = cycSize σ x := by
  refine (Nat.card_congr (Equiv.ofBijective
    (fun y : {y // σ.SameCycle x y} => (⟨f y, (sameCycle_iff f hf _ _).2 y.2⟩ :
      {y // σ'.SameCycle (f x) y})) ⟨fun y y' h => ?_, ?_⟩)).symm
  · exact Subtype.ext (f.injective (congrArg Subtype.val h))
  · rintro ⟨_, n, rfl⟩
    exact ⟨⟨(σ ^ n) x, n, rfl⟩, Subtype.ext (sameCycle_map f hf x n)⟩

variable [Finite N] [Finite N']

/-- The length of a cycle. -/
def cycLen (σ : Perm N) : Cyc σ → ℕ+ :=
  Quotient.lift (fun x => ⟨cycSize σ x, cycSize_pos σ x⟩) (by
    rintro x _ ⟨n, rfl⟩
    refine PNat.eq ?_
    change Nat.card _ = Nat.card _
    simp only [Perm.sameCycle_zpow_left])

theorem cycLen_mk (σ : Perm N) (x : N) : (cycLen σ (Quotient.mk _ x) : ℕ) = cycSize σ x := rfl

/-- The cycle numbers of a permutation: `cyc σ k` is the number of `k`-cycles of `σ`, and fixed points
are `1`-cycles. -/
def cyc (σ : Perm N) : ℕ+ →₀ ℕ := ∑ c : Cyc σ, Finsupp.single (cycLen σ c) 1

theorem cyc_apply (σ : Perm N) (k : ℕ+) : cyc σ k = Nat.card {c : Cyc σ // cycLen σ c = k} := by
  classical
  rw [cyc, Finsupp.finsetSum_apply, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
  exact sum_congr (Finset.ext fun _ => by simp) fun c _ => by rw [Finsupp.single_apply]

/-- An equivariant injective map gives an injective map on cycles. -/
def cycMap {σ : Perm N} {σ' : Perm N'} (f : N ↪ N') (hf : ∀ x, f (σ x) = σ' (f x)) :
    Cyc σ ↪ Cyc σ' where
  toFun := Quotient.map f fun x y h => (sameCycle_iff f hf x y).2 h
  inj' c c' h := by
    induction c using Quotient.inductionOn with | _ x => ?_
    induction c' using Quotient.inductionOn with | _ y => ?_
    exact Quotient.sound ((sameCycle_iff f hf x y).1 (Quotient.exact h))

theorem cycLen_cycMap {σ : Perm N} {σ' : Perm N'} (f : N ↪ N') (hf : ∀ x, f (σ x) = σ' (f x))
    (c : Cyc σ) : cycLen σ' (cycMap f hf c) = cycLen σ c := by
  induction c using Quotient.inductionOn with | _ x => ?_
  exact PNat.eq (cycSize_map f hf x)

/-- Conjugate permutations have the same cycle numbers. -/
theorem cyc_conj {σ : Perm N} {σ' : Perm N'} (e : N ≃ N') (h : ∀ x, e (σ x) = σ' (e x)) :
    cyc σ = cyc σ' := by
  have hb : Bijective (cycMap e.toEmbedding h) := ⟨(cycMap _ _).injective, fun c => by
    induction c using Quotient.inductionOn with | _ y => ?_
    exact ⟨Quotient.mk _ (e.symm y), congrArg _ (e.apply_symm_apply y)⟩⟩
  rw [cyc, cyc, ← (Equiv.ofBijective _ hb).sum_comp]
  exact sum_congr rfl fun c _ => by rw [Equiv.ofBijective_apply, cycLen_cycMap]

/-- `|m| = ∑ k, k * m_k`. -/
def size (m : ℕ+ →₀ ℕ) : ℕ := m.sum fun k a => k * a

theorem size_add (m m' : ℕ+ →₀ ℕ) : size (m + m') = size m + size m' :=
  Finsupp.sum_add_index' (by simp) (by intros; ring)

theorem size_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ+ →₀ ℕ) :
    size (∑ i ∈ s, f i) = ∑ i ∈ s, size (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [size]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, size_add, ih]

theorem size_cyc (σ : Perm N) : size (cyc σ) = Nat.card N := by
  rw [cyc, size_sum, ← Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk (Perm.SameCycle.setoid σ))),
    Nat.card_sigma]
  refine sum_congr rfl fun c _ => ?_
  rw [size, Finsupp.sum_single_index (by simp), mul_one]
  induction c using Quotient.inductionOn with | _ x => ?_
  rw [cycLen_mk, cycSize]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun y =>
    ⟨fun h => Quotient.sound h.symm, fun h => (Quotient.exact h : σ.SameCycle y x).symm⟩)

/-! ### Comparison with Mathlib's cycle type -/

section CycleType

variable {N N' : Type*} [Fintype N] [DecidableEq N]

theorem cyc_of_ne_one (σ : Perm N) (k : ℕ+) (hk : k ≠ 1) :
    cyc σ k = σ.cycleType.count (k : ℕ) := by
  classical
  have hs : ∀ x, σ x ≠ x → cycSize σ x = #(σ.cycleOf x).support := by
    intro x hx
    rw [cycSize, ← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun y => by
      rw [Perm.mem_support_cycleOf_iff, and_iff_left (Perm.mem_support.2 hx)])
  have h1 : ∀ x, cycLen σ (Quotient.mk _ x) = k → σ x ≠ x := fun x hx h => by
    have h2 := Nat.dvd_one.1 ((pow_eq_iff σ x 1).1 (by simpa using h))
    exact hk (hx ▸ PNat.eq h2)
  rw [cyc_apply, Perm.cycleType_def, Multiset.count_map]
  change _ = #(σ.cycleFactorsFinset.filter fun a => (k : ℕ) = #a.support)
  rw [← Nat.card_eq_finsetCard]
  let F : Cyc σ → Perm N := Quotient.lift σ.cycleOf fun x y h => Perm.SameCycle.cycleOf_eq h
  have hF : ∀ c : {c : Cyc σ // cycLen σ c = k},
      F c ∈ σ.cycleFactorsFinset.filter fun a => (k : ℕ) = #a.support := by
    rintro ⟨c, hc⟩
    induction c using Quotient.inductionOn with | _ x => ?_
    rw [mem_filter]
    refine ⟨Perm.cycleOf_mem_cycleFactorsFinset_iff.2 (Perm.mem_support.2 (h1 x hc)), ?_⟩
    exact (congrArg PNat.val hc).symm.trans (hs x (h1 x hc))
  refine Nat.card_congr (Equiv.ofBijective (fun c => ⟨F c, hF c⟩) ⟨?_, ?_⟩)
  · rintro ⟨c, hc⟩ ⟨c', hc'⟩ h
    induction c using Quotient.inductionOn with | _ x => ?_
    induction c' using Quotient.inductionOn with | _ y => ?_
    have h' : σ.cycleOf x = σ.cycleOf y := congrArg Subtype.val h
    refine Subtype.ext (Quotient.sound ?_)
    have hy : y ∈ (σ.cycleOf x).support := by
      rw [h', Perm.mem_support_cycleOf_iff]
      exact ⟨Perm.SameCycle.refl _ _, Perm.mem_support.2 (h1 y hc')⟩
    exact (Perm.mem_support_cycleOf_iff.1 hy).1
  · rintro ⟨f, hf⟩
    rw [mem_filter] at hf
    obtain ⟨x, hx⟩ := (Perm.mem_cycleFactorsFinset_iff.1 hf.1).1.nonempty_support
    have hfx : f = σ.cycleOf x := Perm.cycle_is_cycleOf hx hf.1
    have hx' : σ x ≠ x := Perm.mem_support.1 (Perm.mem_cycleFactorsFinset_support_le hf.1 hx)
    refine ⟨⟨Quotient.mk _ x, PNat.eq ?_⟩, Subtype.ext hfx.symm⟩
    rw [cycLen_mk, hs x hx', ← hfx, ← hf.2]

theorem cycleType_toFinset (σ : Perm N) :
    σ.cycleType.toFinset = ((cyc σ).support.erase 1).map ⟨PNat.val, PNat.coe_injective⟩ := by
  ext n
  simp only [Multiset.mem_toFinset, mem_map, mem_erase, Finsupp.mem_support_iff,
    Function.Embedding.coeFn_mk]
  constructor
  · intro h
    have h2 := Perm.two_le_of_mem_cycleType h
    have hn : (⟨n, by omega⟩ : ℕ+) ≠ 1 := fun e => by
      have := congrArg PNat.val e
      change n = 1 at this
      omega
    refine ⟨⟨n, by omega⟩, ⟨hn, ?_⟩, rfl⟩
    rw [cyc_of_ne_one σ _ hn]
    exact (Multiset.count_pos.2 h).ne'
  · rintro ⟨k, ⟨hk, h⟩, rfl⟩
    rw [cyc_of_ne_one σ k hk] at h
    exact Multiset.count_ne_zero.1 h

theorem cyc_one (σ : Perm N) : cyc σ 1 = Fintype.card N - σ.cycleType.sum := by
  have h : Fintype.card N = cyc σ 1 + σ.cycleType.sum := by
    rw [← Nat.card_eq_fintype_card, ← size_cyc σ]
    conv_lhs => rw [← Finsupp.single_add_erase 1 (cyc σ)]
    rw [size_add, size, Finsupp.sum_single_index (by simp), PNat.one_coe, one_mul]
    congr 1
    rw [Finset.sum_multiset_count, cycleType_toFinset, sum_map, size, Finsupp.sum,
      Finsupp.support_erase]
    refine sum_congr rfl fun k hk => ?_
    have hk1 := (mem_erase.1 hk).1
    rw [Finsupp.erase_ne hk1, cyc_of_ne_one σ k hk1, smul_eq_mul, mul_comm]
    rfl
  omega

/-- `z_m = ∏ k, k ^ m_k * m_k!`. -/
def z (m : ℕ+ →₀ ℕ) : ℕ := m.prod fun k a => (k : ℕ) ^ a * a.factorial

omit [Fintype N] [DecidableEq N] in
theorem z_pos (m : ℕ+ →₀ ℕ) : 0 < z m :=
  prod_pos fun k _ => Nat.mul_pos (pow_pos k.pos _) (Nat.factorial_pos _)

theorem card_centralizer (σ : Perm N) : Nat.card (Subgroup.centralizer {σ}) = z (cyc σ) := by
  have h : z (cyc σ) = (cyc σ 1).factorial *
      ∏ k ∈ (cyc σ).support.erase 1, ((k : ℕ) ^ cyc σ k * (cyc σ k).factorial) := by
    rw [z, Finsupp.prod]
    by_cases h1 : (1 : ℕ+) ∈ (cyc σ).support
    · rw [← mul_prod_erase _ _ h1]; simp
    · rw [erase_eq_of_notMem h1, Finsupp.notMem_support_iff.1 h1]; simp
  rw [Perm.nat_card_centralizer, ← cyc_one, h, mul_assoc, prod_multiset_count, ← prod_mul_distrib,
    cycleType_toFinset, prod_map]
  congr 1
  refine prod_congr rfl fun k hk => ?_
  rw [cyc_of_ne_one σ k (mem_erase.1 hk).1]
  rfl

omit [Fintype N] in
theorem isConj_of_cyc_eq [Finite N] {σ τ : Perm N} (h : cyc σ = cyc τ) : IsConj σ τ := by
  cases nonempty_fintype N
  refine Perm.isConj_of_cycleType_eq (Multiset.ext.2 fun n => ?_)
  by_cases h0 : n = 0 ∨ n = 1
  · have : ∀ ρ : Perm N, ρ.cycleType.count n = 0 := fun ρ => Multiset.count_eq_zero.2 fun hn => by
      have := Perm.two_le_of_mem_cycleType hn
      omega
    rw [this, this]
  · have hn : (⟨n, by omega⟩ : ℕ+) ≠ 1 := fun e => by
      have := congrArg PNat.val e
      change n = 1 at this
      omega
    have h1 := cyc_of_ne_one σ _ hn
    have h2 := cyc_of_ne_one τ _ hn
    rw [h, h2] at h1
    exact h1.symm

end CycleType

/-- Permutations with the same cycle numbers are conjugate, also if they act on different sets. -/
theorem exists_conj {σ : Perm N} {τ : Perm N'} (h : cyc σ = cyc τ) :
    ∃ u : N ≃ N', ∀ a, u (σ a) = τ (u a) := by
  classical
  have hc : Nat.card N = Nat.card N' := by rw [← size_cyc σ, h, size_cyc]
  let e : N ≃ N' := (Finite.equivFin N).trans ((finCongr hc).trans (Finite.equivFin N').symm)
  have h1 : cyc σ = cyc ((e.trans τ).trans e.symm) := by
    rw [h]
    refine (cyc_conj e fun x => ?_).symm
    exact e.apply_symm_apply _
  obtain ⟨c, hc⟩ := isConj_iff.1 (isConj_of_cyc_eq h1)
  refine ⟨c.trans e, fun a => ?_⟩
  have h2 := congrArg (fun ρ : Perm N => ρ (c a)) hc
  have h3 : c⁻¹ (c a) = a := c.symm_apply_apply a
  simp only [Perm.mul_apply, h3, Equiv.trans_apply] at h2
  rw [Equiv.trans_apply, h2]
  exact e.apply_symm_apply _

/-- If `σ` and `τ` have the cycle numbers `m`, then there are exactly `z m` bijections that conjugate
`σ` to `τ`. -/
theorem card_conjugators {σ : Perm N} {τ : Perm N'} (h : cyc σ = cyc τ) :
    Nat.card {u : N ≃ N' // ∀ a, u (σ a) = τ (u a)} = z (cyc σ) := by
  classical
  obtain ⟨u₀, hu₀⟩ := exists_conj h
  rw [← card_centralizer]
  have hu₀' : ∀ b, u₀.symm (τ b) = σ (u₀.symm b) := fun b => by
    rw [Equiv.symm_apply_eq, hu₀, Equiv.apply_symm_apply]
  refine Nat.card_congr
    { toFun := fun u => ⟨u.1.trans u₀.symm, Subgroup.mem_centralizer_singleton_iff.2 ?_⟩
      invFun := fun c => ⟨(c.1 : N ≃ N).trans u₀, fun a => ?_⟩
      left_inv := fun u => Subtype.ext (Equiv.ext fun a => u₀.apply_symm_apply _)
      right_inv := fun c => Subtype.ext (Equiv.ext fun a => u₀.symm_apply_apply _) }
  · ext a
    simp only [Perm.mul_apply, Equiv.trans_apply, u.2, hu₀']
  · have h2 := congrArg (fun ρ : Perm N => ρ a) (Subgroup.mem_centralizer_singleton_iff.1 c.2)
    simp only [Perm.mul_apply] at h2
    rw [Equiv.trans_apply, Equiv.trans_apply, ← hu₀, h2]

omit [Finite N] in
theorem sum_map_toMultiset (m : ℕ+ →₀ ℕ) :
    ((Finsupp.toMultiset m).map PNat.val).sum = size m := by
  induction m using Finsupp.induction_linear with
  | zero => simp [size]
  | add f g hf hg => rw [map_add, Multiset.map_add, Multiset.sum_add, hf, hg, size_add]
  | single k a =>
    rw [Finsupp.toMultiset_single, size, Finsupp.sum_single_index (by simp), Multiset.map_nsmul,
      Multiset.sum_nsmul, Multiset.map_singleton, Multiset.sum_singleton, smul_eq_mul, mul_comm]

/-- Every sequence `m` is the sequence of cycle numbers of a permutation of `|m|` points. -/
theorem exists_cyc_eq (m : ℕ+ →₀ ℕ) : ∃ σ : Perm (Fin (size m)), cyc σ = m := by
  classical
  let M : Multiset ℕ := (Finsupp.toMultiset (m.erase 1)).map PNat.val
  have hs : size m = m 1 + M.sum := by
    conv_lhs => rw [← Finsupp.single_add_erase 1 m]
    rw [size_add, sum_map_toMultiset]
    congr 1
    rw [size, Finsupp.sum_single_index (by simp), PNat.one_coe, one_mul]
  have hM : ∀ k : ℕ+, M.count (k : ℕ) = m.erase 1 k := fun k => by
    rw [← Finsupp.count_toMultiset]
    exact Multiset.count_map_eq_count' _ _ PNat.coe_injective k
  obtain ⟨σ, hσ⟩ := (Perm.exists_with_cycleType_iff (Fin (size m)) (m := M)).2
    ⟨by rw [Fintype.card_fin]; omega, fun a ha => by
      obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 ha
      have h1 : k ≠ 1 := by
        rintro rfl
        have := Multiset.count_pos.2 hk
        rw [Finsupp.count_toMultiset, Finsupp.erase_same] at this
        exact this.false
      have h2 := k.pos
      have h3 : (k : ℕ) ≠ 1 := fun h => h1 (PNat.eq h)
      change 2 ≤ (k : ℕ)
      omega⟩
  refine ⟨σ, Finsupp.ext fun k => ?_⟩
  by_cases hk : k = 1
  · rw [hk, cyc_one, hσ, Fintype.card_fin]
    omega
  · rw [cyc_of_ne_one σ k hk, hσ, hM, Finsupp.erase_ne hk]

end WreathCycleIndex
