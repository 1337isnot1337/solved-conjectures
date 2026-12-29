import Conjectures.HindmanStraussLargeness.Ideals
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.Real.Irrational

/-!
# Two signs for the returns of an irrational rotation

Each minimal left ideal on the positive integers contains idempotents whose returns to zero under an
irrational rotation come from a prescribed side. A set `H` whose changes are sparse has a constant
answer on each minimal left ideal, so the side may be chosen according to `H`. This gives a strongly
central set.
-/

open Filter

namespace HindmanStraussLargeness

open HindmanStraussDensityJ (mem_add)
open EssentialCrMatrixPreimages (star_mem distInt distInt_sub_lt)

attribute [local instance] Ultrafilter.add Ultrafilter.addSemigroup

/-! ### Limits modulo one -/

section Null

variable {S : Type*}

/-- The real function `φ` tends to zero modulo one along `q`. -/
def Null (q : Ultrafilter S) (φ : S → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → {x | ∃ m : ℤ, |φ x - m| < ε} ∈ q

theorem isClosed_null (φ : S → ℝ) : IsClosed {q : Ultrafilter S | Null q φ} := by
  simp only [Null, Set.ofPred_forall]
  exact isClosed_iInter fun ε => isClosed_iInter fun _ => ultrafilter_isClosed_basic _

variable [AddCommSemigroup S]

/-- Additive functions tend to zero modulo one along idempotents. -/
theorem null_of_idempotent {q : Ultrafilter S} (hq : q + q = q) {φ : S → ℝ}
    (hφ : ∀ x y, φ (x + y) = φ x + φ y) : Null q φ := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  obtain ⟨c, hc⟩ : ∃ c : Fin (N + 1),
      {x | ⌊((N + 1 : ℕ) : ℝ) * Int.fract (φ x)⌋ = (c : ℕ)} ∈ q := by
    refine Ultrafilter.eventually_exists_iff.1 (Eventually.of_forall fun x => ?_)
    have h0 : 0 ≤ ((N + 1 : ℕ) : ℝ) * Int.fract (φ x) :=
      mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _)
    have h1 : ((N + 1 : ℕ) : ℝ) * Int.fract (φ x) < (N + 1 : ℕ) :=
      mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one _)
    have h2 := Int.floor_nonneg.2 h0
    have h3 : ⌊((N + 1 : ℕ) : ℝ) * Int.fract (φ x)⌋ < ((N + 1 : ℕ) : ℤ) :=
      Int.floor_lt.2 (by exact_mod_cast h1)
    exact ⟨⟨⌊((N + 1 : ℕ) : ℝ) * Int.fract (φ x)⌋.toNat, by omega⟩, by
      simp only [Int.toNat_of_nonneg h2]⟩
  obtain ⟨x, hx, hx'⟩ := q.nonempty_of_mem (star_mem hq hc)
  refine mem_of_superset hx' fun y hy => ?_
  have h1 := distInt_sub_lt (Nat.succ_pos N) (a := φ x) (b := φ (x + y)) (hx.trans hy.symm)
  rw [hφ, add_sub_cancel_left] at h1
  refine ⟨round (φ y), (EssentialCrMatrixPreimages.distInt_eq _).symm.le.trans_lt (h1.trans ?_)⟩
  exact_mod_cast hN

theorem Null.add {q r : Ultrafilter S} {φ : S → ℝ} (hq : Null q φ) (hr : Null r φ)
    (hφ : ∀ x y, φ (x + y) = φ x + φ y) : Null (q + r) φ := by
  intro ε hε
  refine mem_add.2 (mem_of_superset (hq (ε / 2) (half_pos hε)) fun x ⟨m, hm⟩ => ?_)
  refine mem_of_superset (hr (ε / 2) (half_pos hε)) fun y ⟨n, hn⟩ => ⟨m + n, ?_⟩
  rw [hφ]
  push_cast
  calc |φ x + φ y - (m + n)| = |(φ x - m) + (φ y - n)| := by ring_nf
    _ ≤ |φ x - m| + |φ y - n| := abs_add_le _ _
    _ < ε := by linarith

end Null

/-! ### The two sides -/

/-- The positive integers `n` for which `θ n` lies, modulo one, at distance less than `1 / 4` from
zero on the side given by the sign `s`. -/
def sideSet (θ : ℝ) (s : ℤ) : Set ℕ+ :=
  {n | ∃ m : ℤ, 0 < s * (θ * (n : ℕ) - m) ∧ s * (θ * (n : ℕ) - m) < 1 / 4}

theorem exists_side {θ : ℝ} (hθ : Irrational θ) {s : ℤ} (hs : s = 1 ∨ s = -1) {ε : ℝ}
    (hε : 0 < ε) : ∃ (n : ℕ+) (m : ℤ), 0 < s * (θ * (n : ℕ) - m) ∧ s * (θ * (n : ℕ) - m) < ε := by
  have hs2 : (s : ℝ) * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hne : ∀ (n : ℕ+) (m : ℤ), θ * (n : ℕ) - m ≠ 0 := fun n m h =>
    ((hθ.mul_natCast n.ne_zero).ne_int m) (sub_eq_zero.1 h)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  obtain ⟨j, k, hk, -, h1⟩ := Real.exists_int_int_abs_mul_sub_le θ (Nat.succ_pos N)
  let n : ℕ+ := ⟨k.toNat, by omega⟩
  have hnk : ((n : ℕ) : ℝ) = k := by
    have : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk.le
    exact_mod_cast this
  have h2 : |θ * (n : ℕ) - j| < ε ∧ |θ * (n : ℕ) - j| ≤ 1 / 2 := by
    rw [hnk, mul_comm θ]
    have h3 : (1 : ℝ) / ((N.succ : ℕ) + 1) ≤ 1 / (N + 1) := by
      push_cast
      gcongr
      linarith
    have h4 : (1 : ℝ) / ((N.succ : ℕ) + 1) ≤ 1 / 2 := by
      push_cast
      gcongr
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      linarith
    exact ⟨h1.trans_lt (h3.trans_lt hN), h1.trans h4⟩
  have habs : |(s : ℝ) * (θ * (n : ℕ) - j)| = |θ * (n : ℕ) - j| := by
    rw [abs_mul]; rcases hs with rfl | rfl <;> simp
  have hs0 : (s : ℝ) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  rcases lt_or_gt_of_ne (mul_ne_zero hs0 (hne n j)) with h | h
  · -- go around the circle once
    rw [abs_of_neg h] at habs
    set δ := -((s : ℝ) * (θ * (n : ℕ) - j)) with hδ
    have hδ0 : 0 < δ := neg_pos.2 h
    have h3 : 2 ≤ 1 / δ := by
      rw [le_div_iff₀ hδ0]; rw [← habs] at h2; linarith [h2.2]
    have h4 : 1 ≤ ⌊1 / δ⌋₊ := Nat.le_floor (by push_cast; linarith)
    have h5 : (⌊1 / δ⌋₊ : ℝ) * δ ≤ 1 := by
      rw [← le_div_iff₀ hδ0]; exact Nat.floor_le (by positivity)
    have h6 : 1 < ((⌊1 / δ⌋₊ : ℝ) + 1) * δ := by
      rw [← div_lt_iff₀ hδ0]; exact Nat.lt_floor_add_one _
    let M : ℕ+ := ⟨⌊1 / δ⌋₊, h4⟩
    have h7 : (s : ℝ) * (θ * ((n * M : ℕ+) : ℕ) - ((⌊1 / δ⌋₊ * j - s : ℤ) : ℝ)) =
        1 - ⌊1 / δ⌋₊ * δ := by
      rw [PNat.mul_coe, show ((M : ℕ+) : ℕ) = ⌊1 / δ⌋₊ from rfl]
      push_cast
      have h8 : (⌊1 / δ⌋₊ : ℝ) * δ = -(⌊1 / δ⌋₊ * ((s : ℝ) * (θ * (n : ℕ) - j))) := by
        rw [hδ]; ring
      rw [h8]
      linear_combination hs2
    refine ⟨n * M, ⌊1 / δ⌋₊ * j - s, ?_, ?_⟩
    · refine lt_of_le_of_ne ?_ (mul_ne_zero hs0 (hne _ (⌊1 / δ⌋₊ * j - s))).symm
      rw [h7]; linarith
    · rw [h7]; rw [← habs] at h2; linarith [h2.1]
  · rw [abs_of_pos h] at habs
    exact ⟨n, j, h, habs ▸ h2.1⟩

/-- A shift that is small modulo one does not leave the open side. -/
theorem sideSet_mem_add {θ : ℝ} {s : ℤ} (hs : s = 1 ∨ s = -1) {z q : Ultrafilter ℕ+}
    (hz : sideSet θ s ∈ z) (hq : Null q fun n : ℕ+ => θ * (n : ℕ)) : sideSet θ s ∈ z + q := by
  refine mem_add.2 (mem_of_superset hz fun n ⟨m, h1, h2⟩ => ?_)
  refine mem_of_superset (hq _ (lt_min h1 (sub_pos.2 h2))) fun y ⟨k, hk⟩ => ⟨m + k, ?_⟩
  obtain ⟨h3, h4⟩ := lt_min_iff.1 hk
  have h5 : |(s : ℝ) * (θ * (y : ℕ) - k)| = |θ * (y : ℕ) - k| := by
    rw [abs_mul]; rcases hs with rfl | rfl <;> simp
  rw [← h5] at h3 h4
  have h6 : (s : ℝ) * (θ * ((n + y : ℕ+) : ℕ) - ((m + k : ℤ) : ℝ)) =
      s * (θ * (n : ℕ) - m) + s * (θ * (y : ℕ) - k) := by push_cast; ring
  rw [h6]
  constructor
  · linarith [(abs_lt.1 h3).1]
  · linarith [(abs_lt.1 h4).2]

/-- Each minimal left ideal contains an idempotent on either prescribed side of the rotation. -/
theorem exists_side_idempotent {θ : ℝ} (hθ : Irrational θ) {s : ℤ} (hs : s = 1 ∨ s = -1)
    {L : Set (Ultrafilter ℕ+)} (hL : IsMinimalLeftIdeal L) :
    ∃ p ∈ L, p + p = p ∧ sideSet θ s ∈ p := by
  have hadd : ∀ x y : ℕ+, θ * ((x + y : ℕ+) : ℕ) = θ * (x : ℕ) + θ * (y : ℕ) := fun x y => by
    push_cast; ring
  obtain ⟨q, hqL, hq⟩ := hL.exists_idempotent Ultrafilter.continuous_add_left
  choose n m h0 h1 using fun k : ℕ => exists_side hθ hs (Nat.one_div_pos_of_nat (n := k))
  let z : Ultrafilter ℕ+ := (hyperfilter ℕ).map n
  have hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in (hyperfilter ℕ : Filter ℕ),
      s * (θ * (n k : ℕ) - m k) < ε := fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine Nat.hyperfilter_le_atTop (mem_of_superset (eventually_ge_atTop N) fun k hk => ?_)
    refine (h1 k).trans (lt_of_le_of_lt ?_ hN)
    have : (N : ℝ) ≤ k := Nat.cast_le.2 hk
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hz1 : sideSet θ s ∈ z := by
    change n ⁻¹' sideSet θ s ∈ hyperfilter ℕ
    exact mem_of_superset (hsmall (1 / 4) (by norm_num)) fun k hk => ⟨m k, h0 k, hk⟩
  have hz2 : Null z fun n : ℕ+ => θ * (n : ℕ) := fun ε hε => by
    change {k | ∃ m : ℤ, |θ * (n k : ℕ) - m| < ε} ∈ hyperfilter ℕ
    refine mem_of_superset (hsmall ε hε) fun k hk => ⟨m k, ?_⟩
    have h5 : |(s : ℝ) * (θ * (n k : ℕ) - m k)| = |θ * (n k : ℕ) - m k| := by
      rw [abs_mul]; rcases hs with rfl | rfl <;> simp
    rw [← h5, abs_of_pos (h0 k)]
    exact hk
  obtain ⟨p, ⟨hpL, -, hp⟩, hpp⟩ := exists_idempotent_in_compact_add_subsemigroup
    Ultrafilter.continuous_add_left
    (L ∩ ({p | Null p fun n : ℕ+ => θ * (n : ℕ)} ∩ {p | sideSet θ s ∈ p}))
    ⟨z + q, hL.prop.2 z q hqL, hz2.add (null_of_idempotent hq hadd) hadd,
      sideSet_mem_add hs hz1 (null_of_idempotent hq hadd)⟩
    ((hL.isClosed Ultrafilter.continuous_add_left).inter
      ((isClosed_null _).inter (ultrafilter_isClosed_basic _))).isCompact
    (by
      rintro x ⟨hx, hx1, hx2⟩ y ⟨hy, hy1, hy2⟩
      exact ⟨hL.prop.2 x y hy, hx1.add hy1 hadd, sideSet_mem_add hs hx2 hy1⟩)
  exact ⟨p, hpL, hpp, hp⟩

/-! ### Sets with sparse changes -/

/-- The positive integers `n` for which the indicator of `H` differs at `n` and `a + n`. -/
def change (H : Set ℕ+) (a : ℕ+) : Set ℕ+ := {n | ¬(n ∈ H ↔ a + n ∈ H)}

/-- For each shift `a`, two integers at a fixed large distance that both see a change of `H` lie in
a bounded range. This holds if the distances between successive changes of `H` tend to infinity, by
`sparseChanges_of_distances` in the main file. -/
def SparseChanges (H : Set ℕ+) : Prop :=
  ∀ a : ℕ+, ∃ w : ℕ, ∀ δ : ℕ+, w < δ → ∃ N : ℕ+, ∀ n, N ≤ n → n ∈ change H a → δ + n ∉ change H a

theorem large_mem {p : Ultrafilter ℕ+} (hp : p ∈ smallestIdeal (Ultrafilter ℕ+)) (N : ℕ+) :
    {n | N ≤ n} ∈ p := by
  obtain ⟨u, hu⟩ := mem_smallestIdeal.1 hp (pure N)
  rw [← hu]
  refine mem_add.2 (mem_of_superset univ_mem fun m _ => ?_)
  change {y | N ≤ m + (N + y)} ∈ p
  refine mem_of_superset univ_mem fun y _ => ?_
  change (N : ℕ) ≤ m + (N + y)
  omega

/-- The set of changes belongs to no ultrafilter in the smallest ideal. -/
theorem change_notMem {H : Set ℕ+} (hH : SparseChanges H) {p : Ultrafilter ℕ+}
    (hp : p ∈ smallestIdeal (Ultrafilter ℕ+)) (a : ℕ+) : change H a ∉ p := by
  intro h
  obtain ⟨w, hw⟩ := hH a
  obtain ⟨u, hu⟩ := mem_smallestIdeal.1 hp (hyperfilter ℕ+)
  rw [← hu] at h
  obtain ⟨m, hm⟩ := u.nonempty_of_mem (mem_add.1 h)
  have hm' : {b | {y | m + (b + y) ∈ change H a} ∈ p} ∈ hyperfilter ℕ+ := hm
  obtain ⟨b₁, hb₁⟩ := (hyperfilter ℕ+).nonempty_of_mem hm'
  obtain ⟨b₂, hb₂, hb⟩ : ∃ b₂ ∈ {b | {y | m + (b + y) ∈ change H a} ∈ p}, (b₁ : ℕ) + w < b₂ := by
    by_contra! hcon
    refine Set.Finite.notMem_hyperfilter (((Set.finite_Iic ((b₁ : ℕ) + w)).preimage
      PNat.coe_injective.injOn).subset fun b hb => hcon b hb) hm'
  have hlt : b₁ < b₂ := by change (b₁ : ℕ) < b₂; omega
  have hδ : ((b₂ - b₁ : ℕ+) : ℕ) = b₂ - b₁ := by rw [PNat.sub_coe, ite_eq_left hlt]
  obtain ⟨N, hN⟩ := hw (b₂ - b₁) (by omega)
  obtain ⟨y, ⟨h1, h2⟩, hy⟩ := p.nonempty_of_mem (inter_mem (inter_mem hb₁ hb₂) (large_mem hp N))
  have hy' : (N : ℕ) ≤ y := hy
  refine hN (m + (b₁ + y)) (by change (N : ℕ) ≤ m + (b₁ + y); omega) h1 ?_
  have h3 : b₂ - b₁ + (m + (b₁ + y)) = m + (b₂ + y) := by
    apply PNat.coe_injective
    push_cast [hδ]
    omega
  rw [h3]
  exact h2

/-- The answer to `H ∈ p` is constant on each minimal left ideal. -/
theorem mem_iff_of_sparse {H : Set ℕ+} (hH : SparseChanges H) {L : Set (Ultrafilter ℕ+)}
    (hL : IsMinimalLeftIdeal L) {p q : Ultrafilter ℕ+} (hp : p ∈ L) (hq : q ∈ L) :
    H ∈ p ↔ H ∈ q := by
  rw [hL.eq_range hq] at hp
  obtain ⟨u, rfl⟩ := hp
  have key : ∀ n : ℕ+, {y | n + y ∈ H} ∈ q ↔ H ∈ q := fun n => by
    have h := Ultrafilter.compl_mem_iff_notMem.2 (change_notMem hH ⟨L, hL, hq⟩ n)
    constructor
    · exact fun h1 => mem_of_superset (inter_mem h h1) fun y hy => (not_not.1 hy.1).2 hy.2
    · exact fun h1 => mem_of_superset (inter_mem h h1) fun y hy => (not_not.1 hy.1).1 hy.2
  change {n | {y | n + y ∈ H} ∈ q} ∈ u ↔ _
  simp only [key]
  exact eventually_const (f := (u : Filter ℕ+))

/-- The set that uses the positive side on `H` and the negative side elsewhere. -/
def signed (θ : ℝ) (H : Set ℕ+) : Set ℕ+ := H ∩ sideSet θ 1 ∪ Hᶜ ∩ sideSet θ (-1)

theorem isStronglyCentral_signed {θ : ℝ} (hθ : Irrational θ) {H : Set ℕ+} (hH : SparseChanges H) :
    IsStronglyCentral (signed θ H) := by
  intro L hL
  obtain ⟨p, hpL, hp, h1⟩ := exists_side_idempotent hθ (Or.inl rfl) hL
  by_cases h : H ∈ p
  · exact ⟨p, hpL, hp, mem_of_superset (inter_mem h h1) Set.subset_union_left⟩
  · obtain ⟨q, hqL, hq, h2⟩ := exists_side_idempotent hθ (Or.inr rfl) hL
    have h3 := Ultrafilter.compl_mem_iff_notMem.2 fun h' =>
      h ((mem_iff_of_sparse hH hL hpL hqL).2 h')
    exact ⟨q, hqL, hq, mem_of_superset (inter_mem h3 h2) Set.subset_union_right⟩

end HindmanStraussLargeness
