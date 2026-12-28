import Conjectures.BukhPrimitiveRelations.Lower
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Field.ZMod

/-!
# Upper bounds

`le_of_no_relation` is the other half of the dichotomy in Bukh's Theorem 3: without a primitive
linear relation an `L`-matrix of rank `r` has order at most `|L| r + 1`.
`le_pow_card` is the entrywise product bound, valid whenever `0 ∉ L`.
-/

namespace BukhPrimitiveRelations

open Finset Matrix

variable {F : Type*} [Field F]

/-- A matrix over a field factors through its rank. -/
theorem FacRank.of_rank {X Y : Type*} [Finite X] [Fintype Y] (M : Matrix X Y F) :
    FacRank M M.rank := by
  classical
  let S := LinearMap.range M.mulVecLin
  let b : Module.Basis (Fin (Module.finrank F S)) F S := Module.finBasis F S
  have hmem : ∀ y, M.col y ∈ S := fun y => ⟨Pi.single y 1, by simp⟩
  refine ⟨Matrix.of fun x c => (b c : X → F) x, Matrix.of fun c y => b.repr ⟨M.col y, hmem y⟩ c, ?_⟩
  ext x y
  have h := congrArg (fun v : S => (v : X → F) x) (b.sum_repr ⟨M.col y, hmem y⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  exact h.symm.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem le_of_facRank_diagonal {n k : ℕ} {d : Fin n → F} (hd : ∀ i, d i ≠ 0)
    (h : FacRank (Matrix.diagonal d) k) : n ≤ k := by
  have h1 : (Matrix.diagonal d).rank = n := by
    rw [Matrix.rank_of_det_ne_zero, Fintype.card_fin]
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hd i
  exact h1 ▸ h.rank_le

/-- The entrywise product bound: if `0 ∉ L`, an `L`-matrix of rank at most `r` has order at
most `(r + 1) ^ |L|`. -/
theorem le_pow_card {L : Finset F} (h0 : (0 : F) ∉ L) {n r : ℕ} {M : Matrix (Fin n) (Fin n) F}
    (hM : IsLMatrix L M) (hr : M.rank ≤ r) : n ≤ (r + 1) ^ L.card := by
  classical
  have hfac : ∀ s : Finset F,
      FacRank (Matrix.of fun i j => ∏ α ∈ s, (M i j - α)) ((r + 1) ^ s.card) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using FacRank.ones
    | insert α s hα ih =>
      have h1 : FacRank (Matrix.of fun i j => M i j - α) (r + 1) := by
        convert ((FacRank.of_rank M).mono hr).sub (FacRank.ones.smul α) using 1
        ext i j; simp
      have h2 := (h1.kron ih).submatrix (fun i => (i, i)) (fun j => (j, j))
      rw [Finset.card_insert_of_notMem hα, pow_succ, mul_comm]
      convert h2 using 1
      ext i j
      simp [Finset.prod_insert hα]
  have h := hfac L
  have hdiag : (Matrix.of fun i j => ∏ α ∈ L, (M i j - α)) =
      Matrix.diagonal fun _ => ∏ α ∈ L, (0 - α) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hM.1]
    · rw [Matrix.diagonal_apply_ne _ hij, Matrix.of_apply]
      exact Finset.prod_eq_zero (hM.2 i j hij) (sub_self _)
  rw [hdiag] at h
  refine le_of_facRank_diagonal (fun _ => Finset.prod_ne_zero_iff.2 fun α hα => ?_) h
  rw [zero_sub, neg_ne_zero]
  exact fun h => h0 (h ▸ hα)

/-- Without a primitive relation, a prime divides the coefficient sum of every integer linear
relation. -/
theorem exists_prime {L : Finset F} (hL : ¬ HasPrimitiveRelation L) :
    ∃ p : ℕ, p.Prime ∧ ∀ A : F → ℤ, ∑ x ∈ L, (A x : F) * x = 0 → (p : ℤ) ∣ ∑ x ∈ L, A x := by
  let H : AddSubgroup ℤ :=
    { carrier := {m | ∃ A : F → ℤ, ∑ x ∈ L, (A x : F) * x = 0 ∧ ∑ x ∈ L, A x = m}
      zero_mem' := ⟨0, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
        exact ⟨A + B, by simp [add_mul, Finset.sum_add_distrib, hA, hB],
          by simp [Finset.sum_add_distrib]⟩
      neg_mem' := by
        rintro _ ⟨A, hA, rfl⟩
        exact ⟨-A, by simp [Finset.sum_neg_distrib, hA], by simp [Finset.sum_neg_distrib]⟩ }
  obtain ⟨d, hd⟩ := (AddSubgroup.isAddCyclic H).exists_zsmul_surjective
  have hd1 : (d : ℤ).natAbs ≠ 1 := by
    intro h
    have h1 : (1 : ℤ) ∈ H := by
      rcases Int.natAbs_eq_iff.1 h with h | h
      · have := d.2; rwa [h] at this
      · have := H.neg_mem d.2; rwa [h] at this
    obtain ⟨A, hA, hA1⟩ := h1
    exact hL ⟨A, hA1, hA⟩
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
  refine ⟨p, hp, fun A hA => ?_⟩
  obtain ⟨k, hk⟩ := hd ⟨∑ x ∈ L, A x, A, hA, rfl⟩
  have hk' : k * (d : ℤ) = ∑ x ∈ L, A x := by simpa using congrArg Subtype.val hk
  rw [← hk']
  exact (Int.natCast_dvd.2 hpd).mul_left k

/-- Without a primitive linear relation, an `L`-matrix of rank at most `r` has order at most
`|L| r + 1`. -/
theorem le_of_no_relation {L : Finset F} (hL : ¬ HasPrimitiveRelation L) {n r : ℕ}
    {M : Matrix (Fin n) (Fin n) F} (hM : IsLMatrix L M) (hr : M.rank ≤ r) :
    n ≤ L.card * r + 1 := by
  classical
  obtain ⟨p, hp, hdvd⟩ := exists_prime hL
  have : Fact p.Prime := ⟨hp⟩
  -- columns spanning the column space
  obtain ⟨m, hm, B, hBspan⟩ : ∃ m ≤ r, ∃ B : Fin m → Fin n,
      ∀ j, M.col j ∈ Submodule.span F (Set.range fun b => M.col (B b)) := by
    obtain ⟨f, hf, hs, -⟩ := Submodule.exists_fun_fin_finrank_span_eq F (Set.range M.col)
    choose B hB using hf
    refine ⟨_, (Matrix.rank_eq_finrank_span_cols M).symm.trans_le hr, B, fun j => ?_⟩
    simp_rw [hB]
    rw [hs]
    exact Submodule.subset_span ⟨j, rfl⟩
  -- the integer coefficient vector of a combination of the entries in a column
  let u : (Fin n → ℤ) → Fin n → F → ℤ := fun w j x =>
    ∑ i, if i ≠ j ∧ M i j = x then w i else 0
  have hu : ∀ w j, ∑ x ∈ L, (u w j x : F) * x = ∑ i, (w i : F) * M i j := by
    intro w j
    simp only [u, Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hij : i = j
    · subst hij; simp [hM.1]
    · rw [Finset.sum_eq_single (M i j)]
      · simp [hij]
      · intro x _ hx; simp [Ne.symm hx]
      · exact fun h => absurd (hM.2 i j hij) h
  have hu1 : ∀ w j, ∑ x ∈ L, u w j x = ∑ i, if i ≠ j then w i else 0 := by
    intro w j
    simp only [u]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · rw [Finset.sum_eq_single (M i j)]
      · simp [hij]
      · intro x _ hx; simp [Ne.symm hx]
      · exact fun h => absurd (hM.2 i j hij) h
  have hkill : ∀ w : Fin n → ℤ, (∀ b, ∑ i, (w i : F) * M i (B b) = 0) →
      ∀ j, ((∑ i, if i ≠ j then w i else 0 : ℤ) : ZMod p) = 0 := by
    intro w hw j
    let φ : (Fin n → F) →ₗ[F] F := ∑ i, (w i : F) • LinearMap.proj i
    have hφ : ∀ j, φ (M.col j) = ∑ i, (w i : F) * M i j := fun j => by simp [φ]
    have hle : Submodule.span F (Set.range fun b => M.col (B b)) ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro _ ⟨b, rfl⟩
      exact (hφ (B b)).trans (hw b)
    have h0 : ∑ i, (w i : F) * M i j = 0 := (hφ j).symm.trans (hle (hBspan j))
    rw [← hu1, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hdvd _ ((hu w j).trans h0)
  -- the lattice of coefficient vectors of row combinations restricted to those columns
  let H : Submodule ℤ (L × Fin m → ℤ) :=
    { carrier := {e | ∃ w : Fin n → ℤ, ∀ b, ∑ x : L, (e (x, b) : F) * x = ∑ i, (w i : F) * M i (B b)}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro e e' ⟨w, hw⟩ ⟨w', hw'⟩
        exact ⟨w + w', fun b => by
          simp [add_mul, Finset.sum_add_distrib, hw, hw', -Finset.univ_eq_attach]⟩
      smul_mem' := by
        rintro a e ⟨w, hw⟩
        exact ⟨a • w, fun b => by
          simp [mul_assoc, ← Finset.mul_sum, hw, -Finset.univ_eq_attach]⟩ }
  have hfin : Module.finrank ℤ H ≤ L.card * r := by
    refine (Submodule.finrank_le H).trans ?_
    rw [Module.finrank_fintype_fun_eq_card]
    simpa using Nat.mul_le_mul_left _ hm
  let b := Module.finBasis ℤ H
  choose W hW using fun t => (b t).2
  have hrow : FacRank (Matrix.of fun i j : Fin n => if i ≠ j then (1 : ZMod p) else 0)
      (Module.finrank ℤ H) := by
    have hdec : ∀ k : Fin n, ∃ a : Fin (Module.finrank ℤ H) → ℤ, ∀ j,
        (if k ≠ j then (1 : ZMod p) else 0) =
          ∑ t, (a t : ZMod p) * ((∑ i, if i ≠ j then W t i else 0 : ℤ) : ZMod p) := by
      intro k
      let w : Fin n → ℤ := Pi.single k 1
      let e : H := ⟨fun y => u w (B y.2) y.1, w, fun b => by
        rw [← hu]
        exact Finset.sum_coe_sort L (fun x => (u w (B b) x : F) * x)⟩
      refine ⟨fun t => b.repr e t, fun j => ?_⟩
      have he : ∀ y, (e : L × Fin m → ℤ) y =
          ∑ t, b.repr e t * (b t : L × Fin m → ℤ) y := by
        intro y
        have h := congrArg (fun v : H => (v : L × Fin m → ℤ) y) (b.sum_repr e)
        simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul] at h
        exact h.symm
      have hk := hkill (w - ∑ t, b.repr e t • W t) (fun c => by
        have h1 : ∑ i, (w i : F) * M i (B c) = ∑ x : L, ((e : L × Fin m → ℤ) (x, c) : F) * x := by
          rw [← hu]
          exact (Finset.sum_coe_sort L (fun x => (u w (B c) x : F) * x)).symm
        have h2 : ∑ x : L, ((e : L × Fin m → ℤ) (x, c) : F) * x =
            ∑ t, (b.repr e t : F) * ∑ i, (W t i : F) * M i (B c) := by
          simp_rw [he, Int.cast_sum, Int.cast_mul, Finset.sum_mul, ← hW, Finset.mul_sum]
          rw [Finset.sum_comm]
          simp_rw [mul_assoc]
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub,
          Int.cast_sum, Int.cast_mul, sub_mul, Finset.sum_sub_distrib]
        rw [h1, h2, sub_eq_zero]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp_rw [mul_assoc]) j
      have h3 : ∑ i, (if i ≠ j then (w - ∑ t, b.repr e t • W t) i else 0) =
          (if k ≠ j then 1 else 0) -
            ∑ t, b.repr e t * ∑ i, if i ≠ j then W t i else 0 := by
        have h4 : ∑ i, (if i ≠ j then w i else 0) = if k ≠ j then 1 else 0 := by
          rw [Finset.sum_eq_single k]
          · simp [w]
          · intro i _ hi; simp [w, hi]
          · simp
        rw [← h4]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
      rw [h3] at hk
      push_cast at hk ⊢
      exact sub_eq_zero.1 hk
    choose a ha using hdec
    exact ⟨Matrix.of fun k t => (a k t : ZMod p), Matrix.of fun t j =>
      ((∑ i, if i ≠ j then W t i else 0 : ℤ) : ZMod p), by
        ext k j; rw [Matrix.mul_apply]; exact ha k j⟩
  have hone : FacRank (Matrix.diagonal fun _ : Fin n => (1 : ZMod p))
      (1 + Module.finrank ℤ H) := by
    convert FacRank.ones.sub hrow using 1
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have := le_of_facRank_diagonal (fun _ => one_ne_zero) hone
  omega

end BukhPrimitiveRelations
