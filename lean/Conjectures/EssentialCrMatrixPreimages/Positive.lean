import Conjectures.EssentialCrMatrixPreimages.CSets
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# The positive direction

Section 2 of the written proof: a rational solution of `A z = 1` gives a common shift after the
selected sums have been made divisible, and a correction chosen after the rows makes the inputs
admissible. A compactness argument gives idempotent ultrafilters for the preimages.
-/

open Finset Filter Matrix

namespace EssentialCrMatrixPreimages

open Scalar (toInt toInt_add toInt_injective exists_toInt)

attribute [local instance] Ultrafilter.add

variable {S : Type*} [AddCommSemigroup S] [Scalar S]

/-- A regular family on the inputs that has all preimages of members of an idempotent ultrafilter
has them as members of an idempotent ultrafilter of the family. -/
theorem essential_sol {ι κ : Type*} [Fintype κ] [Finite ι] (A : Matrix ι κ ℚ)
    {L : Set (κ → S) → Prop} (hL : Regular L) {p : Ultrafilter S} (hp : p + p = p)
    (h : ∀ P ∈ p, L (sol A P)) {C : Set S} (hC : C ∈ p) : Essential L (sol A C) := by
  let 𝓕 : Filter (κ → S) :=
    { sets := {B | ∃ P ∈ p, sol A P ⊆ B}
      univ_sets := ⟨_, hC, Set.subset_univ _⟩
      sets_of_superset := fun ⟨P, hP, h1⟩ h2 => ⟨P, hP, h1.trans h2⟩
      inter_sets := by
        rintro B D ⟨P, hP, h1⟩ ⟨Q, hQ, h2⟩
        exact ⟨P ∩ Q, inter_mem hP hQ, Set.subset_inter
          ((sol_mono A Set.inter_subset_left).trans h1)
          ((sol_mono A Set.inter_subset_right).trans h2)⟩ }
  obtain ⟨q, hq, hq𝓕, hqL⟩ := hL.exists_idempotent 𝓕
    (by rintro V ⟨P, hP, h1⟩; exact hL.mono (h P hP) h1) (by
      rintro V ⟨P, hP, h1⟩
      refine ⟨_, star_mem hp hP, fun x hx => ?_⟩
      choose c hc hcx using hx
      refine ⟨_, iInter_mem.2 fun i => (hc i).2, fun y hy => h1 fun i => ?_⟩
      obtain ⟨b, hb, hby⟩ := hy i
      refine ⟨c i + b, Set.mem_iInter.1 hb i, ?_⟩
      have h2 : (fun j => toInt ((x + y) j)) = (fun j => toInt (x j)) + fun j => toInt (y j) :=
        funext fun j => toInt_add _ _
      rw [h2, map_add, Pi.add_apply, hcx, hby, toInt_add]
      push_cast
      rfl)
  exact ⟨q, hq, hq𝓕 ⟨C, hC, subset_rfl⟩, hqL⟩

variable {ι κ : Type*} [Fintype κ]

/-- Selected rows and a common integer shift `t` for a CR set `B` of multiples of `q`. -/
theorem exists_common_shift [Finite ι] [Nonempty ι] (A : Matrix ι κ ℚ) {q : ℕ} (hq : 0 < q)
    {B : Set S} (hB : IsCR B) (hBq : ∀ b ∈ B, (q : ℤ) ∣ toInt b) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (α : Type) (_ : Finite α) (_ : Nonempty α), ∀ x : α → Fin k → κ → S,
      ∃ (H : Finset α) (t : ℤ), H.Nonempty ∧ (q : ℤ) ∣ t ∧ ∀ c i, ∃ b ∈ B,
        t + im A (∑ s ∈ H, fun j => toInt (x s c j)) i = (toInt b : ℚ) := by
  classical
  have := Fintype.ofFinite ι
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨L, hL, hgood⟩ := hB.exists_good (Fin k × ι)
  obtain ⟨d, hd, hA⟩ := exists_clear A
  obtain ⟨n, hn, hsum⟩ := exists_dvd_sum (d * q) (Nat.mul_pos hd hq) (Fin k × κ)
  refine ⟨(_ : Fin L) × Fin n, inferInstance, ⟨⟨⟨0, hL⟩, ⟨0, hn⟩⟩⟩, fun x => ?_⟩
  choose H hH hHd using fun r => hsum fun s b => toInt (x ⟨r, s⟩ b.1 b.2)
  let X : Fin L → Fin k → κ → ℤ := fun r c => ∑ s ∈ H r, fun j => toInt (x ⟨r, s⟩ c j)
  have hX : ∀ r c i, ∃ m : ℤ, im A (X r c) i = m ∧ (q : ℤ) ∣ m := fun r c =>
    hA q _ fun j => by
      simp only [X, Finset.sum_apply]
      exact hHd r (c, j)
  choose μ hμ hμd using hX
  let C : Fin L → ℤ := fun r => q * (1 + ∑ b : Fin k × ι, |μ r b.1 b.2|)
  have hC : ∀ r (b : Fin k × ι), 0 < C r + μ r b.1 b.2 := by
    intro r b
    have h1 : |μ r b.1 b.2| ≤ ∑ b : Fin k × ι, |μ r b.1 b.2| :=
      single_le_sum (f := fun b : Fin k × ι => |μ r b.1 b.2|) (fun _ _ => abs_nonneg _) (mem_univ b)
    have h2 := neg_abs_le (μ r b.1 b.2)
    have h0 := abs_nonneg (μ r b.1 b.2)
    have hq1 : (1 : ℤ) ≤ q := by exact_mod_cast hq
    have h3 : 1 * (1 + ∑ b : Fin k × ι, |μ r b.1 b.2|) ≤ C r :=
      mul_le_mul_of_nonneg_right hq1 (by linarith)
    linarith
  choose f hf using fun r b => exists_toInt (S := S) _ (hC r b)
  obtain ⟨a, F, hF, ha⟩ := hgood f
  have hval : ∀ b, toInt (shiftSum a (fun r => f r b) F) =
      toInt a + ∑ r ∈ F, C r + ∑ r ∈ F, μ r b.1 b.2 := by
    intro b
    rw [toInt_shiftSum, sum_congr rfl fun r _ => hf r b, sum_add_distrib, ← add_assoc]
  refine ⟨F.sigma H, toInt a + ∑ r ∈ F, C r, ?_, ?_, fun c i => ⟨_, ha (c, i), ?_⟩⟩
  · obtain ⟨r, hr⟩ := hF
    exact ⟨⟨r, (hH r).choose⟩, mem_sigma.2 ⟨hr, (hH r).choose_spec⟩⟩
  · let b : Fin k × ι := Classical.arbitrary _
    have h1 := hBq _ (ha b)
    rw [hval] at h1
    exact (dvd_add_left (dvd_sum fun r _ => hμd r b.1 b.2)).1 h1
  · rw [hval, sum_sigma]
    change _ + im A (∑ r ∈ F, X r c) i = _
    rw [map_sum, Finset.sum_apply, sum_congr rfl fun r _ => hμ r c i]
    push_cast
    ring

/-- The preimage of a CR set of integers is CR if `A z = 1` has an integral solution. -/
theorem isCR_sol_of_integral [Finite ι] [Nonempty ι] {A : Matrix ι κ ℚ} {z : κ → ℤ}
    (hz : ∀ i, im A z i = 1) {C : Set ℤ} (hC : IsCR C) : IsCR (sol A C : Set (κ → ℤ)) := by
  refine isCR_of_good fun k hk => ?_
  obtain ⟨α, h1, h2, h⟩ := exists_common_shift A one_pos hC (fun b _ => by simp) hk
  refine ⟨α, h1, h2, fun x => ?_⟩
  obtain ⟨H, t, hH, -, h3⟩ := h x
  refine ⟨t • z, H, hH, fun c i => ?_⟩
  obtain ⟨b, hb, h4⟩ := h3 c i
  refine ⟨b, hb, ?_⟩
  rw [toInt_shiftSum_pi, map_add, Pi.add_apply, ← h4]
  change im A (t • z) i + _ = _
  rw [map_zsmul, Pi.smul_apply, hz]
  simp

/-- A rational solution of `A z = 1` and corrections by members of an idempotent ultrafilter of CR
sets give CR preimages. -/
theorem isCR_sol [Finite ι] [Nonempty ι] {A : Matrix ι κ ℚ} {q : ℕ} (hq : 0 < q) {z₀ : κ → ℤ}
    (hz : ∀ i, im A z₀ i = q) {p : Ultrafilter S} (hp : p + p = p) (hCR : ∀ B ∈ p, IsCR B)
    (hcorr : ∀ P ∈ p, ∀ z : κ → ℤ, ∃ y : κ → ℤ, Hits A P y ∧ ∀ j, ∃ s : S, toInt s = y j + z j)
    {C : Set S} (hC : C ∈ p) : IsCR (sol A C : Set (κ → S)) := by
  refine isCR_of_good fun k hk => ?_
  obtain ⟨α, h1, h2, h⟩ := exists_common_shift A hq
    (hCR _ (inter_mem (star_mem hp hC) (multiples_mem hp q hq))) (fun b hb => hb.2) hk
  refine ⟨α, h1, h2, fun x => ?_⟩
  obtain ⟨H, t, hH, ⟨u, rfl⟩, h3⟩ := h x
  choose b hb hbt using h3
  obtain ⟨y, hy, hyz⟩ := hcorr (⋂ r : Fin k × ι, {s | b r.1 r.2 + s ∈ C})
    (iInter_mem.2 fun r => (hb r.1 r.2).1.2) (u • z₀)
  choose w hw using hyz
  refine ⟨w, H, hH, fun c i => ?_⟩
  obtain ⟨s, hs, hsy⟩ := hy i
  refine ⟨b c i + s, Set.mem_iInter.1 hs (c, i), ?_⟩
  have h4 : (fun j => toInt (w j)) = y + u • z₀ := funext hw
  rw [toInt_shiftSum_pi, h4, map_add, map_add, Pi.add_apply, Pi.add_apply, hsy, toInt_add,
    Int.cast_add, ← hbt, map_zsmul, Pi.smul_apply, hz, zsmul_eq_mul]
  push_cast
  ring

/-- Clearing denominators in a rational solution of `A z = 1`. -/
theorem exists_integral_multiple {A : Matrix ι κ ℚ} {z : κ → ℚ} (hz : A *ᵥ z = 1) :
    ∃ q : ℕ, 0 < q ∧ ∃ z₀ : κ → ℤ, ∀ i, im A z₀ i = q := by
  obtain ⟨q, hq, h⟩ := exists_denominator z
  choose z₀ hz₀ using h
  refine ⟨q, hq, z₀, fun i => ?_⟩
  rw [im_of_cast A (t := (q : ℚ)) (g := z) (fun j => (hz₀ j).symm), hz]
  simp

/-- Over the integers the correction is a multiple of the solution. -/
theorem isCR_sol_int [Finite ι] [Nonempty ι] {A : Matrix ι κ ℚ} {z : κ → ℚ} (hz : A *ᵥ z = 1)
    {p : Ultrafilter ℤ} (hp : p + p = p) (hCR : ∀ B ∈ p, IsCR B) {C : Set ℤ} (hC : C ∈ p) :
    IsCR (sol A C : Set (κ → ℤ)) := by
  obtain ⟨q, hq, z₀, hz₀⟩ := exists_integral_multiple hz
  refine isCR_sol hq hz₀ hp hCR (fun P hP z' => ?_) hC
  obtain ⟨t, ht, u, hu⟩ := (p : Filter ℤ).nonempty_of_mem (inter_mem hP (multiples_mem hp q hq))
  refine ⟨u • z₀, fun i => ⟨t, ht, ?_⟩, fun j => ⟨_, rfl⟩⟩
  rw [map_zsmul, Pi.smul_apply, hz₀, hu, zsmul_eq_mul]
  push_cast
  ring

/-- Over the positive integers the correction is a large vector with outputs in a given member. -/
theorem isCR_sol_pnat [Finite ι] [Nonempty ι] {A : Matrix ι κ ℚ} (hA : ImagePartitionRegular A)
    {z : κ → ℚ} (hz : A *ᵥ z = 1) {p : Ultrafilter ℕ+} (hp : p + p = p)
    (hCR : ∀ B ∈ p, IsCR B) {C : Set ℕ+} (hC : C ∈ p) : IsCR (sol A C : Set (κ → ℕ+)) := by
  obtain ⟨q, hq, z₀, hz₀⟩ := exists_integral_multiple hz
  refine isCR_sol hq hz₀ hp hCR (fun P hP z' => ?_) hC
  obtain ⟨y, hy, hyP⟩ := hA.exists_large hp (fun B hB => (hCR B hB).isJSet) hP
    (1 + ∑ j, (z' j).natAbs)
  refine ⟨y, hyP, fun j => exists_toInt _ ?_⟩
  have h1 : (z' j).natAbs ≤ ∑ j, (z' j).natAbs :=
    single_le_sum (f := fun j => (z' j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)
  have h2 := hy j
  omega

end EssentialCrMatrixPreimages
