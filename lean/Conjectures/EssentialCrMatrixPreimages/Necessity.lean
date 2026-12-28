import Conjectures.EssentialCrMatrixPreimages.Localized
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Necessity

Section 4 of the written proof. A linear relation among the rows of `A` prevents two inputs at the
required distance from both having outputs in the localized set. The integral criterion is obtained
from residue classes and the Smith normal form.
-/

open Finset Filter Matrix

namespace EssentialCrMatrixPreimages

open Scalar (toInt toInt_add toInt_injective exists_toInt)

variable {ι κ : Type*} [Fintype κ]

/-- If `A z = 1` has no rational solution, some integer relation among the rows of `A` has a
positive sum of coefficients. -/
theorem exists_relation [Fintype ι] {A : Matrix ι κ ℚ} (h : ¬ ∃ z, A *ᵥ z = 1) :
    ∃ c : ι → ℤ, (∀ z, ∑ i, (c i : ℚ) * im A z i = 0) ∧ 0 < ∑ i, c i := by
  classical
  obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_notMem (K := ℚ)
    (p := LinearMap.range A.mulVecLin) (v := (1 : ι → ℚ)) (by
      rintro ⟨z, hz⟩
      exact h ⟨z, by simpa using hz⟩)
  obtain ⟨d, hd, hdf⟩ := exists_denominator fun i => f (Pi.single i 1)
  choose e he using hdf
  have hfe : ∀ v : ι → ℚ, ∑ i, (e i : ℚ) * v i = d * f v := by
    intro v
    conv_rhs => rw [← univ_sum_single v, map_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [show Pi.single i (v i) = v i • (Pi.single i (1 : ℚ) : ι → ℚ) by
      rw [← Pi.single_smul]; simp, map_smul, smul_eq_mul, ← he]
    ring
  have h0 : ∀ z, ∑ i, (e i : ℚ) * im A z i = 0 := fun z => by
    have h1 : f (im A z) = 0 := hker ⟨fun j => (z j : ℚ), rfl⟩
    rw [hfe, h1, mul_zero]
  have h1 : (∑ i, (e i : ℚ)) ≠ 0 := by
    have := hfe 1
    simp only [Pi.one_apply, mul_one] at this
    rw [this]
    exact mul_ne_zero (Nat.cast_ne_zero.2 hd.ne') hf
  have h2 : ∑ i, e i ≠ 0 := by exact_mod_cast h1
  rcases lt_or_gt_of_ne h2 with h3 | h3
  · refine ⟨fun i => -e i, fun z => ?_, by rw [sum_neg_distrib]; omega⟩
    have := h0 z
    push_cast
    simp only [neg_mul, sum_neg_distrib, this, neg_zero]
  · exact ⟨e, h0, h3⟩

/-- A matrix without zero rows has an integer input whose outputs are nonzero integers. -/
theorem exists_nonvanishing [Finite ι] {A : Matrix ι κ ℚ} (h : ∀ i, ∃ j, A i j ≠ 0) :
    ∃ (w : κ → ℤ) (b : ι → ℤ), ∀ i, im A w i = b i ∧ b i ≠ 0 := by
  classical
  obtain ⟨v, hv⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists (K := ℚ)
    (fun i => (LinearMap.proj i : (ι → ℚ) →ₗ[ℚ] ℚ) ∘ₗ A.mulVecLin) fun i => by
      obtain ⟨j, hj⟩ := h i
      exact ⟨Pi.single j 1, by simpa using hj⟩
  obtain ⟨d, hd, hdv⟩ := exists_denominator v
  choose v' hv' using hdv
  obtain ⟨d', hd', hA⟩ := exists_clear A
  have hw : ∀ j, (((d' : ℤ) * v' j : ℤ) : ℚ) = ((d' : ℚ) * d) * v j := fun j => by
    push_cast
    rw [← hv']
    ring
  choose b hb using hA 1 (fun j => (d' : ℤ) * v' j) fun j => by simp
  refine ⟨fun j => (d' : ℤ) * v' j, b, fun i => ⟨(hb i).1, fun h0 => ?_⟩⟩
  have h1 := (hb i).1
  rw [im_of_cast A hw, h0, Int.cast_zero] at h1
  have h2 : (A *ᵥ v) i ≠ 0 := by simpa using hv i
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 hd'.ne') (Nat.cast_ne_zero.2 hd.ne')) h2 h1

variable {S : Type*} [AddCommSemigroup S] [Scalar S]

/-- The conclusion of the lemma of Section 3 for a set of integers. -/
structure IsLocalized (θ η : ℝ) (C : Set S) (M p : ℕ → ℕ) : Prop where
  pos : ∀ j, 0 < M j
  ne : ∀ x ∈ C, toInt x ≠ 0
  near : ∀ x ∈ C, ∀ y ∈ C, ∀ j i : ℕ, 1 ≤ i → i ≤ j → |toInt x - toInt y| = i * M j →
    distInt ((toInt x : ℝ) / p j - θ) < 3 * η

/-- Without a rational solution of `A z = 1` the preimage of a suitable localized set has no row
bound for arrays with two columns. -/
theorem exists_not_rowBound [Fintype ι] {A : Matrix ι κ ℚ} (h : ¬ ∃ z, A *ᵥ z = 1) :
    ∃ θ η : ℝ, 0 < η ∧ ∀ (C : Set S) (M p : ℕ → ℕ), IsLocalized θ η C M p →
      ∀ R, ¬ RowBound (sol A C : Set (κ → S)) 2 R := by
  classical
  obtain ⟨c, hc, hs⟩ := exists_relation h
  have hsR : (0 : ℝ) < ∑ i, (c i : ℝ) := by exact_mod_cast hs
  have habs : ∑ i, (c i : ℝ) ≤ ∑ i, |(c i : ℝ)| := sum_le_sum fun i _ => le_abs_self _
  have hc0 : 0 < ∑ i, |(c i : ℝ)| := hsR.trans_le habs
  refine ⟨1 / (2 * ∑ i, (c i : ℝ)), 1 / (10 * ∑ i, |(c i : ℝ)|), by positivity,
    fun C M p hC R hR => ?_⟩
  obtain ⟨one, hone⟩ := exists_toInt (S := S) 1 one_pos
  by_cases hrow : ∀ i, ∃ j, A i j ≠ 0
  swap
  · push Not at hrow
    obtain ⟨i, hi⟩ := hrow
    obtain ⟨a, H, -, h1⟩ := hR fun _ _ _ => one
    obtain ⟨e, he, h2⟩ := h1 0 i
    refine hC.ne e he ?_
    have : im A (fun j => toInt (shiftSum a (fun _ _ => one) H j)) i = 0 := by
      simp [im_apply, mulVec, dotProduct, hi]
    rw [this] at h2
    exact_mod_cast h2.symm
  obtain ⟨w, b, hb⟩ := exists_nonvanishing hrow
  let j := R * ∑ i, (b i).natAbs
  let K : ℤ := 1 + ∑ l, |(M j : ℤ) * w l|
  have hK0 : 0 ≤ ∑ l, |(M j : ℤ) * w l| := sum_nonneg fun _ _ => abs_nonneg _
  have hK : ∀ l, 0 < K + (M j : ℤ) * w l := fun l => by
    have h1 : |(M j : ℤ) * w l| ≤ ∑ l, |(M j : ℤ) * w l| :=
      single_le_sum (f := fun l => |(M j : ℤ) * w l|) (fun _ _ => abs_nonneg _) (mem_univ l)
    have h2 := neg_abs_le ((M j : ℤ) * w l)
    simp only [K]
    omega
  obtain ⟨u, hu⟩ := exists_toInt (S := S) K (by simp only [K]; omega)
  choose u' hu' using fun l => exists_toInt (S := S) _ (hK l)
  obtain ⟨a, H, hH, h1⟩ := hR fun _ => ![fun _ => u, u']
  have h2 := h1 0
  have h3 := h1 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2 h3
  change Hits A C _ at h2
  change Hits A C _ at h3
  rw [toInt_shiftSum_pi, sum_const] at h2 h3
  have hu1 : (fun l => toInt (u' l)) = (fun _ => toInt u) + (M j : ℤ) • w :=
    funext fun l => by rw [hu']; simp [hu]
  rw [hu1, smul_add, ← add_assoc] at h3
  choose e he hey using h2
  choose e' he' hey' using h3
  have hdiff : ∀ i, toInt (e' i) - toInt (e i) = #H * (M j * b i) := by
    intro i
    have h4 := hey' i
    rw [map_add, Pi.add_apply, hey, map_nsmul, Pi.smul_apply, map_zsmul, Pi.smul_apply,
      (hb i).1] at h4
    simp only [nsmul_eq_mul, zsmul_eq_mul] at h4
    have h5 : ((toInt (e' i) - toInt (e i) : ℤ) : ℚ) = ((#H * (M j * b i) : ℤ) : ℚ) := by
      push_cast
      push_cast at h4
      linarith
    exact_mod_cast h5
  have hHR : #H ≤ R := by simpa using card_le_univ H
  have hnear : ∀ i, distInt ((toInt (e i) : ℝ) / p j - 1 / (2 * ∑ i, (c i : ℝ))) ≤
      3 * (1 / (10 * ∑ i, |(c i : ℝ)|)) := by
    intro i
    refine (hC.near (e i) (he i) (e' i) (he' i) j (#H * (b i).natAbs) ?_ ?_ ?_).le
    · exact Nat.mul_pos hH.card_pos (Int.natAbs_pos.2 (hb i).2)
    · exact Nat.mul_le_mul hHR
        (single_le_sum (f := fun i => (b i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i))
    · rw [abs_sub_comm, hdiff, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
      push_cast
      ring
  have hrel : ∑ i, (c i : ℝ) * (toInt (e i) : ℝ) = 0 := by
    have h4 := hc ((fun j => toInt (a j)) + #H • fun _ => toInt u)
    simp only [hey] at h4
    exact_mod_cast h4
  have hhalf :
      ∑ i, (c i : ℝ) * ((toInt (e i) : ℝ) / p j - 1 / (2 * ∑ i, (c i : ℝ))) = -(1 / 2) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    have h4 : ∑ i, (c i : ℝ) * ((toInt (e i) : ℝ) / p j) = 0 := by
      simp only [← mul_div_assoc, ← sum_div, hrel, zero_div]
    rw [h4]
    field_simp
    ring
  have hle : distInt (∑ i, (c i : ℝ) * ((toInt (e i) : ℝ) / p j - 1 / (2 * ∑ i, (c i : ℝ)))) ≤
      ∑ i, |(c i : ℝ)| * (3 * (1 / (10 * ∑ i, |(c i : ℝ)|))) := by
    refine le_trans ?_ (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hnear i) (abs_nonneg _))
    have h4 : ∀ (n : ℤ) (x : ℝ), distInt (n * x) ≤ |(n : ℝ)| * distInt x := fun n x => by
      have h5 := norm_zsmul_le n (x : UnitAddCircle)
      rw [← AddCircle.coe_zsmul, zsmul_eq_mul] at h5
      exact h5
    refine le_trans ?_ (sum_le_sum fun i _ => h4 (c i) _)
    have h5 : ∀ (F : Finset ι) (g : ι → ℝ), distInt (∑ i ∈ F, g i) ≤ ∑ i ∈ F, distInt (g i) := by
      intro F g
      induction F using Finset.induction_on with
      | empty => simp [distInt]
      | insert i F hi ih =>
        rw [sum_insert hi, sum_insert hi]
        exact (distInt_add_le _ _).trans (by linarith)
    exact h5 _ _
  rw [hhalf, distInt_neg, ← sum_mul] at hle
  have h4 : (∑ i, |(c i : ℝ)|) * (3 * (1 / (10 * ∑ i, |(c i : ℝ)|))) = 3 / 10 := by
    field_simp
  have h5 : distInt (1 / 2) = 1 / 2 := by
    rw [distInt_eq, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, round_two_inv]
    norm_num
  rw [h4, h5] at hle
  norm_num at hle

/-! ### From the positive integers to the integers -/

/-- The inclusion of the positive integers in the integers. -/
def incl (n : ℕ+) : ℤ := ((n : ℕ) : ℤ)

theorem incl_add (a b : ℕ+) : incl (a + b) = incl a + incl b := by
  simp only [incl]
  push_cast
  rfl

/-- A CR set of positive integers is CR in the integers. -/
theorem isCR_incl {B : Set ℕ+} (hB : IsCR B) : IsCR (incl '' B) := by
  intro k hk
  obtain ⟨R, hR, h⟩ := hB k hk
  refine ⟨R, hR, fun x => ?_⟩
  have hpos : ∀ t j, 0 < 1 + ∑ l, |x t l| + x t j := fun t j => by
    have h1 : |x t j| ≤ ∑ l, |x t l| :=
      single_le_sum (f := fun l => |x t l|) (fun _ _ => abs_nonneg _) (mem_univ j)
    have h2 := neg_abs_le (x t j)
    omega
  choose y hy using fun t j => exists_toInt (S := ℕ+) _ (hpos t j)
  obtain ⟨a, H, hH, h1⟩ := h y
  refine ⟨incl a + ∑ t ∈ H, (1 + ∑ l, |x t l|), H, hH, fun j => ⟨_, h1 j, ?_⟩⟩
  rw [map_shiftSum incl incl_add, map_shiftSum (fun z : ℤ => z) (fun _ _ => rfl), add_assoc,
    ← sum_add_distrib]
  exact congrArg _ (sum_congr rfl fun t _ => hy t j)

attribute [local instance] Ultrafilter.add in
/-- An essential CR set of positive integers is essential CR in the integers. -/
theorem isEssentialCR_incl {B : Set ℕ+} (hB : IsEssentialCR B) : IsEssentialCR (incl '' B) := by
  obtain ⟨p, hp, hBp, h⟩ := hB
  refine ⟨p.map incl, ?_, ?_, fun D hD => ?_⟩
  · refine Ultrafilter.coe_inj.mp <| Filter.ext' fun P => ?_
    rw [Ultrafilter.eventually_add]
    change (∀ᶠ a in p, ∀ᶠ b in p, P (incl a + incl b)) ↔ ∀ᶠ a in p, P (incl a)
    conv_rhs => rw [← hp, Ultrafilter.eventually_add]
    simp only [incl_add]
  · exact Ultrafilter.mem_map.2 (mem_of_superset hBp fun x hx => ⟨x, hx, rfl⟩)
  · exact (isCR_incl (h _ (Ultrafilter.mem_map.1 hD))).mono (by rintro _ ⟨x, hx, rfl⟩; exact hx)

/-- Without a rational solution of `A z = 1`, some essential CR set of positive integers has a
preimage without a row bound for two columns. -/
theorem exists_failure_pnat [Fintype ι] {A : Matrix ι κ ℚ} (h : ¬ ∃ z, A *ᵥ z = 1) :
    ∃ C : Set ℕ+, IsEssentialCR C ∧ ∀ R, ¬ RowBound (sol A C : Set (κ → ℕ+)) 2 R := by
  obtain ⟨θ, η, hη, h1⟩ := exists_not_rowBound (S := ℕ+) h
  obtain ⟨C, M, p, hC, hM, hnear⟩ := exists_localized θ hη
  refine ⟨C, hC, h1 C M p ⟨fun j => (hM j).1, fun x _ => ?_, fun x hx y hy j i h2 h3 h4 => ?_⟩⟩
  · exact Nat.cast_ne_zero.2 x.ne_zero
  · have := (hnear x hx y hy j i h2 h3 h4).1
    simpa [toInt] using this

/-- The same failure over the integers. -/
theorem exists_failure_int [Fintype ι] {A : Matrix ι κ ℚ} (h : ¬ ∃ z, A *ᵥ z = 1) :
    ∃ C : Set ℤ, IsEssentialCR C ∧ ∀ R, ¬ RowBound (sol A C : Set (κ → ℤ)) 2 R := by
  obtain ⟨θ, η, hη, h1⟩ := exists_not_rowBound (S := ℤ) h
  obtain ⟨C, M, p, hC, hM, hnear⟩ := exists_localized θ hη
  refine ⟨incl '' C, isEssentialCR_incl hC, h1 _ M p ⟨fun j => (hM j).1, ?_, ?_⟩⟩
  · rintro _ ⟨x, -, rfl⟩
    exact Nat.cast_ne_zero.2 x.ne_zero
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ j i h2 h3 h4
    have := (hnear x hx y hy j i h2 h3 h4).1
    simpa [toInt, incl] using this

/-! ### The integral criterion -/

/-- The elements congruent to one modulo `d` form a CR set. -/
theorem isCR_residue {d : ℕ} (hd : 0 < d) : IsCR {s : S | (d : ℤ) ∣ toInt s - 1} := by
  refine isCR_of_good fun k _ => ?_
  obtain ⟨n, hn, h⟩ := exists_dvd_sum d hd (Fin k)
  refine ⟨Fin n, inferInstance, ⟨⟨0, hn⟩⟩, fun x => ?_⟩
  obtain ⟨H, hH, h1⟩ := h fun t j => toInt (x t j)
  obtain ⟨one, hone⟩ := exists_toInt (S := S) 1 one_pos
  refine ⟨one, H, hH, fun j => ?_⟩
  change (d : ℤ) ∣ toInt _ - 1
  rw [toInt_shiftSum, hone, add_sub_cancel_left]
  exact h1 j

/-- A vector outside a subgroup of `ℤ^u` stays outside modulo some positive integer. -/
theorem exists_modulus [Finite ι] (N : Submodule ℤ (ι → ℤ)) {v : ι → ℤ} (hv : v ∉ N) :
    ∃ d : ℕ, 0 < d ∧ ∀ y ∈ N, ¬ ∀ i, (d : ℤ) ∣ v i - y i := by
  classical
  obtain ⟨n, snf⟩ := N.smithNormalForm (Pi.basisFun ℤ ι)
  -- a coordinate that detects the vector
  obtain ⟨i, g, hg, hgN⟩ : ∃ (i : ι) (g : ℤ), ¬ g ∣ snf.bM.repr v i ∧
      ∀ y ∈ N, g ∣ snf.bM.repr y i := by
    by_contra hcon
    push Not at hcon
    refine hv ?_
    have := Fintype.ofFinite ι
    rw [← snf.bM.sum_repr v]
    refine N.sum_mem fun i _ => ?_
    by_cases hi : i ∈ Set.range snf.f
    · obtain ⟨l, rfl⟩ := hi
      have h1 : snf.a l ∣ snf.bM.repr v (snf.f l) := by
        by_contra h1
        obtain ⟨y, hy, h2⟩ := hcon _ _ h1
        refine h2 ?_
        rw [show y = ((⟨y, hy⟩ : N) : ι → ℤ) from rfl, snf.repr_apply_embedding_eq_repr_smul,
          map_smul, Finsupp.smul_apply, smul_eq_mul]
        exact dvd_mul_right _ _
      obtain ⟨m, hm⟩ := h1
      rw [hm, mul_comm, mul_smul, ← snf.snf]
      exact N.smul_mem _ (snf.bN l).2
    · have h1 : (0 : ℤ) ∣ snf.bM.repr v i := by
        by_contra h1
        obtain ⟨y, hy, h2⟩ := hcon _ _ h1
        exact h2 (by rw [snf.repr_eq_zero_of_notMem_range ⟨y, hy⟩ hi])
      rw [zero_dvd_iff.1 h1, zero_smul]
      exact N.zero_mem
  have key : ∀ (d : ℕ) (y : ι → ℤ), (∀ i, (d : ℤ) ∣ v i - y i) →
      (d : ℤ) ∣ snf.bM.repr v i - snf.bM.repr y i := by
    intro d y h
    choose u hu using h
    have h1 : v = y + (d : ℤ) • u := funext fun i => by
      have := hu i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      omega
    rw [h1, map_add, map_smul]
    simp
  by_cases hg0 : g = 0
  · subst hg0
    rw [zero_dvd_iff] at hg
    refine ⟨(snf.bM.repr v i).natAbs + 1, Nat.succ_pos _, fun y hy h => hg ?_⟩
    have h1 := key _ y h
    rw [zero_dvd_iff.1 (hgN y hy), sub_zero] at h1
    refine Int.eq_zero_of_abs_lt_dvd h1 ?_
    push_cast
    rw [← Int.natCast_natAbs]
    omega
  · refine ⟨g.natAbs, Int.natAbs_pos.2 hg0, fun y hy h => hg ?_⟩
    have h1 := key _ y h
    rw [Int.natCast_natAbs, abs_dvd] at h1
    exact (dvd_sub_left (hgN y hy)).1 h1

/-- If `A z = 1` has no integral solution, the preimage of some residue class is empty. -/
theorem exists_empty_preimage [Finite ι] {A : Matrix ι κ ℚ} (h : ¬ ∃ z, ∀ i, im A z i = 1) :
    ∃ d : ℕ, 0 < d ∧ (sol A {s : ℤ | (d : ℤ) ∣ s - 1} : Set (κ → ℤ)) = ∅ := by
  let N : Submodule ℤ (ι → ℤ) := AddSubgroup.toIntSubmodule
    { carrier := {y | ∃ z, ∀ i, im A z i = (y i : ℚ)}
      zero_mem' := ⟨0, fun i => by simp⟩
      add_mem' := by
        rintro y y' ⟨z, hz⟩ ⟨z', hz'⟩
        exact ⟨z + z', fun i => by rw [map_add, Pi.add_apply, hz, hz']; simp⟩
      neg_mem' := by
        rintro y ⟨z, hz⟩
        exact ⟨-z, fun i => by rw [map_neg, Pi.neg_apply, hz]; simp⟩ }
  obtain ⟨d, hd, h1⟩ := exists_modulus N (v := 1) (by
    rintro ⟨z, hz⟩
    exact h ⟨z, fun i => by simpa using hz i⟩)
  refine ⟨d, hd, Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_⟩
  choose y hy hyx using hx
  refine h1 y ⟨_, hyx⟩ fun i => ?_
  rw [Pi.one_apply, ← dvd_neg, neg_sub]
  exact hy i

end EssentialCrMatrixPreimages
