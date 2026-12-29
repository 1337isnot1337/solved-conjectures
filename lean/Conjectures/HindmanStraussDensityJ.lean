import Conjectures.HindmanStraussDensityJ.JSetExample
import Conjectures.HindmanStraussDensityJ.Lemmas
import Conjectures.HindmanStraussDensityJ.PiecewiseSyndetic

/-!
# Positive density, J-sets and the comparison theorem of Hindman and Strauss

For a rational matrix `A` with finitely many rows and columns, `solPNat A C` is the set of the
vectors `x` of positive integers such that all entries of `A x` belong to `C`. Condition (h) of the
comparison theorem of Hindman and Strauss is `Unital A`: the matrix `A` is image partition regular
over the positive integers and `A z = 1` for some integer vector `z`. This development answers their
Question 5.7.

* `density_tfae`: `solPNat A C` has positive upper Banach density for all `C` of positive upper
  Banach density exactly if it is nonempty for all such `C`, and exactly if condition (h) holds.
* `question_5_7`: the analogous statements for J-sets do not follow from condition (h).
* `piecewiseSyndetic_tfae`: conditions (a), (e) and (h) are equivalent.
* `posShift_isJSet_tfae`, `posShift_density_tfae`: the strong forms for J-sets and positive density
  are equivalent to condition (h) if they are defined with positive shifts.
* `negShift_counterexample`: with negative shifts the strong forms do not follow from condition (h),
  even for a matrix of full rank.
* `negShift_isJSet_iff`, `negShift_density_iff`: the criterion for negative shifts and matrices with
  nonnegative entries.

No published theorem is assumed. In particular the density Hales–Jewett theorem is proved in
`density_hales_jewett`. Limiting proportions in boxes are replaced by invariant means on the integer
vectors (`exists_mean_of_le`, `le_of_mean`), and the first entries matrices in the proof of the main
theorem by the ranks of the rows from `ImagePartitionRegular.exists_layers`.
-/

namespace HindmanStraussDensityJ

open EssentialCrMatrixPreimages (ImagePartitionRegular solPNat IsJSet)

variable {ι κ : Type} [Finite ι] [Fintype κ]

/-- **The density theorem.** For a rational matrix `A` the following are equivalent: the preimage of
each set of positive upper Banach density has positive upper Banach density; the preimage of each
such set is nonempty; `A` is image partition regular and `A z = 1` for some integer vector `z`. -/
theorem density_tfae (A : Matrix ι κ ℚ) : List.TFAE
    [∀ C : Set ℕ+, 0 < upperDensity C → 0 < upperBanachDensity (solPNat A C),
     ∀ C : Set ℕ+, 0 < upperDensity C → (solPNat A C).Nonempty,
     Unital A] := by
  tfae_have 1 → 2 := fun h C hC => by
    by_contra hcon
    have h1 := h C hC
    rw [Set.not_nonempty_iff_eq_empty.1 hcon] at h1
    exact regular_density.empty h1
  tfae_have 2 → 3 := fun h => ⟨fun _ χ => (exists_dense_class χ).imp fun _ ha => h _ ha,
    (exists_unit_solution fun _ hd => h _ (density_residue hd)).imp fun _ hz => funext hz⟩
  tfae_have 3 → 1 := fun ⟨hA, _, hz⟩ _ hC => density_preimage hA (congrFun hz) hC
  tfae_finish

/-- **The answer to Question 5.7.** Condition (h) is equivalent to the preservation of positive upper
Banach density and to the existence of images in all sets of positive upper Banach density. For some
matrix with condition (h) one J-set of positive integers has an empty preimage, so neither the
existence nor the preservation statement for J-sets follows from condition (h). -/
theorem question_5_7 :
    (∀ (u v : ℕ) (A : Matrix (Fin u) (Fin v) ℚ),
      (Unital A ↔ ∀ C : Set ℕ+, 0 < upperDensity C → 0 < upperBanachDensity (solPNat A C)) ∧
      (Unital A ↔ ∀ C : Set ℕ+, 0 < upperDensity C → (solPNat A C).Nonempty)) ∧
    ∃ A : Matrix (Fin 12) (Fin 4) ℚ, Unital A ∧
      (¬ ∀ C : Set ℕ+, IsJSet C → (solPNat A C).Nonempty) ∧
      ¬ ∀ C : Set ℕ+, IsJSet C → IsJSet (solPNat A C) := by
  refine ⟨fun u v A => ⟨(density_tfae A).out 3 1, (density_tfae A).out 3 2⟩, ?_⟩
  obtain ⟨⟨h1, z, h2⟩, C, h3, h4⟩ := jSet_counterexample
  let e : Fin 12 ≃ Fin 4 × Fin 3 := (finProdFinEquiv (m := 4) (n := 3)).symm
  have h5 : ∀ C, solPNat (jMatrix.submatrix e id) C = solPNat jMatrix C := fun C =>
    Set.ext fun x => ⟨fun h i => by
      obtain ⟨i, rfl⟩ := e.surjective i
      exact h i, fun h i => h (e i)⟩
  have h6 : ¬ (solPNat (jMatrix.submatrix e id) C).Nonempty := by
    rw [h5, h4]
    exact Set.not_nonempty_empty
  refine ⟨jMatrix.submatrix e id, ⟨fun r χ => ?_, z, funext fun i => congrFun h2 (e i)⟩,
    fun h => h6 (h C h3), fun h => h6 ?_⟩
  · obtain ⟨a, ha⟩ := h1 r χ
    exact ⟨a, (h5 _).symm ▸ ha⟩
  · obtain ⟨a, H, -, h7⟩ := h C h3 1 le_rfl fun _ _ _ => 1
    exact ⟨_, h7 0⟩

/-! ### Cubes, and the lower density of the sets `U j` -/

open Finset Filter
open scoped Classical

/-- **Cubes may replace boxes.** The upper Banach density is the infimum over `L` of the supremum of
the proportions in the cubes of side `L`. -/
theorem upperBanachDensity_eq_cubes {κ : Type} [Fintype κ] (V : Set (κ → ℕ+)) :
    upperBanachDensity V = ⨅ L : ℕ+, ⨆ a : κ → ℕ+, proportion V (box a fun _ => L) := by
  have hb : ∀ L : ℕ+, BddAbove (Set.range fun a : κ → ℕ+ => proportion V (box a fun _ => L)) :=
    fun L => ⟨1, by rintro _ ⟨a, rfl⟩; exact proportion_le_one _ _⟩
  refine le_antisymm (le_ciInf fun L => ?_) ?_
  · -- the average over the translates of one cube
    obtain ⟨M, hM, hF, h⟩ := exists_mean_of_le (le_refl (upperBanachDensity V))
    let B : Finset (κ → ℕ+) := box (fun _ => 1) fun _ => L
    have hB : (0 : ℝ) < #B := by exact_mod_cast card_pos.2 (box_nonempty _ _)
    set s := ⨆ a : κ → ℕ+, proportion V (box a fun _ => L)
    have hs : 0 ≤ s := Real.iSup_nonneg fun a => proportion_nonneg _ _
    have key : ∀ x : κ → ℤ, (∑ y ∈ B, ind (toZ '' V) (x + toZ y)) ≤
        s * #B + #B * ind {x : κ → ℤ | ∀ j, 0 < x j}ᶜ x := by
      intro x
      by_cases hx : ∀ j, 0 < x j
      · obtain ⟨u, rfl⟩ := exists_toZ hx
        rw [ind_of_notMem fun h : toZ u ∈ {x : κ → ℤ | ∀ j, 0 < x j}ᶜ => h hx, mul_zero, add_zero]
        have h1 : box (u + fun _ => 1) (fun _ => L) = B.map (addLeftEmbedding u) := by
          ext y
          simp only [Finset.mem_map, box, B, Fintype.mem_piFinset, Finset.mem_Ico, Pi.add_apply]
          constructor
          · intro hy
            have h2 : ∀ j, u j < y j := fun j => lt_of_lt_of_le (PNat.lt_add_right _ _) (hy j).1
            refine ⟨fun j => y j - u j, fun j => ⟨one_le, ?_⟩, funext fun j => ?_⟩
            · have h3 := (hy j).2
              rw [← PNat.add_sub_of_lt (h2 j), add_assoc] at h3
              exact lt_of_add_lt_add_left h3
            · exact PNat.add_sub_of_lt (h2 j)
          · rintro ⟨z, hz, rfl⟩ j
            refine ⟨add_le_add_right (hz j).1 _, ?_⟩
            change u j + z j < _
            rw [add_assoc]
            exact add_lt_add_right (hz j).2 _
        have h2 := le_ciSup (hb L) (u + fun _ => 1)
        rw [proportion_eq, h1, card_map, sum_map, div_le_iff₀ hB] at h2
        refine le_trans (le_of_eq (sum_congr rfl fun y _ => ind_congr ?_)) h2
        have h3 : toZ u + toZ y = toZ (addLeftEmbedding u y) := funext fun j => by simp [toZ]
        rw [h3, toZ_injective.mem_set_image]
      · rw [ind_of_mem (A := {x : κ → ℤ | ∀ j, 0 < x j}ᶜ) hx, mul_one]
        have : (∑ y ∈ B, ind (toZ '' V) (x + toZ y)) ≤ #B :=
          (sum_le_sum fun y _ => ind_le_one _ _).trans (by simp)
        nlinarith
    have h1 : ∀ y : κ → ℕ+, Bd fun x : κ → ℤ => ind (toZ '' V) (x + toZ y) :=
      fun y => (Bd.ind _).comp fun x => x + toZ y
    have h2 := M.mono (Bd.sum fun y _ => h1 y)
      ((Bd.const (s * #B)).add ((Bd.ind {x : κ → ℤ | ∀ j, 0 < x j}ᶜ).smul (#B : ℝ))) key
    rw [M.sum _ h1, sum_congr rfl fun y _ => hM (toZ y) (Bd.ind _), sum_const, nsmul_eq_mul,
      M.add (Bd.const _) ((Bd.ind _).smul _), M.const, M.smul _ (Bd.ind _)] at h2
    have h3 : M.val (ind {x : κ → ℤ | ∀ j, 0 < x j}ᶜ) = 0 := by
      have := M.mass_compl {x : κ → ℤ | ∀ j, 0 < x j}
      rw [hF 0, sub_self] at this
      exact this
    rw [h3, mul_zero, add_zero, mul_comm s] at h2
    exact h.trans (le_of_mul_le_mul_left h2 hB)
  · refine le_ciInf fun L => (ciInf_le ⟨0, ?_⟩ L).trans (ciSup_le fun a => ?_)
    · rintro _ ⟨L, rfl⟩
      exact Real.iSup_nonneg fun a => proportion_nonneg _ _
    · exact le_ciSup (bddAbove_proportion V L) ⟨(a, fun _ => L), fun _ => le_rfl⟩

/-- For `N ≥ 2 ^ (4 j)` the set `U j` contains at least `N / 2 ^ (j + 2)` of the numbers up to
`N`. -/
theorem le_card_U {j : ℕ} (hj : 16 ≤ j) {N : ℕ} (hN : 2 ^ (4 * j) ≤ N) :
    N ≤ 2 ^ (j + 2) * #((Icc 1 N).filter fun n => ∃ u ∈ U j, (u : ℕ) = n) := by
  have hN0 : N ≠ 0 := by have : 0 < 2 ^ (4 * j) := by positivity
                         omega
  set m := Nat.log 2 N
  have hm : 4 * j ≤ m := Nat.le_log_of_pow_le one_lt_two hN
  have h1 : 2 ^ m ≤ N := Nat.pow_log_le_self 2 hN0
  have h2 : N < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self one_lt_two N
  have h3 : #(low j m) ≤ #((Icc 1 N).filter fun n => ∃ u ∈ U j, (u : ℕ) = n) :=
    card_le_card fun n hn => by
      have h4 := mem_filter.1 hn
      exact mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h4.2.1, (mem_range.1 h4.1).le.trans h1⟩,
        low_subset hj hn⟩
  have h4 := (Nat.le_add_right _ _).trans ((card_low hj m hm).trans h3)
  refine h2.le.trans ((le_of_eq ?_).trans (Nat.mul_le_mul_left (2 ^ (j + 2)) h4))
  rw [← pow_add]
  congr 1
  omega

/-- The sets `U j` have positive lower density. -/
theorem lowerDensity_U_pos {j : ℕ} (hj : 16 ≤ j) :
    0 < liminf (fun N : ℕ =>
      (#((Icc 1 N).filter fun n => ∃ u ∈ U j, (u : ℕ) = n) : ℝ) / N) atTop := by
  have hc : (0 : ℝ) < 1 / 2 ^ (j + 2) := by positivity
  refine hc.trans_le (le_liminf_of_le ?_ ?_)
  · refine IsBoundedUnder.isCoboundedUnder_ge ⟨1, ?_⟩
    refine eventually_map.2 (Eventually.of_forall fun N => ?_)
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    exact_mod_cast (card_filter_le _ _).trans (by simp)
  · filter_upwards [eventually_ge_atTop (2 ^ (4 * j))] with N hN
    have h0 : (0 : ℝ) < N := by
      have : 0 < 2 ^ (4 * j) := by positivity
      exact_mod_cast this.trans_le hN
    rw [div_le_div_iff₀ (by positivity) h0, one_mul, mul_comm]
    exact_mod_cast le_card_U hj hN

end HindmanStraussDensityJ
