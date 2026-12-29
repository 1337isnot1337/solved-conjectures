import Conjectures.HindmanStraussLargeness.FirstEntries
import Conjectures.HindmanStraussLargeness.Necessity
import Conjectures.HindmanStraussLargeness.Sufficiency
import Conjectures.EssentialCrMatrixPreimages

/-!
# Matrix preimages of D-sets, quasi-central sets and strongly central sets

For a rational matrix `A` with finitely many rows and columns, `solPNat A C` is the set of the
vectors `x` of positive integers such that all entries of `A x` belong to `C`. Hindman and Strauss
asked which of their results on the largeness of these sets need a condition on the rank.

* `largeness_tfae`: `A` is image partition regular exactly if the preimage of each D-set is a D-set,
  and exactly if the preimage of each quasi-central set is quasi-central.
* `strongly_central_iff`: the preimage of each strongly central set is strongly central exactly if
  all entries of `A` are nonnegative and the distinct rows of `A` are linearly independent.
* `pairs_dSet`, `pairs_quasiCentral`: the pairs `(x, y)` with `x`, `y` and `x + y` in a D-set form a
  D-set, and the same holds for quasi-central sets. The second statement answers Question 4.11 of
  Hindman and Strauss.
* `pairs_not_stronglyCentral`: for some strongly central set these pairs do not form a strongly
  central set.

The sums of ultrafilters are those of `Mathlib.Combinatorics.Hindman`: a set `B` belongs to `p + q`
if `{s | {t | s + t ∈ B} ∈ q} ∈ p`. No published theorem is assumed. The proof does not pass to a
first entries matrix, but uses ranks of the rows from `ImagePartitionRegular.exists_layers`. The
assertion for first entries matrices is proved in `firstEntries_density` and `firstEntries_quasi`.
-/

open Filter Matrix

namespace HindmanStraussLargeness

open HindmanStraussDensityJ (IsDSet IsDSetNat isDSet_solPNat upperBanachDensity upperDensity)
open HLSConsecutiveTriples (exists_minimalIdempotent)
open EssentialCrMatrixPreimages (ImagePartitionRegular solPNat schur mem_solPNat_schur
  imagePartitionRegular_schur)

attribute [local instance] Ultrafilter.add Ultrafilter.addSemigroup

/-- An idempotent on the positive integers in the closure of the smallest ideal whose members all
have positive upper Banach density. -/
theorem exists_common_idempotent_nat : ∃ p : Ultrafilter ℕ+, p + p = p ∧
    p ∈ closure (smallestIdeal (Ultrafilter ℕ+)) ∧ ∀ P ∈ p, 0 < upperDensity P := by
  obtain ⟨p, hp, -⟩ := exists_minimalIdempotent (pure (1 : ℕ+))
  -- the same idempotent on vectors with one coordinate
  let f : ℕ+ →ₙ+ (Unit → ℕ+) := ⟨fun n _ => n, fun _ _ => rfl⟩
  let g : (Unit → ℕ+) →ₙ+ ℕ+ := ⟨fun x => x (), fun _ _ => rfl⟩
  have hfg : ∀ q : Ultrafilter (Unit → ℕ+), (q.map g).map f = q := fun q =>
    Ultrafilter.coe_inj.1 (Filter.ext fun _ => Iff.rfl)
  refine ⟨p, hp.1, subset_closure (mem_smallestIdeal_of_minimal hp), fun P hP => ?_⟩
  refine density_of_mem_closure (p := p.map f)
    (subset_closure (mem_smallestIdeal.2 fun w => ?_)) _ hP
  obtain ⟨u, hu⟩ := hp.2 (w.map g)
  refine ⟨u.map f, ?_⟩
  conv_rhs => rw [← hu]
  rw [HLSConsecutiveTriples.map_add', HLSConsecutiveTriples.map_add', hfg]

/-- Preservation of a property of all members of an idempotent forces image partition
regularity. -/
theorem imagePartitionRegular_of_nonempty {ι κ : Type} [Fintype κ] {A : Matrix ι κ ℚ}
    {p : Ultrafilter ℕ+} (h : ∀ C ∈ p, (solPNat A C).Nonempty) : ImagePartitionRegular A := by
  intro r χ
  obtain ⟨a, ha⟩ := Ultrafilter.eventually_exists_iff.1
    (Eventually.of_forall (f := (p : Filter ℕ+)) (p := fun n => ∃ a, χ n = a) fun n => ⟨_, rfl⟩)
  exact ⟨a, h _ ha⟩

variable {ι κ : Type} [Finite ι] [Fintype κ]

/-- **D-sets and quasi-central sets.** For a rational matrix `A` the following are equivalent: `A` is
image partition regular; the preimage of each D-set is a D-set; the preimage of each quasi-central
set is quasi-central. There is no condition on the rank of `A`. -/
theorem largeness_tfae (A : Matrix ι κ ℚ) : List.TFAE
    [ImagePartitionRegular A,
     ∀ C : Set ℕ+, IsDSetNat C → IsDSet (solPNat A C),
     ∀ C : Set ℕ+, IsQuasiCentral C → IsQuasiCentral (solPNat A C)] := by
  obtain ⟨p, hp, hpK, hpD⟩ := exists_common_idempotent_nat
  tfae_have 1 → 2 := fun hA C hC => isDSet_solPNat hA hC
  tfae_have 1 → 3 := by
    rintro hA C ⟨q, hqK, hq, hCq⟩
    have := Fintype.ofFinite ι
    obtain ⟨ρ, g, hg, hAg⟩ := hA.exists_layers
    obtain ⟨w, hw, hwK, h⟩ := exists_common regular_piecewiseSyndetic hq fun P hP =>
      piecewiseSyndetic_sol hg hAg hq (mem_closure_smallestIdeal.1 hqK) hP
    exact ⟨w, mem_closure_smallestIdeal.2 hwK, hw, h C hCq⟩
  tfae_have 2 → 1 := fun h => imagePartitionRegular_of_nonempty (p := p) fun C hC => by
    obtain ⟨q, -, h1, -⟩ := h C ⟨p, hp, hC, hpD⟩
    exact q.nonempty_of_mem h1
  tfae_have 3 → 1 := fun h => imagePartitionRegular_of_nonempty (p := p) fun C hC => by
    obtain ⟨q, -, -, h1⟩ := h C ⟨p, hpK, hp, hC⟩
    exact q.nonempty_of_mem h1
  tfae_finish

/-- **Strongly central sets.** The preimage of each strongly central set under a rational matrix `A`
is strongly central exactly if all entries of `A` are nonnegative and the distinct rows of `A` are
linearly independent. -/
theorem strongly_central_iff (A : Matrix ι κ ℚ) :
    (∀ C : Set ℕ+, IsStronglyCentral C → IsStronglyCentral (solPNat A C)) ↔
      (∀ i j, 0 ≤ A i j) ∧ LinearIndependent ℚ ((↑) : Set.range A → κ → ℚ) := by
  -- the matrix of the distinct rows
  let A' : Matrix (Set.range A) κ ℚ := fun r => r
  have hsol : ∀ C, solPNat A' C = solPNat A C := fun C => Set.ext fun x =>
    ⟨fun h i => h ⟨A i, i, rfl⟩, fun h => by rintro ⟨_, i, rfl⟩; exact h i⟩
  have : Finite (Set.range A) := Set.finite_range A |>.to_subtype
  have := Fintype.ofFinite (Set.range A)
  simp only [← hsol]
  constructor
  · intro h
    have h0 : ∀ r j, 0 ≤ A' r j := nonneg_of_strong h
    refine ⟨fun i j => h0 ⟨A i, i, rfl⟩ j, ?_⟩
    by_contra hdep
    rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.linearIndependent_iff] at hdep
    push Not at hdep
    obtain ⟨b, hb, r, hr⟩ := hdep
    obtain ⟨C, hC, h1⟩ := exists_failure (A := A') Subtype.val_injective h0
      (row_ne_zero_of_strong h) (b := b) (fun h2 => hr (congrFun h2 r)) fun j => by
        have := congrFun hb j
        simpa [A'] using this
    exact h1 (h C hC)
  · rintro ⟨h0, hA⟩ C hC
    exact isStronglyCentral_solPNat (by rintro ⟨_, i, rfl⟩ j; exact h0 i j) hA hC

/-! ### The forms `x`, `y`, `x + y` -/

theorem solPNat_schur (C : Set ℕ+) :
    solPNat schur C = {x : Fin 2 → ℕ+ | x 0 ∈ C ∧ x 1 ∈ C ∧ x 0 + x 1 ∈ C} :=
  Set.ext fun _ => mem_solPNat_schur

/-- The pairs with both entries and their sum in a D-set form a D-set. -/
theorem pairs_dSet {C : Set ℕ+} (hC : IsDSetNat C) :
    IsDSet {x : Fin 2 → ℕ+ | x 0 ∈ C ∧ x 1 ∈ C ∧ x 0 + x 1 ∈ C} :=
  have h : ImagePartitionRegular schur ↔ ∀ C, IsDSetNat C → IsDSet (solPNat schur C) :=
    (largeness_tfae schur).out 1 2
  solPNat_schur C ▸ h.1 imagePartitionRegular_schur C hC

/-- **The answer to Question 4.11.** The pairs with both entries and their sum in a quasi-central set
form a quasi-central set. -/
theorem pairs_quasiCentral {C : Set ℕ+} (hC : IsQuasiCentral C) :
    IsQuasiCentral {x : Fin 2 → ℕ+ | x 0 ∈ C ∧ x 1 ∈ C ∧ x 0 + x 1 ∈ C} :=
  have h : ImagePartitionRegular schur ↔
      ∀ C, IsQuasiCentral C → IsQuasiCentral (solPNat schur C) :=
    (largeness_tfae schur).out 1 3
  solPNat_schur C ▸ h.1 imagePartitionRegular_schur C hC

/-- For some strongly central set the pairs with both entries and their sum in the set do not form a
strongly central set. -/
theorem pairs_not_stronglyCentral : ∃ C : Set ℕ+, IsStronglyCentral C ∧
    ¬ IsStronglyCentral {x : Fin 2 → ℕ+ | x 0 ∈ C ∧ x 1 ∈ C ∧ x 0 + x 1 ∈ C} := by
  by_contra! hcon
  obtain ⟨-, h⟩ := (strongly_central_iff schur).1 fun C hC => solPNat_schur C ▸ hcon C hC
  have hinj : Function.Injective fun i : Fin 3 => (⟨schur i, i, rfl⟩ : Set.range schur) := by
    intro i i' h
    have h1 : schur i = schur i' := congrArg Subtype.val h
    have h2 := congrFun h1 0
    have h3 := congrFun h1 1
    fin_cases i <;> fin_cases i' <;> simp [schur] at h2 h3 ⊢
  have h1 := Fintype.linearIndependent_iff.1 (h.comp _ hinj) ![1, 1, -1] (by
    funext j
    fin_cases j <;> simp [Fin.sum_univ_three, schur]) 0
  simp at h1

/-! ### Sparse changes from the distances between successive changes -/

/-- If the distances between the changes of `H` tend to infinity, then `H` has sparse changes in the
sense of `SparseChanges`. Here `n` is a change if exactly one of `n` and `n + 1` belongs to `H`, and
finitely many changes are allowed. -/
theorem sparseChanges_of_distances {H : Set ℕ+}
    (h : ∀ D : ℕ, ∃ N : ℕ+, ∀ n m : ℕ+, N ≤ n → n < m → n ∈ change H 1 → m ∈ change H 1 →
      (n : ℕ) + D < m) : SparseChanges H := by
  -- a change for the shift `a` comes from a change between successive integers
  have key : ∀ (a : ℕ) (n : ℕ+) (ha : 0 < a), n ∈ change H ⟨a, ha⟩ →
      ∃ c : ℕ+, n ≤ c ∧ (c : ℕ) < n + a ∧ c ∈ change H 1 := by
    intro a
    induction a with
    | zero => exact fun n ha => absurd ha (lt_irrefl 0)
    | succ a ih =>
      intro n ha hn
      rcases Nat.eq_zero_or_pos a with rfl | ha'
      · exact ⟨n, le_rfl, Nat.lt_succ_self _, hn⟩
      · by_cases h1 : n ∈ change H ⟨a, ha'⟩
        · obtain ⟨c, h2, h3, h4⟩ := ih n ha' h1
          exact ⟨c, h2, by omega, h4⟩
        · refine ⟨⟨a, ha'⟩ + n, ?_, ?_, fun h2 => ?_⟩
          · change (n : ℕ) ≤ a + n
            omega
          · change a + (n : ℕ) < n + (a + 1)
            omega
          · let A : ℕ+ := ⟨a, ha'⟩
            let A' : ℕ+ := ⟨a + 1, ha⟩
            have h3 : 1 + (A + n) = A' + n := PNat.coe_injective (by
              change 1 + (a + (n : ℕ)) = a + 1 + n
              omega)
            change A + n ∈ H ↔ 1 + (A + n) ∈ H at h2
            rw [h3] at h2
            exact hn ((not_not.1 h1).trans h2)
  intro a
  refine ⟨a, fun δ hδ => ?_⟩
  obtain ⟨N, hN⟩ := h (δ + a)
  refine ⟨N, fun n hn h1 h2 => ?_⟩
  obtain ⟨c, h3, h4, h5⟩ := key a n a.pos h1
  obtain ⟨d, h6, h7, h8⟩ := key a (δ + n) a.pos h2
  have h3' : (n : ℕ) ≤ c := h3
  have h6' : (δ : ℕ) + n ≤ d := h6
  have h7' : (d : ℕ) < δ + n + a := h7
  have h9 := hN c d (hn.trans h3) (show (c : ℕ) < d by omega) h5 h8
  omega

/-! ### The odd numbers -/

/-- The odd numbers are piecewise syndetic and have positive upper Banach density, but no `x`, `y`
and `x + y` are all odd. So an idempotent is needed in the hypotheses of `pairs_dSet` and
`pairs_quasiCentral`. -/
theorem odd_example : HindmanStraussDensityJ.IsPiecewiseSyndetic {n : ℕ+ | Odd (n : ℕ)} ∧
    0 < upperDensity {n : ℕ+ | Odd (n : ℕ)} ∧
    {x : Fin 2 → ℕ+ | Odd (x 0 : ℕ) ∧ Odd (x 1 : ℕ) ∧ Odd ((x 0 + x 1 : ℕ+) : ℕ)} = ∅ := by
  have key : ∀ n : ℕ+, ∃ g ∈ ({1, 2} : Finset ℕ+), Odd ((g + n : ℕ+) : ℕ) := fun n => by
    rcases Nat.even_or_odd (n : ℕ) with h | h
    · exact ⟨1, by simp, by rw [PNat.add_coe]; exact odd_one.add_even h⟩
    · exact ⟨2, by simp, by rw [PNat.add_coe]; exact even_two.add_odd h⟩
  refine ⟨⟨{1, 2}, fun F => ⟨1, fun f _ => key _⟩⟩, density_of_piecewiseSyndetic
    ⟨{fun _ => 1, fun _ => 2}, fun F => ⟨1, fun f _ => ?_⟩⟩, ?_⟩
  · obtain ⟨g, hg, h⟩ := key (f () + 1)
    refine ⟨fun _ => g, ?_, h⟩
    rcases Finset.mem_insert.1 hg with rfl | hg
    · exact Finset.mem_insert_self _ _
    · rw [Finset.mem_singleton.1 hg]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · refine Set.eq_empty_of_forall_notMem fun x ⟨h0, h1, h2⟩ => ?_
    rw [PNat.add_coe] at h2
    exact Nat.not_odd_iff_even.2 (h0.add_odd h1) h2

end HindmanStraussLargeness
