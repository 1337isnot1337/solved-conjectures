import Conjectures.MetschPlaneBlockers.Blocking
import Conjectures.MetschPlaneBlockers.Lemma1
import Conjectures.MetschPlaneBlockers.Recursion

/-!
# Metsch's conjecture on lines blocking the planes of `PG(5,q)`

See `results/metsch-plane-blockers/FORMALIZATION.md` for the scope of this
module.  The projective space `PG(5,q)` is the lattice of subspaces of `K⁶`
(`Fin 6 → K`) for a finite field `K` with `q` elements; lines and planes are the
subspaces of vector-space dimension `2` and `3`.

Proved here:

* Metsch's family, with exactly `F(q) = q^6 + 2q^4 + 2q^3 + 2q^2 + q` lines
  blocking every plane, exists for every finite field (`metsch_upper_bound`), so
  the minimum `f(5,q)` is at most `F(q)`;
* Section 1 of the note: the excess identity and bound (`excess_eq`,
  `excess_le`), `s_l ≥ 0` for lines outside the family (`sLine_nonneg`) and
  Lemma 1 (`lemma1`), for any six-dimensional space over a finite field;
* Section 7, conditional on Metsch's conjecture for `K`: a family of lines of
  `PG(6,q)` blocking all planes has at least `F(q)(q⁷ - 1)/(q⁵ - 1)` members
  (`pg6_bound_of_conjecture`; the recursion is proved, not assumed), hence at
  least `500` for `q = 2` and `8726` for `q = 3` (`pg6_values_of_conjecture`);
* the numerical values `F(2) = 122`, `F(3) = 966` and the arithmetic identity
  behind equation (1).

The conjecture itself (`MetschConjecture`, the lower bound `f(5,q) ≥ F(q)`) is
stated but not proved: Sections 2 to 6 of the note (Proposition 2, Lemmas 3 to 6
and the finite searches for `q = 2, 3`) are not formalized.
-/

namespace MetschPlaneBlockers

open Module

/-- **Metsch's construction** (Theorem 1.2 of Metsch 2004, proved in the
introduction of the note): for every finite field `K` with `q` elements there is a
family of exactly `F(q)` lines of `PG(5,q)` such that every plane contains one of
them. -/
theorem metsch_upper_bound (K : Type*) [Field K] [Fintype K] :
    ∃ S : Finset (Submodule K (Fin 6 → K)), IsLineFamily S ∧ BlocksPlanes S ∧
      S.card = metschF (Fintype.card K) := by
  classical
  have : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K (ringChar K)⟩
  let L := FiniteField.Extension K (ringChar K) 2
  let _ : Fintype L := Fintype.ofFinite L
  have hL : finrank K L = 2 := FiniteField.finrank_extension K (ringChar K) 2
  have hcard : Nat.card (Projectivization K (K × K)) = Nat.card (Projectivization K L) := by
    rw [Projectivization.card_of_finrank_two K (K × K) (by simp [Module.finrank_prod]),
      Projectivization.card_of_finrank_two K L hL]
  obtain ⟨e⟩ := Finite.card_eq.mp hcard
  have h6 : finrank K (Amb K L) = finrank K (Fin 6 → K) := by
    rw [finrank_amb hL, Module.finrank_fin_fun]
  obtain ⟨hS, hB, hc⟩ := transfer (LinearEquiv.ofFinrankEq _ _ h6) (metschFamily e)
    (metschFamily_isLineFamily hL e) (metschFamily_blocks hL e)
  exact ⟨_, hS, hB, hc.trans (card_metschFamily hL e)⟩

/-- Under Metsch's conjecture, `F(q)` is exactly the minimum size of a family of
lines of `PG(5,q)` blocking all planes. -/
theorem metsch_min_eq_of_conjecture (K : Type*) [Field K] [Fintype K]
    (h : MetschConjecture K) :
    IsLeast {n | ∃ S : Finset (Submodule K (Fin 6 → K)), IsLineFamily S ∧ BlocksPlanes S ∧
      S.card = n} (metschF (Fintype.card K)) := by
  refine ⟨metsch_upper_bound K, ?_⟩
  rintro n ⟨S, hS, hB, rfl⟩
  exact h S hS hB

/-- Lemma 1 of the note, stated for `PG(5,q) = ℙ(K⁶)`. -/
theorem lemma1_pg5 (K : Type*) [Field K] [Fintype K] (B : Finset (Submodule K (Fin 6 → K)))
    (hS : IsLineFamily B) (hB : BlocksPlanes B) (hcard : B.card + 1 ≤ metschF (Fintype.card K)) :
    ∃ l : Submodule K (Fin 6 → K), Lemma1Line B l :=
  lemma1 B (Module.finrank_fin_fun K) hS hB hcard

/-- The smallest values `F(2) = 122` and `F(3) = 966`. -/
theorem metschF_two_three : metschF 2 = 122 ∧ metschF 3 = 966 := by decide

/-- The count of the construction: `(q² + 1)q⁴ + (q + 1)(q³ + q² + q) = F(q)`. -/
theorem construction_count (q : ℕ) :
    (q ^ 2 + 1) * q ^ 4 + (q + 1) * (q ^ 3 + q ^ 2 + q) = metschF q := by
  unfold metschF; ring

/-- The arithmetic behind equation (1): with `D = q² + 1`, `Q = q² + q + 1`,
`N = (q + 1)D`, one has `N + s + q²DQ - qR + Σ = F + 1 + s + q(q⁴ - R) + Σ`. -/
theorem equation_one_arith (q s R σ : ℤ) :
    (q + 1) * (q ^ 2 + 1) + s + q ^ 2 * (q ^ 2 + 1) * (q ^ 2 + q + 1) - q * R + σ =
      ((q ^ 6 + 2 * q ^ 4 + 2 * q ^ 3 + 2 * q ^ 2 + q) + 1 + s + q * (q ^ 4 - R) + σ) := by
  ring

/-- Section 7: the values `⌈F(q)(q⁷ - 1)/(q⁵ - 1)⌉` are `500` for `q = 2` and
`8726` for `q = 3` (ceiling written as `(a + b - 1) / b`). -/
theorem section7_values :
    (metschF 2 * (2 ^ 7 - 1) + (2 ^ 5 - 1) - 1) / (2 ^ 5 - 1) = 500 ∧
      (metschF 3 * (3 ^ 7 - 1) + (3 ^ 5 - 1) - 1) / (3 ^ 5 - 1) = 8726 := by
  decide

end MetschPlaneBlockers



namespace MetschPlaneBlockers

open Module

/-- The hypotheses of `MetschConjecture` are not vacuous the trivial way: the empty
family blocks no plane of `K⁶`, since `K⁶` has a subspace of dimension 3. -/
theorem not_blocksPlanes_empty (K : Type*) [Field K] [Fintype K] :
    ¬ BlocksPlanes (∅ : Finset (Submodule K (Fin 6 → K))) := by
  intro h
  obtain ⟨π, hπ⟩ : ∃ π : Submodule K (Fin 6 → K), finrank K π = 3 := by
    let f : Fin 6 → Fin 3 := fun i => ⟨i.val % 3, Nat.mod_lt _ (by norm_num)⟩
    have hf : Function.Surjective f := fun j => ⟨⟨j.val, by omega⟩, Fin.ext (Nat.mod_eq_of_lt j.isLt)⟩
    refine ⟨LinearMap.range (LinearMap.funLeft K K f), ?_⟩
    rw [LinearMap.finrank_range_of_inj (LinearMap.funLeft_injective_of_surjective K K f hf),
      Module.finrank_fin_fun]
  obtain ⟨ℓ, hℓ, -⟩ := h π hπ
  simp at hℓ

/-- Instance of the upper bound for `𝔽₂`: a blocking family of exactly 122 lines. -/
example : ∃ S : Finset (Submodule (ZMod 2) (Fin 6 → ZMod 2)), IsLineFamily S ∧
    BlocksPlanes S ∧ S.card = 122 := by
  obtain ⟨S, h1, h2, h3⟩ := metsch_upper_bound (ZMod 2)
  exact ⟨S, h1, h2, by rw [h3, ZMod.card]; decide⟩

end MetschPlaneBlockers
