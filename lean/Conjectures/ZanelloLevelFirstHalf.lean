import Conjectures.ZanelloLevelFirstHalf.Codimension

/-!
# The first half of a level Hilbert function in three variables

Zanello's Question 6 asks whether level Hilbert functions of codimension three and type two are
flawless and have a differentiable first half. This file proves both for every type and over every
field.

A standard graded Artinian algebra is a quotient of a polynomial ring by a homogeneous ideal. The
predicate `ZanelloLevelInterval.IsLevelAlgebra I e` says that the quotient by `I` is level of socle
degree `e`, and `ZanelloLevelInterval.hilbertFunction I` is its Hilbert function.

* `finrank_le_finrank_gradedPiece_mul` is Theorem 1. Multiplication by the forms of degree `t` does
  not lower the dimension of a subspace of the piece of degree `i` if `2 * i + t ≤ e`.
* `IsLevelHilbert.le_of_add_le` and `IsLevelHilbert.isOSequence_firstDiff` are Theorem 2 for all
  level algebras of codimension at most three.
* `exists_common_factor_of_growth` is Lemma 1 on the common factor.
* `exists_orderIdeal_example` and `not_isLevelHilbert_example` treat the sequence
  `1, 3, 6, 9, 10, 11, 13`.

The proof of Theorem 1 for Gorenstein algebras is in `Gorenstein`, the passage to level algebras is
in `Level`, and the O-sequence is obtained in `Differences`. That last step uses a linear form with
coefficients in a division ring, from `GorensteinHilbertMinima.NcRank`, and Macaulay's bound for
monomials, from `GorensteinHilbertMinima.MacaulayBound`.
-/

namespace ZanelloLevelFirstHalf

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Pol gradedPiece hilbertFunction hilbertFunction_add IsLevelAlgebra
  IsLevelHilbert)
open GorensteinHilbertMinima (cnt deg dec dec_le deg_dec isLowerSet_of_dec growth le_growth_iff
  shad_cnt_le)

universe u

variable {K : Type u} [Field K]

/-- **Theorem 1.** Let the quotient `A` of `K[x, y, z]` by `I` be level of socle degree `e`, of any
type. If `t ≤ e - 2 i`, then `dim (S_t U) ≥ dim U` for every subspace `U` of `A_i`. The product
`gradedPiece I t * U` is the span of the products of elements of `A_t` and `U`. -/
theorem finrank_le_finrank_gradedPiece_mul {I : Ideal (MvPolynomial (Fin 3) K)} {e : ℕ}
    (hI : IsLevelAlgebra I e) {i t : ℕ} (h : 2 * i + t ≤ e)
    (U : Submodule K (MvPolynomial (Fin 3) K ⧸ I)) (hU : U ≤ gradedPiece I i) :
    finrank K U ≤ finrank K ↥(gradedPiece I t * U) := finrank_le_finrank_mul hI h hU

/-- **Theorem 2, first part.** The Hilbert function of a level algebra of socle degree `e` and
codimension at most three satisfies `h_i ≤ h_j` whenever `i ≤ j ≤ e - i`. -/
theorem IsLevelHilbert.le_of_add_le {e : ℕ} {h : ℕ → ℕ} (hh : IsLevelHilbert K e h)
    (h3 : h 1 ≤ 3) {i j : ℕ} (hij : i ≤ j) (hje : i + j ≤ e) : h i ≤ h j := by
  obtain ⟨n, I, hI, hIh⟩ := hh
  obtain ⟨I', hI', hI'h⟩ := exists_three_variables hI (by rwa [hIh])
  rw [← hIh i, ← hIh j, ← hI'h i, ← hI'h j]
  exact hilbertFunction_le hI' hij hje

/-- The Hilbert function of a level algebra of codimension at most three is flawless. -/
theorem IsLevelHilbert.flawless {e : ℕ} {h : ℕ → ℕ} (hh : IsLevelHilbert K e h) (h3 : h 1 ≤ 3)
    {i : ℕ} (hi : 2 * i ≤ e) : h i ≤ h (e - i) :=
  IsLevelHilbert.le_of_add_le hh h3 (by omega) (by omega)

/-- **Theorem 2, second part.** Let `h` be the Hilbert function of a level algebra of socle degree
`e` and codimension at most three, and let `m = ⌊(e + 1) / 2⌋`. The differences
`h_0, h_1 - h_0, …, h_m - h_(m-1)` count the monomials of degrees `0, …, m` in a set of monomials
closed under divisors. -/
theorem IsLevelHilbert.isOSequence_firstDiff {e : ℕ} {h : ℕ → ℕ} (hh : IsLevelHilbert K e h)
    (h3 : h 1 ≤ 3) : IsOSequence (firstDiff h) ((e + 1) / 2) := by
  obtain ⟨n, I, hI, hIh⟩ := hh
  obtain ⟨I', hI', hI'h⟩ := exists_three_variables hI (by rwa [hIh])
  obtain rfl : hilbertFunction I' = h := _root_.funext fun j => (hI'h j).trans (hIh j)
  exact ZanelloLevelFirstHalf.isOSequence_firstDiff hI'

/-- The differences in the first half satisfy the growth condition of Macaulay's theorem. -/
theorem IsLevelHilbert.firstDiff_le_growth {e : ℕ} {h : ℕ → ℕ} (hh : IsLevelHilbert K e h)
    (h3 : h 1 ≤ 3) {l : ℕ} (hl : 1 ≤ l) (hle : l + 1 ≤ (e + 1) / 2) :
    0 ≤ firstDiff h l ∧ firstDiff h (l + 1) ≤ growth l (firstDiff h l).toNat :=
  (IsLevelHilbert.isOSequence_firstDiff hh h3).growth_le hl hle

/-- **Lemma 1.** Let `B` be the quotient of `K[x, y, z]` by `J`, let `i` be a degree with `J_i ≠ 0`
and `dim B_(i+1) > dim B_i`, and suppose that no nonzero element of `B` of degree less than `i` is
killed by two independent linear forms. Then there is a form `p` of degree `s` with `1 ≤ s ≤ i` such
that `g = dim J_i / (J_i ∩ p S_(i-s))` satisfies `2 g ≤ N_i - 2 N_(i-s) + N_(i-2s)`, where `N_a` is
the number of monomials of degree `a`. The field is infinite. -/
theorem exists_common_factor_of_growth [Infinite K] {J : Ideal (MvPolynomial (Fin 3) K)} {i : ℕ}
    (hne : ∃ f ∈ Pol (Fin 3) K i, f ∈ J ∧ f ≠ 0)
    (hgrow : hilbertFunction J i < hilbertFunction J (i + 1))
    (hkill : ∀ a ∈ Pol (Fin 3) K 1, ∀ b ∈ Pol (Fin 3) K 1, LinearIndependent K ![a, b] →
      ∀ l < i, ∀ f ∈ Pol (Fin 3) K l, a * f ∈ J → b * f ∈ J → f ∈ J) :
    ∃ (p : MvPolynomial (Fin 3) K) (s : ℕ), 1 ≤ s ∧ s ≤ i ∧ p ≠ 0 ∧ p ∈ Pol (Fin 3) K s ∧
      2 * finrank K (piece J i) + 2 * (i - s + 2).choose 2 ≤
        2 * finrank K ↥(piece J i ⊓ multiples p) + (i + 2).choose 2 +
          if 2 * s ≤ i then (i - 2 * s + 2).choose 2 else 0 := by
  have h1 : hilbertFunction J i + finrank K (piece J i) = _ := hilbertFunction_add J i
  have h2 : hilbertFunction J (i + 1) + finrank K (piece J (i + 1)) = _ :=
    hilbertFunction_add J (i + 1)
  obtain ⟨p, s, H, hs1, hsi, hp, hps, hH, hJH, hcount⟩ := exists_factor_of_changes (J := J) (i := i)
    (by
      obtain ⟨f, hf, hfJ, hf0⟩ := hne
      exact (Submodule.ne_bot_iff _).2 ⟨f, ⟨hf, hfJ⟩, hf0⟩)
    (by omega) (fun ψ hψ => hkill _ (hψ.linear 1) _ (hψ.linear 2) (by
      have h3 : LinearIndependent K (X : Fin 3 → MvPolynomial (Fin 3) K) := by
        have h4 := (basisMonomials (Fin 3) K).linearIndependent
        rw [coe_basisMonomials] at h4
        exact h4.comp (fun a : Fin 3 => Finsupp.single a 1)
          (Finsupp.single_left_injective one_ne_zero)
      have h5 := (h3.comp ![1, 2] (by decide)).map' ψ.toLinearMap
        (LinearMap.ker_eq_bot.2 ψ.injective)
      convert h5 using 1
      ext a : 1
      fin_cases a <;> rfl))
  refine ⟨p, s, hs1, hsi, hp, hps, ?_⟩
  have h3 := finrank_map_add (piece J i) (multiples p).mkQ
  rw [ker_mkQ] at h3
  have h4 : (piece J i).map (multiples p).mkQ ≤ H.map (multiples p).mkQ := by
    refine (map_mono hJH).trans ?_
    rw [Submodule.map_sup, mkQ_map_self, bot_sup_eq]
  have h5 := (finrank_mono h4).trans (finrank_map_le _ _)
  have h6 : ∀ a : ℕ, 2 * (a + 2).choose 2 = (a + 1) * (a + 2) := fun a => by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd, mul_comm]
    rfl
  rw [← h6, ← h6, ← h6] at hcount
  split_ifs at hcount ⊢ <;> omega

/-- The set of monomials for the example. -/
def exampleSet : Finset (Fin 3 → ℕ) :=
  {m ∈ Fintype.piFinset fun _ => Finset.range 7 |
    deg m ≤ 6 ∧ (m 0 ≤ 1 ∨ m 0 = 2 ∧ 2 * m 1 + m 2 ≤ 2)}

/-- Macaulay's theorem allows the sequence `1, 3, 6, 9, 10, 11, 13`: these are the numbers of
monomials of degrees `0, …, 6` in a set of monomials in three variables closed under divisors. -/
theorem exists_orderIdeal_example : ∃ O : Finset (Fin 3 → ℕ), IsLowerSet (O : Set (Fin 3 → ℕ)) ∧
    ∀ l ≤ 6, cnt O l = [1, 3, 6, 9, 10, 11, 13].getD l 0 := by
  refine ⟨exampleSet, isLowerSet_of_dec fun m hm a ha => ?_, by decide +kernel⟩
  simp only [exampleSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hm ⊢
  have h0 := dec_le m a
  have h1 := deg_dec ha
  have h2 : dec m a 0 ≤ m 0 := h0 0
  have h3 : dec m a 1 ≤ m 1 := h0 1
  have h4 : dec m a 2 ≤ m 2 := h0 2
  exact ⟨fun j => (h0 j).trans_lt (hm.1 j), by omega, by omega⟩

/-- A set of monomials closed under divisors with one member of degree five has at most one member of
degree six. So the differences `1, 2, 3, 3, 1, 1, 2` of the example do not form an O-sequence. -/
theorem cnt_six_le {r : ℕ} {O : Finset (Fin r → ℕ)} (hO : IsLowerSet (O : Set (Fin r → ℕ)))
    (h : cnt O 5 = 1) : cnt O 6 ≤ 1 := by
  have h1 := (le_growth_iff 4 _ _).2 (shad_cnt_le r O hO 5)
  rw [h] at h1
  exact h1.trans (by decide)

/-- No level algebra of codimension at most three and socle degree at least `11` has a Hilbert
function that starts with `1, 3, 6, 9, 10, 11, 13`. -/
theorem not_isLevelHilbert_example {e : ℕ} (he : 11 ≤ e) {h : ℕ → ℕ}
    (hs : ∀ l ≤ 6, h l = [1, 3, 6, 9, 10, 11, 13].getD l 0) : ¬ IsLevelHilbert K e h := by
  intro hh
  have h1 : h 1 = 3 := hs 1 (by omega)
  have h4 : h 4 = 10 := hs 4 (by omega)
  have h5 : h 5 = 11 := hs 5 (by omega)
  have h6 : h 6 = 13 := hs 6 (by omega)
  obtain ⟨r, O, hO, hc⟩ := IsLevelHilbert.isOSequence_firstDiff hh h1.le
  have h7 := hc 5 (by omega)
  have h8 := hc 6 (by omega)
  rw [firstDiff, h4, h5] at h7
  rw [firstDiff, h5, h6] at h8
  have h9 := cnt_six_le hO (by omega)
  omega

/-! ## Checks on the definitions -/

section Checks

attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ : Type*}

/-- The definition of a level algebra in the written proof implies `IsLevelAlgebra`: the piece of
degree `e` is not zero, the pieces of larger degree are zero, and every nonzero element of a piece
of degree `j ≤ e` has a nonzero multiple by an element of the piece of degree `e - j`. -/
theorem isLevelAlgebra_of_multiples {I : Ideal (MvPolynomial σ K)} {e : ℕ}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    (hfin : Module.Finite K (MvPolynomial σ K ⧸ I)) (htop : gradedPiece I e ≠ ⊥)
    (hzero : ∀ j, e < j → gradedPiece I j = ⊥)
    (hmul : ∀ j ≤ e, ∀ u ∈ gradedPiece I j, u ≠ 0 → ∃ v ∈ gradedPiece I (e - j), v * u ≠ 0) :
    IsLevelAlgebra I e := by
  classical
  refine ⟨hI, hfin, htop, le_antisymm (fun x hx => ?_) fun x hx i => ?_⟩
  · obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hcomp : ∀ j, j ≠ e → homogeneousComponent j g ∈ I := by
      intro j hj
      by_contra hne
      have hmem : Ideal.Quotient.mk I (homogeneousComponent j g) ∈ gradedPiece I j :=
        mem_map_of_mem (f := (Ideal.Quotient.mkₐ K I).toLinearMap)
          (homogeneousComponent_isHomogeneous j g)
      have hne' : Ideal.Quotient.mk I (homogeneousComponent j g) ≠ 0 := fun h =>
        hne (Ideal.Quotient.eq_zero_iff_mem.1 h)
      rcases lt_or_ge e j with h | h
      · rw [hzero j h, mem_bot] at hmem
        exact hne' hmem
      · obtain ⟨v, hv, hvu⟩ := hmul j h _ hmem hne'
        refine hvu ?_
        clear hvu
        -- the component is in the socle, and `v` has positive degree
        have hsoc : Ideal.Quotient.mk I (homogeneousComponent j g) ∈
            ZanelloLevelInterval.socle I := by
          intro i
          have h1 : X i * g ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 (by
            rw [map_mul]; exact hx i)
          have h2 := homogeneousComponent_mem_of_mem hI h1 (j + 1)
          rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
          have h3 : homogeneousComponent (j + 1) (X i * g) = X i * homogeneousComponent j g := by
            conv_lhs => rw [← sum_homogeneousComponent g, Finset.mul_sum, map_sum]
            have h6 : ∀ m, homogeneousComponent (j + 1) (X i * homogeneousComponent m g) =
                if m = j then X i * homogeneousComponent m g else 0 := fun m => by
              have h7 : (X i * homogeneousComponent m g).IsHomogeneous (m + 1) := by
                rw [add_comm]
                exact (isHomogeneous_X K i).mul (homogeneousComponent_isHomogeneous m g)
              rw [homogeneousComponent_of_mem h7]
              simp only [Nat.add_right_cancel_iff, eq_comm]
            simp only [h6, Finset.sum_ite_eq', Finset.mem_range]
            split_ifs with h7
            · rfl
            · rw [homogeneousComponent_eq_zero _ _ (by omega), mul_zero]
          rwa [h3] at h2
        obtain ⟨n, hn⟩ : ∃ n, e - j = n + 1 := ⟨e - j - 1, by omega⟩
        rw [hn, ← gradedPiece_mul] at hv
        rw [mem_socle_iff] at hsoc
        induction hv using Submodule.mul_induction_on' with
        | mem_mul_mem a _ b hb => rw [mul_assoc, hsoc b hb, mul_zero]
        | add a _ b _ ha hb => rw [add_mul, ha, hb, add_zero]
    have h1 : Ideal.Quotient.mk I g = Ideal.Quotient.mk I (homogeneousComponent e g) := by
      rw [Ideal.Quotient.eq]
      have h2 : ∀ m, homogeneousComponent m (g - homogeneousComponent e g) ∈ I := fun m => by
        rw [map_sub, homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous e g)]
        split_ifs with h
        · rw [h, sub_self]
          exact zero_mem _
        · rw [sub_zero]
          exact hcomp m h
      rw [← sum_homogeneousComponent (g - homogeneousComponent e g)]
      exact sum_mem fun m _ => h2 m
    rw [h1]
    exact mem_map_of_mem (f := (Ideal.Quotient.mkₐ K I).toLinearMap)
      (homogeneousComponent_isHomogeneous e g)
  · have h1 : Ideal.Quotient.mk I (X i) * x ∈ gradedPiece I (1 + e) := by
      rw [← gradedPiece_mul]
      exact mul_mem_mul (mem_map_of_mem (f := (Ideal.Quotient.mkₐ K I).toLinearMap)
        (isHomogeneous_X K i)) hx
    rwa [hzero _ (by omega), mem_bot] at h1

/-- The Hilbert function of a level algebra starts with `1`. -/
theorem IsLevelHilbert.zero {e : ℕ} {h : ℕ → ℕ} (hh : IsLevelHilbert K e h) (h3 : h 1 ≤ 3) :
    h 0 = 1 := by
  obtain ⟨n, I, hI, hIh⟩ := hh
  obtain ⟨I', hI', hI'h⟩ := exists_three_variables hI (by rwa [hIh])
  rw [← hIh 0, ← hI'h 0]
  exact hilbertFunction_zero hI'

end Checks

end ZanelloLevelFirstHalf
