import Conjectures.PolynomialJSets.VanDerWaerden
import Conjectures.UnavoidableEquationsJSets.Defs

/-!
# A finite family of polynomials that works for every coloring

Lemma 2 of `PROOF.md`. The polynomial van der Waerden theorem that the written proof cites is
replaced by `PolynomialJSets.poly_vdw`, applied in the ring of integer polynomials in countably many
rows of variables. A linear projection then removes the constant terms and the terms of high degree.
-/

namespace UnavoidableEquationsJSets

open MvPolynomial

/-- The part of a polynomial in degrees `1, …, e`. -/
noncomputable def trunc {σ : Type*} (e : ℕ) : MvPolynomial σ ℤ →ₗ[ℤ] MvPolynomial σ ℤ :=
  ∑ n ∈ Finset.Icc 1 e, homogeneousComponent n

theorem trunc_apply {σ : Type*} (e : ℕ) (x : MvPolynomial σ ℤ) :
    trunc e x = ∑ n ∈ Finset.Icc 1 e, homogeneousComponent n x := by
  simp [trunc]

theorem totalDegree_trunc_le {σ : Type*} (e : ℕ) (x : MvPolynomial σ ℤ) :
    (trunc e x).totalDegree ≤ e := by
  rw [trunc_apply]
  refine totalDegree_finsetSum_le fun n hn => ?_
  exact (homogeneousComponent_isHomogeneous n x).totalDegree_le.trans (Finset.mem_Icc.1 hn).2

theorem eval_zero_trunc {σ : Type*} (e : ℕ) (x : MvPolynomial σ ℤ) :
    eval 0 (trunc e x) = 0 := by
  rw [trunc_apply, map_sum]
  refine Finset.sum_eq_zero fun n hn => ?_
  have h := (Finset.mem_Icc.1 hn).1
  rw [eval_zero, constantCoeff_eq, coeff_homogeneousComponent]
  simp only [map_zero, ite_eq_right_iff]
  omega

theorem trunc_of_le {σ : Type*} {e : ℕ} {x : MvPolynomial σ ℤ} (h0 : eval 0 x = 0)
    (h : x.totalDegree ≤ e) : trunc e x = x := by
  have h1 : ∑ n ∈ Finset.range (e + 1), homogeneousComponent n x = x := by
    conv_rhs => rw [← sum_homogeneousComponent x]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hn => ?_
    exact homogeneousComponent_eq_zero _ _ (by simpa using hn)
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), homogeneousComponent_zero,
    ← constantCoeff_eq, ← eval_zero, h0, C_0, zero_add] at h1
  rw [trunc_apply]
  exact h1

/-- Substituting a linear form does not increase the degree. -/
theorem totalDegree_aeval_le {σ : Type*} (P : Polynomial ℤ) {l : MvPolynomial σ ℤ}
    (hl : l.totalDegree ≤ 1) : (Polynomial.aeval l P).totalDegree ≤ P.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine totalDegree_finsetSum_le fun n hn => ?_
  refine (totalDegree_smul_le _ _).trans ((totalDegree_pow _ _).trans ?_)
  have := Finset.mem_range.1 hn
  nlinarith

theorem eval_zero_aeval {σ : Type*} (P : Polynomial ℤ) {l : MvPolynomial σ ℤ} (hl : eval 0 l = 0)
    (hP : P.eval 0 = 0) : eval 0 (Polynomial.aeval l P) = 0 := by
  have : eval 0 (Polynomial.aeval l P) = P.eval (eval 0 l) := by
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval, RingHom.ext_int (R := ℤ)
      ((eval 0).comp (algebraMap ℤ (MvPolynomial σ ℤ))) (RingHom.id ℤ)]
  rw [this, hl, hP]

/-- **Lemma 2.** Finitely many tests are fixed: a finite family `T` of integer polynomials of
degrees at most `e` vanishing at zero, and a finite set `ι` of columns. Then there are a number `N`
of rows and a finite nonempty set `G` of integer polynomials of degrees at most `e` without constant
terms, in the variables `X (i, j)` with `i < N` and `j ∈ ι`, such that every coloring of `G` with
the given finite set of colors gives one color to some `g ∈ G` and to all
`g + P (∑ i ∈ L, X (i, j)) ∈ G`, for one nonempty `L`. -/
theorem exists_family_for_colorings {ι κ : Type} [Finite ι] [Finite κ] [Nonempty κ]
    (T : Finset (Polynomial ℤ)) (e : ℕ) (hT : ∀ P ∈ T, P.eval 0 = 0 ∧ P.natDegree ≤ e) :
    ∃ (N : ℕ) (G : Finset (MvPolynomial (Fin N × ι) ℤ)), G.Nonempty ∧
      (∀ g ∈ G, eval 0 g = 0 ∧ g.totalDegree ≤ e) ∧
      ∀ c : MvPolynomial (Fin N × ι) ℤ → κ, ∃ g ∈ G, ∃ L : Finset (Fin N), L.Nonempty ∧
        ∀ P ∈ T, ∀ j, g + Polynomial.aeval (∑ i ∈ L, X (i, j)) P ∈ G ∧
          c (g + Polynomial.aeval (∑ i ∈ L, X (i, j)) P) = c g := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨W, hW, hc⟩ := PolynomialJSets.poly_vdw (D := MvPolynomial (ℕ × ι) ℤ)
    (Finset.univ.image fun (j : ι) (i : ℕ) => X (i, j)) (T.image (Polynomial.map C)) (by
      intro Q hQ
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hQ
      rw [← C_0, Polynomial.eval_map, Polynomial.eval₂_at_apply, (hT P hP).1]) κ
  let N := W.sup (fun p => p.2.sup id) + 1
  have hN : ∀ p ∈ W, ∀ i ∈ p.2, i < N := fun p hp i hi => Nat.lt_succ_of_le <|
    (Finset.le_sup (f := id) hi).trans (Finset.le_sup (f := fun p => p.2.sup id) hp)
  let φ : MvPolynomial (ℕ × ι) ℤ →ₐ[ℤ] MvPolynomial (Fin N × ι) ℤ :=
    aeval fun q => if h : q.1 < N then X (⟨q.1, h⟩, q.2) else 0
  let L : Finset ℕ → Finset (Fin N) := fun H => Finset.univ.filter fun i => (i : ℕ) ∈ H
  let l : Finset ℕ → ι → MvPolynomial (Fin N × ι) ℤ := fun H j => ∑ i ∈ L H, X (i, j)
  have hl : ∀ p ∈ W, ∀ j, φ (∑ i ∈ p.2, X (i, j)) = l p.2 j := by
    intro p hp j
    rw [map_sum]
    symm
    refine Finset.sum_bij (fun i _ => (i : ℕ)) (fun i hi => (Finset.mem_filter.1 hi).2)
      (fun i _ i' _ h => Fin.ext h) (fun i hi => ⟨⟨i, hN p hp i hi⟩, by simp [L, hi], rfl⟩) ?_
    intro i _
    simp [φ, aeval_X]
  have hl1 : ∀ H j, (l H j).totalDegree ≤ 1 := fun H j =>
    totalDegree_finsetSum_le fun i _ => (totalDegree_X _).le
  have hl0 : ∀ H j, eval 0 (l H j) = 0 := fun H j => by simp [l]
  have hQ0 : ∀ P ∈ T, ∀ H j, eval 0 (Polynomial.aeval (l H j) P) = 0 := fun P hP H j =>
    eval_zero_aeval P (hl0 H j) (hT P hP).1
  have hQ1 : ∀ P ∈ T, ∀ H j, (Polynomial.aeval (l H j) P).totalDegree ≤ e := fun P hP H j =>
    (totalDegree_aeval_le P (hl1 H j)).trans (hT P hP).2
  let g : MvPolynomial (ℕ × ι) ℤ × Finset ℕ → MvPolynomial (Fin N × ι) ℤ := fun p =>
    trunc e (φ p.1)
  have hg : ∀ p ∈ W, ∀ P ∈ T, ∀ j,
      trunc e (φ (p.1 + (P.map C).eval (∑ i ∈ p.2, X (i, j)))) =
        g p + Polynomial.aeval (l p.2 j) P := by
    intro p hp P hP j
    have h1 : (P.map C).eval (∑ i ∈ p.2, X (i, j)) =
        Polynomial.aeval (∑ i ∈ p.2, X (i, j) : MvPolynomial (ℕ × ι) ℤ) P := by
      rw [Polynomial.eval_map, Polynomial.aeval_def]; rfl
    rw [map_add, map_add, h1, ← Polynomial.aeval_algHom_apply, hl p hp j,
      trunc_of_le (hQ0 P hP _ _) (hQ1 P hP _ _)]
  let G : Finset (MvPolynomial (Fin N × ι) ℤ) := W.biUnion fun p =>
    insert (g p) ((T ×ˢ Finset.univ).image fun q => g p + Polynomial.aeval (l p.2 q.2) q.1)
  have hgG : ∀ p ∈ W, g p ∈ G := fun p hp =>
    Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_insert_self _ _⟩
  refine ⟨N, G, ?_, ?_, fun c => ?_⟩
  · obtain ⟨p, hp, -⟩ := hc fun _ => Classical.arbitrary κ
    exact ⟨_, hgG p hp⟩
  · intro x hx
    obtain ⟨p, -, hx⟩ := Finset.mem_biUnion.1 hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨eval_zero_trunc _ _, totalDegree_trunc_le _ _⟩
    · obtain ⟨⟨P, j⟩, hq, rfl⟩ := Finset.mem_image.1 hx
      have hP := (Finset.mem_product.1 hq).1
      refine ⟨?_, (totalDegree_add _ _).trans (max_le (totalDegree_trunc_le _ _) (hQ1 P hP _ _))⟩
      rw [map_add, eval_zero_trunc, hQ0 P hP, add_zero]
  · obtain ⟨p, hp, h1⟩ := hc fun x => c (trunc e (φ x))
    refine ⟨g p, hgG p hp, L p.2, ?_, fun P hP j => ⟨?_, ?_⟩⟩
    · obtain ⟨i, hi⟩ := hW p hp
      exact ⟨⟨i, hN p hp i hi⟩, by simp [L, hi]⟩
    · exact Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_insert_of_mem (Finset.mem_image.2
        ⟨(P, j), Finset.mem_product.2 ⟨hP, Finset.mem_univ _⟩, rfl⟩)⟩
    · have h2 := h1 _ (Finset.mem_image_of_mem _ hP) _
        (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      rwa [hg p hp P hP j] at h2

end UnavoidableEquationsJSets
