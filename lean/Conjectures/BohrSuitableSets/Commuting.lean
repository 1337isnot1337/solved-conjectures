import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.GroupTheory.IsPerfect
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Commuting noncommutative subgroups of linear groups

Lemma 2 of the paper: pairwise commuting nontrivial perfect subgroups `R₁, …, Rₘ` of `U(n)`
satisfy `m < n` (`lemma_2`). Only a noncommuting pair in each group is used. Instead of the
isotypic decomposition of the paper the proof uses that commuting self-adjoint operators are
simultaneously diagonalizable, so that at most `n` of them can be linearly independent. For
arbitrary finite-dimensional algebras there is the weaker bound `card_le_finrank`.
-/

open Module Set Matrix

namespace BohrSuitableSets

/-- Pairs `(a i, b i)` such that different pairs commute and `a i`, `b i` do not commute. -/
structure IsPairFamily {ι M : Type*} [Mul M] (a b : ι → M) : Prop where
  comm_aa : ∀ i j, i ≠ j → Commute (a i) (a j)
  comm_ab : ∀ i j, i ≠ j → Commute (a i) (b j)
  comm_bb : ∀ i j, i ≠ j → Commute (b i) (b j)
  not_comm : ∀ i, ¬ Commute (a i) (b i)

theorem IsPairFamily.map {ι M N : Type*} [Monoid M] [Monoid N] {a b : ι → M}
    (h : IsPairFamily a b) (φ : M →* N) (hφ : Function.Injective φ) :
    IsPairFamily (φ ∘ a) (φ ∘ b) where
  comm_aa i j hij := (h.comm_aa i j hij).map φ
  comm_ab i j hij := (h.comm_ab i j hij).map φ
  comm_bb i j hij := (h.comm_bb i j hij).map φ
  not_comm i hc := h.not_comm i (hφ (by simpa using hc.eq))

/-- If `h i` commutes with `b j` exactly for `i ≠ j`, then a relation between the `h i` and `1`
is trivial. -/
theorem coeff_eq_zero {ι K A : Type*} [Fintype ι] [Field K] [Ring A] [Algebra K A]
    {h b : ι → A} (hne : ∀ i j, i ≠ j → Commute (h i) (b j)) (hn : ∀ i, ¬ Commute (h i) (b i))
    {c : ι → K} {d : K} (hc : ∑ i, c i • h i = algebraMap K A d) (i : ι) : c i = 0 := by
  classical
  by_contra h0
  refine hn i ?_
  have h1 : c i • h i = algebraMap K A d - ∑ j ∈ Finset.univ.erase i, c j • h j := by
    rw [← hc, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    abel
  have h2 : Commute (c i • h i) (b i) := by
    rw [h1]
    have h3 : Commute (algebraMap K A d) (b i) := Algebra.commutes d (b i)
    refine h3.sub_left (Commute.sum_left _ _ _ fun j hj => ?_)
    exact (hne j i (Finset.ne_of_mem_erase hj)).smul_left _
  have h3 := h2.smul_left (c i)⁻¹
  rwa [smul_smul, inv_mul_cancel₀ h0, one_smul] at h3

/-- In a finite-dimensional algebra a family of pairs has at most `finrank K A` members. -/
theorem IsPairFamily.card_le_finrank {ι K A : Type*} [Fintype ι] [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] {a b : ι → A} (h : IsPairFamily a b) :
    Fintype.card ι ≤ finrank K A := by
  have : LinearIndependent K a := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    exact coeff_eq_zero (d := (0 : K)) h.comm_ab h.not_comm (by rw [hc, map_zero])
  exact this.fintype_card_le_finrank

/-- A linearly independent family of commuting symmetric operators has at most `finrank K E`
members. -/
theorem card_le_of_commute_symmetric {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {T : ι → E →ₗ[ℂ] E}
    (hT : ∀ i, (T i).IsSymmetric) (hc : ∀ i j, i ≠ j → Commute (T i) (T j))
    (hi : LinearIndependent ℂ T) : Fintype.card ι ≤ finrank ℂ E := by
  have htop := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hT fun i j hij => hc i j hij
  let J : Set E := {x | ∃ χ : ι → ℂ, ∀ i, T i x = χ i • x}
  have hJ : ⊤ ≤ Submodule.span ℂ J := by
    rw [← htop]
    refine iSup_le fun χ x hx => Submodule.subset_span ⟨χ, fun i => ?_⟩
    exact End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hx i)
  let b := Basis.ofSpan hJ
  have hb l : b l ∈ J := Basis.ofSpan_subset hJ ⟨l, rfl⟩
  choose χ hχ using hb
  have := FiniteDimensional.fintypeBasisIndex b
  let Φ : (ι → ℂ) →ₗ[ℂ] (_ → ℂ) := LinearMap.pi fun l => ∑ i, χ l i • LinearMap.proj i
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c h0
    refine funext (Fintype.linearIndependent_iff.1 hi c (b.ext fun l => ?_))
    have h1 : ∑ i, χ l i * c i = 0 := by simpa [Φ] using congrFun h0 l
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, hχ, smul_smul, ← Finset.sum_smul,
      LinearMap.zero_apply]
    rw [show ∑ i, c i * χ l i = 0 by rw [← h1]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _,
      zero_smul]
  have h2 := LinearMap.finrank_le_finrank_of_injective hΦ
  rwa [finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card, ← finrank_eq_card_basis b] at h2

/-- For a noncommuting pair of a unitary matrix `a` and a matrix `b` there is a hermitian matrix
in the span of `a` and `a*` which does not commute with `b`. -/
theorem exists_hermitian {n : Type*} [Fintype n] [DecidableEq n] {a b : Matrix n n ℂ}
    (h : ¬ Commute a b) : ∃ s : Matrix n n ℂ, s.IsHermitian ∧ ¬ Commute s b ∧
      ∀ x, Commute a x → Commute (star a) x → Commute s x := by
  by_cases h1 : Commute (a + star a) b
  · refine ⟨Complex.I • (a - star a), ?_, fun h2 => h ?_, fun x hx hx' =>
      (hx.sub_left hx').smul_left _⟩
    · change star _ = _
      rw [star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg,
        neg_sub]
    · have h3 : a = (1 / 2 : ℂ) • ((a + star a) - Complex.I • (Complex.I • (a - star a))) := by
        rw [smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add,
          show a + star a + (a - star a) = (2 : ℂ) • a by rw [two_smul]; abel, smul_smul]
        norm_num
      rw [h3]
      exact (h1.sub_left (h2.smul_left _)).smul_left _
  · exact ⟨a + star a, by change star _ = _; rw [star_add, star_star, add_comm], h1,
      fun x hx hx' => hx.add_left hx'⟩

/-- A family of pairs in `U(n)`, `n ≥ 1`, has fewer than `n` members. -/
theorem IsPairFamily.card_lt_unitary {ι : Type*} [Fintype ι] {n : ℕ} (hn : 1 ≤ n)
    {a b : ι → unitaryGroup (Fin n) ℂ} (h : IsPairFamily a b) : Fintype.card ι < n := by
  have hstar (x y : unitaryGroup (Fin n) ℂ) (hxy : Commute x y) :
      Commute (star (x : Matrix (Fin n) (Fin n) ℂ)) (y : Matrix (Fin n) (Fin n) ℂ) :=
    hxy.inv_left.map (unitaryGroup (Fin n) ℂ).subtype
  have hval (x y : unitaryGroup (Fin n) ℂ) (hxy : Commute x y) :
      Commute (x : Matrix (Fin n) (Fin n) ℂ) (y : Matrix (Fin n) (Fin n) ℂ) :=
    hxy.map (unitaryGroup (Fin n) ℂ).subtype
  have hex i := exists_hermitian (a := (a i : Matrix (Fin n) (Fin n) ℂ)) (b := b i)
    fun hc => h.not_comm i (Subtype.ext hc.eq)
  choose s hs hsb hsx using hex
  have hsb' i j (hij : i ≠ j) : Commute (s i) (b j) :=
    hsx i _ (hval _ _ (h.comm_ab i j hij)) (hstar _ _ (h.comm_ab i j hij))
  have hsa i j (hij : i ≠ j) : Commute (s i) (a j) :=
    hsx i _ (hval _ _ (h.comm_aa i j hij)) (hstar _ _ (h.comm_aa i j hij))
  have hsa' i j (hij : i ≠ j) : Commute (s i) (star (a j : Matrix (Fin n) (Fin n) ℂ)) := by
    have := (hsa i j hij).star_star
    rwa [show star (s i) = s i from hs i] at this
  have hss i j (hij : i ≠ j) : Commute (s i) (s j) :=
    (hsx j _ (hsa i j hij).symm (hsa' i j hij).symm).symm
  have : NeZero n := ⟨by omega⟩
  let S : Option ι → Matrix (Fin n) (Fin n) ℂ := fun o => o.elim 1 s
  have hS : LinearIndependent ℂ S := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fintype.sum_option] at hc
    have h1 : ∑ i, c (some i) • s i = algebraMap ℂ _ (-c none) := by
      rw [Algebra.algebraMap_eq_smul_one, neg_smul]
      exact (neg_eq_of_add_eq_zero_right hc).symm
    have h2 := coeff_eq_zero hsb' hsb h1
    rintro (_ | i)
    · have h3 : c none • (1 : Matrix (Fin n) (Fin n) ℂ) = 0 := by simpa [h2, S] using hc
      exact (smul_eq_zero.1 h3).resolve_right one_ne_zero
    · exact h2 i
  let e := (toEuclideanLin (𝕜 := ℂ) (m := Fin n) (n := Fin n))
  have hcard := card_le_of_commute_symmetric (T := fun o => e (S o)) ?_ ?_
    (hS.map' e.toLinearMap e.ker)
  · rw [Fintype.card_option, finrank_euclideanSpace_fin] at hcard
    exact hcard
  · intro o
    refine isSymmetric_toEuclideanLin_iff.2 ?_
    rcases o with _ | i
    · exact isHermitian_one
    · exact hs i
  · have hmul (x y : Matrix (Fin n) (Fin n) ℂ) (hxy : Commute x y) : Commute (e x) (e y) := by
      have := hxy.map (toEuclideanCLM (n := Fin n) (𝕜 := ℂ))
      exact LinearMap.ext fun v => congrArg (fun f : _ →L[ℂ] _ => f v) this.eq
    rintro (_ | i) (_ | j) hij
    · exact (hij rfl).elim
    · exact hmul _ _ (Commute.one_left _)
    · exact hmul _ _ (Commute.one_right _)
    · exact hmul _ _ (hss i j fun h => hij (h ▸ rfl))

/-- **Lemma 2.** If `R₁, …, Rₘ` are nontrivial perfect subgroups of `U(n)`, `n ≥ 1`, and `Rᵢ`,
`Rⱼ` commute for `i ≠ j`, then `m < n`. -/
theorem lemma_2 {m n : ℕ} (hn : 1 ≤ n) (R : Fin m → Subgroup (unitaryGroup (Fin n) ℂ))
    (h1 : ∀ i, R i ≠ ⊥) (hp : ∀ i, Group.IsPerfect (R i))
    (hc : ∀ i j, i ≠ j → ∀ x ∈ R i, ∀ y ∈ R j, x * y = y * x) : m < n := by
  have hex i : ∃ x ∈ R i, ∃ y ∈ R i, ¬ Commute x y := by
    by_contra! hcon
    refine h1 i ?_
    rw [← (Subgroup.isPerfect_iff).1 (hp i), eq_bot_iff, Subgroup.commutator_le]
    intro x hx y hy
    exact Subgroup.mem_bot.2 (commutatorElement_eq_one_iff_mul_comm.2 (hcon x hx y hy).eq)
  choose a ha b hb hab using hex
  have : IsPairFamily a b := ⟨fun i j hij => hc i j hij _ (ha i) _ (ha j),
    fun i j hij => hc i j hij _ (ha i) _ (hb j), fun i j hij => hc i j hij _ (hb i) _ (hb j), hab⟩
  simpa using this.card_lt_unitary hn

end BohrSuitableSets
