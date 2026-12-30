import Conjectures.RandomMonomialLefschetz.TheoremThree
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# Algebras of Krull dimension zero

Section 3.5 of the written proof: the Hilbert function of the quotient by `I` is not almost surely
unimodal when this quotient has Krull dimension zero.
-/

namespace RandomMonomialLefschetz

open Finset Filter Topology MvPolynomial

/-- The quotient by a proper monomial ideal that contains a power of every variable has Krull
dimension zero. -/
theorem ringKrullDim_eq_zero {n : ℕ} (K : Type*) [Field K] {M : Set (Fin n →₀ ℕ)} {e : ℕ}
    (h0 : (0 : Fin n →₀ ℕ) ∉ up M) (h : ∀ i, Finsupp.single i e ∈ up M) :
    ringKrullDim (MvPolynomial (Fin n) K ⧸ monIdeal K M) = 0 := by
  classical
  have hne : monIdeal K M ≠ ⊤ := fun htop => by
    have h1 : (monomial 0 (1 : K)) ∈ monIdeal K M := htop ▸ Submodule.mem_top
    exact h0 (((hasExponents_monIdeal M).monomial_mem 0).mp h1)
  have : Nontrivial (MvPolynomial (Fin n) K ⧸ monIdeal K M) := Ideal.Quotient.nontrivial_iff.mpr hne
  have hfin : Module.Finite K (MvPolynomial (Fin n) K ⧸ monIdeal K M) := by
    refine ⟨⟨(box fun _ : Fin n => range e).image fun u =>
      Ideal.Quotient.mkₐ K (monIdeal K M) (monomial u 1), ?_⟩⟩
    rw [eq_top_iff]
    rintro y -
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (monIdeal K M) y
    rw [f.as_sum, map_sum]
    refine Submodule.sum_mem _ fun u _ => ?_
    have h1 : (monomial u (f.coeff u) : MvPolynomial (Fin n) K) = f.coeff u • monomial u 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [h1, map_smul]
    refine Submodule.smul_mem _ _ ?_
    by_cases hu : ∀ i, u i < e
    · exact Submodule.subset_span (mem_coe.mpr (mem_image_of_mem _
        (mem_box.mpr fun i => mem_range.mpr (hu i))))
    · push Not at hu
      obtain ⟨i, hi⟩ := hu
      have h2 : (monomial u (1 : K)) ∈ monIdeal K M := ((hasExponents_monIdeal M).monomial_mem u).mpr
        (up_mono (h i) (Finsupp.single_le_iff.mpr hi))
      have h3 : Ideal.Quotient.mkₐ K (monIdeal K M) (monomial u 1) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr h2
      rw [h3]; exact Submodule.zero_mem _
  have : IsArtinianRing (MvPolynomial (Fin n) K ⧸ monIdeal K M) :=
    IsArtinianRing.of_finite K _
  exact ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance

theorem zero_notMem_up {n D : ℕ} {B : Finset (Fin n →₀ ℕ)} (hB : B ⊆ low n D) :
    (0 : Fin n →₀ ℕ) ∉ up (B : Set (Fin n →₀ ℕ)) := by
  rintro ⟨g, hg, hg0⟩
  exact (mem_low.mp (hB hg)).1 (nonpos_iff_eq_zero.mp hg0)

/-- The probability that `B` contains no power of some variable. -/
theorem prob_no_power_le {n D : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    Pr (low n D) p (fun B => ∃ i ∈ (univ : Finset (Fin n)),
      ∀ g ∈ (Icc 1 D).map ⟨fun e => (Finsupp.single i e : Fin n →₀ ℕ),
        Finsupp.single_injective i⟩, g ∉ B) ≤ n * Real.exp (-(p * D)) := by
  refine (Pr_exists_le hp hp1 _ _).trans ?_
  calc _ ≤ ∑ _i : Fin n, Real.exp (-(p * D)) := sum_le_sum fun i _ => by
        refine Pr_avoid_le_exp hp1 (fun g hg => ?_) (by simp)
        obtain ⟨e, he, rfl⟩ := mem_map.mp hg
        have he := mem_Icc.mp he
        refine mem_low.mpr ⟨fun h0 => ?_, by simpa using he.2⟩
        have := Finsupp.single_eq_zero.mp h0
        omega
    _ = _ := by simp

/-- Section 3.5, first part. In three variables let `p → 0` and `p D → ∞`. Then with probability
tending to `1` the quotient by `I` itself has Krull dimension zero and a Hilbert function that is
not unimodal. This disproves the conjecture of Nagel and Petrović that these Hilbert functions are
almost surely unimodal when the Krull dimension is zero. -/
theorem krullDim_zero_not_unimodal (K : Type*) [Field K] {l : Filter ℕ} (hl : l ≤ atTop)
    {p : ℕ → unitInterval} (hp : Tendsto (fun D => (p D : ℝ)) l (𝓝 0))
    (hpD : Tendsto (fun D => (p D : ℝ) * (D : ℝ)) l atTop) :
    Tendsto (fun D => prob₁ 3 D (p D) fun B =>
      ringKrullDim (MvPolynomial (Fin 3) K ⧸ monIdeal K B) = 0 ∧
        ¬ IsUnimodal (hilb (monIdeal K B))) l (𝓝 1) := by
  have h1 : Tendsto (fun D => (p D : ℝ) * (D : ℝ) ^ 3) l atTop := by
    refine tendsto_atTop_mono' l ?_ hpD
    filter_upwards [hl (eventually_gt_atTop 0)] with D hD
    have hD : (1 : ℝ) ≤ D := by exact_mod_cast hD
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hD (by norm_num)) (p D).2.1
  have h2 := theorem_3 K hp h1 (M := fun _ => ∅) fun D m hm => absurd hm (Set.notMem_empty m)
  have h3 : Tendsto (fun D => ((3 : ℕ) : ℝ) * Real.exp (-((p D : ℝ) * D))) l (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hpD).const_mul ((3 : ℕ) : ℝ)
    simpa using this
  have h4 := (tendsto_const_nhds (x := (1 : ℝ))).sub (h2.add h3)
  rw [add_zero, sub_zero] at h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h4 tendsto_const_nhds (fun D => ?_)
    fun D => ?_
  · have hp0 := (p D).2.1
    have hp1 := (p D).2.2
    dsimp only
    rw [prob₁_eq, prob₁_eq]
    have h5 := prob_no_power_le (n := 3) (D := D) hp0 hp1
    have h6 := Pr_or_le (U := low 3 D) hp0 hp1
      (E := fun B => IsUnimodal (hilb (monIdeal K (B : Set (Fin 3 →₀ ℕ)) ⊔ monIdeal K ∅)))
      (F := fun B => ∃ i ∈ (univ : Finset (Fin 3)),
        ∀ g ∈ (Icc 1 D).map ⟨fun e => (Finsupp.single i e : Fin 3 →₀ ℕ),
          Finsupp.single_injective i⟩, g ∉ B)
    have h7 : Pr (low 3 D) (p D) (fun B => ¬
        (ringKrullDim (MvPolynomial (Fin 3) K ⧸ monIdeal K (B : Set (Fin 3 →₀ ℕ))) = 0 ∧
          ¬ IsUnimodal (hilb (monIdeal K (B : Set (Fin 3 →₀ ℕ)))))) ≤ Pr (low 3 D) (p D) (fun B =>
        IsUnimodal (hilb (monIdeal K (B : Set (Fin 3 →₀ ℕ)) ⊔ monIdeal K ∅)) ∨
          ∃ i ∈ (univ : Finset (Fin 3)), ∀ g ∈ (Icc 1 D).map
            ⟨fun e => (Finsupp.single i e : Fin 3 →₀ ℕ), Finsupp.single_injective i⟩, g ∉ B) := by
      refine Pr_mono hp0 hp1 fun B hB hn => ?_
      by_contra hcon
      push Not at hcon
      obtain ⟨e1, e2⟩ := hcon
      have h8 : monIdeal K (B : Set (Fin 3 →₀ ℕ)) ⊔ monIdeal K ∅ = monIdeal K B := by
        rw [monIdeal_sup, Set.union_empty]
      rw [h8] at e1
      refine hn ⟨ringKrullDim_eq_zero K (e := D) (zero_notMem_up hB) fun i => ?_, e1⟩
      obtain ⟨g, hg, hgB⟩ := e2 i (mem_univ i)
      obtain ⟨e, he, rfl⟩ := mem_map.mp hg
      exact ⟨_, hgB, Finsupp.single_mono (mem_Icc.mp he).2⟩
    rw [Pr_not] at h7
    linarith
  · exact prob₁_le_one _ _ _ _

/-! ### The example for constant `p` -/

/-- The exponents of `x_1, x_2, x_3` in the monomials outside the ideal `K` of Section 3.5. -/
def exTriples : Finset (ℕ × ℕ × ℕ) :=
  (range 5 ×ˢ range 5).image (fun q => (q.1, q.2, 0)) ∪ {(0, 0, 1), (1, 0, 1), (0, 1, 1), (0, 0, 2)}

/-- The exponents of `x_1, x_2, x_3` in the eight generators of `K` in these variables. -/
def exGens : Finset (ℕ × ℕ × ℕ) :=
  {(5, 0, 0), (0, 5, 0), (2, 0, 1), (1, 1, 1), (0, 2, 1), (1, 0, 2), (0, 1, 2), (0, 0, 3)}

/-- The monomial `x_1^a x_2^b x_3^c` in `m + 3` variables. -/
noncomputable def triple (m : ℕ) (q : ℕ × ℕ × ℕ) : Fin (m + 3) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i =>
    if (i : ℕ) = 0 then q.1 else if (i : ℕ) = 1 then q.2.1 else if (i : ℕ) = 2 then q.2.2 else 0

theorem triple_apply (m : ℕ) (q : ℕ × ℕ × ℕ) (i : Fin (m + 3)) : triple m q i =
    if (i : ℕ) = 0 then q.1 else if (i : ℕ) = 1 then q.2.1 else if (i : ℕ) = 2 then q.2.2 else 0 :=
  rfl

theorem degree_triple (m : ℕ) (q : ℕ × ℕ × ℕ) : (triple m q).degree = q.1 + q.2.1 + q.2.2 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [triple_apply, add_assoc, Nat.mod_eq_of_lt (show 2 < m + 3 by omega)]

theorem triple_injective (m : ℕ) : Function.Injective (triple m) := fun q q' h => by
  have h0 := DFunLike.congr_fun h ⟨0, by omega⟩
  have h1 := DFunLike.congr_fun h ⟨1, by omega⟩
  have h2 := DFunLike.congr_fun h ⟨2, by omega⟩
  simp only [triple_apply] at h0 h1 h2
  exact Prod.ext (by simpa using h0) (Prod.ext (by simpa using h1) (by simpa using h2))

theorem triple_le (m : ℕ) {q : ℕ × ℕ × ℕ} {u : Fin (m + 3) →₀ ℕ} :
    triple m q ≤ u ↔ q.1 ≤ u ⟨0, by omega⟩ ∧ q.2.1 ≤ u ⟨1, by omega⟩ ∧ q.2.2 ≤ u ⟨2, by omega⟩ := by
  constructor
  · intro h
    have h0 := h ⟨0, by omega⟩
    have h1 := h ⟨1, by omega⟩
    have h2 := h ⟨2, by omega⟩
    simp only [triple_apply] at h0 h1 h2
    exact ⟨by simpa using h0, by simpa using h1, by simpa using h2⟩
  · rintro ⟨h0, h1, h2⟩ ⟨i, hi⟩
    rw [triple_apply]
    dsimp only
    split_ifs with e0 e1 e2
    · subst e0; exact h0
    · subst e1; exact h1
    · subst e2; exact h2
    · exact Nat.zero_le _

/-- The `m + 8` generators of the ideal `K` of Section 3.5 in `m + 3` variables. -/
noncomputable def exIdealGens (m : ℕ) : Finset (Fin (m + 3) →₀ ℕ) := by
  classical
  exact exGens.image (triple m) ∪
    (univ : Finset (Fin m)).image fun i => Finsupp.single (Fin.natAdd 3 i |>.cast (by omega)) 1

/-- The monomials outside `K` are the 29 monomials of `exTriples`. -/
theorem notMem_up_exIdealGens (m : ℕ) (u : Fin (m + 3) →₀ ℕ) :
    u ∉ up (exIdealGens m : Set (Fin (m + 3) →₀ ℕ)) ↔ ∃ q ∈ exTriples, triple m q = u := by
  classical
  set a := u ⟨0, by omega⟩ with ha
  set b := u ⟨1, by omega⟩ with hb
  set c := u ⟨2, by omega⟩ with hc
  have hup : u ∈ up (exIdealGens m : Set (Fin (m + 3) →₀ ℕ)) ↔
      (∃ q ∈ exGens, q.1 ≤ a ∧ q.2.1 ≤ b ∧ q.2.2 ≤ c) ∨ ∃ i : Fin (m + 3), 3 ≤ (i : ℕ) ∧ u i ≠ 0 := by
    constructor
    · rintro ⟨g, hg, hgu⟩
      rcases mem_union.mp (mem_coe.mp hg) with h | h
      · obtain ⟨q, hq, rfl⟩ := mem_image.mp h
        exact .inl ⟨q, hq, (triple_le m).mp hgu⟩
      · obtain ⟨i, -, rfl⟩ := mem_image.mp h
        refine .inr ⟨(Fin.natAdd 3 i).cast (by omega), Nat.le_add_right 3 _, ?_⟩
        have := Finsupp.single_le_iff.mp hgu
        omega
    · rintro (⟨q, hq, h⟩ | ⟨i, hi, hiu⟩)
      · exact ⟨_, mem_coe.mpr (mem_union_left _ (mem_image_of_mem _ hq)), (triple_le m).mpr h⟩
      · refine ⟨Finsupp.single i 1, mem_coe.mpr (mem_union_right _ (mem_image.mpr
          ⟨⟨i - 3, by omega⟩, mem_univ _, ?_⟩)), Finsupp.single_le_iff.mpr (by omega)⟩
        congr 1
        ext
        simp only [Fin.val_cast, Fin.val_natAdd]
        omega
  have hgens : (∃ q ∈ exGens, q.1 ≤ a ∧ q.2.1 ≤ b ∧ q.2.2 ≤ c) ↔
      5 ≤ a ∨ 5 ≤ b ∨ (2 ≤ a ∧ 1 ≤ c) ∨ (1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c) ∨ (2 ≤ b ∧ 1 ≤ c) ∨
        (1 ≤ a ∧ 2 ≤ c) ∨ (1 ≤ b ∧ 2 ≤ c) ∨ 3 ≤ c := by
    simp [exGens]
  have htr : (a, b, c) ∈ exTriples ↔ (a < 5 ∧ b < 5 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 1) ∨
      (a = 1 ∧ b = 0 ∧ c = 1) ∨ (a = 0 ∧ b = 1 ∧ c = 1) ∨ (a = 0 ∧ b = 0 ∧ c = 2) := by
    simp only [exTriples, mem_union, mem_image, mem_product, mem_range, Prod.exists, Prod.mk.injEq,
      mem_insert, mem_singleton]
    constructor
    · rintro (⟨x, y, ⟨h1, h2⟩, rfl, rfl, h3⟩ | h)
      · exact .inl ⟨h1, h2, h3.symm⟩
      · exact .inr h
    · rintro (⟨h1, h2, h3⟩ | h)
      · exact .inl ⟨a, b, ⟨h1, h2⟩, rfl, rfl, h3.symm⟩
      · exact .inr h
  rw [hup, hgens]
  constructor
  · intro h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨(a, b, c), htr.mpr (by omega), ?_⟩
    ext ⟨i, hi⟩
    rw [triple_apply]
    dsimp only
    split_ifs with e0 e1 e2
    · subst e0; rfl
    · subst e1; rfl
    · subst e2; rfl
    · exact (h2 ⟨i, hi⟩ (by dsimp only; omega)).symm
  · rintro ⟨q, hq, rfl⟩
    have h0 : a = q.1 := by rw [ha, triple_apply]; simp
    have h1 : b = q.2.1 := by rw [hb, triple_apply]; simp
    have h2 : c = q.2.2 := by rw [hc, triple_apply]; simp
    have h3 : (a, b, c) ∈ exTriples := by rw [h0, h1, h2]; exact hq
    rw [htr] at h3
    rintro (h | ⟨i, hi, hne⟩)
    · omega
    · rw [triple_apply, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)] at hne
      exact hne rfl

/-- The Hilbert function of the example is `1, 3, 6, 4, 5, 4, 3, 2, 1`. -/
theorem cnt_exIdealGens (m d : ℕ) : cnt (exIdealGens m : Set (Fin (m + 3) →₀ ℕ)) d =
    [1, 3, 6, 4, 5, 4, 3, 2, 1].getD d 0 := by
  classical
  have h1 : cnt (exIdealGens m : Set (Fin (m + 3) →₀ ℕ)) d =
      #(exTriples.filter fun q => q.1 + q.2.1 + q.2.2 = d) := by
    rw [cnt, ← card_image_of_injective _ (triple_injective m), ← Set.ncard_coe_finset]
    congr 1
    ext u
    simp only [Set.mem_ofPred_eq, notMem_up_exIdealGens, coe_image, coe_filter, Set.mem_image]
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hd⟩
      exact ⟨q, ⟨hq, by rw [← hd, degree_triple]⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hd⟩, rfl⟩
      exact ⟨⟨q, hq, rfl⟩, by rw [degree_triple, hd]⟩
  rw [h1]
  rcases lt_or_ge d 9 with hd | hd
  · interval_cases d <;> decide
  · have hz : [1, 3, 6, 4, 5, 4, 3, 2, 1].getD d 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hd)]; rfl
    rw [hz, card_eq_zero, filter_eq_empty_iff]
    intro q hq hqd
    have : ∀ q ∈ exTriples, q.1 + q.2.1 + q.2.2 ≤ 8 := by decide
    have := this q hq
    omega

/-- The quotient by the example ideal `K` has the Hilbert function `1, 3, 6, 4, 5, 4, 3, 2, 1`. -/
theorem hilb_example (K : Type*) [Field K] (m d : ℕ) :
    hilb (monIdeal K (exIdealGens m : Set (Fin (m + 3) →₀ ℕ))) d =
      [1, 3, 6, 4, 5, 4, 3, 2, 1].getD d 0 := by
  rw [hilb_monIdeal]; exact cnt_exIdealGens m d

/-- Section 3.5, second part. For every `n ≥ 3`, every `p` and every `D ≥ 9` the algebra of the first
model has Krull dimension zero and a Hilbert function that is not unimodal with probability at least
`p^(n+5) (1-p)^28`, a number that does not depend on `D`. -/
theorem constant_p_not_unimodal (K : Type*) [Field K] {n : ℕ} (hn : 3 ≤ n) {D : ℕ} (hD : 9 ≤ D)
    (p : unitInterval) {M : Set (Fin n →₀ ℕ)} (hM : ∀ m ∈ M, D ≤ m.degree) :
    (p : ℝ) ^ (n + 5) * (1 - (p : ℝ)) ^ 28 ≤ prob₁ n D p fun B =>
      ringKrullDim (MvPolynomial (Fin n) K ⧸ (monIdeal K B ⊔ monIdeal K M)) = 0 ∧
        ¬ IsUnimodal (hilb (monIdeal K B ⊔ monIdeal K M)) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hp0 := p.2.1
  have hp1 := p.2.2
  let Q : Finset (Fin (m + 3) →₀ ℕ) := (exTriples.erase (0, 0, 0)).image (triple m)
  have hQ : #Q = 28 := by
    simp only [Q]; rw [card_image_of_injective _ (triple_injective m)]; decide
  have hS : #(exIdealGens m) ≤ m + 3 + 5 := by
    unfold exIdealGens
    refine (card_union_le _ _).trans ?_
    have h1 := card_image_le (s := exGens) (f := triple m)
    have h2 : #exGens = 8 := by decide
    have h3 := card_image_le (s := (univ : Finset (Fin m)))
      (f := fun i => (Finsupp.single (Fin.natAdd 3 i |>.cast (by omega)) 1 : Fin (m + 3) →₀ ℕ))
    rw [card_univ, Fintype.card_fin] at h3
    omega
  have hSlow : exIdealGens m ⊆ low (m + 3) D := fun g hg => by
    unfold exIdealGens at hg
    rcases mem_union.mp hg with h | h
    · obtain ⟨q, hq, rfl⟩ := mem_image.mp h
      have h1 : ∀ q ∈ exGens, 0 < q.1 + q.2.1 + q.2.2 ∧ q.1 + q.2.1 + q.2.2 ≤ 9 := by decide
      have h2 := h1 q hq
      rw [← degree_triple m] at h2
      refine mem_low.mpr ⟨fun h0 => ?_, h2.2.trans hD⟩
      rw [h0, map_zero] at h2
      exact absurd h2.1 (lt_irrefl _)
    · obtain ⟨i, -, rfl⟩ := mem_image.mp h
      exact mem_low.mpr ⟨by simp, by rw [Finsupp.degree_single]; omega⟩
  have hstd : ∀ g ∈ Q, g ∉ up (exIdealGens m : Set (Fin (m + 3) →₀ ℕ)) := fun g hg => by
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hg
    exact (notMem_up_exIdealGens m _).mpr ⟨q, mem_of_mem_erase hq, rfl⟩
  have hdisj : Disjoint (exIdealGens m) Q := disjoint_left.mpr fun g h1 h2 =>
    hstd g h2 ⟨g, h1, le_rfl⟩
  rw [prob₁_eq]
  calc (p : ℝ) ^ (m + 3 + 5) * (1 - (p : ℝ)) ^ 28
      ≤ (p : ℝ) ^ #(exIdealGens m) * (1 - (p : ℝ)) ^ #(Q ∩ low (m + 3) D) := by
        refine mul_le_mul (pow_le_pow_of_le_one hp0 hp1 hS) ?_
          (pow_nonneg (sub_nonneg.mpr hp1) _) (pow_nonneg hp0 _)
        exact pow_le_pow_of_le_one (sub_nonneg.mpr hp1) (by linarith)
          (hQ ▸ card_le_card inter_subset_left)
    _ = _ := (Pr_pattern hSlow Q hdisj p).symm
    _ ≤ _ := Pr_mono hp0 hp1 fun B hB ⟨h1, h2⟩ => by
      have hup : up ((B : Set (Fin (m + 3) →₀ ℕ)) ∪ M) = up (exIdealGens m : Set _) := by
        ext u
        constructor
        · intro hu
          by_contra hu'
          obtain ⟨q, hq, rfl⟩ := (notMem_up_exIdealGens m u).mp hu'
          have hdeg : ∀ q ∈ exTriples, q.1 + q.2.1 + q.2.2 ≤ 8 := by decide
          have hdeg := hdeg q hq
          rw [up_union] at hu
          rcases hu with ⟨g, hg, hgu⟩ | ⟨g, hg, hgu⟩
          · have h3 : g ∉ up (exIdealGens m : Set (Fin (m + 3) →₀ ℕ)) := fun h =>
              hu' (up_mono h hgu)
            obtain ⟨q', hq', rfl⟩ := (notMem_up_exIdealGens m g).mp h3
            refine h2 _ (mem_image_of_mem _ (mem_erase.mpr ⟨?_, hq'⟩)) hg
            rintro rfl
            refine (mem_low.mp (hB hg)).1 ?_
            rw [← Finsupp.degree_eq_zero_iff, degree_triple]; rfl
          · have h3 := (hM g hg).trans (Finsupp.degree_mono hgu)
            rw [degree_triple] at h3
            omega
        · rintro ⟨g, hg, hgu⟩
          exact ⟨g, .inl (h1 hg), hgu⟩
      rw [monIdeal_sup]
      constructor
      · refine ringKrullDim_eq_zero K (e := 5) ?_ fun i => ?_
        · rw [hup, notMem_up_exIdealGens]
          exact ⟨(0, 0, 0), by decide, by
            rw [← Finsupp.degree_eq_zero_iff, degree_triple]; rfl⟩
        · rw [hup]
          by_contra h
          obtain ⟨q, hq, h⟩ := (notMem_up_exIdealGens m _).mp h
          have h3 := congrArg Finsupp.degree h
          rw [degree_triple, Finsupp.degree_single] at h3
          have h4 := DFunLike.congr_fun h i
          rw [Finsupp.single_eq_same, triple_apply] at h4
          have h5 : ∀ q ∈ exTriples, q.1 ≤ 4 ∧ q.2.1 ≤ 4 ∧ q.2.2 ≤ 4 := by decide
          have h5 := h5 q hq
          split_ifs at h4 <;> omega
      · have h3 : hilb (monIdeal K ((B : Set (Fin (m + 3) →₀ ℕ)) ∪ M)) =
            fun d => [1, 3, 6, 4, 5, 4, 3, 2, 1].getD d 0 := by
          funext d
          rw [hilb_monIdeal, hup]
          exact cnt_exIdealGens m d
        rw [h3]
        exact not_isUnimodal (t := 2) (d := 3) (by norm_num) (by decide) (by decide)

end RandomMonomialLefschetz
