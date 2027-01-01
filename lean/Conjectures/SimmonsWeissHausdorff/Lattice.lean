import Conjectures.SimmonsWeissHausdorff.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Lattices in `ℝ²`

The definition of a lattice in `SL_d(ℝ)`, the statement of the Benoist–Quint theorem, and for
the space `X = SL₂(ℝ)/SL₂(ℤ)` Mahler's criterion (both directions) and noncompactness.
-/

open Filter Topology MeasureTheory Matrix
open scoped ENNReal MatrixGroups

namespace SimmonsWeissHausdorff

/-! ## The Benoist–Quint theorem, as a statement -/

/-- `Λ` is a lattice in `SL_d(ℝ)`: it is discrete, and some set of finite Haar measure meets
every coset `g Λ`. -/
def IsLatticeSL {d : ℕ} (Λ : Subgroup (SpecialLinearGroup (Fin d) ℝ)) : Prop :=
  letI : MeasurableSpace (SpecialLinearGroup (Fin d) ℝ) := borel _
  DiscreteTopology Λ ∧ ∃ μ : Measure (SpecialLinearGroup (Fin d) ℝ), μ.IsHaarMeasure ∧
    ∃ S, MeasurableSet S ∧ (∀ g, ∃ γ ∈ Λ, g * γ ∈ S) ∧ μ S < ⊤

/-- `Γ` is Zariski dense in `SL_d(ℝ)`: every polynomial in the matrix entries which vanishes
on `Γ` vanishes on `SL_d(ℝ)`. -/
def ZariskiDenseSL {d : ℕ} (Γ : Set (SpecialLinearGroup (Fin d) ℝ)) : Prop :=
  ∀ f : MvPolynomial (Fin d × Fin d) ℝ,
    (∀ γ ∈ Γ, MvPolynomial.eval (fun p => γ.1 p.1 p.2) f = 0) →
      ∀ g : SpecialLinearGroup (Fin d) ℝ, MvPolynomial.eval (fun p => g.1 p.1 p.2) f = 0

/-- **Benoist–Quint** (Ann. of Math. 174 (2011), Corollary 1.2 b), for the groups `SL_d(ℝ)`,
`d ≥ 2`: if `Λ` is a lattice and `Γ` a Zariski dense subsemigroup, then every infinite closed
`Γ`-invariant subset of `SL_d(ℝ)/Λ` is everything. This is a published theorem which is not
proved here; it appears as a hypothesis. -/
def BenoistQuint : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Λ : Subgroup (SpecialLinearGroup (Fin d) ℝ), IsLatticeSL Λ →
    ∀ Γ : Subsemigroup (SpecialLinearGroup (Fin d) ℝ), ZariskiDenseSL (d := d) (SetLike.coe Γ) →
      ∀ F : Set (SpecialLinearGroup (Fin d) ℝ ⧸ Λ), IsClosed F → F.Infinite →
        (∀ γ ∈ Γ, ∀ x ∈ F, γ • x ∈ F) → F = Set.univ

/-! ## `SL₂(ℤ)` in `SL₂(ℝ)` -/

abbrev G2 := SpecialLinearGroup (Fin 2) ℝ

/-- The inclusion `SL₂(ℤ) → SL₂(ℝ)`. -/
def ι : SL(2, ℤ) →* G2 := SpecialLinearGroup.map (Int.castRingHom ℝ)

def Lam : Subgroup G2 := ι.range

/-- The space of unimodular lattices in the plane. -/
abbrev X2 := G2 ⧸ Lam

lemma ι_apply (γ : SL(2, ℤ)) (i j) : (ι γ).1 i j = (γ.1 i j : ℝ) := rfl

lemma coe_ι (γ : SL(2, ℤ)) :
    ((ι γ : G2) : Matrix (Fin 2) (Fin 2) ℝ) = γ.1.map (Int.cast : ℤ → ℝ) := rfl

lemma det_two (g : G2) : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
  rw [← det_fin_two]; exact g.2

lemma continuous_entry (i j : Fin 2) : Continuous fun g : G2 => g.1 i j :=
  continuous_subtype_val.matrix_elem i j

instance : DiscreteTopology Lam := by
  refine discreteTopology_of_isOpen_singleton_one ?_
  have hU : IsOpen (⋂ i : Fin 2, ⋂ j : Fin 2,
      {g : G2 | |g.1 i j - (1 : G2).1 i j| < 1}) :=
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt ((continuous_entry i j).sub continuous_const).abs continuous_const
  convert hU.preimage (continuous_subtype_val (p := (· ∈ Lam)))
  ext ⟨g, γ, rfl⟩
  simp only [Set.mem_singleton_iff, Set.preimage_iInter, Set.mem_iInter, Set.mem_preimage,
    Set.mem_ofPred_eq]
  constructor
  · intro h i j
    have : ι γ = 1 := congrArg Subtype.val h
    rw [this]
    simp
  · intro h
    refine Subtype.ext (Subtype.ext (Matrix.ext fun i j => ?_))
    have h1 := h i j
    have h2 : (1 : G2).1 i j = ((1 : SL(2, ℤ)).1 i j : ℝ) := by
      rw [← ι_apply, map_one]
    rw [h2, ι_apply] at h1
    have h3 : |γ.1 i j - (1 : SL(2, ℤ)).1 i j| < 1 := by exact_mod_cast h1
    have h4 := Int.abs_lt_one_iff.1 h3
    show (ι γ).1 i j = (1 : G2).1 i j
    rw [h2, ι_apply, sub_eq_zero.1 h4]

lemma isClosed_box (R : ℝ) : IsCompact {g : G2 | ∀ i j, |g.1 i j| ≤ R} := by
  have h : IsCompact (X := Matrix (Fin 2) (Fin 2) ℝ)
      (Set.pi Set.univ fun _ : Fin 2 => Set.pi Set.univ fun _ : Fin 2 => Set.Icc (-R) R) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have h' := SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage h
  refine h'.of_isClosed_subset ?_ fun g hg => ?_
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le (continuous_entry i j).abs continuous_const
  · exact fun i _ j _ => abs_le.1 (hg i j)

/-! ## Reduction theory -/

/-- The squared length of the lattice vector `g m`. -/
def nsq (g : G2) (m : ℤ × ℤ) : ℝ :=
  (g.1 0 0 * m.1 + g.1 0 1 * m.2) ^ 2 + (g.1 1 0 * m.1 + g.1 1 1 * m.2) ^ 2

/-- The columns of `g` form a reduced basis. -/
def Reduced (g : G2) : Prop :=
  |g.1 0 0 * g.1 0 1 + g.1 1 0 * g.1 1 1| ≤ (g.1 0 0 ^ 2 + g.1 1 0 ^ 2) / 2 ∧
    g.1 0 0 ^ 2 + g.1 1 0 ^ 2 ≤ g.1 0 1 ^ 2 + g.1 1 1 ^ 2

lemma sq_le_nsq (g : G2) (m : ℤ × ℤ) :
    (m.1 : ℝ) ^ 2 ≤ (g.1 1 1 ^ 2 + g.1 0 1 ^ 2) * nsq g m ∧
      (m.2 : ℝ) ^ 2 ≤ (g.1 1 0 ^ 2 + g.1 0 0 ^ 2) * nsq g m := by
  have hd := det_two g
  unfold nsq
  set x := g.1 0 0 * m.1 + g.1 0 1 * m.2 with hx
  set y := g.1 1 0 * m.1 + g.1 1 1 * m.2 with hy
  have h1 : (m.1 : ℝ) = g.1 1 1 * x - g.1 0 1 * y := by
    rw [hx, hy]; linear_combination -(m.1 : ℝ) * hd
  have h2 : (m.2 : ℝ) = g.1 0 0 * y - g.1 1 0 * x := by
    rw [hx, hy]; linear_combination -(m.2 : ℝ) * hd
  constructor
  · rw [h1]; nlinarith [sq_nonneg (g.1 1 1 * y + g.1 0 1 * x)]
  · rw [h2]; nlinarith [sq_nonneg (g.1 0 0 * x + g.1 1 0 * y)]

lemma nsq_pos (g : G2) {m : ℤ × ℤ} (hm : m ≠ 0) : 0 < nsq g m := by
  have h0 : 0 ≤ nsq g m := by unfold nsq; positivity
  refine lt_of_le_of_ne h0 fun h => hm ?_
  have := sq_le_nsq g m
  rw [← h, mul_zero, mul_zero] at this
  have h1 : (m.1 : ℝ) = 0 := sq_eq_zero_iff.1 (le_antisymm this.1 (sq_nonneg _))
  have h2 : (m.2 : ℝ) = 0 := sq_eq_zero_iff.1 (le_antisymm this.2 (sq_nonneg _))
  exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)

lemma finite_nsq_le (g : G2) (R : ℝ) : {m : ℤ × ℤ | nsq g m ≤ R}.Finite := by
  set C := (g.1 1 1 ^ 2 + g.1 0 1 ^ 2) * R + (g.1 1 0 ^ 2 + g.1 0 0 ^ 2) * R with hC
  obtain ⟨K, hK⟩ := exists_nat_ge C
  refine Set.Finite.subset ((Set.finite_Icc (-(K : ℤ)) K).prod (Set.finite_Icc (-(K : ℤ)) K))
    fun m hm => ?_
  have h := sq_le_nsq g m
  have hR : nsq g m ≤ R := hm
  have h0 : 0 ≤ nsq g m := by unfold nsq; positivity
  have bound : ∀ z : ℤ, (z : ℝ) ^ 2 ≤ C → z ∈ Set.Icc (-(K : ℤ)) K := by
    intro z hz
    have h1 : z ^ 2 ≤ (K : ℤ) := by exact_mod_cast le_trans hz hK
    have h2 : |z| ≤ z ^ 2 := by
      rw [← sq_abs]
      exact Int.le_self_sq _
    exact abs_le.1 (le_trans h2 h1)
  have hR0 : 0 ≤ R := le_trans h0 hR
  have a1 := mul_le_mul_of_nonneg_left hR
    (show 0 ≤ g.1 1 1 ^ 2 + g.1 0 1 ^ 2 by positivity)
  have a2 := mul_le_mul_of_nonneg_left hR
    (show 0 ≤ g.1 1 0 ^ 2 + g.1 0 0 ^ 2 by positivity)
  have b1 : 0 ≤ (g.1 1 1 ^ 2 + g.1 0 1 ^ 2) * R := mul_nonneg (by positivity) hR0
  have b2 : 0 ≤ (g.1 1 0 ^ 2 + g.1 0 0 ^ 2) * R := mul_nonneg (by positivity) hR0
  exact ⟨bound _ (by linarith [h.1]), bound _ (by linarith [h.2])⟩

lemma exists_reduced (g : G2) : ∃ γ : SL(2, ℤ), Reduced (g * ι γ) := by
  have hne : ((1, 0) : ℤ × ℤ) ≠ 0 := by simp [Prod.ext_iff]
  set S := {m : ℤ × ℤ | m ≠ 0 ∧ nsq g m ≤ nsq g (1, 0)} with hS
  have hSf : S.Finite := (finite_nsq_le g (nsq g (1, 0))).subset fun m hm => hm.2
  obtain ⟨m, hmS, hmin⟩ := Set.exists_min_image S (nsq g) hSf ⟨(1, 0), hne, le_rfl⟩
  have hmin' : ∀ m' : ℤ × ℤ, m' ≠ 0 → nsq g m ≤ nsq g m' := by
    intro m' hm'
    by_cases h : nsq g m' ≤ nsq g (1, 0)
    · exact hmin m' ⟨hm', h⟩
    · exact le_trans hmS.2 (le_of_lt (not_le.1 h))
  have hcop : IsCoprime m.1 m.2 := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hg : 0 < Int.gcd m.1 m.2 := by
      rw [Nat.pos_iff_ne_zero, Ne, Int.gcd_eq_zero_iff]
      exact fun h => hmS.1 (Prod.ext h.1 h.2)
    obtain ⟨k, a, b, hk, hco, ha, hb⟩ := Int.exists_gcd_one' hg
    have hab : ((a, b) : ℤ × ℤ) ≠ 0 := fun h => by
      rw [Prod.ext_iff] at h
      apply hmS.1
      have h1 : a = 0 := h.1
      have h2 : b = 0 := h.2
      exact Prod.ext (by rw [ha, h1]; simp) (by rw [hb, h2]; simp)
    have e : nsq g m = (k : ℝ) ^ 2 * nsq g (a, b) := by
      unfold nsq
      rw [ha, hb]
      push_cast
      ring
    have h1 := hmin' (a, b) hab
    have h2 := nsq_pos g hab
    have h3 : (k : ℝ) ^ 2 ≤ 1 := by
      rw [e] at h1
      nlinarith
    have h4 : k ^ 2 ≤ 1 := by exact_mod_cast h3
    have h5 : k = 1 := le_antisymm (le_trans (Nat.le_self_pow two_ne_zero k) h4) hk
    rw [ha, hb, h5]
    simpa using hco
  obtain ⟨x, y, hxy⟩ := hcop
  set e : ℝ := g.1 0 0 * m.1 + g.1 0 1 * m.2 with he
  set f : ℝ := g.1 1 0 * m.1 + g.1 1 1 * m.2 with hf
  set k : ℤ := round ((e * (g.1 0 0 * (-y) + g.1 0 1 * x)
    + f * (g.1 1 0 * (-y) + g.1 1 1 * x)) / (e ^ 2 + f ^ 2)) with hk
  have hdet : (!![m.1, -y - k * m.1; m.2, x - k * m.2] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
    rw [det_fin_two_of]
    linear_combination hxy
  refine ⟨⟨_, hdet⟩, ?_⟩
  set h := g * ι ⟨_, hdet⟩ with hh
  have mul : ∀ i j, h.1 i j = g.1 i 0 * ((ι ⟨_, hdet⟩).1 0 j) + g.1 i 1 * ((ι ⟨_, hdet⟩).1 1 j) :=
    fun i j => by rw [hh, SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two]
  have h00 : h.1 0 0 = e := by rw [mul]; rfl
  have h10 : h.1 1 0 = f := by rw [mul]; rfl
  have h01 : h.1 0 1 = (g.1 0 0 * (-y) + g.1 0 1 * x) - k * e := by
    rw [mul]
    show g.1 0 0 * ((-y - k * m.1 : ℤ) : ℝ) + g.1 0 1 * ((x - k * m.2 : ℤ) : ℝ) = _
    rw [he]
    push_cast
    ring
  have h11 : h.1 1 1 = (g.1 1 0 * (-y) + g.1 1 1 * x) - k * f := by
    rw [mul]
    show g.1 1 0 * ((-y - k * m.1 : ℤ) : ℝ) + g.1 1 1 * ((x - k * m.2 : ℤ) : ℝ) = _
    rw [hf]
    push_cast
    ring
  have hr : 0 < e ^ 2 + f ^ 2 := nsq_pos g hmS.1
  unfold Reduced
  rw [h00, h10]
  constructor
  · rw [h01, h11]
    set p := e * (g.1 0 0 * (-y) + g.1 0 1 * x) + f * (g.1 1 0 * (-y) + g.1 1 1 * x) with hp
    have e1 : e * ((g.1 0 0 * (-y) + g.1 0 1 * x) - k * e)
        + f * ((g.1 1 0 * (-y) + g.1 1 1 * x) - k * f)
        = (p / (e ^ 2 + f ^ 2) - k) * (e ^ 2 + f ^ 2) := by
      rw [sub_mul, div_mul_cancel₀ _ hr.ne', hp]
      ring
    rw [e1, abs_mul, abs_of_pos hr]
    have := abs_sub_round (p / (e ^ 2 + f ^ 2))
    rw [← hk] at this
    have := mul_le_mul_of_nonneg_right this hr.le
    linarith
  · have hm' : ((-y - k * m.1, x - k * m.2) : ℤ × ℤ) ≠ 0 := by
      intro h0
      rw [Prod.ext_iff] at h0
      obtain ⟨u, v⟩ := h0
      simp only [Prod.fst_zero, Prod.snd_zero] at u v
      rw [det_fin_two_of, u, v] at hdet
      simp at hdet
    have := hmin' _ hm'
    have e2 : nsq g (-y - k * m.1, x - k * m.2) = h.1 0 1 ^ 2 + h.1 1 1 ^ 2 := by
      rw [h01, h11]
      unfold nsq
      rw [he, hf]
      push_cast
      ring
    rw [e2] at this
    exact this

lemma reduced_bounds (g : G2) (h : Reduced g) :
    g.1 0 0 ^ 2 + g.1 1 0 ^ 2 ≤ 2 ∧
      (g.1 0 1 ^ 2 + g.1 1 1 ^ 2) * (g.1 0 0 ^ 2 + g.1 1 0 ^ 2)
        ≤ 1 + (g.1 0 0 ^ 2 + g.1 1 0 ^ 2) ^ 2 / 4 := by
  have hd := det_two g
  have lag : (g.1 0 0 ^ 2 + g.1 1 0 ^ 2) * (g.1 0 1 ^ 2 + g.1 1 1 ^ 2)
      = (g.1 0 0 * g.1 0 1 + g.1 1 0 * g.1 1 1) ^ 2 + 1 := by
    linear_combination (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 + 1) * hd
  obtain ⟨h1, h2⟩ := h
  set r := g.1 0 0 ^ 2 + g.1 1 0 ^ 2 with hr
  have hr0 : 0 ≤ r := by positivity
  have h3 : (g.1 0 0 * g.1 0 1 + g.1 1 0 * g.1 1 1) ^ 2 ≤ (r / 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h4 := mul_le_mul_of_nonneg_left h2 hr0
  constructor
  · nlinarith
  · nlinarith

/-- **Mahler's criterion**, the compactness direction: lattices without short vectors lie in a
compact part of `X`. -/
lemma exists_compact_of_no_short {c : ℝ} (hc : 0 < c) :
    ∃ K : Set G2, IsCompact K ∧
      ∀ g : G2, (∀ m : ℤ × ℤ, m ≠ 0 → c ^ 2 ≤ nsq g m) → (g : X2) ∈ QuotientGroup.mk '' K := by
  set R : ℝ := 2 + 1 / c ^ 2 with hR
  refine ⟨_, isClosed_box R, fun g hg => ?_⟩
  obtain ⟨γ, hγ⟩ := exists_reduced g
  refine ⟨g * ι γ, ?_, QuotientGroup.mk_mul_of_mem g ⟨γ, rfl⟩⟩
  set h := g * ι γ with hh
  have hfirst : c ^ 2 ≤ h.1 0 0 ^ 2 + h.1 1 0 ^ 2 := by
    have hm : ((γ.1 0 0, γ.1 1 0) : ℤ × ℤ) ≠ 0 := by
      intro h0
      rw [Prod.ext_iff] at h0
      have := γ.2
      rw [det_fin_two, show γ.1 0 0 = 0 from h0.1, show γ.1 1 0 = 0 from h0.2] at this
      simp at this
    refine le_trans (hg _ hm) (le_of_eq ?_)
    simp [nsq, hh, SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two, coe_ι]
  obtain ⟨b1, b2⟩ := reduced_bounds h hγ
  have hc2 : 0 < c ^ 2 := by positivity
  set r := h.1 0 0 ^ 2 + h.1 1 0 ^ 2 with hr
  have hr0 : 0 < r := lt_of_lt_of_le hc2 hfirst
  set s := h.1 0 1 ^ 2 + h.1 1 1 ^ 2 with hs
  have hs1 : s ≤ 1 / c ^ 2 + 1 / 2 := by
    have h1 : s ≤ 1 / r + r / 4 := by
      rw [div_add_div _ _ hr0.ne' (by norm_num), le_div_iff₀ (by positivity)]
      nlinarith
    have h2 : 1 / r ≤ 1 / c ^ 2 := one_div_le_one_div_of_le hc2 hfirst
    linarith
  have hc0 : 0 ≤ 1 / c ^ 2 := by positivity
  have small : ∀ x : ℝ, x ^ 2 ≤ R → |x| ≤ R := by
    intro x hx
    have hR1 : 1 ≤ R := by rw [hR]; linarith
    rw [abs_le]
    constructor <;> nlinarith
  intro i j
  refine small _ ?_
  have : h.1 i j ^ 2 ≤ r ∨ h.1 i j ^ 2 ≤ s := by
    fin_cases i <;> fin_cases j
    · exact Or.inl (le_add_of_nonneg_right (sq_nonneg _))
    · exact Or.inr (le_add_of_nonneg_right (sq_nonneg _))
    · exact Or.inl (le_add_of_nonneg_left (sq_nonneg _))
    · exact Or.inr (le_add_of_nonneg_left (sq_nonneg _))
  rcases this with h | h <;> linarith

instance : LocallyCompactSpace G2 :=
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
  SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace

/-- **Mahler's criterion**, the other direction: a compact part of `X` has no short vectors. -/
lemma no_short_of_compact {C : Set X2} (hC : IsCompact C) :
    ∃ c : ℝ, 0 < c ∧ ∀ g : G2, (g : X2) ∈ C → ∀ m : ℤ × ℤ, m ≠ 0 → c ≤ nsq g m := by
  choose V hVc hV using fun g : G2 => exists_compact_mem_nhds g
  have hcov : C ⊆ ⋃ g : G2, QuotientGroup.mk '' interior (V g) := by
    intro x _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact Set.mem_iUnion.2 ⟨g, g, mem_interior_iff_mem_nhds.2 (hV g), rfl⟩
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover _
    (fun g => QuotientGroup.isOpenMap_coe _ isOpen_interior) hcov
  set K := ⋃ g ∈ s, V g with hK
  have hKc : IsCompact K := s.isCompact_biUnion fun g _ => hVc g
  have hbd : ∀ i j : Fin 2, ∃ B : ℝ, ∀ g ∈ K, |g.1 i j| ≤ B := fun i j => by
    obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn (continuous_entry i j).continuousOn
    exact ⟨B, fun g hg => by simpa using hB g hg⟩
  choose B hB using hbd
  set M := ∑ i, ∑ j, |B i j| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1 / (2 * M ^ 2 + 1), by positivity, fun g hg m hm => ?_⟩
  obtain ⟨x, hx, hxg⟩ : ∃ x ∈ K, (x : X2) = (g : X2) := by
    obtain ⟨a, ha, h⟩ := Set.mem_iUnion₂.1 (hs hg)
    obtain ⟨x, hx, e⟩ := h
    exact ⟨x, Set.mem_biUnion ha (interior_subset hx), e⟩
  obtain ⟨γ, hγ⟩ : x⁻¹ * g ∈ Lam := QuotientGroup.eq.1 hxg
  have hg' : g = x * ι γ := by rw [hγ, mul_inv_cancel_left]
  set m' : ℤ × ℤ := (γ.1 0 0 * m.1 + γ.1 0 1 * m.2, γ.1 1 0 * m.1 + γ.1 1 1 * m.2) with hm'
  have hm'0 : m' ≠ 0 := by
    intro h0
    rw [Prod.ext_iff] at h0
    have u : γ.1 0 0 * m.1 + γ.1 0 1 * m.2 = 0 := h0.1
    have v : γ.1 1 0 * m.1 + γ.1 1 1 * m.2 = 0 := h0.2
    have d := γ.2
    rw [det_fin_two] at d
    apply hm
    refine Prod.ext ?_ ?_
    · show m.1 = 0
      linear_combination γ.1 1 1 * u - γ.1 0 1 * v - m.1 * d
    · show m.2 = 0
      linear_combination γ.1 0 0 * v - γ.1 1 0 * u - m.2 * d
  have e : nsq g m = nsq x m' := by
    rw [hg']
    simp only [nsq, hm', SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two, coe_ι, Matrix.map_apply]
    push_cast
    ring
  rw [e]
  have hent : ∀ i j, x.1 i j ^ 2 ≤ M ^ 2 := by
    intro i j
    have h1 : |x.1 i j| ≤ M := by
      refine le_trans (hB i j x hx) (le_trans (le_abs_self _) ?_)
      exact le_trans (Finset.single_le_sum (f := fun j => |B i j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)) (Finset.single_le_sum (f := fun i => ∑ j, |B i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h := sq_le_nsq x m'
  have hn := nsq_pos x hm'0
  have h1 : (1 : ℝ) ≤ (m'.1 : ℝ) ^ 2 ∨ (1 : ℝ) ≤ (m'.2 : ℝ) ^ 2 := by
    have key : ∀ z : ℤ, z ≠ 0 → (1 : ℝ) ≤ (z : ℝ) ^ 2 := fun z hz => by
      have : 0 < z ^ 2 := by positivity
      exact_mod_cast (show 1 ≤ z ^ 2 by omega)
    by_cases h0 : m'.1 = 0
    · exact Or.inr (key _ fun h => hm'0 (Prod.ext h0 h))
    · exact Or.inl (key _ h0)
  have h2 : (1 : ℝ) ≤ (2 * M ^ 2) * nsq x m' := by
    rcases h1 with h1 | h1
    · refine le_trans h1 (le_trans h.1 (mul_le_mul_of_nonneg_right ?_ hn.le))
      linarith [hent 1 1, hent 0 1]
    · refine le_trans h1 (le_trans h.2 (mul_le_mul_of_nonneg_right ?_ hn.le))
      linarith [hent 1 0, hent 0 0]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma not_compactSpace_X2 : ¬ IsCompact (Set.univ : Set X2) := by
  intro h
  obtain ⟨c, hc, H⟩ := no_short_of_compact h
  set t : ℝ := min c 1 / 2 with ht
  have ht0 : 0 < t := by have := lt_min hc one_pos; positivity
  have hdet : (!![t, 0; 0, t⁻¹] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    rw [det_fin_two_of, mul_inv_cancel₀ ht0.ne']
    ring
  have := H ⟨_, hdet⟩ (Set.mem_univ _) (1, 0) (by simp [Prod.ext_iff])
  have e : nsq ⟨_, hdet⟩ (1, 0) = t ^ 2 := by simp [nsq]
  rw [e] at this
  have h1 : t < c := by
    have := min_le_left c 1
    rw [ht]; linarith
  have h2 : t ≤ 1 := by
    have := min_le_right c 1
    rw [ht]; linarith
  nlinarith

end SimmonsWeissHausdorff
