import Conjectures.BerndtssonZeros.Square2
import Conjectures.BerndtssonZeros.Seq
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The Müntz–Szász problem in two variables

Corollary 2 by duality: the monomials of a dense set of lattice points span `C₀` and `L²`.
-/

open MeasureTheory Set Filter Topology unitInterval
open scoped ENNReal InnerProductSpace

namespace BerndtssonZeros

/-- The cone of the points with positive coordinates. -/
def orthant (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 < x i}

lemma isOpenConvexCone_orthant (n : ℕ) : IsOpenConvexCone (orthant n) where
  isOpen := by
    have : orthant n = ⋂ i, {x | 0 < x i} := by ext; simp [orthant]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  convex := fun x hx y hy a b ha hb hab i => by
    have h1 := hx i; have h2 := hy i
    change 0 < a * x i + b * y i
    rcases ha.eq_or_lt with h | h
    · subst h; rw [zero_add] at hab; subst hab; simpa
    · have := mul_nonneg hb h2.le; positivity
  smul_mem := fun s hs x hx i => mul_pos hs (hx i)
  nonempty := ⟨fun _ => 1, fun _ => one_pos⟩

/-- An angle in the first quadrant. -/
def angle (ε : ℝ) : Set (Fin 2 → ℝ) := {x | ε * x 0 < x 1 ∧ ε * x 1 < x 0}

lemma wellInside_angle {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : WellInside (angle ε) (orthant 2) where
  isOpen := (isOpen_lt (f := fun x : Fin 2 → ℝ => ε * x 0) (g := fun x => x 1) (by fun_prop)
    (by fun_prop)).inter (isOpen_lt (f := fun x : Fin 2 → ℝ => ε * x 1) (g := fun x => x 0)
      (by fun_prop) (by fun_prop))
  nonempty := ⟨fun _ => 1, by simpa [angle] using h1⟩
  smul_mem := fun s hs x hx => by
    obtain ⟨a, b⟩ := hx
    constructor <;> simp only [Pi.smul_apply, smul_eq_mul] <;> nlinarith
  closure_subset := by
    rintro x ⟨hx, hx0⟩
    have hc : IsClosed {x : Fin 2 → ℝ | ε * x 0 ≤ x 1 ∧ ε * x 1 ≤ x 0} :=
      (isClosed_le (f := fun x : Fin 2 → ℝ => ε * x 0) (g := fun x => x 1) (by fun_prop)
        (by fun_prop)).inter (isClosed_le (f := fun x : Fin 2 → ℝ => ε * x 1) (g := fun x => x 0)
          (by fun_prop) (by fun_prop))
    obtain ⟨a, b⟩ := closure_minimal (s := angle ε)
      (fun x (hx : ε * x 0 < x 1 ∧ ε * x 1 < x 0) => And.intro hx.1.le hx.2.le) hc hx
    have h2 : 0 ≤ x 0 := by
      by_contra! h'
      nlinarith [mul_le_mul_of_nonneg_left a h0.le, mul_pos h0 h0, mul_lt_mul_of_neg_left h1 h']
    have h3 : 0 ≤ x 1 := le_trans (by positivity) a
    have h4 : 0 < x 0 := by
      refine h2.lt_of_ne' fun h' => hx0 ?_
      have h5 : x 1 = 0 := by rw [h'] at b; nlinarith
      ext i; fin_cases i <;> simpa
    intro i
    fin_cases i
    · exact h4
    · exact lt_of_lt_of_le (by positivity) a

lemma euc_two (x : Fin 2 → ℝ) : euc x = √(x 0 ^ 2 + x 1 ^ 2) := by simp [euc, Fin.sum_univ_two]

/-- The number of points of `Ω` in the `k`-th dyadic shell. -/
noncomputable def latticeCount (Ω : Set (ℕ × ℕ)) (k : ℕ) : ℕ :=
  {w ∈ Ω | 2 ^ k ≤ √((w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) ∧
    √((w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) < 2 ^ (k + 1)}.ncard

/-- A functional that vanishes on the monomials of `Ω` vanishes on `C₀`. -/
theorem vanish_of_lattice {Ω : Set (ℕ × ℕ)} (hpos : ∀ w ∈ Ω, 1 ≤ w.1 ∧ 1 ≤ w.2) {ε : ℝ} (hε : 0 < ε)
    (hang : ∀ w ∈ Ω, ε * w.1 ≤ w.2 ∧ ε * w.2 ≤ w.1)
    (hdiv : ¬ Summable fun k => ((latticeCount Ω k : ℝ) / 4 ^ k) ^ 2) (L : C(I × I, ℂ) →L[ℂ] ℂ)
    (h : ∀ w ∈ Ω, L (mono w.1 w.2) = 0) : ∀ f ∈ C₀, L f = 0 := by
  set ε' := min ε 1 / 2 with hε'
  have h0 : 0 < ε' := by positivity
  have h1 : ε' < 1 := by have := min_le_right ε 1; linarith
  have h2 : ε' < ε := by have := min_le_left ε 1; linarith
  let P : ℕ × ℕ → Fin 2 → ℝ := fun w => ![w.1, w.2]
  have inj : Function.Injective P := fun a b hab => by
    have e0 := congrFun hab 0; have e1 := congrFun hab 1
    simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_inj] at e0 e1
    exact Prod.ext e0 e1
  have hF : DifferentiableOn ℂ (fun z : Fin 2 → ℂ => L (mn (z 0) (z 1))) (Tube (orthant 2)) :=
    differentiableOn_transform L (by fun_prop) (by fun_prop) (fun z hz => hz 0) (fun z hz => hz 1)
  have hz := eq_zero_of_vanishing (isOpenConvexCone_orthant 2) (wellInside_angle h0 h1)
    (E := P '' Ω) ?_ one_pos ?_ ?_ hF ⟨‖L‖, fun z _ => ?_⟩ ?_
  · refine vanish_C₀ L fun p q hp hq => ?_
    have := hz (fun i => (P (p, q) i : ℂ)) (fun i => by
      fin_cases i <;> simp [P, reV] <;> omega)
    rw [mono_eq_mn hp hq]
    simpa [P] using this
  · rintro _ ⟨w, hw, rfl⟩
    have a := hang w hw; have b := hpos w hw
    have b1 : (1:ℝ) ≤ w.1 := by exact_mod_cast b.1
    have b2 : (1:ℝ) ≤ w.2 := by exact_mod_cast b.2
    simp only [angle, P, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> nlinarith
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ hne
    have hi : ∃ i, (1:ℝ) ≤ |(P w - P w') i| := by
      have nat : ∀ a b : ℕ, a ≠ b → (1:ℝ) ≤ |(a:ℝ) - b| := fun a b h => by
        have : (1 : ℤ) ≤ |(a : ℤ) - b| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast h))
        exact_mod_cast this
      by_cases e1 : w.1 = w'.1
      · exact ⟨1, nat _ _ fun e2 => hne (by rw [Prod.ext e1 e2])⟩
      · exact ⟨0, nat _ _ e1⟩
    obtain ⟨i, hi⟩ := hi
    exact hi.trans (abs_le_euc _ i)
  · have e : ∀ k, shellCount (P '' Ω) k = latticeCount Ω k := fun k => by
      rw [shellCount, latticeCount, ← Set.ncard_image_of_injective _ inj]
      congr 1; ext x
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, h1⟩
        refine ⟨w, ⟨hw, ?_⟩, rfl⟩
        rw [euc_two] at h1; simpa [P] using h1
      · rintro ⟨w, ⟨hw, h1⟩, rfl⟩
        refine ⟨⟨w, hw, rfl⟩, ?_⟩
        rw [euc_two]; simpa [P] using h1
    have e2 : ∀ k : ℕ, (2:ℝ) ^ (k * 2) = 4 ^ k := fun k => by
      rw [mul_comm, pow_mul]; norm_num
    simp_rw [e, e2]; exact hdiv
  · exact (L.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_mn_le _ _))
  · rintro _ ⟨w, hw, rfl⟩
    have b := hpos w hw
    have := h w hw
    rw [mono_eq_mn b.1 b.2] at this
    have e0 : cpx (P w) 0 0 = (w.1 : ℂ) := Complex.ext (by simp [cpx, P]) (by simp [cpx])
    have e1 : cpx (P w) 0 1 = (w.2 : ℂ) := Complex.ext (by simp [cpx, P]) (by simp [cpx])
    change L (mn (cpx (P w) 0 0) (cpx (P w) 0 1)) = 0
    rw [e0, e1]; exact this

/-- **Corollary 2 for `C₀`.** -/
theorem span_mono_C₀ {Ω : Set (ℕ × ℕ)} (hpos : ∀ w ∈ Ω, 1 ≤ w.1 ∧ 1 ≤ w.2) {ε : ℝ} (hε : 0 < ε)
    (hang : ∀ w ∈ Ω, ε * w.1 ≤ w.2 ∧ ε * w.2 ≤ w.1)
    (hdiv : ¬ Summable fun k => ((latticeCount Ω k : ℝ) / 4 ^ k) ^ 2) :
    (Submodule.span ℂ ((fun w => mono w.1 w.2) '' Ω)).topologicalClosure = C₀ := by
  refine le_antisymm (Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) isClosed_C₀)
    fun f hf => mem_closure_of_dual _ _ fun L hL =>
      vanish_of_lattice hpos hε hang hdiv L (fun w hw => hL _ (Submodule.subset_span ⟨w, hw, rfl⟩)) f hf
  rintro _ ⟨w, hw, rfl⟩
  have b := hpos w hw
  dsimp only
  rw [mono_eq_mn b.1 b.2]
  exact mn_mem_C₀ (by simpa using (by omega : 0 < w.1)) (by simpa using (by omega : 0 < w.2))

/-- **Corollary 2 for `L²`.** -/
theorem span_mono_L2 {Ω : Set (ℕ × ℕ)} (hpos : ∀ w ∈ Ω, 1 ≤ w.1 ∧ 1 ≤ w.2) {ε : ℝ} (hε : 0 < ε)
    (hang : ∀ w ∈ Ω, ε * w.1 ≤ w.2 ∧ ε * w.2 ≤ w.1)
    (hdiv : ¬ Summable fun k => ((latticeCount Ω k : ℝ) / 4 ^ k) ^ 2) :
    (Submodule.span ℂ ((fun w => toL2 (mono w.1 w.2)) '' Ω)).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro g hg
  rw [Submodule.mem_orthogonal'] at hg
  exact dense_C₀ g (vanish_of_lattice hpos hε hang hdiv (innerSL ℂ g ∘L toL2)
    fun w hw => hg _ (Submodule.subset_span ⟨w, hw, rfl⟩))

end BerndtssonZeros
