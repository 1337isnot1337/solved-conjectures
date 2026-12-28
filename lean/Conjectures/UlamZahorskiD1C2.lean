import Conjectures.UlamZahorskiD1C2.Cantor
import Conjectures.UlamZahorskiD1C2.Convex
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Topology.MetricSpace.Perfect

/-!
# Every differentiable function agrees with a `C²` function on a perfect set

Let `g` be differentiable at every point of an open interval `I`. Then there are a `C²` function
`f` on the line and a nonempty perfect set `Q ⊆ I` with `f = g` on `Q`
(`exists_contDiff_eqOn_perfect`). In particular `UZ(D¹, C²)` and `UZ(D¹, D²)` hold (`uz_D1_C2`,
`uz_D1_D2`). The second statement is Problem 6.5 of Ciesielski and Seoane-Sepúlveda,
*Differentiability versus continuity: Restriction and extension theorems and monstrous examples*.

* `UlamZahorskiD1C2.Whitney` proves Whitney's extension theorem for `C²` functions and compact
  subsets of the line.
* `UlamZahorskiD1C2.Convex` treats functions that are convex on some interval.
* `UlamZahorskiD1C2.Cantor` treats functions that are neither convex nor concave on any interval.
-/

open Set MeasureTheory

namespace UlamZahorskiD1C2

/-- An uncountable compact set on which Whitney's condition holds gives a `C²` function and a
nonempty perfect set. The first two derivatives of the function on this set are the given ones. -/
lemma exists_perfect_of_whitney {K I : Set ℝ} {g g₁ g₂ : ℝ → ℝ} (hKI : K ⊆ I) (hK : IsCompact K)
    (hKc : ¬ K.Countable) (hW : WhitneyCondition K g g₁ g₂) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ ∃ Q ⊆ I, Perfect Q ∧ Q.Nonempty ∧ EqOn f g Q ∧
      EqOn (deriv f) g₁ Q ∧ EqOn (deriv (deriv f)) g₂ Q := by
  obtain ⟨f, hf, h₀, h₁, h₂⟩ := whitney_extension hK hW
  obtain ⟨Q, hQ, hQne, hQK⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable hK.isClosed hKc
  exact ⟨f, hf, Q, hQK.trans hKI, hQ, hQne, fun x hx => h₀ x (hQK hx), fun x hx => h₁ x (hQK hx),
    fun x hx => h₂ x (hQK hx)⟩

/-- **Main theorem.** Let `g` be differentiable at every point of the nonempty open set `I`, for
example an open interval. Then there are a `C²` function `f` on the line and a nonempty perfect set
`Q ⊆ I` with `f = g` on `Q`. -/
theorem exists_contDiff_eqOn_perfect {I : Set ℝ} (hI : IsOpen I) (hne : I.Nonempty) {g : ℝ → ℝ}
    (hg : ∀ x ∈ I, DifferentiableAt ℝ g x) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ ∃ Q ⊆ I, Perfect Q ∧ Q.Nonempty ∧ EqOn f g Q := by
  by_cases hn : NowhereConvexConcave g I
  · obtain ⟨K, hKI, hK, hKc, c, hW⟩ := exists_whitney_of_nowhere hI hne hg hn
    obtain ⟨f, hf, Q, hQI, hQ, hQne, h, -⟩ := exists_perfect_of_whitney hKI hK hKc hW
    exact ⟨f, hf, Q, hQI, hQ, hQne, h⟩
  · -- the convex case, for `g` or for `-g`
    have convex : ∀ (h : ℝ → ℝ) (p q : ℝ), p < q → Ioo p q ⊆ I →
        (∀ x ∈ I, DifferentiableAt ℝ h x) → ConvexOn ℝ (Ioo p q) h →
        ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ ∃ Q ⊆ I, Perfect Q ∧ Q.Nonempty ∧ EqOn f h Q := by
      intro h p q hpq hsub hh hc
      obtain ⟨K, hKI, hK, hK0, hW⟩ := exists_whitney_of_convexOn hpq (fun x hx => hh x (hsub hx)) hc
      obtain ⟨f, hf, Q, hQI, hQ, hQne, h, -⟩ := exists_perfect_of_whitney (hKI.trans hsub) hK
        (fun hct => hK0.ne' (hct.measure_zero _)) hW
      exact ⟨f, hf, Q, hQI, hQ, hQne, h⟩
    simp only [NowhereConvexConcave, not_forall, not_and_or, not_not] at hn
    obtain ⟨p, q, hpq, hsub, hc | hc⟩ := hn
    · exact convex g p q hpq hsub hg hc
    · obtain ⟨f, hf, Q, hQI, hQ, hQne, h⟩ :=
        convex (-g) p q hpq hsub (fun x hx => (hg x hx).neg) hc.neg
      exact ⟨-f, hf.neg, Q, hQI, hQ, hQne, fun x hx => by simp [h hx]⟩

/-- First remark of Section 5: if `g x - L / 2 * x ^ 2` is neither convex nor concave on any open
interval in `I`, then `f` can be chosen with `f'' = L` on `Q`. For `L = 0` this is the main case of
the proof. -/
theorem exists_contDiff_eqOn_perfect_second_deriv {I : Set ℝ} (hI : IsOpen I) (hne : I.Nonempty)
    {g : ℝ → ℝ} (hg : ∀ x ∈ I, DifferentiableAt ℝ g x) (L : ℝ)
    (hn : NowhereConvexConcave (fun x => g x - L / 2 * x ^ 2) I) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ ∃ Q ⊆ I, Perfect Q ∧ Q.Nonempty ∧ EqOn f g Q ∧
      ∀ x ∈ Q, deriv (deriv f) x = L := by
  obtain ⟨K, hKI, hK, hKc, c, hW⟩ := exists_whitney_of_nowhere hI hne
    (fun x hx => (hg x hx).fun_sub (by fun_prop)) hn
  have hW' : WhitneyCondition K g (fun x => c x + L * x) (fun _ => L) := by
    intro ε hε
    obtain ⟨δ, hδ, H⟩ := hW ε hε
    refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
    obtain ⟨h₀, h₁⟩ := H x hx y hy hxy
    refine ⟨le_trans (le_of_eq ?_) h₀, le_trans (le_of_eq ?_) h₁⟩ <;> congr 1 <;> ring
  obtain ⟨f, hf, Q, hQI, hQ, hQne, h₀, -, h₂⟩ := exists_perfect_of_whitney hKI hK hKc hW'
  exact ⟨f, hf, Q, hQI, hQ, hQne, h₀, h₂⟩

/-! ### The generalized Ulam–Zahorski problem -/

/-- The interpolation statement `UZ(F, G)`: every `g ∈ F` agrees with some `f ∈ G` on an
uncountable set. -/
def UZ (F G : Set (ℝ → ℝ)) : Prop := ∀ g ∈ F, ∃ f ∈ G, ¬ {x | f x = g x}.Countable

/-- The class `Dⁿ` of `n` times differentiable functions on the line. -/
def classD (n : ℕ) : Set (ℝ → ℝ) := {f | ∀ k < n, Differentiable ℝ (iteratedDeriv k f)}

/-- The class `Cⁿ` of `n` times continuously differentiable functions on the line. -/
def classC (n : ℕ) : Set (ℝ → ℝ) := {f | ContDiff ℝ n f}

/-- `UZ(D¹, C²)`: every differentiable function on the line agrees with some `C²` function on an
uncountable set. -/
theorem uz_D1_C2 : UZ (classD 1) (classC 2) := by
  intro g hg
  have hg' : Differentiable ℝ g := by simpa using hg 0 one_pos
  obtain ⟨f, hf, Q, -, hQ, hQne, h⟩ :=
    exists_contDiff_eqOn_perfect isOpen_univ univ_nonempty fun x _ => hg' x
  refine ⟨f, by exact_mod_cast hf, fun hct => ?_⟩
  obtain ⟨x, hx, -, hinj⟩ := hQ.exists_nat_bool_injection hQne
  exact not_countable_range hinj (hct.mono fun t ht => h (hx ht))

/-- **Problem 6.5 of Ciesielski and Seoane-Sepúlveda** has the answer yes: `UZ(D¹, D²)` holds. -/
theorem uz_D1_D2 : UZ (classD 1) (classD 2) := by
  intro g hg
  obtain ⟨f, hf, h⟩ := uz_D1_C2 g hg
  refine ⟨f, fun k hk => ?_, h⟩
  have hf' : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) f := hf
  exact hf'.differentiable_iteratedDeriv k (by exact_mod_cast hk)

/-- `D¹` is the class of differentiable functions. -/
lemma mem_classD_one {f : ℝ → ℝ} : f ∈ classD 1 ↔ Differentiable ℝ f := by
  simp [classD]

/-- `D²` is the class of differentiable functions with a differentiable derivative. -/
lemma mem_classD_two {f : ℝ → ℝ} :
    f ∈ classD 2 ↔ Differentiable ℝ f ∧ Differentiable ℝ (deriv f) := by
  constructor
  · intro h
    exact ⟨by simpa using h 0 two_pos, by simpa using h 1 one_lt_two⟩
  · rintro ⟨h₀, h₁⟩ k hk
    interval_cases k
    · simpa using h₀
    · simpa using h₁

/-- `Cⁿ ⊆ Dⁿ`. -/
lemma classC_subset_classD (n : ℕ) : classC n ⊆ classD n := by
  intro f hf k hk
  have hf' : ContDiff ℝ (n : WithTop ℕ∞) f := hf
  exact hf'.differentiable_iteratedDeriv k (by exact_mod_cast hk)

/-- **Problem 6.5** without the class notation: every differentiable function on the line agrees
with some twice differentiable function on an uncountable set. -/
theorem exists_twice_differentiable_uncountable {g : ℝ → ℝ} (hg : Differentiable ℝ g) :
    ∃ f : ℝ → ℝ, Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧
      ¬ {x | f x = g x}.Countable := by
  obtain ⟨f, hf, h⟩ := uz_D1_D2 g (mem_classD_one.2 hg)
  exact ⟨f, (mem_classD_two.1 hf).1, (mem_classD_two.1 hf).2, h⟩

end UlamZahorskiD1C2
