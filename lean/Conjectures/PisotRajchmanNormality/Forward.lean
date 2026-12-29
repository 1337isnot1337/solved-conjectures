import Conjectures.PisotRajchmanNormality.Criterion
import Conjectures.PisotRajchmanNormality.Powers
import Mathlib.Algebra.AlgebraicCard

/-!
# Joint normality of images of a self-similar probability

Rajchman self-similar probabilities, and those with a contraction of irrational logarithm, are
jointly normal in distinct Pisot bases after `C¹` changes of variables.
-/

open MeasureTheory Filter Topology Finset

namespace PisotRajchmanNormality

variable {m : ℕ}

/-- `x` is normal in base `b`: its greedy orbit equidistributes for the Rényi–Parry
probability. -/
def IsNormal (b x : ℝ) : Prop := Equidistributes (fun n => (greedy b)^[n] x) (parry b)

/-- The condition at one base: `μ` is Rajchman or some contraction ratio has irrational logarithm
in base `b`. -/
def GoodBase (μ : Measure ℝ) (r : Fin m → ℝ) (b : ℝ) : Prop :=
  IsRajchman μ ∨ ∃ j, Irrational (Real.logb b |r j|)

/-- `f` is `C¹` on a neighborhood of the support of `μ` and its derivative is nonzero almost
everywhere. -/
def IsChange (μ : Measure ℝ) (f : ℝ → ℝ) : Prop :=
  (∃ U, IsOpen U ∧ μ.support ⊆ U ∧ ContDiffOn ℝ 1 f U) ∧ ∀ᵐ x ∂μ, deriv f x ≠ 0

lemma isChange_affine (μ : Measure ℝ) {a : ℝ} (ha : a ≠ 0) (c : ℝ) :
    IsChange μ fun x => a * x + c := by
  refine ⟨⟨Set.univ, isOpen_univ, Set.subset_univ _, by fun_prop⟩, ae_of_all _ fun x => ?_⟩
  have : HasDerivAt (fun x : ℝ => a * x + c) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const c
  rwa [this.deriv]

/-- **Theorem 1, sufficiency.** If the condition holds at each of finitely many distinct Pisot
bases, then after any `C¹` changes of variables almost every point has jointly equidistributed
greedy orbits. -/
theorem joint_normality {μ : Measure ℝ} {p r t : Fin m → ℝ} (h : IsSelfSimilar μ p r t)
    [NullSingletonClass μ] {ι : Type*} [Fintype ι] {b : ι → ℝ} (hb : ∀ i, IsPisot (b i))
    (hinj : Function.Injective b) (hgood : ∀ i, GoodBase μ r (b i)) {f : ι → ℝ → ℝ}
    (hf : ∀ i, IsChange μ (f i)) :
    ∀ᵐ x ∂μ, Equidistributes (greedySeq b fun i => f i x) (parryPi b) := by
  classical
  simp only [product_criterion hb, equidistributes_torus_iff]
  refine ae_all_iff.2 fun k => ?_
  by_cases hk : k = 0
  · exact ae_of_all _ fun _ h => absurd hk h
  let c : ι → ℝ := fun i => ∑ l, (k ⟨i, l⟩ : ℝ) * b i ^ (l : ℕ)
  let I := {i : ι // (fun l => k ⟨i, l⟩) ≠ 0}
  have hI : Nonempty I := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    refine hk (funext fun q => ?_)
    by_contra hq
    exact hne.false ⟨q.1, fun h0 => hq (congrFun h0 q.2)⟩
  obtain ⟨i₀, -, hi₀⟩ := exists_max_image (univ : Finset I) (fun i => b i) univ_nonempty
  choose hf1 hf2 using hf
  choose U hU hKU hfU using hf1
  have h1 := powers_average h (ι := I) (b := fun i => b i) (c := fun i => c i) (i₀ := i₀)
    (fun i => (hb i).2.1) (fun i hi => lt_of_le_of_ne (hi₀ i (mem_univ _)) fun h2 =>
      hi (Subtype.ext (hinj h2))) (sum_ne_zero _ i₀.2) (fun i => hU i) (fun i => hKU i)
    (f := fun i => f i) (fun i => hfU i) (hf2 i₀) (hgood i₀)
  filter_upwards [h1] with x hx _
  refine hx.congr fun N => avg_congr fun n _ => ?_
  rw [mFourier_torusSeq]
  congr 1
  have h2 : ∀ i, ∑ l, (k ⟨i, l⟩ : ℝ) * (b i ^ n * f i x * b i ^ (l : ℕ)) = c i * b i ^ n * f i x := by
    intro i
    simp only [c, sum_mul]
    exact sum_congr rfl fun l _ => by ring
  simp only [h2]
  rw [← sum_filter_of_ne (s := univ) (p := fun i => (fun l => k ⟨i, l⟩) ≠ 0)]
  · exact (sum_subtype (p := fun i => (fun l => k ⟨i, l⟩) ≠ 0) _
      (fun i => mem_filter.trans (and_iff_right (mem_univ i))) fun i => c i * b i ^ n * f i x).symm
  · intro i _ hi h0
    refine hi ?_
    have : c i = 0 := sum_eq_zero fun l _ => by rw [congrFun h0 l]; simp
    rw [this]; ring

/-- **The answer to Problem 4.3.** A non-atomic Rajchman self-similar probability is pointwise
normal in every Pisot base. More generally `GoodBase` suffices. -/
theorem pointwise_normal {μ : Measure ℝ} {p r t : Fin m → ℝ} (h : IsSelfSimilar μ p r t)
    [NullSingletonClass μ] {b : ℝ} (hb : IsPisot b) (hgood : GoodBase μ r b) :
    ∀ᵐ x ∂μ, IsNormal b x := by
  have h1 := joint_normality h (ι := Unit) (b := fun _ => b) (fun _ => hb)
    (fun _ _ _ => rfl) (fun _ => hgood) (f := fun _ x => 1 * x + 0)
    fun _ => isChange_affine μ one_ne_zero 0
  filter_upwards [h1] with x hx
  simp only [one_mul, add_zero] at hx
  exact (equidistributes_single hb.2.1).1 hx

lemma countable_pisot : Countable {b : ℝ // IsPisot b} := by
  have h1 : Set.Countable {x : ℝ | IsAlgebraic ℤ x} := Algebraic.countable ℤ ℝ
  exact (h1.mono fun b hb => hb.1.isAlgebraic).to_subtype

/-- One full-measure set works for all finite lists of distinct Pisot bases that satisfy the
condition of `joint_normality`, with identity maps. -/
theorem simultaneous_normality {μ : Measure ℝ} {p r t : Fin m → ℝ} (h : IsSelfSimilar μ p r t)
    [NullSingletonClass μ] :
    ∀ᵐ x ∂μ, ∀ s : Finset ℝ, (∀ b ∈ s, IsPisot b ∧ GoodBase μ r b) →
      Equidistributes (greedySeq (fun b : s => (b : ℝ)) fun _ => x)
        (parryPi fun b : s => (b : ℝ)) := by
  classical
  let T := {s : Finset ℝ // ∀ b ∈ s, IsPisot b ∧ GoodBase μ r b}
  have hT : Countable T := by
    have := countable_pisot
    let e : T → Finset {b : ℝ // IsPisot b} := fun s =>
      s.1.attach.image fun b => ⟨b.1, (s.2 b.1 b.2).1⟩
    refine Function.Injective.countable (f := e) fun s s' hs => Subtype.ext ?_
    have h1 : ∀ s : T, (e s).image Subtype.val = s.1 := by
      intro s
      ext b
      simp only [e, mem_image, mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨c, hc, ⟨d, hd, hdc⟩, rfl⟩
        rw [Subtype.mk.injEq] at hdc
        exact hdc ▸ hd
      · intro hb
        exact ⟨b, (s.2 b hb).1, ⟨b, hb, rfl⟩, rfl⟩
    rw [← h1 s, ← h1 s', hs]
  have h1 : ∀ᵐ x ∂μ, ∀ s : T, Equidistributes (greedySeq (fun b : s.1 => (b : ℝ)) fun _ => x)
      (parryPi fun b : s.1 => (b : ℝ)) := by
    refine ae_all_iff.2 fun s => ?_
    have h2 := joint_normality h (ι := s.1) (b := fun b => (b : ℝ)) (fun b => (s.2 b b.2).1)
      Subtype.val_injective (fun b => (s.2 b b.2).2) (f := fun _ x => 1 * x + 0)
      fun _ => isChange_affine μ one_ne_zero 0
    simpa only [one_mul, add_zero] using h2
  filter_upwards [h1] with x hx s hs using hx ⟨s, hs⟩

end PisotRajchmanNormality
