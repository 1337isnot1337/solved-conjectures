import Conjectures.StretchedGridFlats.Induction
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.FilterProduct

/-!
# Transfer from an ultrapower to the real numbers

`transfer` applies `covered` to the field of germs of real sequences along an ultrafilter and
states the outcome for real numbers.
-/

namespace StretchedGridFlats

open Finset Module Filter

section PowRing

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The elements that are bounded by some power of `g`. -/
def powRing (g : K) (hg : 2 ≤ g) : Subring K where
  carrier := {y | ∃ N : ℕ, |y| ≤ g ^ N}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨0, by simp⟩
  neg_mem' := by rintro y ⟨N, h⟩; exact ⟨N, by rwa [abs_neg]⟩
  add_mem' := by
    rintro x y ⟨N, h⟩ ⟨M, h'⟩
    have hg1 : 1 ≤ g := by linarith
    refine ⟨max N M + 1, (abs_add_le _ _).trans ?_⟩
    have h1 := h.trans (pow_le_pow_right₀ hg1 (le_max_left N M))
    have h2 := h'.trans (pow_le_pow_right₀ hg1 (le_max_right N M))
    have h3 : 0 < g ^ max N M := by positivity
    rw [pow_succ]
    nlinarith
  mul_mem' := by
    rintro x y ⟨N, h⟩ ⟨M, h'⟩
    refine ⟨N + M, ?_⟩
    rw [abs_mul, pow_add]
    exact mul_le_mul h h' (abs_nonneg _) (by positivity)

lemma isConvex_powRing (g : K) (hg : 2 ≤ g) : IsConvex (powRing g hg) := by
  rintro y z hy hyz ⟨N, h⟩
  refine ⟨N, ?_⟩
  rw [abs_of_nonneg hy]
  exact hyz.trans ((le_abs_self z).trans h)

lemma powRing_lt {g g' : K} {hg : 2 ≤ g} {hg' : 2 ≤ g'} (h : ∀ N : ℕ, g ^ N < g') :
    powRing g hg < powRing g' hg' := by
  refine lt_of_le_of_ne ?_ fun heq => ?_
  · rintro y ⟨N, hN⟩
    refine ⟨N, hN.trans (pow_le_pow_left₀ (by linarith) ?_ N)⟩
    simpa using (h 1).le
  · have h1 : g' ∈ powRing g' hg' := ⟨1, by rw [abs_of_nonneg (by linarith), pow_one]⟩
    rw [← heq] at h1
    obtain ⟨N, hN⟩ := h1
    exact absurd ((le_abs_self g').trans hN) (not_le.2 (h N))

end PowRing

section Germ

variable (U : Ultrafilter ℕ)

/-- The germ of a sequence of real numbers. -/
local notation "⟦" f "⟧ᵍ" => ((f : ℕ → ℝ) : Germ (U : Filter ℕ) ℝ)

lemma germ_sum {ι : Type*} (s : Finset ι) (f g : ι → ℕ → ℝ) :
    ∑ i ∈ s, ⟦f i⟧ᵍ * ⟦g i⟧ᵍ = ⟦fun j => ∑ i ∈ s, f i j * g i j⟧ᵍ := by
  have h := map_sum (Germ.coeRingHom (U : Filter ℕ) : (ℕ → ℝ) →+* _) (fun i => f i * g i) s
  simp only [Germ.coe_coeRingHom, Germ.coe_mul] at h
  rw [← h]
  congr 1
  funext j
  simp

/-- **Transfer.** Let `η b` be sequences of scales such that `η (b + 1)` grows faster than all
powers of `η b`, and let the coordinate `b` range over the sets `Y b j`. For linearly independent
affine functions `β j` there is a family in their span that covers all points equally often, up to
points that are close to one of few exceptional values. All statements hold for almost all `j` with
respect to `U`. -/
theorem transfer {d : ℕ} (hd : 1 ≤ d) (r : ℕ) {η : ℕ → ℕ → ℝ} {Y : ℕ → ℕ → Set ℝ}
    (hη : ∀ b, ∀ᶠ j in (U : Filter ℕ), 2 ≤ η b j)
    (hgrow : ∀ b N : ℕ, ∀ᶠ j in (U : Filter ℕ), η b j ^ N < η (b + 1) j)
    (hY1 : ∀ b < d, ∀ᶠ j in (U : Filter ℕ), ∀ x ∈ Y b j, 1 ≤ x)
    (hY2 : ∀ b < d, ∃ M : ℕ, ∀ᶠ j in (U : Filter ℕ), ∀ x ∈ Y b j, x ≤ η (b + 1) j ^ M)
    (β : ℕ → Fin r → Fin (d + 1) → ℝ)
    (hβ : ∀ᶠ j in (U : Filter ℕ), LinearIndependent ℝ (β j)) :
    ∃ (ι : Type) (_ : Fintype ι) (H : ι → ℕ → Fin (d + 1) → ℝ) (E : Finset (ℕ × (ℕ → ℝ))),
      Fintype.card ι = siz d r ∧ (∀ i j, H i j ∈ Submodule.span ℝ (Set.range (β j))) ∧
      E.card ≤ 2 ^ d - 1 ∧
      (∀ e ∈ E, e.1 < d ∧ ∀ᶠ j in (U : Filter ℕ), e.2 j ∈ Y e.1 j) ∧
      ∀ p : ℕ → ℕ → ℝ, (∀ᶠ j in (U : Filter ℕ), IsPt (fun b => Y b j) d (p j)) →
        (∀ e ∈ E, ∀ N : ℕ, ∀ᶠ j in (U : Filter ℕ), ¬ (p j (e.1 + 1) / e.2 j ≤ η e.1 j ^ N ∧
          e.2 j / p j (e.1 + 1) ≤ η e.1 j ^ N)) →
        ∀ᶠ j in (U : Filter ℕ), (∀ i, ev (H i j) (p j) ≠ 0) ∧
          #{i | 0 < ev (H i j) (p j)} = dep d r := by
  classical
  have hrep : ∀ y : Germ (U : Filter ℕ) ℝ, ∃ f : ℕ → ℝ, ⟦f⟧ᵍ = y := fun y =>
    Germ.inductionOn y fun f => ⟨f, rfl⟩
  choose rep hrep using hrep
  have hg2 : ∀ b, (2 : Germ (U : Filter ℕ) ℝ) ≤ ⟦η b⟧ᵍ := fun b => Germ.coe_le.2 (hη b)
  set O : ℕ → Subring (Germ (U : Filter ℕ) ℝ) := fun b => powRing ⟦η b⟧ᵍ (hg2 b) with hO
  set X : ℕ → Set (Germ (U : Filter ℕ) ℝ) := fun b =>
    {y | ∃ f : ℕ → ℝ, y = ⟦f⟧ᵍ ∧ ∀ᶠ j in (U : Filter ℕ), f j ∈ Y b j} with hX
  have hG : Good O X d := by
    refine ⟨fun b _ => isConvex_powRing _ _, fun b _ => powRing_lt fun N => ?_, ?_, ?_⟩
    · rw [← Germ.coe_pow]
      exact Germ.coe_lt.2 (hgrow b N)
    · rintro b hb _ ⟨f, rfl, hf⟩
      refine (Germ.coe_le (f := fun _ => (1 : ℝ))).2 ?_
      filter_upwards [hf, hY1 b hb] with j h1 h2 using h2 _ h1
    · intro b hb
      obtain ⟨M, hM⟩ := hY2 b hb
      refine ⟨⟦η (b + 1)⟧ᵍ ^ M, (O (b + 1)).pow_mem ⟨1, ?_⟩ M, ?_⟩
      · rw [pow_one, abs_of_nonneg (zero_le_two.trans (hg2 _))]
      · rintro _ ⟨f, rfl, hf⟩
        rw [← Germ.coe_pow]
        refine Germ.coe_le.2 ?_
        filter_upwards [hf, hM] with j h1 h2 using h2 _ h1
  set βg : Fin r → Fin (d + 1) → Germ (U : Filter ℕ) ℝ := fun i n => ⟦fun j => β j i n⟧ᵍ with hβg
  have hind : LinearIndependent (Germ (U : Filter ℕ) ℝ) βg := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 : ∀ n, ∀ᶠ j in (U : Filter ℕ), ∑ i, rep (c i) j * β j i n = 0 := fun n => by
      have h := congrFun hc n
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      have h2 : ∑ i, c i * βg i n = ⟦fun j => ∑ i, rep (c i) j * β j i n⟧ᵍ := by
        rw [← germ_sum U univ (fun i => rep (c i)) (fun i j => β j i n)]
        simp only [hrep, hβg]
      rw [h2] at h
      exact Germ.coe_eq.1 (h.trans Germ.coe_zero.symm)
    intro i
    rw [← hrep (c i), ← Germ.coe_zero]
    refine Germ.coe_eq.2 ?_
    filter_upwards [eventually_all.2 h1, hβ] with j h2 h3
    refine Fintype.linearIndependent_iff.1 h3 (fun i => rep (c i) j) ?_ i
    funext n
    simpa using h2 n
  obtain ⟨ι, _, Hg, B, E, hcard, -, hB, hHW, -, -, hE, hEX, hcov⟩ :=
    covered hd hG r (Submodule.span _ (Set.range βg))
      (by rw [finrank_span_eq_card hind, Fintype.card_fin])
  choose c hc using fun i => Submodule.mem_span_range_iff_exists_fun _ |>.1 (hHW i)
  set H : ι → ℕ → Fin (d + 1) → ℝ := fun i j => ∑ k, rep (c i k) j • β j k with hH
  have hHg : ∀ i n, Hg i n = ⟦fun j => H i j n⟧ᵍ := fun i n => by
    rw [← hc i]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hH]
    rw [← germ_sum U univ (fun k => rep (c i k)) (fun k j => β j k n)]
    simp only [hrep, hβg]
  refine ⟨ι, inferInstance, H, E.image fun e => (e.1, rep e.2), hcard, fun i j => ?_,
    card_image_le.trans hE, ?_, ?_⟩
  · exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · intro e he
    obtain ⟨e, he', rfl⟩ := mem_image.1 he
    obtain ⟨h1, f, hf, h2⟩ := hEX e he'
    refine ⟨h1, ?_⟩
    have h3 := Germ.coe_eq.1 ((hrep e.2).trans hf)
    filter_upwards [h2, h3] with j h4 h5
    rw [h5]
    exact h4
  intro p hp hpE
  set pg : ℕ → Germ (U : Filter ℕ) ℝ := fun n => ⟦fun j => p j n⟧ᵍ with hpg
  have hev : ∀ i, ev (Hg i) pg = ⟦fun j => ev (H i j) (p j)⟧ᵍ := fun i => by
    simp only [ev, hHg, hpg]
    exact germ_sum U univ (fun n j => H i j n) (fun (n : Fin (d + 1)) j => p j n)
  obtain ⟨h1, h2⟩ := hcov pg ⟨Germ.coe_eq.2 (hp.mono fun j hj => hj.1), fun b hb =>
      ⟨_, rfl, hp.mono fun j hj => hj.2 b hb⟩⟩ (by
    rintro e he ⟨⟨N, hN⟩, ⟨M, hM⟩⟩
    have h1 := (le_abs_self _).trans hN
    have h2 := (le_abs_self _).trans hM
    rw [← hrep e.2, hpg, ← Germ.coe_div, ← Germ.coe_pow] at h1 h2
    have h3 := hpE _ (mem_image_of_mem _ he) (max N M)
    obtain ⟨j, h1, h2, h3, h4⟩ :=
      (((Germ.coe_le.1 h1).and ((Germ.coe_le.1 h2).and (h3.and (hη e.1))))).exists
    have h5 : (1 : ℝ) ≤ η e.1 j := by linarith
    exact h3 ⟨h1.trans (pow_le_pow_right₀ h5 (le_max_left _ _)),
      h2.trans (pow_le_pow_right₀ h5 (le_max_right _ _))⟩)
  have h3 : ∀ i, ∀ᶠ j in (U : Filter ℕ), ev (H i j) (p j) ≠ 0 := fun i => by
    rw [← Filter.not_frequently]
    intro h
    have h4 := h1 i
    rw [hev, (Germ.coe_eq (g := fun _ => (0 : ℝ))).2
      (Ultrafilter.frequently_iff_eventually.1 h)] at h4
    have h5 : ⟦fun _ => (0 : ℝ)⟧ᵍ = 0 := rfl
    rw [h5, abs_zero, mul_zero] at h4
    exact absurd h4 (not_le.2 zero_lt_one)
  have h4 : ∀ i, ∀ᶠ j in (U : Filter ℕ), (0 < ev (H i j) (p j) ↔ 0 < ev (Hg i) pg) := fun i => by
    rw [hev, Germ.coe_pos]
    by_cases h : ∀ᶠ j in (U : Filter ℕ), 0 < ev (H i j) (p j)
    · filter_upwards [h] with j hj
      exact ⟨fun _ => h, fun _ => hj⟩
    · filter_upwards [Ultrafilter.eventually_not.2 h] with j hj
      exact ⟨fun h' => absurd h' hj, fun h' => absurd h' h⟩
  filter_upwards [eventually_all.2 h3, eventually_all.2 h4] with j h5 h6
  refine ⟨h5, ?_⟩
  rw [← h2]
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  exact h6 i

end Germ

end StretchedGridFlats
