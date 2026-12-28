import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fintype.Sum

/-!
# The minors of a planar projection depend on few parameters

This is Section 2 of `results/stabbing-triangles-flats/PROOF.md` and the linear algebra of
Section 3. For vectors `c 0, …, c d` of the plane with nonzero minors `br (c a) (c b)`, the
logarithms of the absolute minors are, up to an error in `[0, log d]`, sums of some of `2 d - 1`
real parameters (`exists_parameters`). Every family of `2 d - 1` differences of such sums has a
linear relation with coefficients bounded in terms of `d` (`exists_bounded_relation`).
-/

namespace StabbingTrianglesFlats

open Finset

/-- The determinant of two vectors of the plane. -/
def br (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-! ## Distances of reals and gaps -/

/-- A monotone sequence has a step that is comparable to the whole increment. -/
lemma exists_step {Y : ℕ → ℝ} (hY : Monotone Y) {i j : ℕ} (hij : i < j) :
    ∃ t, i ≤ t ∧ t < j ∧ Y (t + 1) - Y t ≤ Y j - Y i ∧
      Y j - Y i ≤ ((j - i : ℕ) : ℝ) * (Y (t + 1) - Y t) := by
  obtain ⟨t, ht, hmax⟩ := (Ico i j).exists_max_image (fun t => Y (t + 1) - Y t)
    ⟨i, by simp [hij]⟩
  rw [mem_Ico] at ht
  refine ⟨t, ht.1, ht.2, ?_, ?_⟩
  · have h1 := hY ht.1
    have h2 : Y (t + 1) ≤ Y j := hY ht.2
    linarith
  · have h : ∑ s ∈ Ico i j, (Y (s + 1) - Y s) = Y j - Y i := by
      rw [Finset.sum_Ico_eq_sum_range]
      have := Finset.sum_range_sub (fun s => Y (i + s)) (j - i)
      simp only [add_zero, Nat.add_sub_cancel' hij.le] at this
      rw [← this]
      exact sum_congr rfl fun s _ => by rw [add_assoc]
    rw [← h]
    have := Finset.sum_le_card_nsmul _ _ _ hmax
    simpa [nsmul_eq_mul] using this

/-- Up to a factor `d`, all distances between `d` distinct reals are among `d - 1` numbers. -/
lemma exists_gaps {d : ℕ} (hd : 2 ≤ d) (z : Fin d → ℝ) (hz : Function.Injective z) :
    ∃ (g : Fin (d - 1) → ℝ) (τ : Fin d → Fin d → Fin (d - 1)), ∀ a b, a ≠ b →
      0 < g (τ a b) ∧ g (τ a b) ≤ |z b - z a| ∧ |z b - z a| ≤ d * g (τ a b) := by
  set σ := Tuple.sort z
  let Y : ℕ → ℝ := fun k => z (σ ⟨min k (d - 1), by omega⟩)
  have hY : Monotone Y := fun k l hkl =>
    Tuple.monotone_sort z (by simp only [Fin.mk_le_mk]; omega)
  have hYv : ∀ a : Fin d, Y (σ.symm a) = z a := by
    intro a
    have : (⟨min (σ.symm a : ℕ) (d - 1), by omega⟩ : Fin d) = σ.symm a := by
      ext; simp only; omega
    simp only [Y, this, Equiv.apply_symm_apply]
  have key : ∀ a b : Fin d, a ≠ b → ∃ t : Fin (d - 1),
      0 < Y (t + 1) - Y t ∧ Y (t + 1) - Y t ≤ |z b - z a| ∧
        |z b - z a| ≤ d * (Y (t + 1) - Y t) := by
    have main : ∀ a b : Fin d, σ.symm a < σ.symm b → ∃ t : Fin (d - 1),
        0 < Y (t + 1) - Y t ∧ Y (t + 1) - Y t ≤ |z b - z a| ∧
          |z b - z a| ≤ d * (Y (t + 1) - Y t) := by
      intro a b hab
      have hab' : (σ.symm a : ℕ) < σ.symm b := hab
      obtain ⟨t, h1, h2, h3, h4⟩ := exists_step hY hab'
      rw [hYv, hYv] at h3 h4
      have hle : z a ≤ z b := by
        have := hY hab'.le
        rwa [hYv, hYv] at this
      have hlt : 0 < z b - z a := by
        refine sub_pos.2 (lt_of_le_of_ne hle fun h => ?_)
        rw [hz h] at hab
        exact lt_irrefl _ hab
      have hg : 0 ≤ Y (t + 1) - Y t := sub_nonneg.2 (hY (Nat.le_succ t))
      have hg' : 0 < Y (t + 1) - Y t := by
        rcases hg.eq_or_lt with h | h
        · rw [← h] at h4; linarith
        · exact h
      refine ⟨⟨t, by omega⟩, hg', ?_, ?_⟩
      · rwa [abs_of_pos hlt]
      · rw [abs_of_pos hlt]
        refine h4.trans (mul_le_mul_of_nonneg_right ?_ hg)
        exact_mod_cast (by omega : (σ.symm b : ℕ) - σ.symm a ≤ d)
    intro a b hab
    rcases lt_trichotomy (σ.symm a) (σ.symm b) with h | h | h
    · exact main a b h
    · exact absurd (σ.symm.injective h) hab
    · rw [abs_sub_comm]; exact main b a h
  have : Nonempty (Fin (d - 1)) := ⟨⟨0, by omega⟩⟩
  choose! τ hτ using key
  exact ⟨fun t => Y (t + 1) - Y t, τ, hτ⟩

/-! ## The parameters -/

/-- **Lemma 4.** If all minors of `c 0, …, c d` are nonzero, their logarithms are up to an error
in `[0, log d]` sums of some of `2 d - 1` parameters. The functional `f` has the value one on all
these sums, so their differences span at most `2 d - 2` dimensions. -/
lemma exists_parameters {d : ℕ} (hd : 2 ≤ d) (c : ℕ → ℝ × ℝ)
    (hc : ∀ a b, a < b → b ≤ d → br (c a) (c b) ≠ 0) :
    ∃ (E : ℕ → ℕ → Finset (Fin d ⊕ Fin (d - 1))) (y f : Fin d ⊕ Fin (d - 1) → ℝ),
      ∀ a b, a < b → b ≤ d → ∑ i ∈ E a b, f i = 1 ∧
        0 ≤ Real.log |br (c a) (c b)| - ∑ i ∈ E a b, y i ∧
        Real.log |br (c a) (c b)| - ∑ i ∈ E a b, y i ≤ Real.log d := by
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  set s := (c d).1
  set t := (c d).2
  have hst : s ^ 2 + t ^ 2 ≠ 0 := by
    intro h
    have h1 : s = 0 := by nlinarith [sq_nonneg s, sq_nonneg t]
    have h2 : t = 0 := by nlinarith [sq_nonneg s, sq_nonneg t]
    apply hc 0 d (by omega) le_rfl
    simp only [br]
    change (c 0).1 * t - (c 0).2 * s = 0
    rw [h1, h2]; ring
  let u : ℝ × ℝ := (t / (s ^ 2 + t ^ 2), -s / (s ^ 2 + t ^ 2))
  let ρ : ℕ → ℝ := fun a => br (c a) (c d)
  let z : ℕ → ℝ := fun a => br u (c a) / ρ a
  have hρ : ∀ a, a < d → ρ a ≠ 0 := fun a ha => hc a d ha le_rfl
  have hP : ∀ a b, a < b → b < d → br (c a) (c b) = ρ a * ρ b * (z b - z a) := by
    intro a b hab hb
    have ha' := hρ a (hab.trans hb)
    have hb' := hρ b hb
    have e : ρ a * ρ b * (z b - z a) = ρ a * br u (c b) - ρ b * br u (c a) := by
      simp only [z]; field_simp
    rw [e]
    change (c a).1 * (c b).2 - (c a).2 * (c b).1 =
      ((c a).1 * t - (c a).2 * s) * (t / (s ^ 2 + t ^ 2) * (c b).2 -
        -s / (s ^ 2 + t ^ 2) * (c b).1) -
      ((c b).1 * t - (c b).2 * s) * (t / (s ^ 2 + t ^ 2) * (c a).2 -
        -s / (s ^ 2 + t ^ 2) * (c a).1)
    field_simp
    ring
  have hzinj : Function.Injective fun a : Fin d => z a := by
    have aux : ∀ a b : Fin d, a < b → z a ≠ z b := by
      intro a b hab h
      apply hc a b hab b.2.le
      rw [hP a b hab b.2, h]; ring
    intro a b h
    rcases lt_trichotomy a b with h' | h' | h'
    · exact absurd h (aux a b h')
    · exact h'
    · exact absurd h.symm (aux b a h')
  obtain ⟨g, τ, hg⟩ := exists_gaps hd _ hzinj
  have h0 : 0 < d := by omega
  let F : ℕ → Fin d := fun a => ⟨a % d, Nat.mod_lt _ h0⟩
  have hF : ∀ a, a < d → (F a : ℕ) = a := fun a ha => Nat.mod_eq_of_lt ha
  refine ⟨fun a b => if b = d then {Sum.inl (F a)} else
      {Sum.inl (F a), Sum.inl (F b), Sum.inr (τ (F a) (F b))},
    Sum.elim (fun a => Real.log |ρ a|) (fun t => Real.log (g t)),
    Sum.elim (fun _ => 1) (fun _ => -1), ?_⟩
  intro a b hab hb
  rcases hb.eq_or_lt with rfl | hb
  · simp only [ite_true, sum_singleton, Sum.elim_inl, hF a hab]
    refine ⟨trivial, ?_, ?_⟩ <;> simp only [ρ, sub_self]
    · exact le_rfl
    · exact hlogd
  · have ha := hab.trans hb
    have hne : F a ≠ F b := by
      intro h
      have := congrArg Fin.val h
      rw [hF a ha, hF b hb] at this
      omega
    have hsum : ∀ v : Fin d ⊕ Fin (d - 1) → ℝ,
        ∑ i ∈ ({Sum.inl (F a), Sum.inl (F b), Sum.inr (τ (F a) (F b))} :
          Finset (Fin d ⊕ Fin (d - 1))), v i =
        v (Sum.inl (F a)) + (v (Sum.inl (F b)) + v (Sum.inr (τ (F a) (F b)))) := by
      intro v
      rw [sum_insert (by simp [hne]), sum_insert (by simp), sum_singleton]
    obtain ⟨g1, g2, g3⟩ := hg _ _ hne
    simp only [hF a ha, hF b hb] at g2 g3
    have hz0 : 0 < |z b - z a| := g1.trans_le g2
    simp only [hb.ne, ite_false, hsum, Sum.elim_inl, Sum.elim_inr, hF a ha, hF b hb]
    have hw : Real.log |br (c a) (c b)| =
        Real.log |ρ a| + Real.log |ρ b| + Real.log |z b - z a| := by
      rw [hP a b hab hb, abs_mul, abs_mul,
        Real.log_mul (mul_ne_zero (abs_ne_zero.2 (hρ a ha)) (abs_ne_zero.2 (hρ b hb))) hz0.ne',
        Real.log_mul (abs_ne_zero.2 (hρ a ha)) (abs_ne_zero.2 (hρ b hb))]
    rw [hw]
    have l1 := Real.log_le_log g1 g2
    have l2 := Real.log_le_log hz0 g3
    rw [Real.log_mul (by positivity) g1.ne'] at l2
    exact ⟨by ring, by linarith, by linarith⟩

/-! ## Relations with bounded coefficients -/

/-- For a fixed family there is a relation, normalised at its last nonzero coefficient. -/
lemma exists_relation {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (hm : Fintype.card ι = m)
    (hm0 : 0 < m) (U V : Fin m → Finset ι) (f : ι → ℝ)
    (hf : ∀ s, ∑ i ∈ U s, f i = 1 ∧ ∑ i ∈ V s, f i = 1) :
    ∃ (c : Fin m → ℝ) (t : Fin m), c t = 1 ∧ (∀ s, t < s → c s = 0) ∧
      ∀ y : ι → ℝ, ∑ s, c s * (∑ i ∈ U s, y i - ∑ i ∈ V s, y i) = 0 := by
  let v : Fin m → ι → ℝ := fun s i => (if i ∈ U s then 1 else 0) - (if i ∈ V s then 1 else 0)
  have hv : ∀ (s) (y : ι → ℝ), ∑ i, v s i * y i = ∑ i ∈ U s, y i - ∑ i ∈ V s, y i := by
    intro s y
    simp [v, sub_mul, Finset.sum_sub_distrib, Finset.sum_ite_mem]
  have hdep : ¬ LinearIndependent ℝ v := by
    intro hli
    have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp [hm])
    let φ : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ i, f i • LinearMap.proj i
    have hφ : ∀ x, φ x = ∑ i, x i * f i := by
      intro x
      simp [φ, LinearMap.sum_apply, mul_comm]
    have h0 : φ = 0 := by
      apply LinearMap.ext_on_range (v := v) hspan
      intro s
      rw [hφ, hv, (hf s).1, (hf s).2]; simp
    have h1 := (hf ⟨0, hm0⟩).1
    have h2 := hφ (fun i => if i ∈ U ⟨0, hm0⟩ then 1 else 0)
    rw [h0] at h2
    simp [Finset.sum_ite_mem] at h2
    rw [← h2] at h1
    exact zero_ne_one h1
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hdep
  obtain ⟨t, ht, hmax⟩ := (univ.filter fun s => g s ≠ 0).exists_max_image id ⟨i, by simp [hi]⟩
  have ht' : g t ≠ 0 := by simpa using ht
  refine ⟨fun s => g s / g t, t, div_self ht', ?_, ?_⟩
  · intro s hs
    by_contra h
    have : g s ≠ 0 := fun h0 => h (by simp [h0])
    exact absurd (hmax s (by simp [this])) (not_le.2 hs)
  · intro y
    have h2 : ∑ s, g s * (∑ i ∈ U s, y i - ∑ i ∈ V s, y i) = 0 := by
      simp_rw [← hv, mul_sum]
      rw [sum_comm]
      apply sum_eq_zero
      intro i _
      have := congrFun hg i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      simp_rw [← mul_assoc, ← sum_mul, this, zero_mul]
    calc _ = (∑ s, g s * (∑ i ∈ U s, y i - ∑ i ∈ V s, y i)) / g t := by
          rw [sum_div]; exact sum_congr rfl fun s _ => by ring
      _ = 0 := by rw [h2, zero_div]

/-- The coefficients of such relations are bounded in terms of the index type only. -/
lemma exists_bounded_relation (ι : Type*) [Fintype ι] [DecidableEq ι] {m : ℕ}
    (hm : Fintype.card ι = m) (hm0 : 0 < m) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (U V : Fin m → Finset ι) (f : ι → ℝ),
      (∀ s, ∑ i ∈ U s, f i = 1 ∧ ∑ i ∈ V s, f i = 1) →
      ∃ (c : Fin m → ℝ) (t : Fin m), c t = 1 ∧ (∀ s, t < s → c s = 0) ∧ (∀ s, |c s| ≤ Λ) ∧
        ∀ y : ι → ℝ, ∑ s, c s * (∑ i ∈ U s, y i - ∑ i ∈ V s, y i) = 0 := by
  have h : ∀ W : (Fin m → Finset ι) × (Fin m → Finset ι), ∃ Λ : ℝ,
      ∀ f : ι → ℝ, (∀ s, ∑ i ∈ W.1 s, f i = 1 ∧ ∑ i ∈ W.2 s, f i = 1) →
      ∃ (c : Fin m → ℝ) (t : Fin m), c t = 1 ∧ (∀ s, t < s → c s = 0) ∧ (∀ s, |c s| ≤ Λ) ∧
        ∀ y : ι → ℝ, ∑ s, c s * (∑ i ∈ W.1 s, y i - ∑ i ∈ W.2 s, y i) = 0 := by
    intro W
    by_cases hW : ∃ f : ι → ℝ, ∀ s, ∑ i ∈ W.1 s, f i = 1 ∧ ∑ i ∈ W.2 s, f i = 1
    · obtain ⟨f, hf⟩ := hW
      obtain ⟨c, t, h1, h2, h3⟩ := exists_relation hm hm0 W.1 W.2 f hf
      exact ⟨∑ s, |c s|, fun _ _ => ⟨c, t, h1, h2,
        fun s => single_le_sum (f := fun s => |c s|) (fun _ _ => abs_nonneg _) (mem_univ s), h3⟩⟩
    · exact ⟨0, fun f hf => absurd ⟨f, hf⟩ hW⟩
  choose Λ hΛ using h
  refine ⟨∑ W, |Λ W|, sum_nonneg fun _ _ => abs_nonneg _, fun U V f hf => ?_⟩
  obtain ⟨c, t, h1, h2, h3, h4⟩ := hΛ (U, V) f hf
  exact ⟨c, t, h1, h2, fun s => (h3 s).trans ((le_abs_self _).trans
    (single_le_sum (f := fun W => |Λ W|) (fun _ _ => abs_nonneg _) (mem_univ (U, V)))), h4⟩

end StabbingTrianglesFlats
