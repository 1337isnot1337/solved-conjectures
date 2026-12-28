import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Order.Group

/-!
# Repairing a map at infinitely many points

`glue` replaces a map on the line near each point of a set `T`, on pairwise disjoint intervals,
by given continuous pieces. The set `T` may have accumulation points; the result is continuous
there if the pieces shrink to the value of the map.
-/

namespace CroftRotation

open Topology Filter Set

/-- Let `base` be continuous outside `T`. Around each `t ∈ T` a continuous map `Ψ t` is given that
agrees with `base` at both ends of the interval of radius `ρ t`. The intervals are small compared
with the distance of `t` to the other points of the closed set `A ⊇ T`, and near each point of
`A \ T` the pieces are close to `base`. Then the pieces and `base` fit together to a continuous
map. -/
theorem glue {X : Type*} [TopologicalSpace X] {base : ℝ → X} {A T : Set ℝ} (hA : IsClosed A)
    (hTA : T ⊆ A) {ρ : ℝ → ℝ} {Ψ : ℝ → ℝ → X} (hρ : ∀ t ∈ T, 0 < ρ t)
    (hsep : ∀ t ∈ T, ∀ a ∈ A, a ≠ t → 3 * ρ t ≤ |a - t|)
    (hbase : ∀ t, t ∉ T → ContinuousAt base t) (hΨ : ∀ t ∈ T, Continuous (Ψ t))
    (hends : ∀ t ∈ T, ∀ s, |s - t| = ρ t → Ψ t s = base s)
    (hlim : ∀ a ∈ A, a ∉ T → ∀ U ∈ 𝓝 (base a), ∃ δ > 0, ∀ t ∈ T, |t - a| < δ →
      ∀ s, |s - t| < ρ t → Ψ t s ∈ U) :
    ∃ Φ : ℝ → X, Continuous Φ ∧ (∀ s, (∀ t ∈ T, ρ t ≤ |s - t|) → Φ s = base s) ∧
      ∀ s, (∃ t ∈ T, |s - t| < ρ t ∧ Φ s = Ψ t s) ∨
        ((∀ t ∈ T, ρ t ≤ |s - t|) ∧ Φ s = base s) := by
  classical
  have tri : ∀ x y z : ℝ, |x - z| ≤ |x - y| + |y - z| := abs_sub_le
  have uniq : ∀ s, ∀ t ∈ T, ∀ t' ∈ T, |s - t| < ρ t → |s - t'| < ρ t' → t = t' := by
    intro s t ht t' ht' h h'
    by_contra hne
    have a := hsep t ht t' (hTA ht') (Ne.symm hne)
    have b := hsep t' ht' t (hTA ht) hne
    have c := tri t s t'
    rw [abs_sub_comm t s] at c
    rw [abs_sub_comm t' t] at a
    linarith [hρ t ht, hρ t' ht']
  set Φ : ℝ → X := fun s => if hs : ∃ t ∈ T, |s - t| < ρ t then Ψ hs.choose s else base s with hΦ
  have Φin : ∀ s, ∀ t ∈ T, |s - t| < ρ t → Φ s = Ψ t s := by
    intro s t ht h
    have hs : ∃ t ∈ T, |s - t| < ρ t := ⟨t, ht, h⟩
    have : hs.choose = t := uniq s _ hs.choose_spec.1 t ht hs.choose_spec.2 h
    simp only [hΦ, hs, dite_true, this]
  have Φout : ∀ s, (∀ t ∈ T, ρ t ≤ |s - t|) → Φ s = base s := by
    intro s h
    have hs : ¬ ∃ t ∈ T, |s - t| < ρ t := fun ⟨t, ht, h'⟩ => absurd (h t ht) (not_le.2 h')
    simp only [hΦ, hs, dite_false]
  refine ⟨Φ, continuous_iff_continuousAt.2 fun s => ?_, Φout, fun s => ?_⟩
  swap
  · by_cases h : ∃ t ∈ T, |s - t| < ρ t
    · obtain ⟨t, ht, h⟩ := h
      exact Or.inl ⟨t, ht, h, Φin s t ht h⟩
    · push Not at h
      exact Or.inr ⟨h, Φout s h⟩
  have near : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ s' in 𝓝 s, |s' - s| < δ := fun hδ => Metric.ball_mem_nhds s hδ
  by_cases hsA : s ∈ A ∧ s ∉ T
  · -- an accumulation point of `T`, or an isolated point outside `T`
    obtain ⟨hsA, hsT⟩ := hsA
    have hs0 : Φ s = base s := Φout s fun t ht => by
      have := hsep t ht s hsA fun h => hsT (h ▸ ht)
      linarith [hρ t ht]
    rw [ContinuousAt, hs0, tendsto_def]
    intro U hU
    have hbU : ∀ᶠ s' in 𝓝 s, base s' ∈ U := hbase s hsT hU
    obtain ⟨δ, hδ, hδU⟩ := hlim s hsA hsT U hU
    filter_upwards [near (half_pos hδ), hbU] with s' h1 h2
    change Φ s' ∈ U
    by_cases h : ∃ t ∈ T, |s' - t| < ρ t
    · obtain ⟨t, ht, h⟩ := h
      rw [Φin s' t ht h]
      refine hδU t ht ?_ s' h
      have a := hsep t ht s hsA fun h => hsT (h ▸ ht)
      have b := tri s s' t
      rw [abs_sub_comm s s'] at b
      rw [abs_sub_comm t s]
      linarith
    · push Not at h
      rw [Φout s' h]; exact h2
  · -- near all other points at most one interval matters
    have single : (∀ᶠ s' in 𝓝 s, ∀ t ∈ T, ρ t ≤ |s' - t|) ∨
        ∃ t₀ ∈ T, ∀ᶠ s' in 𝓝 s, ∀ t ∈ T, |s' - t| < ρ t → t = t₀ := by
      by_cases hsT : s ∈ T
      · refine Or.inr ⟨s, hsT, ?_⟩
        filter_upwards [near (hρ s hsT)] with s' h1 t ht h2
        by_contra hne
        have a := hsep t ht s (hTA hsT) (Ne.symm hne)
        have b := hsep s hsT t (hTA ht) hne
        have c := tri s s' t
        rw [abs_sub_comm s s'] at c
        rw [abs_sub_comm t s] at b
        linarith [hρ t ht]
      · have hsA' : s ∉ A := fun h => hsA ⟨h, hsT⟩
        obtain ⟨δ, hδ, hδA⟩ := Metric.isOpen_iff.1 hA.isOpen_compl s hsA'
        have far : ∀ a ∈ A, δ ≤ |s - a| := fun a ha => by
          by_contra hlt
          push Not at hlt
          exact hδA (by rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]; exact hlt) ha
        by_cases hex : ∃ s₁, |s₁ - s| < δ / 4 ∧ ∃ t ∈ T, |s₁ - t| < ρ t
        · obtain ⟨s₁, h1, t₀, ht₀, h2⟩ := hex
          refine Or.inr ⟨t₀, ht₀, ?_⟩
          filter_upwards [near (by linarith : 0 < δ / 4)] with s' h3 t ht h4
          by_contra hne
          have a := hsep t ht t₀ (hTA ht₀) (Ne.symm hne)
          have b := hsep t₀ ht₀ t (hTA ht) hne
          have c1 := tri s s₁ t₀
          have c2 := tri s s' t
          have c3 := tri t s t₀
          have f1 := far t (hTA ht)
          have f2 := far t₀ (hTA ht₀)
          have c4 := tri t s' t₀
          have c5 := tri s' s t₀
          have c6 := tri s' s s₁
          have c7 := tri s' s₁ t₀
          rw [abs_sub_comm s s₁] at c1 c6
          rw [abs_sub_comm s s'] at c2
          rw [abs_sub_comm t₀ t] at a
          rw [abs_sub_comm t s'] at c4
          linarith
        · refine Or.inl ?_
          push Not at hex
          filter_upwards [near (by linarith : 0 < δ / 4)] with s' h3 t ht
          exact hex s' h3 t ht
    rcases single with h | ⟨t₀, ht₀, h⟩
    · have hsT : s ∉ T := fun hsT => by
        have := h.self_of_nhds s hsT
        rw [sub_self, abs_zero] at this
        linarith [hρ s hsT]
      exact (hbase s hsT).congr (h.mono fun s' h' => (Φout s' h').symm)
    · rcases lt_or_ge |s - t₀| (ρ t₀) with hlt | hge
      · refine (hΨ t₀ ht₀).continuousAt.congr ?_
        have : ∀ᶠ s' in 𝓝 s, |s' - t₀| < ρ t₀ :=
          (isOpen_lt (continuous_abs.comp (by fun_prop)) continuous_const).mem_nhds hlt
        exact this.mono fun s' h' => (Φin s' t₀ ht₀ h').symm
      · have hsT : s ∉ T := fun hsT => by
          have e := h.self_of_nhds s hsT (by rw [sub_self, abs_zero]; exact hρ s hsT)
          rw [e, sub_self, abs_zero] at hge
          linarith [hρ t₀ ht₀]
        have hs0 : Φ s = base s := Φout s fun t ht => by
          by_contra hc
          push Not at hc
          rw [h.self_of_nhds t ht hc] at hc
          linarith
        rw [ContinuousAt, hs0, tendsto_def]
        intro U hU
        have hbU : ∀ᶠ s' in 𝓝 s, base s' ∈ U := hbase s hsT hU
        have h1 : ∀ᶠ s' in 𝓝 s, |s' - t₀| < ρ t₀ → Ψ t₀ s' ∈ U := by
          rcases hge.lt_or_eq with hgt | heq
          · have : ∀ᶠ s' in 𝓝 s, ρ t₀ < |s' - t₀| :=
              (isOpen_lt continuous_const (continuous_abs.comp (by fun_prop))).mem_nhds hgt
            exact this.mono fun s' a b => absurd b (not_lt.2 a.le)
          · have : ∀ᶠ s' in 𝓝 s, Ψ t₀ s' ∈ U := (hΨ t₀ ht₀).continuousAt
              (by rw [hends t₀ ht₀ s heq.symm]; exact hU)
            exact this.mono fun s' a _ => a
        filter_upwards [h, h1, hbU] with s' a b c
        change Φ s' ∈ U
        by_cases h' : ∃ t ∈ T, |s' - t| < ρ t
        · obtain ⟨t, ht, h'⟩ := h'
          obtain rfl := a t ht h'
          rw [Φin s' t ht h']; exact b h'
        · push Not at h'
          rw [Φout s' h']; exact c

end CroftRotation
