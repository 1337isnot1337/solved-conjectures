import Conjectures.JointWordSeparationLimit

/-! Center the covariance using the exact finite expectation. Because the
events were allowed to vary with the degree, the supremum over events
also tends to zero. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] [∀ N, Nonempty (Ω N)]

def eventCov {X : Type*} [Fintype X] (p : X → Prop) (F : X → ℝ) : ℝ :=
  uniformMean (fun x => ticket (p x) * F x) -
    uniformMean (fun x => ticket (p x)) * uniformMean F

theorem center_cov (E : (N : ℕ) → Ω N → Prop) (f : (N : ℕ) → Ω N → ℝ) {r : ℝ}
    (h : Tendsto (fun N => uniformMean (f N)) atTop (𝓝 r))
    (he : Tendsto (fun N => uniformMean (fun x => ticket (E N x) * f N x) -
      uniformMean (fun x => ticket (E N x)) * r) atTop (𝓝 0)) :
    Tendsto (fun N => eventCov (E N) (f N)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp h) _ (half_pos hε),
    (Metric.tendsto_nhds.mp he) _ (half_pos hε)] with N hN he'
  rw [Real.dist_eq] at hN
  rw [Real.dist_eq,sub_zero] at he' ⊢
  let p := uniformMean fun x => ticket (E N x)
  have hp : |p| ≤ 1 := mean_bound fun x => by
    rw [abs_of_nonneg (ticket_range _).1]
    exact (ticket_range _).2
  have hb : |p * (uniformMean (f N) - r)| < ε / 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hp).trans_lt hN
  unfold eventCov
  unfold p at hb
  rw [mul_sub] at hb
  exact abs_lt.mpr (by constructor <;> linarith only [abs_lt.mp he',abs_lt.mp hb])

theorem varying_sup {Y : Type*} [Nonempty Y] (f : ℕ → Y → ℝ)
    (h : ∀ y : ℕ → Y, Tendsto (fun N => f N (y N)) atTop (𝓝 0)) :
    Tendsto (fun N => ⨆ y, |f N y|) atTop (𝓝 0) := by
  have hv (ε : ℝ) (he : 0 < ε) : ∀ᶠ N in atTop, ∀ y, |f N y| < ε := by
    by_contra hn
    have hc : ∀ N, ∃ y, (∃ u, ε ≤ |f N u|) → ε ≤ |f N y| := by
      intro N
      by_cases hh : ∃ u, ε ≤ |f N u|
      · exact ⟨hh.choose,fun _ => hh.choose_spec⟩
      · exact ⟨Classical.arbitrary Y,fun hu => (hh hu).elim⟩
    choose y hy using hc
    apply hn
    filter_upwards [(Metric.tendsto_nhds.mp (h y)) _ he] with N hN
    rw [Real.dist_eq,sub_zero] at hN
    exact fun u => lt_of_not_ge fun hu => hN.not_ge (hy N ⟨u,hu⟩)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hv _ (half_pos hε)] with N hN
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (Real.iSup_nonneg fun _ => abs_nonneg _)]
  exact (ciSup_le fun y => (hN y).le).trans_lt (half_lt_self hε)

namespace Circuits

variable {I A J K : Type*} [Fintype I] [Fintype A] [Fintype J] [Fintype K]
    {c : Circuits I A} {target : A → Bool} {len : I → ℕ} {s : c.Starts}
    (ht : ∀ a, target (c.flip a) = !target a)
    {E : (N : ℕ) → Inputs target N → Prop}

theorem Roots.short_covariance (h : c.Roots len)
    (e : J ↪ I) (hs : ∀ j, s.base (e j) = e j)
    (a : K → I) (ha : ∀ k, s.base (a k) = a k)
    (d : K → ℕ) (hd : ∀ k, 0 < d k) (D : ℕ)
    (F : (J → UnitRanks) → ℝ) (hb : ∃ C : ℝ, ∀ z, |F z| ≤ C)
    (hc : ∀ (u : ℕ → J → UnitRanks) (x : J → UnitRanks),
      Tendsto (fun k => familyDistance (u k) x) atTop (𝓝 0) →
        Tendsto (fun k => F (u k)) atTop (𝓝 (F x))) :
    Tendsto (fun N => ⨆ B : (K → Fin (D+1) → ℕ) → Prop,
      |eventCov (fun g => B (shortBins ht len a d D g (N := N)))
        (fun g => F (signedRanks ht len e N g))|) atTop (𝓝 0) := by
  refine varying_sup (Y := (K → Fin (D+1) → ℕ) → Prop) (fun N B =>
    eventCov (fun g => B (shortBins ht len a d D g (N := N)))
      (fun g => F (signedRanks ht len e N g))) ?_
  intro B
  exact center_cov (Ω := Inputs target) (fun N g => B N (shortBins ht len a d D g))
    (fun N g => F (signedRanks ht len e N g)) (h.joint_l1 ht e hs F hb hc)
    (h.separate_short ht e hs a ha d hd D B F hb hc)

end Circuits

end
end FerayNonpower.Joint
