import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Rank

/-!
# The Kunen–Martin theorem

`kunen_martin`: the ranks of a well-founded analytic relation on a Hausdorff space are bounded by a
countable ordinal.  For Polish spaces this is Theorem 31.1 in Kechris, *Classical Descriptive Set
Theory*.
-/

namespace AmenableNonElementaryGroup

open Topology Filter Ordinal MeasureTheory

/-- The ranks of a well-founded relation on a countable type are countable. -/
theorem rank_lt_omega_one {W : Type} [Countable W] (s : W → W → Prop) [WellFounded s] (w : W) :
    WellFounded.rank s w < ω₁ := by
  refine WellFounded.induction (r := s) ‹_› (C := fun w => WellFounded.rank s w < ω₁) w fun w ih => ?_
  rw [WellFounded.rank_eq]
  exact Ordinal.iSup_lt_omega_one fun b => (Cardinal.isSuccLimit_omega 1).succ_lt (ih b b.2)

namespace KunenMartin

/-- The first `n` entries of the first `n` sequences. -/
def code (n : ℕ) (a : ℕ → ℕ → ℕ) : Σ n : ℕ, Fin n → Fin n → ℕ := ⟨n, fun i k => a i k⟩

theorem code_eq {m n : ℕ} {a b : ℕ → ℕ → ℕ} (h : code m a = code n b) :
    m = n ∧ ∀ i < n, ∀ k < n, a i k = b i k := by
  obtain rfl : m = n := congrArg Sigma.fst h
  refine ⟨rfl, fun i hi k hk => ?_⟩
  exact congrFun (congrFun (eq_of_heq (Sigma.mk.inj h).2) ⟨i, hi⟩) ⟨k, hk⟩

variable {X : Type}

/-- The sequences `a 0, …, a (n - 1)` witness that `x 0, …, x n` is descending. -/
def Wit (f : (ℕ → ℕ) → X × X) (n : ℕ) (a : ℕ → ℕ → ℕ) (x : ℕ → X) : Prop :=
  ∀ i < n, f (a i) = (x (i + 1), x i)

/-- The extension relation on the codes. -/
def Extends (f : (ℕ → ℕ) → X × X) (w' w : Σ n : ℕ, Fin n → Fin n → ℕ) : Prop :=
  ∃ n a x, Wit f (n + 1) a x ∧ w' = code (n + 1) a ∧ w = code n a

theorem wellFounded_extends [TopologicalSpace X] [T2Space X] {r : X → X → Prop} [WellFounded r]
    {f : (ℕ → ℕ) → X × X} (hf : Continuous f) (hfr : ∀ a, r (f a).1 (f a).2) :
    WellFounded (Extends f) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨w, hw⟩ => ?_⟩
  choose n a x hx h1 h2 using hw
  have hstep : ∀ m, n (m + 1) = n m + 1 ∧ ∀ i < n m + 1, ∀ k < n m + 1, a (m + 1) i k = a m i k := by
    intro m
    obtain ⟨h3, h4⟩ := code_eq ((h2 (m + 1)).symm.trans (h1 m))
    exact ⟨h3, h4⟩
  have hn : ∀ m, m ≤ n m := by
    intro m
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih => rw [(hstep m).1]; omega
  -- the limits of the witnesses
  let A : ℕ → ℕ → ℕ := fun i k => a (max i k) i k
  have hA : ∀ i k m, max i k ≤ m → a m i k = A i k := by
    intro i k m hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [← ih]
      have := hn m
      exact (hstep m).2 i (by omega) k (by omega)
  have hlim : ∀ i, Tendsto (fun m => a m i) atTop (𝓝 (A i)) := by
    refine fun i => tendsto_pi_nhds.2 fun k => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (max i k)] with m hm using (hA i k m hm).symm
  have hx' : ∀ i, Tendsto (fun m => (x m (i + 1), x m i)) atTop (𝓝 (f (A i))) := fun i => by
    refine ((hf.tendsto _).comp (hlim i)).congr' ?_
    filter_upwards [eventually_ge_atTop i] with m hm
    have := hn m
    exact hx m i (by omega)
  have hchain : ∀ i, (f (A i)).1 = (f (A (i + 1))).2 := fun i =>
    tendsto_nhds_unique ((continuous_fst.tendsto _).comp (hx' i))
      ((continuous_snd.tendsto _).comp (hx' (i + 1)))
  refine (wellFounded_iff_isEmpty_descending_chain (r := r)).1 ‹_› |>.false
    ⟨fun i => (f (A i)).2, fun i => ?_⟩
  have := hfr (A i)
  rwa [hchain] at this

end KunenMartin

open KunenMartin in
/-- The Kunen–Martin theorem: a well-founded analytic relation has countable rank. -/
theorem kunen_martin {X : Type} [TopologicalSpace X] [T2Space X] (r : X → X → Prop)
    [WellFounded r] (hr : AnalyticSet {z : X × X | r z.1 z.2}) :
    ∃ γ < ω₁, ∀ x, WellFounded.rank r x ≤ γ := by
  classical
  rw [AnalyticSet] at hr
  rcases hr with hr | ⟨f, hf, hfr⟩
  · refine ⟨0, omega_pos 1, fun x => ?_⟩
    rw [WellFounded.rank_eq]
    refine Ordinal.iSup_le fun b => ?_
    have : ((b : X), x) ∈ {z : X × X | r z.1 z.2} := b.2
    rw [hr] at this
    exact this.elim
  have hfr' : ∀ a, r (f a).1 (f a).2 := fun a => by
    have : f a ∈ {z : X × X | r z.1 z.2} := by rw [← hfr]; exact ⟨a, rfl⟩
    exact this
  have := wellFounded_extends (r := r) hf hfr'
  have key : ∀ x n a y, Wit f n a y → y n = x →
      WellFounded.rank r x ≤ WellFounded.rank (Extends f) (code n a) := by
    intro x
    refine WellFounded.induction (r := r) ‹_› (C := fun x => ∀ n a y, Wit f n a y → y n = x →
      WellFounded.rank r x ≤ WellFounded.rank (Extends f) (code n a)) x fun x ih => ?_
    intro n a y hy hyn
    rw [WellFounded.rank_eq]
    refine Ordinal.iSup_le fun ⟨z, hz⟩ => Order.succ_le_of_lt ?_
    obtain ⟨b, hb⟩ : (z, x) ∈ Set.range f := by rw [hfr]; exact hz
    let a' : ℕ → ℕ → ℕ := fun i => if i = n then b else a i
    let y' : ℕ → X := fun i => if i = n + 1 then z else y i
    have h1 : Wit f (n + 1) a' y' := by
      intro i hi
      by_cases h : i = n
      · subst h
        simp [a', y', hb, hyn]
      · simp only [a', y', ite_eq_right h, ite_eq_right (show i ≠ n + 1 by omega),
          ite_eq_right (show i + 1 ≠ n + 1 by omega)]
        exact hy i (by omega)
    have h2 : code n a' = code n a := by
      refine congrArg (Sigma.mk n) (funext fun i => ?_)
      have := i.2
      simp [a', ite_eq_right (show (i : ℕ) ≠ n by omega)]
    rw [← h2]
    exact (ih z hz (n + 1) a' y' h1 (ite_eq_left rfl)).trans_lt
      (WellFounded.rank_lt_of_rel ⟨n, a', y', h1, rfl, rfl⟩)
  refine ⟨WellFounded.rank (Extends f) (code 0 fun _ _ => 0), rank_lt_omega_one _ _, fun x => ?_⟩
  exact key x 0 _ (fun _ => x) (fun i hi => absurd hi (Nat.not_lt_zero i)) rfl

end AmenableNonElementaryGroup
