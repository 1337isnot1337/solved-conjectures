import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic.Module

/-!
# Reflexive spaces contain no bounded infinite separated trees

A bounded dyadic tree `x_s = (x_{s0} + x_{s1}) / 2`, indexed by all finite binary words, with
`‖x_{s1} - x_{s0}‖ ≥ c > 0` does not exist in a reflexive space. This is a case of the
Radon–Nikodym property of reflexive spaces. The proof here is elementary: weak limits along the
branches exist, they lie in a separable set, and nonnegative supermartingales on the binary tree
replace measures.

Words are lists whose head is the most recent letter.
-/

namespace SeparablePackingConstant

open Set Filter Topology

/-- The prefix of length `n` of the branch `ω`, most recent letter first. -/
def path (ω : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => ω n :: path ω n

theorem path_length (ω : ℕ → Bool) (n : ℕ) : (path ω n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [path, ih]

theorem path_suffix (ω : ℕ → Bool) {m n : ℕ} (h : m ≤ n) : path ω m <:+ path ω n := by
  induction n, h using Nat.le_induction with
  | base => exact List.suffix_refl _
  | succ n _ ih => exact ih.trans (List.suffix_cons _ _)

theorem path_eq_of_suffix {ω : ℕ → Bool} {n : ℕ} {s : List Bool} (h : s <:+ path ω n) :
    ∃ m ≤ n, path ω m = s := by
  refine ⟨s.length, by simpa [path_length] using h.length_le, ?_⟩
  have h1 := path_suffix ω (m := s.length) (n := n) (by simpa [path_length] using h.length_le)
  rcases List.suffix_or_suffix_of_suffix h h1 with h2 | h2
  · exact (h2.eq_of_length (by rw [path_length])).symm
  · exact h2.eq_of_length (by rw [path_length])

/-- A nonnegative supermartingale on the binary tree. -/
def SuperM (g : List Bool → ℝ) : Prop :=
  (∀ t, 0 ≤ g t) ∧ ∀ t, g (true :: t) + g (false :: t) ≤ 2 * g t

/-- Some nonnegative supermartingale has value at most `v` at `s` and reaches `1` along every
branch through `s` that belongs to `A`. So the part of `A` below `s` has relative outer measure at
most `v`. -/
def Cov (A : Set (ℕ → Bool)) (v : ℝ) (s : List Bool) : Prop :=
  ∃ g, SuperM g ∧ g s ≤ v ∧ ∀ ω ∈ A, ∀ n, path ω n = s → ∃ m ≥ n, 1 ≤ g (path ω m)

section compose

/-- The first word `h` on the way from `s` to `t` with `g h ≥ 1`. -/
noncomputable def firstHit (g : List Bool → ℝ) (s : List Bool) : List Bool → Option (List Bool)
  | [] => open Classical in if s = [] ∧ 1 ≤ g [] then some [] else none
  | b :: t => open Classical in match firstHit g s t with
    | some h => some h
    | none => if s <:+ b :: t ∧ 1 ≤ g (b :: t) then some (b :: t) else none

variable {g : List Bool → ℝ} {s : List Bool}

theorem firstHit_cons_some {b : Bool} {t h : List Bool} (ht : firstHit g s t = some h) :
    firstHit g s (b :: t) = some h := by rw [firstHit, ht]

theorem firstHit_none {t : List Bool} (h : ¬ s <:+ t) : firstHit g s t = none := by
  induction t with
  | nil =>
    have : s ≠ [] := by rintro rfl; exact h (List.suffix_refl _)
    simp [firstHit, this]
  | cons b t ih =>
    rw [firstHit, ih fun h' => h (h'.trans (List.suffix_cons _ _))]
    simp [h]

theorem firstHit_new {b : Bool} {t : List Bool} (ht : firstHit g s t = none) :
    firstHit g s (b :: t) = none ∨ (firstHit g s (b :: t) = some (b :: t) ∧ 1 ≤ g (b :: t)) := by
  rw [firstHit, ht]
  by_cases h : s <:+ b :: t ∧ 1 ≤ g (b :: t)
  · right; simp only [ite_eq_left h, true_and]; exact h.2
  · left; simp only [ite_eq_right h]

theorem firstHit_self : firstHit g s s = none ∨ (firstHit g s s = some s ∧ 1 ≤ g s) := by
  cases s with
  | nil =>
    by_cases h : 1 ≤ g []
    · right; simp [firstHit, h]
    · left; simp [firstHit, h]
  | cons b t => exact firstHit_new (firstHit_none fun h => by simpa using h.length_le)

theorem firstHit_spec {t u : List Bool} (hu : firstHit g s t = some u) :
    s <:+ u ∧ u <:+ t ∧ firstHit g s u = some u := by
  induction t generalizing u with
  | nil =>
    have hu' := hu
    by_cases h : s = [] ∧ 1 ≤ g []
    · simp only [firstHit, ite_eq_left h, Option.some.injEq] at hu'
      subst hu'; exact ⟨by simp [h.1], List.suffix_refl _, hu⟩
    · simp only [firstHit, ite_eq_right h] at hu'; cases hu'
  | cons b t ih =>
    have hu' := hu
    rcases ht : firstHit g s t with _ | v
    · rw [firstHit, ht] at hu'
      by_cases h : s <:+ b :: t ∧ 1 ≤ g (b :: t)
      · simp only [ite_eq_left h, Option.some.injEq] at hu'
        subst hu'; exact ⟨h.1, List.suffix_refl _, hu⟩
      · simp only [ite_eq_right h] at hu'; cases hu'
    · rw [firstHit_cons_some ht] at hu'
      cases hu'
      obtain ⟨h1, h2, h3⟩ := ih ht
      exact ⟨h1, h2.trans (List.suffix_cons _ _), h3⟩

theorem firstHit_mono {t t' h : List Bool} (ht : firstHit g s t = some h) (htt : t <:+ t') :
    firstHit g s t' = some h := by
  obtain ⟨l, rfl⟩ := htt
  induction l with
  | nil => exact ht
  | cons b l ih => exact firstHit_cons_some ih

theorem firstHit_hit {t : List Bool} (h : s <:+ t) (hg : 1 ≤ g t) :
    ∃ u, firstHit g s t = some u := by
  cases t with
  | nil =>
    have : s = [] := by simpa using h
    exact ⟨[], by simp [firstHit, this, hg]⟩
  | cons b t =>
    rcases ht' : firstHit g s t with _ | v
    · exact ⟨b :: t, by rw [firstHit, ht']; simp only [ite_eq_left (And.intro h hg)]⟩
    · exact ⟨v, firstHit_cons_some ht'⟩

end compose

/-- If every word has a supermartingale with value at most `v`, then values can be multiplied
by `v`: play the first strategy until it reaches `1`, then start a new one. -/
theorem Cov.mul {A : Set (ℕ → Bool)} {v w : ℝ} (hv : 0 ≤ v) (h : ∀ s, Cov A v s)
    {s : List Bool} (hs : Cov A w s) : Cov A (v * w) s := by
  classical
  choose γ hγ hγs hγA using h
  obtain ⟨g, hg, hgs, hgA⟩ := hs
  let G : List Bool → ℝ := fun t => match firstHit g s t with
    | some h => γ h t
    | none => v * g t
  have hGs : ∀ {t h}, firstHit g s t = some h → G t = γ h t := fun ht => by simp only [G, ht]
  have hGn : ∀ {t}, firstHit g s t = none → G t = v * g t := fun ht => by simp only [G, ht]
  have hle : ∀ {t}, (firstHit g s t = none ∨ (firstHit g s t = some t ∧ 1 ≤ g t)) →
      G t ≤ v * g t := by
    rintro t (ht | ⟨ht, h1⟩)
    · exact (hGn ht).le
    · rw [hGs ht]; exact (hγs t).trans (le_mul_of_one_le_right hv h1)
  refine ⟨G, ⟨fun t => ?_, fun t => ?_⟩, (hle firstHit_self).trans (by gcongr), ?_⟩
  · rcases ht : firstHit g s t with _ | h
    · rw [hGn ht]; exact mul_nonneg hv (hg.1 t)
    · rw [hGs ht]; exact (hγ h).1 t
  · rcases ht : firstHit g s t with _ | h
    · have h1 := hle (firstHit_new (b := true) ht)
      have h2 := hle (firstHit_new (b := false) ht)
      rw [hGn ht]
      nlinarith [hg.2 t]
    · rw [hGs ht, hGs (firstHit_cons_some ht), hGs (firstHit_cons_some ht)]
      exact (hγ h).2 t
  · intro ω hω n hn
    obtain ⟨m, hm, h1⟩ := hgA ω hω n hn
    obtain ⟨u, hu⟩ := firstHit_hit (hn ▸ path_suffix ω hm) h1
    obtain ⟨hsu, hut, huu⟩ := firstHit_spec hu
    obtain ⟨k, hk, rfl⟩ := path_eq_of_suffix hut
    obtain ⟨l, hl, h2⟩ := hγA _ ω hω k rfl
    have hnk : n ≤ k := by
      have := hsu.length_le
      rwa [← hn, path_length, path_length] at this
    refine ⟨l, hnk.trans hl, ?_⟩
    rw [hGs (firstHit_mono huu (path_suffix ω hl))]
    exact h2

theorem Cov.mono {A : Set (ℕ → Bool)} {v w : ℝ} {s : List Bool} (h : Cov A v s) (hvw : v ≤ w) :
    Cov A w s := by
  obtain ⟨g, hg, hs, hA⟩ := h
  exact ⟨g, hg, hs.trans hvw, hA⟩

/-- A set whose relative outer measures are bounded away from `1` is null. -/
theorem cov_null {A : Set (ℕ → Bool)} {v : ℝ} (hv : 0 ≤ v) (hv1 : v < 1) (h : ∀ s, Cov A v s)
    {e : ℝ} (he : 0 < e) (s : List Bool) : Cov A e s := by
  have hpow : ∀ j : ℕ, Cov A (v ^ (j + 1)) s := by
    intro j
    induction j with
    | zero => simpa using h s
    | succ j ih => rw [pow_succ']; exact Cov.mul hv h ih
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one he hv1
  exact (hpow j).mono ((pow_le_pow_of_le_one hv hv1.le (Nat.le_succ j)).trans hj.le)

/-- A supermartingale with initial value less than `1` stays below `1` along some branch. -/
theorem exists_branch {S : List Bool → ℝ} (hS : SuperM S) (h0 : S [] < 1) :
    ∃ ω : ℕ → Bool, ∀ n, S (path ω n) < 1 := by
  classical
  let b : List Bool → Bool := fun t => decide (S (true :: t) ≤ S t)
  let node : ℕ → List Bool := fun n => Nat.rec [] (fun _ t => b t :: t) n
  have hb : ∀ t, S (b t :: t) ≤ S t := by
    intro t
    by_cases h : S (true :: t) ≤ S t
    · simp only [b, h, decide_true]
    · simp only [b, h, decide_false]
      linarith [hS.2 t, not_le.1 h]
  have hp : ∀ n, path (fun n => b (node n)) n = node n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [path, ih]
  refine ⟨fun n => b (node n), fun n => ?_⟩
  rw [hp]
  induction n with
  | zero => exact h0
  | succ n ih => exact (hb (node n)).trans_lt ih

theorem SuperM.le_pow {g : List Bool → ℝ} (hg : SuperM g) (t : List Bool) :
    g t ≤ 2 ^ t.length * g [] := by
  induction t with
  | nil => simp
  | cons b t ih =>
    have h : g (b :: t) ≤ 2 * g t := by
      cases b
      · linarith [hg.2 t, hg.1 (true :: t)]
      · linarith [hg.2 t, hg.1 (false :: t)]
    rw [List.length_cons, pow_succ]; linarith

/-- Countably many null sets do not cover all branches. -/
theorem exists_not_mem {A : ℕ → Set (ℕ → Bool)} (h : ∀ k, ∀ e > 0, Cov (A k) e []) :
    ∃ ω, ∀ k, ω ∉ A k := by
  choose g hg hg0 hgA using fun k => h k ((1 / 2) ^ k / 4) (by positivity)
  have hsum : ∀ t, Summable fun k => g k t := by
    intro t
    refine Summable.of_nonneg_of_le (fun k => (hg k).1 t)
      (fun k => ((hg k).le_pow t).trans (mul_le_mul_of_nonneg_left (hg0 k) (by positivity))) ?_
    exact ((summable_geometric_two).div_const 4).mul_left _
  have hS : SuperM fun t => ∑' k, g k t := by
    refine ⟨fun t => tsum_nonneg fun k => (hg k).1 t, fun t => ?_⟩
    rw [← (hsum _).tsum_add (hsum _), ← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun k => (hg k).2 t) ((hsum _).add (hsum _)) ((hsum _).mul_left _)
  obtain ⟨ω, hω⟩ := exists_branch hS (by
    have h1 : ∑' k, g k [] ≤ ∑' k : ℕ, ((1 : ℝ) / 2) ^ k / 4 :=
      Summable.tsum_le_tsum hg0 (hsum _) ((summable_geometric_two).div_const 4)
    rw [tsum_div_const, tsum_geometric_two] at h1
    exact h1.trans_lt (by norm_num))
  refine ⟨ω, fun k hk => ?_⟩
  obtain ⟨m, -, hm⟩ := hgA k ω hk 0 rfl
  exact absurd (hω m) (not_lt.2 (hm.trans ((hsum _).le_tsum k fun j _ => (hg j).1 _)))

/-- A cover below one child gives a cover below the parent. -/
theorem Cov.parent {A : Set (ℕ → Bool)} {v : ℝ} {s : List Bool} {b : Bool}
    (hv1 : v ≤ 1) (h : Cov A v (b :: s)) : Cov A ((1 + v) / 2) s := by
  classical
  obtain ⟨g, hg, hgs, hgA⟩ := h
  have hv : 0 ≤ v := (hg.1 _).trans hgs
  let G : List Bool → ℝ := fun t =>
    if b :: s <:+ t then g t else if t = s then (1 + v) / 2 else 1
  have hne : ¬ b :: s <:+ s := fun h => by simpa using h.length_le
  have hGs : G s = (1 + v) / 2 := by simp [G, hne]
  have hext : ∀ {t}, b :: s <:+ t → G t = g t := fun h => by simp only [G, ite_eq_left h]
  have hoth : ∀ {t}, ¬ b :: s <:+ t → t ≠ s → G t = 1 := fun h h' => by
    simp only [G, ite_eq_right h, ite_eq_right h']
  have hchild : ∀ a, a ≠ b → G (a :: s) = 1 := fun a ha => by
    refine hoth (fun h => ha ?_) (by simp)
    exact ((List.cons.injEq _ _ _ _).mp (h.eq_of_length (by simp))).1.symm
  refine ⟨G, ⟨fun t => ?_, fun t => ?_⟩, hGs.le, ?_⟩
  · by_cases h1 : b :: s <:+ t
    · rw [hext h1]; exact hg.1 t
    · by_cases h2 : t = s
      · rw [h2, hGs]; linarith
      · rw [hoth h1 h2]; exact zero_le_one
  · by_cases h1 : b :: s <:+ t
    · rw [hext h1, hext (h1.trans (List.suffix_cons _ _)), hext (h1.trans (List.suffix_cons _ _))]
      exact hg.2 t
    · by_cases h2 : t = s
      · subst h2
        have h3 : G (b :: t) ≤ v := by rw [hext (List.suffix_refl _)]; exact hgs
        rw [hGs]
        cases b
        · rw [hchild true (by simp)]; linarith
        · rw [hchild false (by simp)]; linarith
      · have h3 : ∀ a, G (a :: t) ≤ 1 := fun a => by
          have h : ¬ b :: s <:+ a :: t := fun h => by
            rcases List.suffix_cons_iff.1 h with h | h
            · exact h2 ((List.cons.injEq _ _ _ _).mp h).2.symm
            · exact h1 h
          by_cases hs : a :: t = s
          · rw [hs, hGs]; linarith
          · exact (hoth h hs).le
        rw [hoth h1 h2]; linarith [h3 true, h3 false]
  · intro ω hω n hn
    by_cases h : ω n = b
    · obtain ⟨m, hm, h1⟩ := hgA ω hω (n + 1) (by rw [path, hn, h])
      refine ⟨m, (Nat.le_succ n).trans hm, ?_⟩
      rw [hext]; · exact h1
      have := path_suffix ω hm
      rwa [path, hn, h] at this
    · exact ⟨n + 1, Nat.le_succ n, by rw [path, hn, hchild _ h]⟩

section limits

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A real normed space is reflexive if the canonical map into the second dual is onto. -/
def IsReflexiveSpace (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Prop :=
  Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y)

theorem exists_ultralimit {F : Ultrafilter ℕ} {a : ℕ → ℝ} {b : ℝ} (h : ∀ n, |a n| ≤ b) :
    ∃ l, |l| ≤ b ∧ Tendsto a F (𝓝 l) := by
  have hc : IsCompact (Icc (-b) b) := isCompact_Icc
  obtain ⟨l, hl, hle⟩ := isCompact_iff_ultrafilter_le_nhds.1 hc (F.map a) (by
    rw [le_principal_iff]
    exact Filter.Eventually.of_forall (f := (F : Filter ℕ)) (fun n => abs_le.1 (h n)))
  exact ⟨l, abs_le.2 hl, hle⟩

/-- Bounded sequences in a reflexive space have weak limits along ultrafilters. -/
theorem exists_weak_limit (hY : IsReflexiveSpace Y) (F : Ultrafilter ℕ) {y : ℕ → Y} {b : ℝ}
    (hb : ∀ n, ‖y n‖ ≤ b) :
    ∃ m : Y, ∀ f : StrongDual ℝ Y, Tendsto (fun n => f (y n)) F (𝓝 (f m)) := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0)
  choose L hLb hL using fun f : StrongDual ℝ Y => exists_ultralimit (F := F)
    (a := fun n => f (y n)) (b := b * ‖f‖) fun n => by
      rw [mul_comm]; exact (f.le_opNorm (y n)).trans (by gcongr; exact hb n)
  let Φ : StrongDual ℝ Y →ₗ[ℝ] ℝ :=
    { toFun := L
      map_add' := fun f g => tendsto_nhds_unique (hL (f + g)) ((hL f).add (hL g))
      map_smul' := fun c f => tendsto_nhds_unique (hL (c • f)) ((hL f).const_mul c) }
  obtain ⟨m, hm⟩ := hY (Φ.mkContinuous b hLb)
  refine ⟨m, fun f => ?_⟩
  have : f m = L f := by
    have := congrArg (fun T => T f) hm
    simpa [Φ] using this
  rw [this]; exact hL f

/-- **A reflexive space contains no bounded infinite dyadic tree with separated siblings.** -/
theorem IsReflexiveSpace.no_tree (hY : IsReflexiveSpace Y) {x : List Bool → Y} {b c : ℝ}
    (hc : 0 < c) (hb : ∀ s, ‖x s‖ ≤ b)
    (havg : ∀ s, x (true :: s) + x (false :: s) = (2 : ℝ) • x s)
    (hsep : ∀ s, c ≤ ‖x (true :: s) - x (false :: s)‖) : False := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb [])
  let F : Ultrafilter ℕ := hyperfilter ℕ
  choose M hM using fun ω : ℕ → Bool => exists_weak_limit hY F (y := fun n => x (path ω n))
    fun n => hb _
  -- the limits lie in a separable subspace
  set S := (Submodule.span ℝ (range x)).topologicalClosure with hS
  have hMS : ∀ ω, M ω ∈ S := by
    intro ω
    by_contra h
    obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_closed_point S.convex
      (Submodule.isClosed_topologicalClosure _) h
    refine absurd (le_of_tendsto (hM ω f) (Eventually.of_forall fun n => ?_)) (not_le.2 h2)
    exact (h1 _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, rfl⟩))).le
  have hsepS : TopologicalSpace.IsSeparable (S : Set Y) := by
    rw [hS, Submodule.topologicalClosure_coe]
    exact ((countable_range x).isSeparable.span).closure
  obtain ⟨C, hC, hSC⟩ := hsepS
  have hCne : C.Nonempty := by
    rw [← closure_nonempty_iff]; exact ⟨0, hSC (zero_mem S)⟩
  obtain ⟨e, rfl⟩ := hC.exists_eq_range hCne
  let A : ℕ → Set (ℕ → Bool) := fun k => {ω | ‖M ω - e k‖ < c / 8}
  have hcover : ∀ ω, ∃ k, ω ∈ A k := by
    intro ω
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.1 (hSC (hMS ω)) (c / 8) (by positivity)
    exact ⟨k, by rwa [dist_eq_norm] at hk⟩
  set W := 3 * b + 2 * c with hW
  have hW0 : 0 < W := by positivity
  have hcW : c / (4 * W) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  -- a functional that is large at a node gives a cover below that node
  have key : ∀ (f : StrongDual ℝ Y) (k : ℕ) (d : List Bool), ‖f‖ ≤ 1 →
      f (e k) + c / 2 ≤ f (x d) → Cov (A k) (1 - c / (4 * W)) d := by
    intro f k d hf hfd
    rcases (A k).eq_empty_or_nonempty with hA | ⟨ω₀, hω₀⟩
    · exact ⟨fun _ => 0, ⟨fun _ => le_rfl, fun _ => by simp⟩, by linarith, by simp [hA]⟩
    have hfx : ∀ s, |f (x s)| ≤ b := fun s => by
      refine (f.le_opNorm (x s)).trans ?_
      calc ‖f‖ * ‖x s‖ ≤ 1 * b := by gcongr; exact hb s
        _ = b := one_mul b
    have hfA : ∀ ω ∈ A k, |f (M ω) - f (e k)| ≤ c / 8 := fun ω hω => by
      rw [← map_sub]
      refine (f.le_opNorm _).trans ?_
      calc ‖f‖ * ‖M ω - e k‖ ≤ 1 * (c / 8) := by gcongr; exact (mem_ofPred_eq ▸ hω).le
        _ = c / 8 := one_mul _
    have h1 : |f (M ω₀)| ≤ b := le_of_tendsto (hM ω₀ f).abs (Eventually.of_forall fun n => hfx _)
    have h2 := abs_le.1 (hfA ω₀ hω₀)
    have h3 := abs_le.1 h1
    set r := f (e k) + c / 4 with hr
    set b' := 2 * b + c with hb'
    have hD : 0 < b' - r := by linarith
    have hDW : b' - r ≤ W := by linarith
    refine ⟨fun t => (b' - f (x t)) / (b' - r), ⟨fun t => ?_, fun t => ?_⟩, ?_, ?_⟩
    · have := (abs_le.1 (hfx t)).2
      exact div_nonneg (by linarith) hD.le
    · have := congrArg f (havg t)
      rw [map_add, map_smul, smul_eq_mul] at this
      rw [← add_div, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hD.le
      linarith
    · have e1 : c / (4 * W) ≤ (c / 4) / (b' - r) := by
        rw [← div_div]; gcongr
      have e2 : (b' - f (x d)) / (b' - r) ≤ 1 - (c / 4) / (b' - r) := by
        rw [le_sub_iff_add_le, ← add_div, div_le_one hD]; linarith
      linarith
    · intro ω hω n hn
      have h4 : f (M ω) < r := by linarith [(abs_le.1 (hfA ω hω)).2]
      have h5 : ∀ᶠ m in (F : Filter ℕ), n ≤ m :=
        Nat.hyperfilter_le_atTop (eventually_ge_atTop n)
      obtain ⟨m, hm1, hm2⟩ := (((hM ω f).eventually (gt_mem_nhds h4)).and h5).exists
      exact ⟨m, hm2, by rw [one_le_div hD]; linarith⟩
  -- some set is not null
  obtain ⟨k, s, hks⟩ : ∃ k s, ¬ Cov (A k) (1 - c / (8 * W)) s := by
    by_contra! h
    have hv : c / (8 * W) = c / (4 * W) / 2 := by field_simp; norm_num
    have hv0 : 0 < c / (8 * W) := by positivity
    obtain ⟨ω, hω⟩ := exists_not_mem fun k e he =>
      cov_null (by rw [hv]; linarith) (by linarith) (h k) he []
    obtain ⟨k, hk⟩ := hcover ω
    exact hω k hk
  have hlt : ∀ (f : StrongDual ℝ Y) (a : Bool), ‖f‖ ≤ 1 → f (x (a :: s)) < f (e k) + c / 2 := by
    intro f a hf
    by_contra! h
    refine hks (((key f k (a :: s) hf h).parent (sub_le_self _ (by positivity))).mono (le_of_eq ?_))
    field_simp; ring
  obtain ⟨f, hf, hfx⟩ := exists_dual_vector'' ℝ (x (true :: s) - x (false :: s))
  have h1 := hlt f true hf
  have h2 := hlt (-f) false (by rwa [norm_neg])
  have h3 := hsep s
  simp only [map_sub, RCLike.ofReal_real_eq_id, id] at hfx
  simp only [neg_apply] at h2
  linarith

end limits

end SeparablePackingConstant
