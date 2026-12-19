import Conjectures.DaviesKangOccupancy.Extremal
import Mathlib.Topology.Order.Compact
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.EquivFin

/-!
# Davies–Kang occupancy: the minimal counterexample and the main theorems
-/

open Finset Filter Topology
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace DaviesKangOccupancy

universe u

/-! ### padding an instance into a larger vertex type -/

theorem pad {W V : Type u} [Fintype W] [Fintype V] (e : W ↪ V) (G : SimpleGraph W)
    (x : W → ℝ) (hx : ∀ w, 0 ≤ x w) :
    ∃ (G' : SimpleGraph V) (x' : V → ℝ), (∀ v, 0 ≤ x' v) ∧ ∑ v, x' v = ∑ w, x w ∧
      occ G' x' = occ G x ∧ bnd G' x' = bnd G x := by
  set x' : V → ℝ := Function.extend e x 0
  have hcomp : x' ∘ e = x := funext fun w => e.injective.extend_apply x 0 w
  have hoff : ∀ v, v ∉ Set.range e → x' v = 0 := by
    intro v hv
    simp only [x']
    rw [Function.extend_apply' _ _ _ (fun ⟨a, ha⟩ => hv ⟨a, ha⟩)]; rfl
  refine ⟨G.map e, x', ?_, ?_, ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ Set.range e
    · obtain ⟨w, rfl⟩ := hv
      have := congrFun hcomp w
      simp only [Function.comp] at this; rw [this]; exact hx w
    · rw [hoff v hv]
  · rw [← sum_transport e x' hoff]
    exact sum_congr rfl fun w _ => congrFun hcomp w
  · rw [occ_transport (G.map e) e x' hoff, SimpleGraph.comap_map_eq, hcomp]
  · rw [bnd_transport (G.map e) e x' hoff, SimpleGraph.comap_map_eq, hcomp]

/-! ### continuity and compactness -/

section compact

variable {V : Type u} [Fintype V]

theorem continuous_S (G : SimpleGraph V) (P : Finset V → Prop) (f : Finset V → ℝ) :
    Continuous fun x : V → ℝ => S G x P f := by
  unfold S wt
  fun_prop

theorem continuous_sN (G : SimpleGraph V) (v : V) : Continuous fun x : V → ℝ => sN G x v := by
  unfold sN; fun_prop

def Kset (δ T : ℝ) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ δ ≤ ∑ v, x v ∧ ∑ v, x v ≤ T}

theorem isCompact_Kset (δ T : ℝ) : IsCompact (Kset (V := V) δ T) := by
  have hsum : Continuous fun x : V → ℝ => ∑ v, x v := by fun_prop
  have hcl : IsClosed (Kset (V := V) δ T) := by
    have h1 : IsClosed {x : V → ℝ | ∀ v, 0 ≤ x v} := by
      rw [Set.setOf_forall]
      exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
    exact h1.inter ((isClosed_le continuous_const hsum).inter (isClosed_le hsum continuous_const))
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : V → ℝ)) (b := fun _ => T)) hcl
  intro x ⟨h0, _, hT⟩
  refine ⟨fun v => h0 v, fun v => ?_⟩
  exact le_trans (single_le_sum (fun w _ => h0 w) (mem_univ v)) hT

theorem bnd_pos_of_sum {G : SimpleGraph V} {x : V → ℝ} (hx : ∀ v, 0 ≤ x v)
    (hs : 0 < ∑ v, x v) : 0 < bnd G x :=
  lt_of_lt_of_le (div_pos hs (by linarith)) (bnd_ge hx)

theorem continuousOn_ratio (G : SimpleGraph V) {δ T : ℝ} (hδ : 0 < δ) :
    ContinuousOn (fun x => occ G x / bnd G x) (Kset δ T) := by
  apply ContinuousOn.div
  · show ContinuousOn (fun x => S G x (fun _ => True) (fun I => (I.card : ℝ)) /
      S G x (fun _ => True) (fun _ => 1)) _
    exact (continuous_S G _ _).continuousOn.div (continuous_S G _ _).continuousOn
      (fun x hx => (Z_pos hx.1).ne')
  · show ContinuousOn (fun x => ∑ v, x v / (1 + sN G x v)) _
    apply continuousOn_finsetSum
    intro v _
    apply ContinuousOn.div (continuous_apply v).continuousOn
      (continuous_const.add (continuous_sN G v)).continuousOn
    intro x hx
    have := sN_nonneg (G := G) hx.1 v
    exact (by linarith : (0 : ℝ) < 1 + sN G x v).ne'
  · intro x hx
    exact (bnd_pos_of_sum hx.1 (lt_of_lt_of_le hδ hx.2.1)).ne'

end compact

/-! ### the minimization -/

/-- `c` is a lower bound for the ratio over all positive instances with at most `n`
vertices and total activity at most `T`. -/
def Good (n : ℕ) (T c : ℝ) : Prop :=
  ∀ (W : Type u) [Fintype W], Fintype.card W ≤ n → ∀ (G : SimpleGraph W) (x : W → ℝ),
    (∀ v, 0 < x v) → ∑ v, x v ≤ T → c * bnd G x ≤ occ G x

theorem exists_extremal {V₀ : Type u} [Fintype V₀] (G₀ : SimpleGraph V₀) (x₀ : V₀ → ℝ)
    (hx₀ : ∀ v, 0 < x₀ v) (hbad : occ G₀ x₀ ≤ bnd G₀ x₀) (hnc : ¬ Cluster G₀) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ Good.{u} (Fintype.card V₀) (∑ v, x₀ v) c ∧
      ∃ (W : Type u) (_ : Fintype W), Fintype.card W ≤ Fintype.card V₀ ∧
        ∃ (G : SimpleGraph W) (x : W → ℝ), (∀ v, 0 < x v) ∧ ∑ v, x v ≤ ∑ v, x₀ v ∧
          occ G x = c * bnd G x ∧ ¬ Cluster G := by
  set n := Fintype.card V₀
  set T := ∑ v, x₀ v
  by_cases h1 : Good.{u} n T 1
  · refine ⟨1, one_pos, le_rfl, h1, V₀, inferInstance, le_rfl, G₀, x₀, hx₀, le_rfl, ?_, hnc⟩
    have := h1 V₀ le_rfl G₀ x₀ hx₀ le_rfl
    linarith
  -- a strictly bad instance
  simp only [Good, not_forall, not_le, one_mul] at h1
  obtain ⟨W₁, _, hW₁, G₁, x₁, hx₁, hT₁, hlt₁⟩ := h1
  have hx₁0 : ∀ v, 0 ≤ x₁ v := fun v => (hx₁ v).le
  obtain ⟨e₁⟩ := Function.Embedding.nonempty_of_card_le hW₁
  obtain ⟨G₁', x₁', hx₁'0, hs₁', ho₁', hb₁'⟩ := pad e₁ G₁ x₁ hx₁0
  have hexp₁ := occ_ge_exp (G := G₁) hx₁0
  have hb₁ : 0 < bnd G₁ x₁ := by
    have hb0 : 0 ≤ bnd G₁ x₁ := sum_nonneg fun v _ => by
      have := sN_nonneg (G := G₁) hx₁0 v; have := hx₁0 v; positivity
    by_contra h; push Not at h
    have := Real.exp_pos (-(∑ v, x₁ v))
    have hb : bnd G₁ x₁ = 0 := le_antisymm h hb0
    rw [hb] at hexp₁ hlt₁; linarith
  have ho₁ : 0 < occ G₁ x₁ := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hb₁) hexp₁
  set r₁ := occ G₁ x₁ / bnd G₁ x₁ with hr₁
  have hr₁0 : 0 < r₁ := div_pos ho₁ hb₁
  have hr₁1 : r₁ < 1 := (div_lt_one hb₁).2 hlt₁
  set δ := -Real.log r₁ with hδ
  have hδ0 : 0 < δ := by rw [hδ, neg_pos]; exact Real.log_neg hr₁0 hr₁1
  have hexpδ : Real.exp (-δ) = r₁ := by rw [hδ, neg_neg, Real.exp_log hr₁0]
  have hs₁δ : δ ≤ ∑ v, x₁ v := by
    have : Real.exp (-(∑ v, x₁ v)) ≤ r₁ := by rw [hr₁, le_div_iff₀ hb₁]; exact hexp₁
    rw [← hexpδ, Real.exp_le_exp] at this; linarith
  set K := Kset (V := V₀) δ T
  have hx₁K : x₁' ∈ K := ⟨hx₁'0, by rw [hs₁']; exact hs₁δ, by rw [hs₁']; exact hT₁⟩
  have hKne : K.Nonempty := ⟨x₁', hx₁K⟩
  set F : SimpleGraph V₀ → (V₀ → ℝ) → ℝ := fun G x => occ G x / bnd G x
  have hmG : ∀ G : SimpleGraph V₀, ∃ m ∈ K, IsMinOn (F G) K m := fun G =>
    (isCompact_Kset δ T).exists_isMinOn hKne (continuousOn_ratio G hδ0)
  choose m hmK hmmin using hmG
  obtain ⟨Gs, -, hGs⟩ := Finset.exists_min_image univ (fun G => F G (m G)) univ_nonempty
  set c := F Gs (m Gs) with hc
  have hcmin : ∀ G, ∀ x ∈ K, c ≤ F G x := fun G x hx =>
    le_trans (hGs G (mem_univ G)) (hmmin G hx)
  have hcr : c ≤ r₁ := by
    have := hcmin G₁' x₁' hx₁K
    simp only [F] at this; rw [ho₁', hb₁'] at this; exact this
  have hxs := hmK Gs
  have hbs : 0 < bnd Gs (m Gs) := bnd_pos_of_sum hxs.1 (lt_of_lt_of_le hδ0 hxs.2.1)
  have hos : 0 < occ Gs (m Gs) :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) hbs) (occ_ge_exp hxs.1)
  have hc0 : 0 < c := div_pos hos hbs
  refine ⟨c, hc0, by linarith, ?_, ?_⟩
  · -- `c` is a lower bound
    intro W _ hW G x hx hT
    have hx0 : ∀ v, 0 ≤ x v := fun v => (hx v).le
    have hb0 : 0 ≤ bnd G x := sum_nonneg fun v _ => by
      have := sN_nonneg (G := G) hx0 v; have := hx0 v; positivity
    by_cases hs : ∑ v, x v < δ
    · have h := occ_ge_exp (G := G) hx0
      have : r₁ ≤ Real.exp (-(∑ v, x v)) := by
        rw [← hexpδ, Real.exp_le_exp]; linarith
      nlinarith
    · push Not at hs
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hW
      obtain ⟨G', x', hx'0, hs', ho', hb'⟩ := pad e G x hx0
      have hK : x' ∈ K := ⟨hx'0, by rw [hs']; exact hs, by rw [hs']; exact hT⟩
      have h := hcmin G' x' hK
      simp only [F] at h
      rw [ho', hb'] at h
      have hbp : 0 < bnd G x := bnd_pos_of_sum hx0 (lt_of_lt_of_le hδ0 hs)
      rwa [le_div_iff₀ hbp] at h
  · -- the extremal instance, restricted to its support
    set xs := m Gs
    set f := Function.Embedding.subtype (fun v : V₀ => 0 < xs v)
    have hoff : ∀ v, v ∉ Set.range f → xs v = 0 := by
      intro v hv
      have : ¬ 0 < xs v := fun h => hv ⟨⟨v, h⟩, rfl⟩
      exact le_antisymm (not_lt.1 this) (hxs.1 v)
    refine ⟨{v // 0 < xs v}, inferInstance, Fintype.card_subtype_le _, Gs.comap f, xs ∘ f,
      fun w => w.2, ?_, ?_, ?_⟩
    · show ∑ w, xs (f w) ≤ _
      rw [sum_transport f xs hoff]; exact hxs.2.2
    · rw [← occ_transport Gs f xs hoff, ← bnd_transport Gs f xs hoff, hc]
      simp only [F]; field_simp
    · intro hcl
      have := cluster_occ_eq hcl (x := xs ∘ f) (fun w => (w.2 : 0 < xs w).le)
      rw [← occ_transport Gs f xs hoff, ← bnd_transport Gs f xs hoff] at this
      have : c = 1 := by rw [hc]; simp only [F]; rw [this]; exact div_self hbs.ne'
      linarith

/-! ### the theorem for positive activities -/

theorem occ_ge_bnd_pos {V : Type u} [Fintype V] (G : SimpleGraph V) (x : V → ℝ)
    (hx : ∀ v, 0 < x v) : bnd G x ≤ occ G x ∧ (occ G x = bnd G x → Cluster G) := by
  by_contra H
  have hbad : occ G x ≤ bnd G x ∧ ¬ Cluster G := by
    by_cases h : bnd G x ≤ occ G x
    · have : ¬ (occ G x = bnd G x → Cluster G) := fun h' => H ⟨h, h'⟩
      push Not at this
      exact ⟨this.1.le, this.2⟩
    · push Not at h
      refine ⟨h.le, fun hc => ?_⟩
      have := cluster_occ_eq hc (fun v => (hx v).le)
      linarith
  obtain ⟨c, hc0, hc1, hgood, W₀, _, hW₀, G₁, x₁, hx₁, hT₁, heq₁, hnc₁⟩ :=
    exists_extremal G x hx hbad.1 hbad.2
  set T := ∑ v, x v
  set n := Fintype.card V
  let P : ℕ → Prop := fun m => ∃ (W : Type u) (_ : Fintype W), Fintype.card W = m ∧
    ∃ (G : SimpleGraph W) (x : W → ℝ), (∀ v, 0 < x v) ∧ ∑ v, x v ≤ T ∧
      occ G x = c * bnd G x ∧ ¬ Cluster G
  have hP : ∃ m, P m := ⟨_, W₀, inferInstance, rfl, G₁, x₁, hx₁, hT₁, heq₁, hnc₁⟩
  have hle : Nat.find hP ≤ n :=
    le_trans (Nat.find_min' hP ⟨W₀, inferInstance, rfl, G₁, x₁, hx₁, hT₁, heq₁, hnc₁⟩) hW₀
  obtain ⟨W, _, hcard, G', x', hx', hT', heq', hnc'⟩ := Nat.find_spec hP
  apply no_extremal hc0 hc1 G' x' hx' hT'
    (fun G'' x'' hx'' hT'' => hgood W (by rw [hcard]; exact hle) G'' x'' hx'' hT'') heq' hnc'
  intro W' _ G'' x'' hlt hx'' hT'' heq''
  by_contra hnc''
  exact Nat.find_min hP (hcard ▸ hlt) ⟨W', inferInstance, rfl, G'', x'', hx'', hT'', heq'', hnc''⟩

/-! ### nonnegative activities -/

theorem occ_ge_bnd {V : Type u} [Fintype V] (G : SimpleGraph V) (x : V → ℝ)
    (hx : ∀ v, 0 ≤ x v) :
    bnd G x ≤ occ G x ∧ (occ G x = bnd G x ↔ Cluster (G.induce {v | 0 < x v})) := by
  set f := Function.Embedding.subtype (fun v : V => v ∈ {v | 0 < x v})
  have hoff : ∀ v, v ∉ Set.range f → x v = 0 := by
    intro v hv
    have : ¬ 0 < x v := fun h => hv ⟨⟨v, h⟩, rfl⟩
    exact le_antisymm (not_lt.1 this) (hx v)
  have ho := occ_transport G f x hoff
  have hb := bnd_transport G f x hoff
  have hpos : ∀ w : {v | 0 < x v}, 0 < (x ∘ f) w := fun w => w.2
  obtain ⟨h1, h2⟩ := occ_ge_bnd_pos (G.comap f) (x ∘ f) hpos
  refine ⟨by rw [ho, hb]; exact h1, ⟨fun h => h2 (by rw [← ho, ← hb]; exact h), fun h => ?_⟩⟩
  rw [ho, hb]
  exact cluster_occ_eq h (fun w => (hpos w).le)

end DaviesKangOccupancy
