import Conjectures.AmenableNonElementaryGroup.Namioka
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Almost invariant vectors

`exists_almost_invariant` is the Day–Namioka theorem in the form in which we need it: an invariant
mean on a `G`-set gives almost invariant finitely supported probability vectors that are fixed by a
given commensurated subgroup with finite orbits.  Conversely `hasInvMean_of_almost_invariant`
constructs an invariant mean from almost invariant probability vectors.
-/

namespace AmenableNonElementaryGroup

open Topology Filter Pointwise

section Norm

variable {ι κ : Type*}

/-- The `ℓ¹`-norm of a finitely supported function. -/
noncomputable def n1 (w : ι →₀ ℝ) : ℝ := w.sum fun _ a => |a|

theorem n1_eq {w : ι →₀ ℝ} {s : Finset ι} (h : w.support ⊆ s) : n1 w = ∑ x ∈ s, |w x| :=
  Finsupp.sum_of_support_subset _ h _ (by simp)

theorem n1_nonneg (w : ι →₀ ℝ) : 0 ≤ n1 w := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem n1_add_le (v w : ι →₀ ℝ) : n1 (v + w) ≤ n1 v + n1 w := by
  classical
  rw [n1_eq (Finsupp.support_add (g₁ := v) (g₂ := w)), n1_eq (w := v) Finset.subset_union_left,
    n1_eq (w := w) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => abs_add_le _ _

theorem n1_smul (c : ℝ) (w : ι →₀ ℝ) : n1 (c • w) = |c| * n1 w := by
  rw [n1_eq (Finsupp.support_smul (b := c) (g := w)), n1, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by simp [abs_mul]

theorem n1_sum_le {α : Type*} (s : Finset α) (w : α → ι →₀ ℝ) :
    n1 (∑ a ∈ s, w a) ≤ ∑ a ∈ s, n1 (w a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [n1]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (n1_add_le _ _).trans (by gcongr)

theorem n1_mapDomain_of_injective {f : ι → κ} (hf : Function.Injective f) (w : ι →₀ ℝ) :
    n1 (w.mapDomain f) = n1 w := by
  rw [n1, Finsupp.sum_mapDomain_index_inj hf]; rfl

theorem n1_single (x : ι) (a : ℝ) : n1 (Finsupp.single x a) = |a| := by
  simp [n1, Finsupp.sum_single_index]

/-- The pairing of a finitely supported function with a function. -/
noncomputable def pair (w : ι →₀ ℝ) (f : ι → ℝ) : ℝ := w.sum fun x a => a * f x

theorem pair_le {w : ι →₀ ℝ} {f : ι → ℝ} {C : ℝ} (h : ∀ x, |f x| ≤ C) :
    |pair w f| ≤ n1 w * C := by
  rw [pair, n1, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h x) (abs_nonneg _)

theorem pair_add (v w : ι →₀ ℝ) (f : ι → ℝ) : pair (v + w) f = pair v f + pair w f :=
  Finsupp.sum_add_index' (by simp) (by intros; ring)

theorem pair_sub (v w : ι →₀ ℝ) (f : ι → ℝ) : pair (v - w) f = pair v f - pair w f :=
  Finsupp.sum_sub_index (by intros; ring)

theorem pair_mapDomain (w : ι →₀ ℝ) (φ : ι → κ) (f : κ → ℝ) :
    pair (w.mapDomain φ) f = pair w fun x => f (φ x) :=
  Finsupp.sum_mapDomain_index (by simp) (by intros; ring)

/-- A finitely supported probability vector. -/
structure IsProb (w : ι →₀ ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ w x
  sum : pair w (fun _ => 1) = 1

/-- The mean given by a probability vector. -/
noncomputable def IsProb.mean {w : ι →₀ ℝ} (hw : IsProb w) : Mean ι where
  val := pair w
  add f g _ _ := by simp [pair, Finsupp.sum, mul_add, Finset.sum_add_distrib]
  smul c f _ := by
    simp only [pair, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  nonneg f _ h := Finset.sum_nonneg fun x _ => mul_nonneg (hw.nonneg x) (h x)
  one := hw.sum

theorem IsProb.mapDomain {w : ι →₀ ℝ} (hw : IsProb w) (φ : ι → κ) : IsProb (w.mapDomain φ) := by
  classical
  refine ⟨fun y => ?_, by rw [pair_mapDomain]; exact hw.sum⟩
  rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply]
  exact Finset.sum_nonneg fun x _ => by
    rw [Finsupp.single_apply]; split_ifs <;> simp [hw.nonneg]

theorem IsProb.nonempty {w : ι →₀ ℝ} (hw : IsProb w) : Nonempty ι := by
  by_contra h
  have := not_nonempty_iff.1 h
  have h1 := hw.sum
  rw [Subsingleton.elim w 0] at h1
  simp [pair] at h1

theorem convex_isProb : Convex ℝ {w : ι →₀ ℝ | IsProb w} := by
  intro v hv w hw a b ha hb hab
  have hs : ∀ (c : ℝ) (u : ι →₀ ℝ), pair (c • u) (fun _ => 1) = c * pair u fun _ => 1 := by
    intro c u
    rw [pair, Finsupp.sum_smul_index' (by simp), pair, Finsupp.mul_sum]
    simp
  refine ⟨fun x => ?_, ?_⟩
  · simpa using add_nonneg (mul_nonneg ha (hv.nonneg x)) (mul_nonneg hb (hw.nonneg x))
  · rw [pair_add, hs, hs, hv.sum, hw.sum]
    simpa using hab

/-- The uniform probability vector on a finite set. -/
noncomputable def unif (s : Finset ι) : ι →₀ ℝ := ∑ x ∈ s, Finsupp.single x ((s.card : ℝ)⁻¹)

theorem unif_apply [DecidableEq ι] (s : Finset ι) (x : ι) :
    unif s x = if x ∈ s then (s.card : ℝ)⁻¹ else 0 := by
  simp [unif, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem pair_unif (s : Finset ι) (f : ι → ℝ) : pair (unif s) f = favg s f := by
  classical
  have : ∀ t : Finset ι, ∀ c : ℝ, pair (∑ x ∈ t, Finsupp.single x c) f = c * ∑ x ∈ t, f x := by
    intro t c
    induction t using Finset.induction_on with
    | empty => simp [pair]
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, pair_add, ih, mul_add, pair,
        Finsupp.sum_single_index (by simp)]
  rw [unif, this, favg, div_eq_inv_mul]

theorem isProb_unif {s : Finset ι} (hs : s.Nonempty) : IsProb (unif s) := by
  classical
  refine ⟨fun x => ?_, by rw [pair_unif, favg_one hs]⟩
  rw [unif_apply]
  split_ifs <;> positivity

theorem pair_sum {α : Type*} (s : Finset α) (w : α → ι →₀ ℝ) (f : ι → ℝ) :
    pair (∑ a ∈ s, w a) f = ∑ a ∈ s, pair (w a) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pair]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pair_add, ih]

theorem linear_eq_pair (L : (ι →₀ ℝ) →ₗ[ℝ] ℝ) (w : ι →₀ ℝ) :
    L w = pair w fun x => L (Finsupp.single x 1) := by
  conv_lhs => rw [← Finsupp.sum_single w]
  rw [Finsupp.sum, map_sum, pair, Finsupp.sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← smul_eq_mul, ← map_smul]
  simp

/-- A convex set at positive distance from the origin in the `ℓ¹`-norm is separated from the origin
by a bounded function. -/
theorem exists_separation {t : Set (ι →₀ ℝ)} (ht : Convex ℝ t) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ b ∈ t, ε ≤ n1 b) : ∃ L : (ι →₀ ℝ) →ₗ[ℝ] ℝ, ∃ c > 0, (∀ b ∈ t, c ≤ L b) ∧
      ∃ C, ∀ x, |L (Finsupp.single x 1)| ≤ C := by
  let _ : Norm (ι →₀ ℝ) := ⟨n1⟩
  have core : SeminormedSpace.Core ℝ (ι →₀ ℝ) :=
    { norm_nonneg := n1_nonneg, norm_smul := n1_smul, norm_triangle := n1_add_le }
  let _ : SeminormedAddCommGroup (ι →₀ ℝ) := .ofCore core
  let _ : NormedSpace ℝ (ι →₀ ℝ) := ⟨fun a b => (n1_smul a b).le⟩
  obtain ⟨L, u, hL, hLt⟩ := geometric_hahn_banach_open (convex_ball (0 : ι →₀ ℝ) ε)
    Metric.isOpen_ball ht (by
      rw [Set.disjoint_left]
      intro b hb hbt
      rw [mem_ball_zero_iff] at hb
      exact absurd hb (not_lt.2 (h b hbt)))
  refine ⟨L.toLinearMap, u, ?_, hLt, ‖L‖, fun x => ?_⟩
  · simpa using hL 0 (Metric.mem_ball_self hε)
  · refine (L.le_opNorm _).trans (le_of_eq ?_)
    change _ * n1 _ = _
    rw [n1_single]
    simp

end Norm

section Actions

variable {G X : Type*} [Group G] [MulAction G X]

/-- Almost invariant probability vectors give an invariant mean. -/
theorem hasInvMean_of_almost_invariant
    (h : ∀ (F : Finset G) (ε : ℝ), 0 < ε → ∃ w : X →₀ ℝ, IsProb w ∧
      ∀ g ∈ F, n1 (w.mapDomain (g • ·) - w) ≤ ε) : HasInvMean G X := by
  classical
  have h' := fun p : Finset G × ℕ => h p.1 (1 / ((p.2 : ℝ) + 1)) (by positivity)
  choose w hw hwF using h'
  let u : Ultrafilter (Finset G × ℕ) := Ultrafilter.of atTop
  refine ⟨Mean.ultralimit u fun p => (hw p).mean, fun g f hf => ?_⟩
  obtain ⟨C, hC⟩ := id hf
  have h1 := (Mean.ultralimit_tendsto u (fun p => (hw p).mean) (hf.comp (g • ·))).sub
    (Mean.ultralimit_tendsto u (fun p => (hw p).mean) hf)
  have h0 : Tendsto (fun p : Finset G × ℕ => 1 / ((p.2 : ℝ) + 1) * C) u (𝓝 0) := by
    have : Tendsto (fun p : Finset G × ℕ => p.2) atTop atTop := by
      rw [← prod_atTop_atTop_eq]
      exact tendsto_snd
    simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp this).mul_const C
      |>.mono_left (Ultrafilter.of_le _)
  have h2 : Tendsto (fun p : Finset G × ℕ => (hw p).mean.val (fun x => f (g • x)) -
      (hw p).mean.val f) u (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h0
    have : ∀ᶠ p : Finset G × ℕ in atTop, g ∈ p.1 :=
      (eventually_ge_atTop (({g} : Finset G), 0)).mono fun p hp => hp.1 (Finset.mem_singleton_self g)
    refine Ultrafilter.of_le _ (this.mono fun p hp => ?_)
    change |pair (w p) (fun x => f (g • x)) - pair (w p) f| ≤ _
    rw [← pair_mapDomain (w p) (g • ·) f, ← pair_sub]
    refine (pair_le hC).trans ?_
    exact mul_le_mul_of_nonneg_right (hwF p g hp) ((abs_nonneg _).trans (hC (hw p).nonempty.some))
  exact sub_eq_zero.1 (tendsto_nhds_unique h1 h2)

/-- The Day–Namioka theorem: an invariant mean gives almost invariant probability vectors, which can
be chosen to be invariant under a commensurated subgroup with finite orbits. -/
theorem exists_almost_invariant (h : HasInvMean G X) {S : Subgroup G} (hS : FinOrb S X)
    (hc : Commensurated S) (F : Finset G) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : X →₀ ℝ, IsProb w ∧ (∀ s ∈ S, ∀ x, w (s • x) = w x) ∧
      ∀ g ∈ F, n1 (w.mapDomain (g • ·) - w) ≤ ε := by
  classical
  obtain ⟨m, hm⟩ := h
  by_contra hcon
  push Not at hcon
  let v : (X →₀ ℝ) → G → X →₀ ℝ := fun w g => w.mapDomain (g • ·) - w
  let Φ : (X →₀ ℝ) →ₗ[ℝ] (G × X →₀ ℝ) :=
    ∑ g ∈ F, (Finsupp.lmapDomain ℝ ℝ (Prod.mk g)).comp
      (Finsupp.lmapDomain ℝ ℝ (g • ·) - LinearMap.id)
  have hΦ : ∀ w f, pair (Φ w) f = ∑ g ∈ F, pair (v w g) fun x => f (g, x) := by
    intro w f
    have : Φ w = ∑ g ∈ F, (v w g).mapDomain (Prod.mk g) := by
      simp [Φ, v, LinearMap.sum_apply]
    rw [this, pair_sum]
    exact Finset.sum_congr rfl fun g _ => pair_mapDomain _ _ _
  let P : Set (X →₀ ℝ) := {w | IsProb w ∧ ∀ s ∈ S, ∀ x, w (s • x) = w x}
  have hP : Convex ℝ P := by
    intro v hv w hw a b ha hb hab
    refine ⟨convex_isProb hv.1 hw.1 ha hb hab, fun s hs x => ?_⟩
    simp [hv.2 s hs x, hw.2 s hs x]
  obtain ⟨L, c, hc0, hL, C, hC⟩ := exists_separation (hP.linear_image Φ) hε (by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨g, hg, hgw⟩ := hcon w hw.1 hw.2
    refine hgw.le.trans ?_
    let f : G × X → ℝ := fun p => if p.1 = g then SignType.sign (v w g p.2) else 0
    have h1 : pair (Φ w) f = n1 (v w g) := by
      rw [hΦ, Finset.sum_eq_single_of_mem g hg]
      · simp only [pair, n1, f, ite_true]
        exact Finset.sum_congr rfl fun x _ => self_mul_sign _
      · intro g' _ hne
        simp [pair, f, hne]
    have h2 : ∀ p, |f p| ≤ 1 := by
      intro p
      simp only [f]
      split_ifs
      · rcases lt_trichotomy (v w g p.2) 0 with h | h | h <;> simp [h]
      · simp
    have := pair_le (w := Φ w) h2
    rw [h1, mul_one, abs_of_nonneg (n1_nonneg _)] at this
    exact this)
  let l : G → X → ℝ := fun g x => L (Finsupp.single (g, x) 1)
  have hl : ∀ g, Bdd (l g) := fun g => ⟨C, fun x => hC _⟩
  have hb : ∀ g, Bdd (oavg S fun x => l g (g • x)) := fun g => ((hl g).comp _).oavg S
  have key : ∀ x, c ≤ ∑ g ∈ F, (oavg S (fun x => l g (g • x)) x - oavg S (l g) x) := by
    intro x
    have hu : unif (orb S x) ∈ P := by
      refine ⟨isProb_unif ⟨x, self_mem_orb hS x⟩, fun s hs y => ?_⟩
      have : s • y ∈ orb S x ↔ y ∈ orb S x := by
        rw [mem_orb hS, mem_orb hS]
        constructor
        · rintro ⟨t, ht, h⟩
          exact ⟨s⁻¹ * t, S.mul_mem (S.inv_mem hs) ht, by rw [mul_smul, h, inv_smul_smul]⟩
        · rintro ⟨t, ht, h⟩
          exact ⟨s * t, S.mul_mem hs ht, by rw [mul_smul, h]⟩
      simp [unif_apply, this]
    have h1 := hL _ ⟨_, hu, rfl⟩
    rw [linear_eq_pair L, hΦ] at h1
    refine h1.trans (le_of_eq (Finset.sum_congr rfl fun g _ => ?_))
    simp only [v]
    rw [pair_sub, pair_mapDomain, pair_unif, pair_unif]
    rfl
  have h1 := m.mono (bdd_const c) (bdd_sum F fun g _ => (hb g).sub ((hl g).oavg S)) key
  rw [m.const, m.sum F fun g _ => (hb g).sub ((hl g).oavg S)] at h1
  rw [Finset.sum_eq_zero fun g _ => by
    rw [m.sub (hb g) ((hl g).oavg S), mean_oavg_smul hm (hl g) hS hc g, sub_self]] at h1
  exact absurd h1 (not_le.2 hc0)

end Actions

end AmenableNonElementaryGroup
