import Conjectures.BugeaudCantorSelfNormal.Reduce
import Mathlib.Topology.Algebra.Order.Field

/-!
# Separation of short words

For a fixed length `L` and all bases outside a countable set, the words of length `L` realized on
`[0, 1)` do not change in a neighbourhood of the base, and points of `[0, 1)` with three different
successive words of length `L` cannot be close to each other.
-/

open Set PisotRajchmanNormality Filter Topology

namespace BugeaudCantorSelfNormal

/-- The words of length `n` with letters at most `a`. -/
def allWords (a : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => Finset.image₂ List.cons (Finset.range (a + 1)) (allWords a n)

lemma digs_mem_allWords {b B : ℝ} (hb : 0 ≤ b) (hB : b ≤ B) (n : ℕ) :
    ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → digs b n x ∈ allWords ⌊B⌋₊ n := by
  induction n with
  | zero => intro x _; simp [digs, allWords]
  | succ n ih =>
    intro x hx
    refine Finset.mem_image₂.2 ⟨_, ?_, _, ih (greedy_mem b x), rfl⟩
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.floor_le_floor ((mul_le_of_le_one_right hb hx.2).trans hB)

lemma val_anti {b b' : ℝ} (hb : 0 < b) (h : b ≤ b') (v : List ℕ) : val b' v ≤ val b v := by
  induction v with
  | nil => exact le_rfl
  | cons a w ih =>
    have h1 : b'⁻¹ ≤ b⁻¹ := inv_anti₀ hb h
    have h2 := val_nonneg (hb.trans_le h).le w
    have h3 : 0 < b⁻¹ := by positivity
    simp only [val]; gcongr

lemma val_strictAnti {b b' : ℝ} (hb : 0 < b) (h : b < b') {v : List ℕ} (hv : 0 < val b v) :
    val b' v < val b v := by
  cases v with
  | nil => simp [val] at hv
  | cons a w =>
    simp only [val] at hv ⊢
    have h3 : 0 < b⁻¹ := by positivity
    have h4 : 0 < a + val b w := pos_of_mul_pos_right hv h3.le
    have h5 : 0 < b'⁻¹ := inv_pos.2 (hb.trans h)
    calc _ ≤ b'⁻¹ * (a + val b w) := by gcongr; exact val_anti hb h.le w
      _ < _ := by gcongr

/-- Only countably many bases give some word the value 1. -/
lemma countable_exceptional : {b : ℝ | 0 < b ∧ ∃ v, val b v = 1}.Countable := by
  have h : {b : ℝ | 0 < b ∧ ∃ v, val b v = 1} = ⋃ v : List ℕ, {b | 0 < b ∧ val b v = 1} := by
    ext; simp
  rw [h]
  refine countable_iUnion fun v => Set.Subsingleton.countable ?_
  rintro b ⟨hb, h1⟩ b' ⟨hb', h2⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h3 | h3
  · have := val_strictAnti hb h3 (by rw [h1]; exact one_pos : 0 < val b v); linarith
  · have := val_strictAnti hb' h3 (by rw [h2]; exact one_pos : 0 < val b' v); linarith

lemma continuousAt_val {b : ℝ} (hb : 0 < b) (v : List ℕ) : ContinuousAt (fun b => val b v) b := by
  induction v with
  | nil => exact continuousAt_const
  | cons a w ih =>
    exact (continuousAt_inv₀ hb.ne').mul (continuousAt_const.add ih)

/-- The words of length `L` realized on `[0, 1)`. -/
def Adm (L : ℕ) (b : ℝ) : Set (List ℕ) := {w | ∃ x ∈ Ico (0 : ℝ) 1, digs b L x = w}

/-- Points of `[0, 1)` with three successively larger words of length `L`, for bases in `S`, span
a length of at least `γ`. -/
def Gap (L : ℕ) (γ : ℝ) (S : Set ℝ) : Prop :=
  ∀ b₁ ∈ S, ∀ b₂ ∈ S, ∀ b₃ ∈ S, ∀ x₁ ∈ Ico (0 : ℝ) 1, ∀ x₂ ∈ Ico (0 : ℝ) 1, ∀ x₃ ∈ Ico (0 : ℝ) 1,
    digs b₁ L x₁ < digs b₂ L x₂ → digs b₂ L x₂ < digs b₃ L x₃ → γ ≤ x₃ - x₁

lemma digs_val_self {b : ℝ} (hb : 1 < b) : ∀ {w : List ℕ}, (∀ i, val b (w.drop i) < 1) →
    digs b w.length (val b w) = w := by
  intro w
  induction w with
  | nil => intro _; rfl
  | cons a w ih =>
    intro h
    have h1 : val b w < 1 := h 1
    rw [List.length_cons, val, digs_cons hb _ _ ⟨val_nonneg (by linarith) _, h1⟩,
      ih fun i => h (i + 1)]

lemma mem_Adm_iff {b : ℝ} (hb : 1 < b) {L : ℕ} {w : List ℕ} :
    w ∈ Adm L b ↔ w.length = L ∧ ∀ i, val b (w.drop i) < 1 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨length_digs _ _ _, fun i => ?_⟩
    rcases le_or_gt i L with hi | hi
    · rw [drop_digs b hi]
      have h1 := iterate_mem_Ico (b := b) hx i
      exact (val_digs_le hb _ (Ico_subset_Icc_self h1)).trans_lt h1.2
    · rw [List.drop_eq_nil_of_le (by simpa using hi.le)]; simp [val]
  · rintro ⟨rfl, h⟩
    exact ⟨val b w, ⟨val_nonneg (by linarith) _, h 0⟩, digs_val_self hb h⟩

lemma val_lt_of_lt {b : ℝ} (hb : 1 < b) {L : ℕ} {w x : List ℕ} (hw : w ∈ Adm L b) (hx : x ∈ Adm L b)
    (h : w < x) : val b w < val b x := by
  obtain ⟨y, hy, rfl⟩ := hw
  obtain ⟨z, hz, rfl⟩ := hx
  by_contra hc
  have h1 := digs_mono (by linarith : 0 ≤ b) le_rfl L (val_nonneg (by linarith) _) (not_lt.1 hc)
  rw [digs_val hb L (Ico_subset_Icc_self hy), digs_val hb L (Ico_subset_Icc_self hz)] at h1
  exact absurd h (not_lt.2 h1)

/-- The separation property for bases with the same realized words and close values. -/
lemma exists_gap {b₀ : ℝ} (hb₀ : 1 < b₀) (L : ℕ) : ∃ γ > 0, ∀ S : Set ℝ,
    (∀ b ∈ S, 1 < b ∧ Adm L b = Adm L b₀ ∧ ∀ w ∈ Adm L b₀, |val b w - val b₀ w| ≤ γ / 4) →
      Gap L (γ / 2) S := by
  classical
  have hfin : (Adm L b₀).Finite := (allWords ⌊b₀⌋₊ L).finite_toSet.subset (by
    rintro _ ⟨x, hx, rfl⟩
    exact digs_mem_allWords (by linarith) le_rfl L (Ico_subset_Icc_self hx))
  obtain ⟨γ, hγ, h⟩ : ∃ γ > 0, ∀ w ∈ Adm L b₀, ∀ x ∈ Adm L b₀, w < x →
      γ ≤ val b₀ x - val b₀ w := by
    set P := (hfin.toFinset ×ˢ hfin.toFinset).filter fun q => q.1 < q.2 with hP
    rcases P.eq_empty_or_nonempty with h0 | h0
    · refine ⟨1, one_pos, fun w hw x hx hwx => ?_⟩
      have : (w, x) ∈ P := by simp [hP, hw, hx, hwx]
      simp [h0] at this
    · obtain ⟨q, hq, hmin⟩ := P.exists_min_image (fun q => val b₀ q.2 - val b₀ q.1) h0
      simp only [hP, Finset.mem_filter, Finset.mem_product, Finite.mem_toFinset] at hq
      refine ⟨_, sub_pos.2 (val_lt_of_lt hb₀ hq.1.1 hq.1.2 hq.2), fun w hw x hx hwx => ?_⟩
      exact hmin (w, x) (by simp [hP, hw, hx, hwx])
  refine ⟨γ, hγ, fun S hS b₁ h₁ b₂ h₂ b₃ h₃ x₁ hx₁ x₂ hx₂ x₃ hx₃ h12 h23 => ?_⟩
  obtain ⟨hb1, hA1, hv1⟩ := hS b₁ h₁
  obtain ⟨hb2, hA2, -⟩ := hS b₂ h₂
  obtain ⟨hb3, hA3, hv3⟩ := hS b₃ h₃
  have hw2 : digs b₂ L x₂ ∈ Adm L b₀ := hA2 ▸ ⟨x₂, hx₂, rfl⟩
  have hw3 : digs b₃ L x₃ ∈ Adm L b₀ := hA3 ▸ ⟨x₃, hx₃, rfl⟩
  have e1 := h _ hw2 _ hw3 h23
  have e2 := (abs_le.1 (hv1 _ hw2)).2
  have e3 := (abs_le.1 (hv3 _ hw3)).1
  have e4 := val_digs_le hb3 L (Ico_subset_Icc_self hx₃)
  have e5 : x₁ < val b₁ (digs b₂ L x₂) := by
    by_contra hc
    obtain ⟨z, hz, hz2⟩ : digs b₂ L x₂ ∈ Adm L b₁ := hA1 ▸ hw2
    have h6 := digs_mono (by linarith : 0 ≤ b₁) le_rfl L (val_nonneg (by linarith) _) (not_lt.1 hc)
    rw [← hz2, digs_val hb1 L (Ico_subset_Icc_self hz), hz2] at h6
    exact absurd h12 (not_lt.2 h6)
  linarith

/-- The separation property for a single base. -/
lemma gap_singleton {b₀ : ℝ} (hb₀ : 1 < b₀) (L : ℕ) : ∃ γ > 0, Gap L γ {b₀} := by
  obtain ⟨γ, hγ, h⟩ := exists_gap hb₀ L
  refine ⟨γ / 2, by positivity, h _ fun b hb => ?_⟩
  rw [mem_singleton_iff] at hb
  subst hb
  exact ⟨hb₀, rfl, fun w _ => by simp; positivity⟩

/-- The separation property in a neighbourhood of a base for which no word has the value 1. -/
lemma gap_nhds {b₀ : ℝ} (hb₀ : 1 < b₀) (h1 : ∀ v, val b₀ v ≠ 1) (L : ℕ) :
    ∃ γ > 0, ∃ U ∈ 𝓝 b₀, Gap L γ U := by
  have hb0 : 0 < b₀ := by linarith
  obtain ⟨γ, hγ, h⟩ := exists_gap hb₀ L
  set W := allWords ⌊b₀ + 1⌋₊ L with hW
  have e1 : ∀ᶠ b in 𝓝 b₀, ∀ w ∈ W, ∀ i ∈ Finset.range (L + 1),
      (val b (w.drop i) < 1 ↔ val b₀ (w.drop i) < 1) := by
    rw [Filter.eventually_all_finset]
    intro w _
    rw [Filter.eventually_all_finset]
    intro i _
    have hc := (continuousAt_val hb0 (w.drop i)).tendsto
    rcases lt_or_gt_of_ne (h1 (w.drop i)) with h2 | h2
    · filter_upwards [hc.eventually (gt_mem_nhds h2)] with b hb
      exact iff_of_true hb h2
    · filter_upwards [hc.eventually (lt_mem_nhds h2)] with b hb
      exact iff_of_false (not_lt.2 (le_of_lt hb)) (not_lt.2 h2.le)
  have e2 : ∀ᶠ b in 𝓝 b₀, ∀ w ∈ W, |val b w - val b₀ w| ≤ γ / 4 := by
    rw [Filter.eventually_all_finset]
    intro w _
    have hc := Metric.tendsto_nhds.1 (continuousAt_val hb0 w).tendsto (γ / 4) (by positivity)
    filter_upwards [hc] with b hb
    rw [← Real.dist_eq]; exact hb.le
  have e3 : ∀ᶠ b in 𝓝 b₀, 1 < b ∧ b < b₀ + 1 :=
    (lt_mem_nhds hb₀).and (gt_mem_nhds (by linarith))
  refine ⟨γ / 2, by positivity, _, e1.and (e2.and e3), h _ ?_⟩
  rintro b ⟨h2, h3, h4, h5⟩
  have hsub : ∀ {b}, 1 < b → b < b₀ + 1 → ∀ w ∈ Adm L b, w ∈ W := by
    rintro b hb hb' _ ⟨x, hx, rfl⟩
    exact digs_mem_allWords (by linarith) hb'.le L (Ico_subset_Icc_self hx)
  have key : ∀ w ∈ W, w.length = L → ((∀ i, val b (w.drop i) < 1) ↔ ∀ i, val b₀ (w.drop i) < 1) := by
    intro w hw hl
    refine forall_congr' fun i => ?_
    rcases le_or_gt i L with hi | hi
    · exact h2 w hw i (Finset.mem_range.2 (by omega))
    · rw [List.drop_eq_nil_of_le (by omega)]; simp [val]
  refine ⟨h4, ?_, fun w hw => h3 w (hsub hb₀ (by linarith) w hw)⟩
  ext w
  constructor
  · intro hw
    have hw' := (mem_Adm_iff h4).1 hw
    exact (mem_Adm_iff hb₀).2 ⟨hw'.1, (key w (hsub h4 h5 w hw) hw'.1).1 hw'.2⟩
  · intro hw
    have hw' := (mem_Adm_iff hb₀).1 hw
    exact (mem_Adm_iff h4).2 ⟨hw'.1, (key w (hsub hb₀ (by linarith) w hw) hw'.1).2 hw'.2⟩

lemma Gap.mono {L : ℕ} {γ : ℝ} {S S' : Set ℝ} (h : Gap L γ S) (hS : S' ⊆ S) : Gap L γ S' :=
  fun b₁ h₁ b₂ h₂ b₃ h₃ => h b₁ (hS h₁) b₂ (hS h₂) b₃ (hS h₃)

end BugeaudCantorSelfNormal
