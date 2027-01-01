import Conjectures.PlanarShortWindows.Cover

/-! # An independent walk covers the range with the predicted probability at most -/

open MeasureTheory Set Filter
open scoped Topology Real

namespace PlanarShortWindows

variable {ι : Type*} {l : Filter ι}

lemma dep_Cov (w : ℕ) (z : Site) (t : ℕ) : Dep t (· ∈ Cov w z t) := by
  intro ω ω' h
  refine propext (forall₂_congr fun y _ => ?_)
  refine exists_congr fun j => and_congr_right fun hj => ?_
  rw [show pos ω j = pos ω' j from (dep_pos j).mono hj ω ω' h]

/-- The centres of the disks. -/
def ctr (w a : ℕ) : Site := (4 * w * (a + 1), 0)

lemma nm_axis (a : ℤ) : nm (a, 0) = |(a : ℝ)| := by simp [nm, Real.sqrt_sq_eq_abs]

lemma nm_ctr (w a : ℕ) : nm (ctr w a) = 4 * w * (a + 1) := by
  rw [ctr, nm_axis]; push_cast; exact abs_of_nonneg (by positivity)

lemma nm_ctr_sub (w : ℕ) {a b : ℕ} (h : a ≠ b) : 4 * (w : ℝ) ≤ nm (ctr w a - ctr w b) := by
  have h1 : ctr w a - ctr w b = (4 * w * ((a : ℤ) - b), 0) := by
    simp only [ctr, Prod.mk_sub_mk, sub_zero]; congr 1; ring
  rw [h1, nm_axis]; push_cast
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * w)]
  refine le_mul_of_one_le_right (by positivity) ?_
  have : (1 : ℤ) ≤ |(a : ℤ) - b| := Int.one_le_abs (by omega)
  exact_mod_cast this

/-- A lower bound for the probability that the future walk meets a set with one site in each disk. -/
noncomputable def meet (M w m : ℕ) (U : ℝ) : ℝ :=
  (M * (al (U / 2) - C₀) - M * (al ((4 * M + 1) * w) + C₀)) /
    (M * (al (U / 2) - C₀) - (M - 1) * (al w - C₀)) - (U + 1) ^ 2 / m

lemma meet_le {M w m : ℕ} (hM : 1 ≤ M) (hw : 1 ≤ w) (hm : 0 < m) {U : ℝ} (hU : 2 * ((4 * M + 1) * w) ≤ U)
    (hp : (M - 1 : ℝ) * (al w - C₀) < M * (al (U / 2) - C₀)) {y : Fin M → Site}
    (hy : ∀ a, nm (y a - ctr w a) ≤ w) :
    meet M w m U ≤ Pr {η | ∃ i ≤ m, ∃ a, pos η i = y a} := by
  classical
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  -- distances
  have hsep : ∀ a b, a ≠ b → (w : ℝ) ≤ nm (y a - y b) := by
    intro a b hab
    have h1 := nm_ctr_sub w (fun h => hab (Fin.ext h) : (a : ℕ) ≠ b)
    have h2 := hy a; have h3 := hy b
    have h4 : ctr w a - ctr w b = (ctr w a - y a) + (y a - y b) + (y b - ctr w b) := by abel
    have h5 := (nm_add_le (ctr w a - y a + (y a - y b)) (y b - ctr w b)).trans
      (add_le_add_left (nm_add_le _ _) _)
    rw [← h4, nm_sub_comm (ctr w a) (y a)] at h5; linarith
  have hlo : ∀ a, (w : ℝ) ≤ nm (y a) := by
    intro a
    have h1 := nm_sub_ge (ctr w a) (ctr w a - y a)
    rw [sub_sub_cancel, nm_sub_comm, nm_ctr] at h1
    have h2 := hy a
    have h3 : (4 : ℝ) * w ≤ 4 * w * ((a : ℕ) + 1) := le_mul_of_one_le_right (by positivity) (by
      have : (0 : ℝ) ≤ (a : ℕ) := Nat.cast_nonneg _
      linarith)
    linarith
  have hhi : ∀ a, nm (y a) ≤ (4 * M + 1) * w := by
    intro a
    have h1 := nm_add_le (y a - ctr w a) (ctr w a)
    rw [sub_add_cancel, nm_ctr] at h1
    have h2 := hy a
    have h3 : ((a : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast a.2
    have h4 : 4 * (w : ℝ) * ((a : ℕ) + 1) ≤ 4 * w * M := by gcongr
    linarith
  have hinj : Function.Injective y := fun a b h => by
    by_contra hab
    have := hsep a b hab
    rw [h, sub_self, nm_zero] at this; linarith
  let A : Finset Site := Finset.univ.image y
  have hsum : ∀ f : Site → ℝ, ∑ z ∈ A, f z = ∑ a, f (y a) := fun f => Finset.sum_image fun a _ b _ h => hinj h
  have hw0 : 0 ≤ (4 * (M : ℝ) + 1) * w := by positivity
  have h1 := hit_by (w := U) (m₁ := (M - 1) * (al w - C₀)) (m₂ := M * (al (U / 2) - C₀)) (by linarith) A hp
    (by
      intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hx
      rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), sub_self, pk_zero, zero_add]
      have h2 : ∀ b ∈ Finset.univ.erase a, al w - C₀ ≤ pk (y a - y b) := fun b hb =>
        pk_ge hw' (hsep a b (Finset.ne_of_mem_erase hb).symm)
      have h3 := Finset.sum_le_sum h2
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub hM, Nat.cast_one] at h3
      exact h3)
    (by
      intro x hx _
      rw [hsum]
      have h2 : ∀ b ∈ (Finset.univ : Finset (Fin M)), al (U / 2) - C₀ ≤ pk (x - y b) := fun b _ => by
        have h5 : (1 : ℝ) ≤ (4 * M + 1) * w := by nlinarith
        refine pk_ge (by linarith) ?_
        linarith [nm_sub_ge x (y b), hhi b]
      have h3 := Finset.sum_le_sum h2
      rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3) hm
  have h4 : ∑ z ∈ A, pk z ≤ M * (al ((4 * M + 1) * w) + C₀) := by
    rw [hsum]
    have h2 : ∀ b ∈ (Finset.univ : Finset (Fin M)), pk (y b) ≤ al ((4 * M + 1) * w) + C₀ := fun b _ =>
      pk_le (hw'.trans (hlo b)) (hhi b)
    have h3 := Finset.sum_le_sum h2
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  refine le_trans ?_ (h1.trans (Pr_mono ?_))
  · rw [meet]
    have h5 : 0 < M * (al (U / 2) - C₀) - (M - 1) * (al w - C₀) := by linarith
    gcongr
  · rintro η ⟨i, hi, h⟩
    obtain ⟨a, _, ha⟩ := Finset.mem_image.1 h
    exact ⟨i, hi, a, ha.symm⟩

/-- Coverage of the range, in terms of coverage of disks. -/
lemma cover_split {M w m t : ℕ} {g : ℝ}
    (h : ∀ y : Fin M → Site, (∀ a, nm (y a - ctr w a) ≤ w) → g ≤ Pr {η | ∃ i ≤ m, ∃ a, pos η i = y a}) :
    PP {p | unv (rng m p.1) t p.2 = ∅} ≤ (1 - g) + (Pr (Cov ((4 * M + 1) * w) 0 t) +
      ∑ a : Fin M, (Pr (Cov w (ctr w a) t) - Pr (Cov ((4 * M + 1) * w) 0 t))) := by
  classical
  have hsub : ∀ a : Fin M, Cov ((4 * M + 1) * w) 0 t ⊆ Cov w (ctr w a) t := by
    intro a ω hω y hy
    refine hω y ?_
    rw [sub_zero]
    have h1 := nm_add_le (y - ctr w a) (ctr w a)
    rw [sub_add_cancel, nm_ctr] at h1
    have h3 : ((a : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast a.2
    have h4 : 4 * (w : ℝ) * ((a : ℕ) + 1) ≤ 4 * w * M := by gcongr
    push_cast; linarith
  have hmC : ∀ a : Fin M, MeasurableSet (Cov w (ctr w a) t) := fun a => (dep_Cov _ _ _).measurableSet
  have hmB : MeasurableSet (Cov ((4 * M + 1) * w) 0 t) := (dep_Cov _ _ _).measurableSet
  set B : Set Steps := {ω | ∃ a : Fin M, ω ∈ Cov w (ctr w a) t} with hB
  have hBm : MeasurableSet B := by
    rw [show B = ⋃ a : Fin M, Cov w (ctr w a) t by ext; simp [hB]]; exact MeasurableSet.iUnion hmC
  have hPB : Pr B ≤ Pr (Cov ((4 * M + 1) * w) 0 t) +
      ∑ a : Fin M, (Pr (Cov w (ctr w a) t) - Pr (Cov ((4 * M + 1) * w) 0 t)) := by
    refine (Pr_mono (B := Cov ((4 * M + 1) * w) 0 t ∪
      ⋃ a ∈ (Finset.univ : Finset (Fin M)), (Cov w (ctr w a) t \ Cov ((4 * M + 1) * w) 0 t)) ?_).trans
      ((Pr_union _ _).trans (add_le_add_right ((Pr_biUnion _ _).trans (Finset.sum_le_sum fun a _ => ?_)) _))
    · rintro ω ⟨a, ha⟩
      by_cases h1 : ω ∈ Cov ((4 * M + 1) * w) 0 t
      · exact Or.inl h1
      · exact Or.inr (mem_biUnion (Finset.mem_univ a) ⟨ha, h1⟩)
    · exact (measureReal_sdiff (hsub a) hmB).le
  have hmD : MeasurableSet {p : Steps × Steps | unv (rng m p.1) t p.2 = ∅} :=
    meas_joint m (Q := fun V ω => unv V t ω = ∅) fun V => ((dep_unv V t).comp fun T => T = ∅).measurableSet
  have h7 : g ≤ 1 := (h (fun a => ctr w a) fun a => by simp).trans (Pr_le_one _)
  rw [PP_past hmD]
  have hle : ∀ ω, Pr {η | (η, ω) ∈ {p : Steps × Steps | unv (rng m p.1) t p.2 = ∅}} ≤
      (1 - g) + B.indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    by_cases hω : ω ∈ B
    · rw [indicator_of_mem hω]
      have h1 := Pr_le_one {η | (η, ω) ∈ {p : Steps × Steps | unv (rng m p.1) t p.2 = ∅}}
      linarith
    · rw [indicator_of_notMem hω]
      have h1 : ∀ a : Fin M, ∃ y, nm (y - ctr w a) ≤ w ∧ ∀ j ≤ t, pos ω j ≠ y := by
        intro a
        by_contra hc; push Not at hc
        exact hω ⟨a, hc⟩
      choose y hy1 hy2 using h1
      have h2 := h y hy1
      have hm2 : MeasurableSet {η : Steps | ∃ i ≤ m, ∃ a, pos η i = y a} := by
        have : Dep m fun η => ∃ i ≤ m, ∃ a, pos η i = y a := by
          intro η η' h
          refine propext (exists_congr fun j => and_congr_right fun hj => ?_)
          rw [show pos η j = pos η' j from (dep_pos j).mono hj η η' h]
        exact this.measurableSet
      have h3 := Pr_compl hm2
      have h4 : Pr {η | (η, ω) ∈ {p : Steps × Steps | unv (rng m p.1) t p.2 = ∅}} ≤
          Pr {η : Steps | ∃ i ≤ m, ∃ a, pos η i = y a}ᶜ := by
        refine Pr_mono fun η hη => ?_
        rintro ⟨i, hi, a, ha⟩
        have h5 : y a ∈ unv (rng m η) t ω :=
          Finset.mem_filter.2 ⟨mem_rng.2 ⟨i, hi, ha⟩, hy2 a⟩
        rw [show unv (rng m η) t ω = ∅ from hη] at h5
        simp at h5
      linarith
  have hi : Integrable (fun ω => (1 - g) + B.indicator (fun _ => (1 : ℝ)) ω) W :=
    (integrable_const (1 - g)).add ((integrable_const (1 : ℝ)).indicator hBm)
  have h0 := integral_mono (μ := W) (by
      refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ω => ?_)
      · exact ((measurable_measure_prodMk_right hmD).ennreal_toReal).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (Pr_nonneg _)]; exact Pr_le_one _) hi hle
  rw [integral_add (integrable_const _) ((integrable_const (1 : ℝ)).indicator hBm), ← Pr_eq_integral hBm] at h0
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h0
  linarith

end PlanarShortWindows
