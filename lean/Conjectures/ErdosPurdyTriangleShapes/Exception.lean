import Conjectures.ErdosPurdyTriangleShapes.FiniteSizes
import Conjectures.ErdosPurdyTriangleShapes.UnevenLevels

/-!
# The divisor condition

An isosceles configuration can reach the equilateral maximum only for `n = 12 k + J` with
`1 ≤ |J| ≤ 3`, and its level groups then have order `4 b` for a proper divisor `b ≥ 2` of `k`.
-/

namespace ErdosPurdyTriangleShapes

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

/-- The total for an isosceles configuration. -/
noncomputable def unevenTotal (α β Δ : Real.Angle) (F : Fin 3 → Finset Real.Angle) : ℕ :=
  unevenMain α F (sh β (F 2)) + ∑ i, ctr Δ (F i)

lemma eps_le_level {α Δ : Real.Angle} {F : Fin 3 → Finset Real.Angle} {L : ℕ}
    (h : LevelData α Δ F L) {i : Fin 3} (hi : i ≠ 2) :
    eps #(F i) ≤ defect qt (F i) ∧ eps #(F i) ≤ defect α (F i) := by
  rcases h.levels i hi with ⟨h1, h2, h3⟩ | ⟨h1, h2, -⟩
  · have : eps #(F i) = 0 := by unfold eps; rw [ite_eq_left (h.four.trans h3)]
    omega
  · have := eps_bounds #(F i); omega

/-- Without excess the sizes are near multiples of the level order. -/
lemma near_multiple {α Δ : Real.Angle} {F : Fin 3 → Finset Real.Angle} {L : ℕ}
    (h : LevelData α Δ F L) {i : Fin 3} (hi : i ≠ 2)
    (h0 : (defect qt (F i) + defect α (F i) : ℤ) = 2 * eps #(F i)) :
    ∃ s : ℤ, -1 ≤ s ∧ s ≤ 1 ∧ (s = 0 ↔ 4 ∣ #(F i)) ∧ (L : ℤ) ∣ #(F i) - s := by
  have b := eps_bounds #(F i)
  rcases h.levels i hi with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact ⟨0, by norm_num, by norm_num, ⟨fun _ => h.four.trans h3, fun _ => rfl⟩, by
      rw [sub_zero]; exact_mod_cast h3⟩
  · have hn : ¬ 4 ∣ #(F i) := fun h4 => by
      unfold eps at h0; rw [ite_eq_left h4] at h0; omega
    rcases h3 (by omega) (by omega) with h4 | h4
    · exact ⟨1, by norm_num, by norm_num, ⟨fun h => absurd h one_ne_zero, fun h => absurd h hn⟩, h4⟩
    · exact ⟨-1, by norm_num, by norm_num, ⟨fun h => absurd h (by norm_num), fun h => absurd h hn⟩,
        by rwa [sub_neg_eq_add]⟩

/-- Equality in the bound for isosceles configurations. -/
structure WinData (α β Δ : Real.Angle) (F : Fin 3 → Finset Real.Angle) (L : ℕ) (m J : ℤ) :
    Prop where
  path : defect β (F 2) = 1
  sizes : ((#(F 0) : ℤ) = m ∧ (#(F 1) : ℤ) = m + sg J) ∨
    ((#(F 0) : ℤ) = m + sg J ∧ (#(F 1) : ℤ) = m)
  quarter : ∀ i : Fin 3, i ≠ 2 → defect qt (F i) = eps #(F i)
  chord : ∀ i : Fin 3, i ≠ 2 → defect α (F i) = eps #(F i)
  column : ∀ i : Fin 3, i ≠ 2 → ctr Δ (F i) + 2 * L = #(F i)

lemma winData_of {α β Δ : Real.Angle} {F : Fin 3 → Finset Real.Angle} {L : ℕ} {m J x y : ℤ}
    (hβ : defect β (F 2) = 1) (k0 : (#(F 0) : ℤ) = m + x) (k1 : (#(F 1) : ℤ) = m + y)
    (w : (x = 0 ∧ y = sg J) ∨ (x = sg J ∧ y = 0))
    (d0 : eps #(F 0) ≤ defect qt (F 0) ∧ eps #(F 0) ≤ defect α (F 0))
    (d1 : eps #(F 1) ≤ defect qt (F 1) ∧ eps #(F 1) ≤ defect α (F 1))
    (hd : (defect α (F 0) : ℤ) + defect qt (F 0) + defect α (F 1) + defect qt (F 1) -
      2 * eps #(F 0) - 2 * eps #(F 1) = 0)
    (hc : ctr Δ (F 0) + 2 * L ≤ #(F 0) ∧ ctr Δ (F 1) + 2 * L ≤ #(F 1))
    (w2 : 2 * m + x + y - 4 * L ≤ (ctr Δ (F 0) : ℤ) + ctr Δ (F 1)) :
    WinData α β Δ F L m J := by
  have two : ∀ i : Fin 3, i ≠ 2 → i = 0 ∨ i = 1 := by decide
  refine ⟨hβ, ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rcases w with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · left; rw [k0, k1, e0, e1]; simp
    · right; rw [k0, k1, e0, e1]; simp
  · rcases two i hi with rfl | rfl <;> omega
  · rcases two i hi with rfl | rfl <;> omega
  · rcases two i hi with rfl | rfl <;> omega

theorem uneven_bound {α β Δ : Real.Angle} (ha : Angs α β Δ) {F : Fin 3 → Finset Real.Angle}
    (hs : Even3 F) {n : ℕ} (hn : #(F 0) + #(F 1) + #(F 2) = n) (hbig : 1000000 ≤ n) {k J : ℤ}
    (hk : (n : ℤ) = 12 * k + J) (hJ : -6 ≤ J ∧ J ≤ 6)
    (h : regularScore n (balanced 3 n) ≤ unevenTotal α β Δ F) :
    J ≠ 0 ∧ -3 ≤ J ∧ J ≤ 3 ∧ ∃ L : ℕ, L = Nat.card (lev qt α) ∧ (L : ℤ) ∣ 4 * k ∧ 4 ∣ L ∧ 8 ≤ L ∧
      (2 * L : ℤ) ≤ 4 * k + 1 ∧
      (unevenTotal α β Δ F : ℤ) ≤ base (4 * k) J + tt3 J - 4 * L ∧
      (base (4 * k) J + tt3 J - 4 * L ≤ unevenTotal α β Δ F → WinData α β Δ F L (4 * k) J) := by
  have hsumF : ∑ i, #(F i) = n := by rw [Fin.sum_univ_three]; exact hn
  have hbest : Best 1 n (balanced 3 n) :=
    (best_iff (by norm_num) le_rfl (by omega)).2 ⟨Equiv.refl _, rfl⟩
  have hvec : ![#(F 0), #(F 1), #(F 2)] = fun i => #(F i) := by
    funext i; fin_cases i <;> rfl
  have hle : regularScore n (fun i => #(F i)) ≤ regularScore n (balanced 3 n) := by
    have h1 := six_regular hsumF
    have h2 := six_regular hbest.1
    have h3 := hbest.2 _ hsumF
    have : (6 * regularScore n (fun i => #(F i)) : ℤ) ≤ 6 * regularScore n (balanced 3 n) := by
      rw [h1, h2]; linarith
    omega
  obtain ⟨hl, hβ, hD⟩ := exists_levels ha hs (by rw [hn, hvec]; exact hle.trans h)
  set L := Nat.card (lev qt α) with hL
  -- deviations
  set m : ℤ := 4 * k with hm
  set b : Fin 3 → ℤ := fun i => #(F i) - m with hbdef
  have hub : ∀ i, (#(F i) : ℤ) = m + b i := fun i => by rw [hbdef]; ring
  have hsum : b 0 + b 1 + b 2 = J := by
    have h1 : (#(F 0) : ℤ) + #(F 1) + #(F 2) = n := by exact_mod_cast hn
    rw [hub, hub, hub] at h1; linarith
  -- lower bound
  have hlow : base m J + cf (bZ J) * m + kf (bZ J) + (m - 10) ≤ unevenTotal α β Δ F := by
    have h1 := six_regular hbest.1
    have h2 := score_six hk (balanced_cast hk) (bZ_sum hJ) 1
    rw [← hm] at h2
    have h3 : (regularScore n (balanced 3 n) : ℤ) ≤ unevenTotal α β Δ F := by exact_mod_cast h
    have e : ∀ x, x - 8 ≤ 3 * iE x := fun x => by unfold iE; omega
    have e0 := e (m + bZ J 0)
    have e1 := e (m + bZ J 1)
    have e2 := e (m + bZ J 2)
    have e3 := bZ_sum hJ
    omega
  have hlow' : 3 * (base m J + cf (bZ J) * m + kf (bZ J)) + (3 * m + J - 24) ≤
      3 * unevenTotal α β Δ F := by
    have h1 := six_regular hbest.1
    have h2 := score_six hk (balanced_cast hk) (bZ_sum hJ) 1
    rw [← hm] at h2
    have h3 : (regularScore n (balanced 3 n) : ℤ) ≤ unevenTotal α β Δ F := by exact_mod_cast h
    have e : ∀ x, x - 8 ≤ 3 * iE x := fun x => by unfold iE; omega
    have e0 := e (m + bZ J 0)
    have e1 := e (m + bZ J 1)
    have e2 := e (m + bZ J 2)
    have e3 := bZ_sum hJ
    omega
  -- the exact total
  set p0 : ℤ := ((defect qt (F 0) : ℕ) : ℤ) with hp0def
  set q0 : ℤ := ((defect α (F 0) : ℕ) : ℤ) with hq0def
  set p1 : ℤ := ((defect qt (F 1) : ℕ) : ℤ) with hp1def
  set q1 : ℤ := ((defect α (F 1) : ℕ) : ℤ) with hq1def
  set c0 : ℤ := ((ctr Δ (F 0) : ℕ) : ℤ) with hc0def
  set c1 : ℤ := ((ctr Δ (F 1) : ℕ) : ℤ) with hc1def
  set M : ℤ := base m J + (b 0 * b 1 + b 0 * b 2 + b 1 * b 2) * m +
    2 * (b 0 * b 1 + b 0 * b 2 + b 1 * b 2) + b 0 * b 1 * b 2 with hM
  have htot : (unevenTotal α β Δ F : ℤ) = M - (q0 * (m + b 1) + p0 * (m + b 2) +
      q1 * (m + b 0) + p1 * (m + b 2) + (2 * m + b 0 + b 1)) + c0 + c1 := by
    have e1 : (sh α (F 0) : ℤ) = m + b 0 - q0 := by
      have := sh_add_defect α (F 0); have := hub 0; omega
    have e2 : (sh α (F 1) : ℤ) = m + b 1 - q1 := by
      have := sh_add_defect α (F 1); have := hub 1; omega
    have e3 : (sh qt (F 0) : ℤ) = m + b 0 - p0 := by
      have := sh_add_defect qt (F 0); have := hub 0; omega
    have e4 : (sh qt (F 1) : ℤ) = m + b 1 - p1 := by
      have := sh_add_defect qt (F 1); have := hub 1; omega
    have e5 : (sh β (F 2) : ℤ) = m + b 2 - 1 := by
      have := sh_add_defect β (F 2); have := hub 2; omega
    unfold unevenTotal unevenMain
    rw [Fin.sum_univ_three, hD.none]
    push_cast
    rw [e1, e2, e3, e4, e5, hub, hub, hub, hM, ← hsum]
    unfold base
    ring
  have d0 := eps_le_level hD (i := 0) (by decide)
  have d1 := eps_le_level hD (i := 1) (by decide)
  have ε0 := eps_bounds #(F 0)
  have ε1 := eps_bounds #(F 1)
  have cb0 : c0 ≤ m + b 0 := by rw [← hub 0]; exact Nat.cast_le.2 (ctr_le Δ (F 0))
  have cb1 : c1 ≤ m + b 1 := by rw [← hub 1]; exact Nat.cast_le.2 (ctr_le Δ (F 1))
  have hsz := hs.2
  rw [hn] at hsz
  have hpos : ∀ i, 0 ≤ m + b i := fun i => by rw [← hub i]; exact Nat.cast_nonneg _
  have hq0 : 0 ≤ q0 := Nat.cast_nonneg _
  have hq1 : 0 ≤ q1 := Nat.cast_nonneg _
  have hp0 : 0 ≤ p0 := Nat.cast_nonneg _
  have hp1 : 0 ≤ p1 := Nat.cast_nonneg _
  have hb : ∀ i, -6 ≤ b i ∧ b i ≤ 6 := by
    refine quad_bound (m := m) (J := J) (by omega) hJ hsum (fun i => ?_) ?_
    · have h1 := hsz i
      have h2 := hub i
      rw [abs_le]; constructor <;> omega
    · have a1 := mul_nonneg hq0 (hpos 1)
      have a2 := mul_nonneg hp0 (hpos 2)
      have a3 := mul_nonneg hq1 (hpos 0)
      have a4 := mul_nonneg hp1 (hpos 2)
      have a5 := kf_bound (bZ_bound hJ)
      have a6 : -2 * m ≤ cf (bZ J) * m := by
        refine mul_le_mul_of_nonneg_right ?_ (by omega)
        obtain ⟨j1, j2⟩ := hJ
        clear * - j1 j2
        interval_cases J <;> decide
      linarith [hpos 0, hpos 1]
  have hz4 : ¬ 4 ∣ b 2 := fun h4 => hD.third (by have := hub 2; omega)
  have hε : ∀ i, eps #(F i) = eZ (b i) := fun i => eps_cast (by rw [hub i])
  have hε2 : eZ (b 2) = 1 := by unfold eZ; rw [ite_eq_right hz4]
  have hcfk : M - (eps #(F 0) * (2 * m + b 1 + b 2) + eps #(F 1) * (2 * m + b 0 + b 2) +
      (2 * m + b 0 + b 1)) = base m J + cf b * m + kf b := by
    rw [hε, hε, hM]; unfold cf kf; rw [hε2]; ring
  have hb' : b = ![b 0, b 1, J - b 0 - b 1] := by
    funext i; fin_cases i <;> simp; linarith
  have hb2 : J - b 0 - b 1 = b 2 := by linarith
  have m0 := mem_Icc.2 (hb 0)
  have m1 := mem_Icc.2 (hb 1)
  have r2 := hb 2
  have f1 := finite_best J (mem_Icc.2 hJ) _ m0 _ m1 (by omega) (by omega)
  have f2 := finite_tie J (mem_Icc.2 hJ) _ m0 _ m1 (by omega) (by omega) (by rwa [hb2])
  have f3 := finite_survivor J (mem_Icc.2 hJ) _ m0 _ m1 (by omega) (by omega) (by rwa [hb2])
  rw [← hb'] at f1 f2 f3
  have hcf : cf b ≤ cf (bZ J) := by rcases f1 with h | h <;> omega
  have kb := kf_bound hb
  have kb' := kf_bound (bZ_bound hJ)
  have hmbig : 300000 ≤ m := by omega
  have mono : ∀ c : ℤ, cf b ≤ cf (bZ J) - c → cf b * m ≤ cf (bZ J) * m - c * m := fun c hc => by
    have := mul_le_mul_of_nonneg_right hc (show 0 ≤ m by omega)
    linarith
  -- loss beyond the equilateral count
  have loss : ∀ w : ℤ, 0 ≤ w → (∀ i, w ≤ m + b i) →
      M - (q0 * (m + b 1) + p0 * (m + b 2) + q1 * (m + b 0) + p1 * (m + b 2) +
        (2 * m + b 0 + b 1)) ≤ base m J + cf b * m + kf b -
          (q0 + p0 + q1 + p1 - 2 * eps #(F 0) - 2 * eps #(F 1)) * w := by
    intro w hw hwi
    have a1 := mul_le_mul_of_nonneg_left (hwi 1) (show 0 ≤ q0 - eps #(F 0) by omega)
    have a2 := mul_le_mul_of_nonneg_left (hwi 2) (show 0 ≤ p0 - eps #(F 0) by omega)
    have a3 := mul_le_mul_of_nonneg_left (hwi 0) (show 0 ≤ q1 - eps #(F 1) by omega)
    have a4 := mul_le_mul_of_nonneg_left (hwi 2) (show 0 ≤ p1 - eps #(F 1) by omega)
    linarith
  have hex := hD.excess
  have hexZ : q0 + p0 + q1 + p1 - 2 * eps #(F 0) - 2 * eps #(F 1) ≤ 1 := by omega
  -- both circles have long columns
  have hcol : ctr Δ (F 0) + 2 * L ≤ #(F 0) ∧ ctr Δ (F 1) + 2 * L ≤ #(F 1) := by
    by_contra hno
    have h0 := hD.column 0 (by decide)
    have h1 := hD.column 1 (by decide)
    have hc : c0 + c1 ≤ 12 := by
      have := hub 0; have := hub 1; have := hb 0; have := hb 1
      omega
    have h2 := loss 0 le_rfl hpos
    have h3 := mono 0 (by omega)
    linarith
  have hcZ : c0 + c1 ≤ 2 * m + b 0 + b 1 - 4 * L := by
    have := hub 0; have := hub 1; omega
  have hL8 := hD.eight
  have hdis : q0 + p0 + q1 + p1 - 2 * eps #(F 0) - 2 * eps #(F 1) = 0 := by
    by_contra hne
    have h1 : q0 + p0 + q1 + p1 - 2 * eps #(F 0) - 2 * eps #(F 1) = 1 := by omega
    obtain ⟨i, -, hi⟩ := exists_min_image univ b univ_nonempty
    have h2 := loss (m + b i) (hpos i) fun j => by have := hi j (mem_univ _); omega
    rw [h1] at h2
    have hbi := hb i
    rcases hcf.lt_or_eq with h3 | h3
    · have h4 := mono 1 (by omega)
      have := hb 0; have := hb 1
      linarith
    · have h4 := f2.2 h3 i
      rw [h3] at h2
      have : (8 : ℤ) ≤ L := by exact_mod_cast hL8
      linarith
  have h2 := loss 0 le_rfl hpos
  rw [mul_zero, sub_zero] at h2
  have hcf' : cf b = cf (bZ J) := by
    by_contra hne
    have : (8 : ℤ) ≤ L := by exact_mod_cast hL8
    by_cases h3 : cf b = cf (bZ J) - 1
    · have h4 := f2.1 h3
      have h5 : cf b * m = cf (bZ J) * m - m := by rw [h3]; ring
      linarith
    · have h4 := mono 2 (by omega)
      have := hb 0; have := hb 1
      linarith
  obtain ⟨g1, g2, g3⟩ := f3 hcf'
  obtain ⟨s, s1, s2, s3, s4⟩ := near_multiple hD (i := 0) (by decide) (by omega)
  obtain ⟨t, t1, t2, t3, t4⟩ := near_multiple hD (i := 1) (by decide) (by omega)
  rw [hub] at s4 t4
  have e4 : (4 : ℤ) ∣ L := by exact_mod_cast hD.four
  have hst : b 0 - s = b 1 - t := by
    have h3 := dvd_sub s4 t4
    have h4 : (b 0 - s) - (b 1 - t) = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd (m := L) ?_ ?_
      · rwa [show m + b 0 - s - (m + b 1 - t) = (b 0 - s) - (b 1 - t) by ring] at h3
      · rw [abs_lt]; constructor <;> omega
    linarith
  have h4s : (4 : ℤ) ∣ b 0 - s := by
    have := e4.trans s4; omega
  have hu0 := hub 0
  have hu1 := hub 1
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := g3 s (mem_Icc.2 ⟨s1, s2⟩) t (mem_Icc.2 ⟨t1, t2⟩)
    (by rw [s3]; omega) (by rw [t3]; omega) hst h4s
  have hcfm : cf b * m = -2 * m := by rw [hcf', z5]
  refine ⟨z2, z3, z4, L, rfl, ?_, hD.four, hD.eight, ?_, by linarith, fun hge => ?_⟩
  · rwa [z1, add_sub_cancel_right] at s4
  · have h5 : b 0 ≤ 1 := z1.trans_le s2
    omega
  · have y1 : b 1 = t := sub_eq_zero.mp (hst.symm.trans (sub_eq_zero.mpr z1))
    have w1 := finite_win J (mem_Icc.2 ⟨z3, z4⟩) (b 0)
      (by rw [z1]; exact mem_Icc.2 ⟨s1, s2⟩) (b 1)
      (by rw [y1]; exact mem_Icc.2 ⟨t1, t2⟩) z2 (by rwa [hb2]) (by rw [← hb', hcf', z5]) (by
        rw [← hb']; linarith)
    exact winData_of hβ hu0 hu1 w1 d0 d1 hdis hcol (by linarith)

end ErdosPurdyTriangleShapes
