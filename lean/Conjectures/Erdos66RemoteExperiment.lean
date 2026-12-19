module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteExperiment.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteEnlarge
public import Conjectures.Erdos66RemoteLowest
public import Conjectures.Erdos66AlgebraSampling

/-! The concrete graph, probability bounds and digit counts in §7.
No bound in the layout depends on the target or the sample horizon. -/

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

open Grid Experiment

variable {B : ℕ → ℕ} {A : Library} {j : ℕ} {c h ε : ℝ}

def blocks (hc : 0 < c) (ht : Timing c B) (hA : Prepared B A) (j k : ℕ) :
    DyadicBlocks (network B A j k) (p c B A) (√(128*c*L B j)) (ℕ × ℕ) (ℕ × ℕ) where
  older := oldBands B j k
  later := newBands B j
  left := labels B A
  right := labels B A
  left_bands := labels_bands hA (fun _ hd ↦ (mem_old.mp hd).2.1)
  right_bands := labels_bands hA (fun _ hd ↦ (mem_new.mp hd).2)
  u d := freeStrings (schedule B d.1) d.2
  v d := freeStrings (schedule B d.1) d.2
  gap d e := topRatio (schedule B j) d.2 e.2
  s_nonneg := Real.sqrt_nonneg _
  u_pos _ _ := freeStrings_pos _ _
  v_pos _ _ := freeStrings_pos _ _
  p_left := by
    rintro ⟨i,y⟩ hd v hv
    obtain ⟨hi,hs,_⟩ := mem_old.mp hd
    exact label_sample hc ht hA (by omega : i ≤ j) hs hv
  p_right := by
    rintro ⟨i,y⟩ hd v hv
    obtain ⟨he,hs⟩ := mem_new.mp hd
    exact label_sample hc ht hA he.le hs hv

theorem fine_cost {x : ℝ} (hx : 80 ≤ x) : 2*(40*x^2) ≤ x^5 := by
  have he := hx.trans (le_self_pow₀ (by linarith : 1 ≤ x) (by decide : 3 ≠ 0))
  calc
    _ = 80*x^2 := by ring
    _ ≤ x^3*x^2 := mul_le_mul_of_nonneg_right he (sq_nonneg _)
    _ = _ := by ring

theorem sample_cost {l : ℝ} (hl : 1 ≤ l) (hc : 128*c ≤ l) : √(128*c*l) ≤ l^2 := by
  have hl' := zero_le_one.trans hl
  exact (sqrt_le_iff.mpr ⟨hl', (mul_le_mul_of_nonneg_right hc hl').trans_eq (sq _).symm⟩).trans
    (le_self_pow₀ hl (by decide))

def stageLayout (hc : 0 < c) (ht : Timing c B) (hA : Prepared B A)
    (H : LargeScale (L B j) h 27 ε) (hL : 80 ≤ log (L B j)) (hc' : 128*c ≤ L B j) :
    Layout (blocks hc ht hA j (cutoff h)) (classSet B A) (classSet B A)
      (2^cutoff h) (L B j) h 5 (schedule B j).d where
  b := (L B j)^5
  r := 40*(log (L B j))^2
  T := exp (h^96)
  steps := (schedule B j).d_pos
  slow := (ready ht (le_refl j)).slow
  many_old := many_old B _ _
  many_new := many_new B _
  sampling := sample_cost (by rw [← H.eq]; exact one_le_pow₀ H.h_one) hc'
  old_free := by
    rintro ⟨i,y⟩ hd
    obtain ⟨hi,hs,hy⟩ := mem_old.mp hd
    exact earlier_free hi hs hy
  new_free := by
    rintro ⟨i,z⟩ hd
    obtain ⟨he,hs⟩ := mem_new.mp hd
    subst i
    exact later_free hs
  gap := by
    rintro ⟨i,y⟩ hd ⟨l,z⟩ he
    obtain ⟨hi,hs,_⟩ := mem_old.mp hd
    obtain ⟨hl,hz⟩ := mem_new.mp he
    subst l
    exact top_gap hi hs hz
  coarse := ⟨one_le_pow₀ (by rw [← H.eq]; exact one_le_pow₀ H.h_one),le_rfl⟩
  fine := by nlinarith only [hL]
  fine_hi := fine_cost hL
  hash := le_rfl
  dx := class_disjoint _ _ _
  dy := class_disjoint _ _ _
  align := by
    rintro ⟨i,y⟩ hd ⟨l,z⟩ he
    obtain ⟨hi,hs,_⟩ := mem_old.mp hd
    obtain ⟨hl,hz⟩ := mem_new.mp he
    subst l
    exact (frame_scale ht hA H hL hi hs.1 hs.2).positioned H.log_lo hs hz
      (earlier_exponent hi hs hz)
  tiny := cutoff_lo _
  low := fun _ hv ↦ lowest_right ht hA H hv

end Erdos66.Remote
