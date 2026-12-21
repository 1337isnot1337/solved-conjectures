module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/Supply.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66GridSegments
public import Conjectures.Erdos66Quality

/-! The only recursive dependence is on strictly shorter subintervals.
    The range y=0 supplies the zero-free-bit projection. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Classical
namespace Erdos66

def short (A : Library) (w : ℕ) : Library :=
  fun x r ↦ if r < w then A x r else Word.free r

def tiny (w : ℕ) := 2^(w/2)

def tests (B : ℕ → ℕ) (A : Library) (x w : ℕ) : Finset (Finset ℕ) :=
  insert (range (tiny w)) (((range (w^2)) ×ˢ (range (w^2))).image
    (fun p ↦ ((Grid.schedule B p.1).slice A p.2 x w).D ∩ range (2^w)))

theorem log_two_lower : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at h
  linarith

theorem log_power_two (w : ℕ) : log (↑(2^w : ℕ)) = w * log 2 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow]

theorem tests_budget (B : ℕ → ℕ) (A : Library) (x w : ℕ) (hw : 64 ≤ w) :
    Admissible (2^w) (tests B A x w) := by
  constructor
  · have hcard : #(tests B A x w) ≤ w^2*w^2+1 := by
      unfold tests
      apply (card_insert_le _ _).trans
      apply Nat.add_le_add_right
      exact card_image_le.trans_eq (by rw [card_product, card_range])
    have h := (Nat.cast_le (α := ℝ)).mpr hcard
    push_cast at h
    rw [log_power_two]
    have hw' : 64 ≤ (w:ℝ) := by exact_mod_cast hw
    calc
      _ ≤ _ := h
      _ ≤ 2 * (w:ℝ)^4 := by nlinarith [one_le_pow₀ (by linarith : 1 ≤ (w:ℝ)) (n := 4)]
      _ ≤ (w:ℝ)^4 * (w/32 : ℝ) := by
        rw [mul_comm 2]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ((w:ℝ)*(1/2))^5 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left log_two_lower (Nat.cast_nonneg _)) _
  · intro P hP
    rcases mem_insert.mp hP with rfl | hP
    · exact range_mono (Nat.pow_le_pow_right (by decide) (Nat.div_le_self w 2))
    obtain ⟨p,_,rfl⟩ := mem_image.mp hP
    exact inter_subset_right

def Supply.build (U : Supply) (B : ℕ → ℕ) (x w : ℕ) : Word :=
  U.select w (tests B (fun a r ↦ if _h : r < w then U.build B a r else Word.free r) x w)
termination_by w

theorem Supply.equation (U : Supply) (B : ℕ → ℕ) (x w : ℕ) :
    U.build B x w = U.select w (tests B (short (U.build B) w) x w) := by
  rw [Supply.build]
  unfold short
  simp only [dite_eq_ite]

theorem Supply.radices (U : Supply) (B : ℕ → ℕ) : Radices (U.build B) := by
  intro x w
  rw [U.equation, U.radix]

structure Prepared (B : ℕ → ℕ) (A : Library) : Prop where
  radix : Radices A
  quality : ∀ x w d, B d ≤ w → (A x w).Quality d (tests B (short A w) x w)

theorem Supply.prepared {U : Supply} {B : ℕ → ℕ}
    (h : ∀ d, 64 ≤ B d ∧ U.threshold d ≤ B d) :
    Prepared B (U.build B) := by
  refine ⟨U.radices B,fun x w d hw ↦ ?_⟩
  have he := U.quality d w ((h d).2.trans hw) _ (tests_budget B (short (U.build B) w)
    x w ((h d).1.trans hw))
  exact (U.equation B x w).symm ▸ he

namespace Prepared
variable {B : ℕ → ℕ} {A : Library} {x w i j d y : ℕ}

theorem test_tiny (hA : Prepared B A) (hw : B d ≤ w) :
    (A x w).Tested (range (tiny w)) :=
  (hA.quality x w d hw).old _ (mem_insert_self _ _)

theorem test_earlier (hA : Prepared B A) (hw : B d ≤ w)
    (hi : i < w^2) (hy : y < w^2)
    (hl : (Grid.schedule B i).Edge x) (hr : (Grid.schedule B i).Edge (x+w))
    (hn : ¬ (Grid.schedule B i).Restricted x w) :
    (A x w).Tested ((Grid.schedule B i).slice A y x w).D := by
  let g := Grid.schedule B i
  have he : g.slice (short A w) y x w = g.slice A y x w :=
    Grid.slice_smaller hr hn (fun _ _ h ↦ ite_eq_left h)
  have hq := Grid.slice_radix (Grid.valid B i) hA.radix y hl hr
  refine (hA.quality x w d hw).old _ (mem_insert_of_mem ?_)
  refine mem_image.mpr ⟨(i,y),mk_mem_product (mem_range.mpr hi) (mem_range.mpr hy),?_⟩
  change (g.slice (short A w) y x w).D ∩ range (2^w) = (g.slice A y x w).D
  rw [he,inter_eq_left]
  exact fun z hz ↦ mem_range.mpr (((g.slice A y x w).lt z hz).trans_eq hq)

theorem stage_core (hA : Prepared B A) (hx : (Grid.schedule B j).Slot x w) :
    (A x w).tile.Good (precision (Grid.schedule B j).d) (A x w).cost :=
  (hA.quality x w _ ((Grid.valid_delay B j).2.trans (hx.range (Grid.valid B j)).1)).core

end Prepared
end Erdos66
