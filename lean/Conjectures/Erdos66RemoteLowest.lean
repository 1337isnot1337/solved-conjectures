module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteLowest.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteSeparation
public import Conjectures.Erdos66AlgebraFarScale

/-! For an actual selected later label, all points in its class
project to one fiber of the first lower digit. The tiny test therefore
uses no further conditioning on earlier Bernoulli variables. -/

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

open Grid Experiment

variable {B : ℕ → ℕ} {A : Library} {i j w y : ℕ} {v : V} {c h ε : ℝ}

theorem first_fiber {W U : Word} {n a : ℕ} (hm : n%(W.join U).q ∈ (W.join U).D)
    (he : (W.join U).encode n = (W.join U).encode a) :
    n%W.q ∈ W.fiber a := by
  have hm' := ((W.join_mem U _).mp hm).1
  rw [Word.join_q, Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)] at hm'
  have hc := ((W.code_pair U _ _).mp (((W.join U).encode_eq _ _).mp he).1).1
  exact (W.mem_fiber a _).mpr ⟨hm',hc.trans (W.code_mod a)⟩

theorem first_word (A : Library) (hs : (schedule B j).Slot 0 w) :
    ∃ U, word B A j = ((schedule B j).full A 0 w).join U := by
  let g := schedule B j
  have hm : w ≤ g.m := by simpa using hs.end_le
  refine ⟨g.full A (0+w) (g.m-w),?_⟩
  change g.full A 0 g.m = (g.full A 0 w).join (g.full A (0+w) (g.m-w))
  rw [← full_add,Nat.add_sub_of_le hm]

theorem lowest_projection (hs : (schedule B j).Slot 0 w) (hv : v ∈ labels B A (j,y)) :
    let W := (schedule B j).full A 0 w
    ∃ a, ∀ n ∈ classSet B A v, n%W.q ∈ W.fiber a := by
  obtain ⟨he,a,_,_,ha⟩ := mem_labels.mp hv
  obtain ⟨U,hu⟩ := first_word A hs
  refine ⟨a,?_⟩
  intro n hn
  obtain ⟨_,hm,hc⟩ := mem_class.mp hn
  rw [he] at hm hc
  have he' := hc.trans ha.symm
  rw [hu] at hm he'
  exact first_fiber hm he'

theorem tiny_sqrt (w : ℕ) : (tiny w:ℝ) ≤ √(↑(2^w:ℕ):ℝ) := by
  apply le_sqrt_of_sq_le
  have he : (tiny w)^2 ≤ 2^w := by
    rw [tiny,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast he

theorem lowest_label (ht : Timing c B) (hA : Prepared B A) (H : LargeScale (L B j) h 27 ε)
    (hv : v ∈ labels B A (j,y)) :
    Lowest (classSet B A v) (2^cutoff h) (40*(log (L B j))^2) := by
  have hj := valid B j
  have hm : 0 < (schedule B j).m :=
    (Nat.mul_pos (schedule B j).d_pos hj.h_pos).trans_le (schedule B j).m_lo
  obtain ⟨w,hs⟩ := (edge_zero _).begins hj hm
  have hz : 2^cutoff h ≤ tiny w :=
    (Nat.cast_le (α := ℝ)).mp ((cutoff_lo h).trans (slot_tiny ht H hs))
  obtain ⟨a,ha⟩ := lowest_projection hs hv
  rcases hs.cases with hr | ⟨hx,hw⟩
  · rw [hr.full A hj] at ha
    have hb := (valid_delay B j).2.trans (hs.range hj).1
    have hg := (hA.test_tiny (x := 0) hb).label a
    rw [card_range] at hg
    exact Lowest.tested (A 0 w).pos hz (by rw [hA.radix]; exact tiny_sqrt w) ha
      (by exact_mod_cast Nat.one_le_of_lt (hashSize_pos _)) (slot_limits ht hA H hs).fine hg
  · have hr : (schedule B j).Released 0 w := Or.inr ⟨hx.ge,by rw [hx,hw]; exact le_rfl⟩
    rw [hr.full A hj] at ha
    refine Lowest.free (q := 2^w) (a := a%(2^w)) (by positivity)
      (hz.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self w 2))) ?_
    intro n hn
    have he := (((Word.free w).mem_fiber a _).mp (ha n hn)).2
    rw [Word.code_mod] at he
    exact he

theorem lowest_right (ht : Timing c B) (hA : Prepared B A) (H : LargeScale (L B j) h 27 ε)
    (hv : v ∈ (network B A j (cutoff h)).right) :
    Lowest (classSet B A v) (2^cutoff h) (40*(log (L B j))^2) := by
  obtain ⟨⟨i,y⟩,hd,hu⟩ := mem_biUnion.mp hv
  have he := (mem_new.mp hd).1
  subst i
  exact lowest_label ht hA H hu

end Erdos66.Remote
