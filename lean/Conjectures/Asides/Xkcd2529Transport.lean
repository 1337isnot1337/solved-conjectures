import Conjectures.Asides.Xkcd2529Scan

/-! # Double counting the labelled switches -/

namespace MarbleWalk.Slots

open Finset
open scoped Classical
noncomputable section

def Move (p r q : ℕ) (w v : Path) :=
  ∃ a ∈ range q, ∃ b ∈ range q, Switch (p+a) (r+b) w v

def Stable (n p r q : ℕ) (F : Finset Path) :=
  (∀ w ∈ F, SAW n w) ∧
    ∀ w v, SAW n w → SAW n v → Move p r q w v → (w ∈ F ↔ v ∈ F)

/-- Outgoing degree for false, incoming degree for true. -/
def degree (p r q : ℕ) (f : Bool) (w : Path) :=
  scan w f p q * scan w (!f) (r + offset f) q

theorem degree_nonneg (p r q : ℕ) (f : Bool) (w : Path) : 0 ≤ degree p r q f w :=
  mul_nonneg (scan_nonneg _ _ _ _) (scan_nonneg _ _ _ _)

theorem degree_le (p r q : ℕ) (f : Bool) (w : Path) : degree p r q f w ≤ (q:ℝ)^2 :=
  (mul_le_mul (scan_le _ _ _ _) (scan_le _ _ _ _) (scan_nonneg _ _ _ _)
    (Nat.cast_nonneg _)).trans_eq (sq _).symm

private theorem expand (p r q : ℕ) (F : Finset Path) (t : Path → ℝ) (f : Bool) :
    ∑ w ∈ F, degree p r q f w * t w =
      ∑ a ∈ range q, ∑ b ∈ range q, ∑ w ∈ F with ready f (p+a) (r+b) w, t w := by
  have e (w : Path) : degree p r q f w * t w =
      ∑ a ∈ range q, ∑ b ∈ range q, if ready f (p+a) (r+b) w then t w else 0 := by
    rw [degree, scan, scan, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [ready,add_right_comm r, ← bit_and]
    split
    · rename_i h
      rw [bit_true h,one_mul]
    · rename_i h
      rw [bit_false h,zero_mul]
  simp_rw [e, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

variable {n p r q : ℕ} {F : Finset Path}

private theorem labelled (hs : Stable n p r q F) {a b : ℕ}
    (ha : a ∈ range q) (hb : b ∈ range q) (sep : p+q+16 ≤ r)
    {f g : Path → ℝ} (h : ∀ w ∈ F, ∀ v ∈ F, Move p r q w v → f w ≤ g v) :
    (∑ w ∈ F with ready false (p+a) (r+b) w, f w) ≤
      ∑ v ∈ F with ready true (p+a) (r+b) v, g v := by
  let A := F.filter (ready false (p+a) (r+b))
  let B := F.filter (ready true (p+a) (r+b))
  have hi : p+a+16 ≤ r+b := by have := mem_range.mp ha; omega
  have mv {w v} (e : Switch (p+a) (r+b) w v) : Move p r q w v := ⟨a,ha,b,hb,e⟩
  have ex (w) (hw : w ∈ A) : ∃ v, v ∈ B ∧ Switch (p+a) (r+b) w v := by
    obtain ⟨hw,hr⟩ := mem_filter.mp hw
    obtain ⟨v,hv,hv',e⟩ := Switch.forward hi (hs.1 w hw) hr
    exact ⟨v,mem_filter.mpr ⟨(hs.2 w v (hs.1 w hw) hv (mv e)).mp hw,hv'⟩,e⟩
  let T (w) := if hw : w ∈ A then (ex w hw).choose else w
  have step (w) (hw : w ∈ A) : T w ∈ B ∧ Switch (p+a) (r+b) w (T w) := by
    simp only [T,dite_eq_left hw]
    exact (ex w hw).choose_spec
  calc
    _ ≤ ∑ w ∈ A, g (T w) := by
      refine sum_le_sum fun w hw => ?_
      exact h w (mem_filter.mp hw).1 _ (mem_filter.mp (step w hw).1).1 (mv (step w hw).2)
    _ = _ := by
      refine sum_bij (fun w _ => T w) (fun w hw => (step w hw).1) ?_ ?_ (fun _ _ => rfl)
      · intro w hw z hz e
        exact (step w hw).2.injective (e.symm ▸ (step z hz).2)
      · intro v hv
        obtain ⟨hv,hr⟩ := mem_filter.mp hv
        obtain ⟨w,hw,hw',e⟩ := Switch.backward hi (hs.1 v hv) hr
        have ha' : w ∈ A := mem_filter.mpr ⟨(hs.2 w v hw (hs.1 v hv) (mv e)).mpr hv,hw'⟩
        exact ⟨w,ha',(step w ha').2.unique e⟩

theorem transport (hs : Stable n p r q F) (sep : p+q+16 ≤ r)
    {f g : Path → ℝ} (h : ∀ w ∈ F, ∀ v ∈ F, Move p r q w v → f w ≤ g v) :
    ∑ w ∈ F, degree p r q false w * f w ≤ ∑ v ∈ F, degree p r q true v * g v := by
  rw [expand,expand]
  exact sum_le_sum fun _ ha => sum_le_sum fun _ hb => labelled hs ha hb sep h

end
end MarbleWalk.Slots
