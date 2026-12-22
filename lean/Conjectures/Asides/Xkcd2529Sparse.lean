import Conjectures.Asides.Xkcd2529Occupancy
import Conjectures.Asides.Xkcd2529Abundant

/-! # Induction on the maximum occupancy of a pattern box

This is the occupancy argument in the proof of Kesten's pattern theorem.
Two consecutive blocks may meet at a vertex. We charge the first of at
least two visits so that no vertex is ever charged twice.
-/

namespace MarbleWalk.Patterns
open Finset Filter Slots
open scoped Classical
noncomputable section

variable {w : Path} {m n r : ℕ} {f : Bool}

theorem block_inj {i j a b : ℕ} (hi : m*i ≤ a) (hi' : a < m*i+m)
    (hj : m*j ≤ b) (hj' : b < m*j+m) (e : a = b) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · have := Nat.mul_le_mul_left m (show i+1 ≤ j from h)
    rw [Nat.mul_succ] at this
    omega
  · exact h
  · have := Nat.mul_le_mul_left m (show j+1 ≤ i from h)
    rw [Nat.mul_succ] at this
    omega

theorem block_end {j : ℕ} (hm : 0 < m) (hj : j < n/m) : m*j+m ≤ n := by
  rw [← Nat.mul_succ,Nat.mul_comm]
  exact (Nat.le_div_iff_mul_le hm).mp hj

private theorem escape_room (hm : 0 < m) (hw : SAW n w) (hr : 1 ≤ r) (h : Sparse f (r+1) w) :
    (escapes m n (Sparse f r) w).card ≤ (room f (m+96) w).card + 2 := by
  let S := escapes m n (Sparse f r) w
  let T := (S.erase 0).erase (n/m-1)
  have exist (j : ↥T) : ∃ i, m*j.val ≤ i ∧ i < m*j.val+m ∧
      site w i ∈ room f (m+96) w := by
    obtain ⟨hne,hj⟩ := mem_erase.mp j.property
    obtain ⟨hn,hj⟩ := mem_erase.mp hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    have hj' := mem_range.mp hj
    obtain ⟨x,hc,hx⟩ := full_box h he
    have hlast := block_end hm (by omega : j.val+1 < n/m)
    rw [Nat.mul_succ] at hlast
    exact make_room hw (Nat.mul_pos hm (Nat.pos_of_ne_zero hn)) (by omega) (hr.trans_lt hc) hx f
  choose F hF using exist
  let G : ↥T → ↥(room f (m+96) w) := fun j => ⟨site w (F j),(hF j).2.2⟩
  have hinj : Function.Injective G := by
    have len (j : ↥T) : F j < w.length := by
      have hj := mem_range.mp (mem_filter.mp (mem_erase.mp (mem_erase.mp j.property).2).2).1
      rw [hw.1]
      exact (lt_of_lt_of_le (hF j).2.1 (block_end hm hj)).trans (Nat.lt_succ_self n)
    intro i j e
    apply Subtype.ext
    exact block_inj (hF i).1 (hF i).2.1 (hF j).1 (hF j).2.1
      (site_inj hw.2.2 (len i) (len j) (congrArg Subtype.val e))
  have h' := card_le_card_of_injective hinj
  have he (A : Finset ℕ) (i : ℕ) : A.card ≤ (A.erase i).card + 1 := by
    rw [card_erase_eq_ite]
    split <;> omega
  change S.card ≤ _
  have h₁ := he S 0
  have h₂ : (S.erase 0).card ≤ T.card + 1 := he _ _
  omega

private theorem induct_rare (hr : 1 ≤ r) (hm : 0 < m)
    (hp : weight m (Sparse f r) ≤ Real.exp (-4)) :
    Rare (fun _ => Sparse f (r+1)) := by
  obtain ⟨α,ha,he⟩ := repeat_rare hm (sparse_local _ _) hp
  apply (he.union (abundant_rare f (m+96) (half_pos ha))).mono
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop
    (half_pos ha)).eventually (eventually_ge_atTop 2)] with n hn
  intro w hw h
  by_cases hd : ((escapes m n (Sparse f r) w).card:ℝ) ≤ α*n
  · exact Or.inl hd
  refine Or.inr ⟨h.1,?_⟩
  have e : ((escapes m n (Sparse f r) w).card:ℝ) ≤ (room f (m+96) w).card + (2:ℝ) := by
    exact_mod_cast escape_room hm hw hr h
  linarith

theorem sparse_step (f : Bool) (r : ℕ) :
    ∃ m, 0 < m ∧ weight m (Sparse f (r+1)) ≤ Real.exp (-4) := by
  induction r with
  | zero => exact ⟨1,Nat.zero_lt_one,sparse_one f⟩
  | succ r ih =>
    obtain ⟨m,hm,hp⟩ := ih
    exact (induct_rare (Nat.succ_pos _) hm hp).once

end
end MarbleWalk.Patterns
