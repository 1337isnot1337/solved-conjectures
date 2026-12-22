import Conjectures.Asides.Xkcd2529Sparse
import Conjectures.Asides.Xkcd2529Inputs

/-! # Linear frequency of the two patterns, with exponential error -/

namespace MarbleWalk
open Finset Slots Filter
open scoped Classical
noncomputable section
namespace Patterns

private theorem mark {m n : ℕ} {w : Path} {f : Bool} (hm : 0 < m) (hw : SAW n w) :
    ((escapes m n (Sparse f (box.card+1)) w).card:ℝ) ≤ scan w f 0 n := by
  let S := escapes m n (Sparse f (box.card+1)) w
  let T := (range n).filter fun i => occurs w f i
  have exist (j : ↥S) : ∃ i, m*j.val ≤ i ∧ i < m*j.val+m ∧ i ∈ T := by
    obtain ⟨hj,he⟩ := mem_filter.mp j.property
    let v := piece w (m*j.val) (m+1)
    have hv : v.Nodup := hw.2.2.sublist (piece_infix _ _ _).sublist
    have h : Has f v := by
      by_contra h
      exact he ⟨h,fun x => (visits_card hv x).trans (Nat.le_succ _)⟩
    obtain ⟨x,a,b,e⟩ := h
    have hl : a.length + size f ≤ m+1 := by
      have len : v.length ≤ m+1 := by
        change (piece _ _ _).length ≤ _
        rw [piece,List.length_take]
        exact min_le_left _ _
      rw [← e,List.length_append,List.length_append,slot_length] at len
      omega
    have hf : 1 < size f := by cases f <;> decide
    have hi : m*j.val + a.length < m*j.val+m := by omega
    have ho : occurs v f a.length := occurs_iff.mpr ⟨a,b,x,rfl,e.symm⟩
    refine ⟨m*j.val + a.length,Nat.le_add_right _ _,hi,mem_filter.mpr
      ⟨mem_range.mpr (hi.trans_le (block_end hm (mem_range.mp hj))),?_⟩⟩
    exact (occurs_same (piece_piece w (i := m*j.val) hl)).mp ho
  choose F hF using exist
  let G : ↥S → ↥T := fun j => ⟨F j,(hF j).2.2⟩
  have hinj : Function.Injective G := by
    intro i j e
    exact Subtype.ext (block_inj (hF i).1 (hF i).2.1 (hF j).1 (hF j).2.1
      (congrArg Subtype.val e))
  simp only [scan,zero_add]
  rw [bit_sum]
  exact Nat.cast_le.mpr (card_le_card_of_injective hinj)

theorem frequent (f : Bool) : ∃ α : ℝ, 0 < α ∧ Rare (fun n w => scan w f 0 n < α*n) := by
  obtain ⟨m,hm,hp⟩ := sparse_step f box.card
  obtain ⟨α,ha,he⟩ := repeat_rare hm (sparse_local _ _) hp
  exact ⟨α,ha,he.mono (Eventually.of_forall fun _ _ h hw => (mark hm h).trans hw.le)⟩

end Patterns

/-- The two cases of Kesten's pattern theorem needed for the switching argument. -/
theorem pattern_frequency : PatternFrequency := by
  obtain ⟨α,ha,c,hc,h⟩ := Patterns.frequent false
  obtain ⟨β,hb,d,hd,g⟩ := Patterns.frequent true
  refine ⟨min α β,min c d,lt_min ha hb,lt_min hc hd,?_⟩
  filter_upwards [h,g] with n hn gn
  intro f
  apply (chance_le_weight _ _).trans
  cases f
  · refine (weight_mono (fun _ _ h => h.trans_le
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n)))).trans (hn.trans ?_)
    rw [Real.exp_le_exp]
    gcongr
    exact min_le_left _ _
  · refine (weight_mono (fun _ _ h => h.trans_le
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n)))).trans (gn.trans ?_)
    rw [Real.exp_le_exp]
    gcongr
    exact min_le_right _ _

end
end MarbleWalk
