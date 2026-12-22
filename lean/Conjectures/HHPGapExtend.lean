import Conjectures.HHPGapCover0
import Conjectures.HHPGapCover1
import Conjectures.HHPGapCover2
import Conjectures.HHPGapCover5

/-! # Translating the four tables to arbitrary numbers of words and omissions -/

namespace HHPGap

variable {t j b q t₀ j₀ : ℕ}

theorem extend_table (h : FullTable t₀ j₀ b) (ht : t₀ ≤ t) (hz : t ≠ 0 → t₀ ≠ 0)
    (hj : j₀ ≤ j) (hb : b + (j-j₀) ≤ q) : FullTable t j q := by
  intro r _
  let xs := List.replicate (t-t₀) 0
  let ys := List.range' b (j-j₀)
  let a := (markers ys + r + 900 - labels xs % 900) % 900
  obtain ⟨p,e,w,hp,h0,he,he',hw,hnd,hw',hmod⟩ := h a (Nat.mod_lt _ (by decide))
  refine ⟨p,e++xs,w++ys,hp,fun ht' => h0 (hz ht'),?_,?_,?_,?_,?_,?_⟩
  · simp only [List.length_append,he,xs,List.length_replicate]
    omega
  · intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · exact he' i hi
    · obtain ⟨hne,rfl⟩ := List.mem_replicate.mp hi
      exact ⟨by decide,h0 (hz (by omega))⟩
  · simp only [List.length_append,hw,ys,List.length_range']
    omega
  · apply hnd.append (List.nodup_range' 1)
    rw [List.disjoint_left]
    intro i hi hi'
    have hlt := hw' i hi
    have hle := (List.mem_range'_1.mp hi').1
    omega
  · intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · exact (hw' i hi).trans_le (by omega)
    · exact (List.mem_range'_1.mp hi).2.trans_le hb
  · rw [← List.append_assoc]
    rw [show labels (p++e++xs) = labels (p++e) + labels xs by simp only
          [labels,List.map_append,List.sum_append],
        show markers (w++ys) = markers w + markers ys by simp only
          [markers,List.map_append,List.sum_append]]
    unfold a at hmod
    omega

/-- Exactly the exceptional pair of counts is left out. -/
theorem available (hq : 24 ≤ q) (hj : 1 ≤ j) (hj' : j ≤ q)
    (hj'' : j ≤ t+1) (h : ¬ (t=1 ∧ j=1)) : FullTable t j q := by
  by_cases ht : t = 0
  · exact extend_table cover0 (by omega) (by omega) (by omega) (by omega)
  by_cases ht' : 5 ≤ t
  · exact extend_table cover5 (by omega) (by omega) (by omega) (by omega)
  by_cases hh : 2 ≤ j
  · exact extend_table cover1 (by omega) (by omega) (by omega) (by omega)
  · exact extend_table cover2 (by omega) (by omega) (by omega) (by omega)

end HHPGap
