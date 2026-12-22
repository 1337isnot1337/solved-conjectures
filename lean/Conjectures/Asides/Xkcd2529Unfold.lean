import Conjectures.Asides.Xkcd2529Front

/-! # Encoding a half-space walk by a bridge and a set of positive integers -/

namespace MarbleWalk.Bridges
open Finset
open scoped Classical

/-- Read the successive spans from largest to smallest, then undo the folds
from last to first. The fuel bound is the number of steps in the walk. -/
def rewind : ℕ → ℕ → Finset ℕ → Path → Path
  | 0, _, _, b => b
  | n+1, z, S, b =>
    let m := S.sup id
    let T := S.erase m
    if T = ∅ then b else fold (z+m) (rewind n (z+m) T b)

private theorem rewind_insert {m n z : ℕ} {T : Finset ℕ} (b : Path)
    (hs : ∀ i ∈ T, i < m) (ht : T.Nonempty) :
    rewind (n+1) z (insert m T) b = fold (z+m) (rewind n (z+m) T b) := by
  have he : (insert m T).sup id = m := by
    refine le_antisymm (Finset.sup_le ?_) (le_sup (f := id) (mem_insert_self _ _))
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact le_rfl
    · exact (hs i hi).le
  have h : m ∉ T := fun hm => (hs m hm).false
  simp only [rewind,he,erase_insert h,ite_eq_right ht.ne_empty]

private theorem encode_front {n f y z : ℕ} {w : Path}
    (hw : SAW n w) (hh : Half w) (hf : Front w z y) (hle : y-z ≤ f) :
    ∃ b ∈ bridges n, ∃ S : Finset ℕ, S.Nonempty ∧ (∀ i ∈ S, 1 ≤ i ∧ i ≤ y-z) ∧
      (z:ℤ) + (↑(∑ i ∈ S, i) : ℤ) = (tip b).2 ∧ rewind f z S b = w := by
  induction f generalizing w z y with
  | zero => have := hf.pos; omega
  | succ f ih =>
    have pos := hf.pos
    by_cases hb : Bridge w
    · have e : (tip w).2 = y := by
        obtain ⟨q,hq,eq⟩ := hf.bounds.2
        exact le_antisymm (hf.bounds.1 _ hw.has_tip) (eq.symm.trans_le (hb.2 q hq))
      refine ⟨w,mem_filter.mpr ⟨mem_space.mpr hw,hb⟩,{y-z},singleton_nonempty _,?_,?_,?_⟩
      · simp; omega
      · rw [sum_singleton]; omega
      · simp [rewind]
    obtain ⟨hw',hh',x,hf',hlt⟩ := hf.next hw hh hb
    obtain ⟨b,hb,T,ht,hi,eq,ew⟩ := ih hw' hh' hf' (by omega)
    have small : ∀ i ∈ T, i < y-z := fun i hii => lt_of_le_of_lt (hi i hii).2 hlt
    refine ⟨b,hb,insert (y-z) T,insert_nonempty _ _,?_,?_,?_⟩
    · intro i hii
      rcases mem_insert.mp hii with rfl|hii
      · omega
      · exact ⟨(hi i hii).1,(small i hii).le⟩
    · rw [sum_insert (fun h => (small _ h).false)]
      omega
    · rw [rewind_insert b small ht,Nat.add_sub_of_le pos.le,ew,fold_twice]

theorem unfold_half {w : Path} {n : ℕ} (hn : 0 < n) (hw : SAW n w) (hh : Half w) :
    ∃ b ∈ bridges n, ∃ S ⊆ Icc 1 n,
      (↑(∑ i ∈ S, i) : ℤ) = (tip b).2 ∧ rewind n 0 S b = w := by
  obtain ⟨y,hy,hf⟩ := first_front hw hn hh
  obtain ⟨b,hb,S,_,hi,eq,ew⟩ := encode_front (f := n) hw hh hf (by omega)
  refine ⟨b,hb,S,?_,by simpa using eq,ew⟩
  intro i hii
  have := hi i hii
  exact mem_Icc.mpr ⟨this.1,by omega⟩

end MarbleWalk.Bridges
