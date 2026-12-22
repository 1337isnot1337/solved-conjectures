import Conjectures.Asides.Xkcd2529Bridges
import Conjectures.Asides.Xkcd2529Window

/-! # Chronological indexing of a walk -/

namespace MarbleWalk.Bridges

def len (w : Path) := w.length - 1
def pos (w : Path) (i : ℕ) := site w (len w - i)
def y (w : Path) (i : ℕ) := (pos w i).2
def Valid (w : Path) := SAW (len w) w
def Arch (w : Path) := Valid w ∧ Bridge w

variable {a b w : Path} {i j n : ℕ} {p : Point}

theorem len_eq (hw : SAW n w) : len w = n := by simp [len,hw.1]

theorem valid (hw : SAW n w) : Valid w := by unfold Valid; rwa [len_eq hw]

theorem Valid.walk (hw : Valid w) : SAW (len w) w := hw

theorem Valid.index (hw : Valid w) (i : ℕ) : len w - i < w.length := by
  have := hw.walk.1
  omega

theorem Valid.mem (hw : Valid w) (i : ℕ) : pos w i ∈ w := by
  rw [pos,site_eq (hw.index i)]
  exact List.getElem_mem _

theorem Valid.time (hw : Valid w) (hp : p ∈ w) : ∃ i ≤ len w, pos w i = p := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hp
  refine ⟨len w-j,Nat.sub_le _ _,?_⟩
  have : j ≤ len w := by have := hw.walk.1; omega
  rw [pos,Nat.sub_sub_self this,site_eq hj]

theorem Valid.inj (hw : Valid w) (hi : i ≤ len w) (hj : j ≤ len w)
    (e : pos w i = pos w j) : i = j := by
  have := site_inj hw.walk.2.2 (hw.index i) (hw.index j) e
  omega

theorem Valid.zero (hw : Valid w) : pos w 0 = origin := by
  have h := hw.walk.last
  rw [List.getLast?_eq_getElem?] at h
  rw [pos,site,Nat.sub_zero,len,h]
  rfl

theorem Valid.endpos (hw : Valid w) : pos w (len w) = tip w := by
  have h := hw.walk.first
  rw [List.head?_eq_getElem?] at h
  rw [pos,site,Nat.sub_self,h]
  rfl

theorem Valid.ext (ha : Valid a) (hb : Valid b) (he : len a = len b)
    (h : ∀ i ≤ len a, pos a i = pos b i) : a = b := by
  apply List.ext_getElem (by rw [ha.walk.1,hb.walk.1,he])
  intro i hi hi'
  have hi₁ : i ≤ len a := by have := ha.walk.1; omega
  have e := h (len a-i) (Nat.sub_le _ _)
  rw [pos,pos,← he,Nat.sub_sub_self hi₁,site_eq hi,site_eq hi'] at e
  exact e

theorem len_join (ha : Valid a) (hb : Valid b) : len (join a b) = len a + len b := by
  rw [len,join_length ha.walk hb.walk,Nat.add_sub_cancel]

theorem pos_left (ha : Valid a) (hb : Valid b) (hi : i ≤ len a) :
    pos (join a b) i = pos a i := by
  have h : (shift (tip a) b.dropLast).length = len b := (shift_length _ _).trans hb.walk.body_length
  rw [pos,len_join ha hb,site,join,List.getElem?_append_right (by omega),h,
    show len a + len b - i - len b = len a-i by omega]
  rfl

theorem pos_right (ha : Valid a) (hb : Valid b) (hi : i ≤ len b) :
    pos (join a b) (len a+i) = tip a + pos b i := by
  by_cases e : i = 0
  · subst i
    rw [Nat.add_zero,pos_left ha hb le_rfl,ha.endpos,hb.zero,origin_zero,add_zero]
  have h : (shift (tip a) b.dropLast).length = len b := (shift_length _ _).trans hb.walk.body_length
  have hl : len b-i < b.dropLast.length := by rw [hb.walk.body_length]; omega
  rw [pos,len_join ha hb,Nat.add_sub_add_left,site,join,List.getElem?_append_left (by omega),
    shift,List.getElem?_map,List.getElem?_dropLast]
  rw [List.length_dropLast] at hl
  simp [site,pos,List.getElem?_eq_getElem (hb.index i),hl]

theorem Arch.join (ha : Arch a) (hb : Arch b) : Arch (MarbleWalk.join a b) := by
  obtain ⟨h,g⟩ := bridge_join ha.1.walk hb.1.walk ha.2 hb.2
  exact ⟨valid h,g⟩

theorem Arch.height (hw : Arch w) (hi : 0 < len w) : 0 < (tip w).2 :=
  hw.2.1 _ hw.1.walk.has_tip (hw.1.walk.tip_ne hi)

theorem Arch.high (hw : Arch w) (i : ℕ) : y w i ≤ (tip w).2 :=
  hw.2.2 _ (hw.1.mem i)

theorem Arch.low (hw : Arch w) (hi : 0 < i) (hi' : i ≤ len w) : 0 < y w i :=
  hw.2.1 _ (hw.1.mem i) fun e => hi.ne' (hw.1.inj hi' (Nat.zero_le _) (e.trans hw.1.zero.symm))

theorem split_at (hw : Valid w) (hi : i ≤ len w) :
    ∃ a b, Valid a ∧ Valid b ∧ len a = i ∧ join a b = w := by
  have he : SAW (i+(len w-i)) w := by rw [Nat.add_sub_of_le hi]; exact hw
  obtain ⟨a,b,ha,hb,h⟩ := cut he
  exact ⟨a,b,valid ha,valid hb,len_eq ha,h⟩

end MarbleWalk.Bridges
