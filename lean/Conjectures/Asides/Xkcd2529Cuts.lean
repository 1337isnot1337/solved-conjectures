import Conjectures.Asides.Xkcd2529Time

/-! # A renewal time separates two bridges at a horizontal line -/

namespace MarbleWalk.Bridges
open Finset
open scoped Classical
noncomputable section

structure Cut (w : Path) (i : ℕ) : Prop where
  le : i ≤ len w
  left : ∀ j ≤ i, y w j ≤ y w i
  right : ∀ j, i < j → j ≤ len w → y w i < y w j

def renew (w : Path) := (range (len w)).filter (Cut w)
def Atom (w : Path) := Arch w ∧ 0 < len w ∧ (renew w).card = 1

variable {a b w : Path} {i j : ℕ}

theorem y_left (ha : Valid a) (hb : Valid b) (hi : i ≤ len a) :
    y (join a b) i = y a i := by rw [y,pos_left ha hb hi]; rfl

theorem y_right (ha : Valid a) (hb : Valid b) (hi : i ≤ len b) :
    y (join a b) (len a+i) = (tip a).2 + y b i := by
  rw [y,pos_right ha hb hi,Prod.snd_add]; rfl

theorem Valid.yend (ha : Valid a) : y a (len a) = (tip a).2 := by rw [y,ha.endpos]

theorem Valid.ystart (ha : Valid a) : y a 0 = 0 := by rw [y,ha.zero]; rfl

theorem Arch.start (ha : Arch a) : Cut a 0 := by
  refine ⟨Nat.zero_le _,fun j hj => by simp [Nat.eq_zero_of_le_zero hj],?_⟩
  intro j hj hj'
  rw [ha.1.ystart]
  exact ha.low hj hj'

theorem Arch.finish (ha : Arch a) : Cut a (len a) :=
  ⟨le_rfl,fun j _ => (ha.high j).trans_eq ha.1.yend.symm,fun _ h h' => (h.not_ge h').elim⟩

theorem cut_join (ha : Arch a) (hb : Arch b) : Cut (join a b) (len a) := by
  refine ⟨by rw [len_join ha.1 hb.1]; omega,?_,?_⟩
  · intro j hj
    rw [y_left ha.1 hb.1 hj,y_left ha.1 hb.1 le_rfl,ha.1.yend]
    exact ha.high _
  · intro j hj hj'
    rw [len_join ha.1 hb.1] at hj'
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj.le
    rw [y_left ha.1 hb.1 le_rfl,ha.1.yend,y_right ha.1 hb.1 (by omega)]
    exact lt_add_of_pos_right _ (hb.low (by omega) (by omega))

theorem cut_arch (ha : Valid a) (hb : Valid b) (hw : Arch (join a b))
    (h : Cut (join a b) (len a)) : Arch a ∧ Arch b := by
  have elen := len_join ha hb
  have e : y (join a b) (len a) = (tip a).2 := (y_left ha hb le_rfl).trans ha.yend
  refine ⟨⟨ha,?_,?_⟩,⟨hb,?_,?_⟩⟩
  · intro p hp ne
    exact hw.2.1 _ (List.mem_append_right _ hp) ne
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := ha.time hp
    exact (y_left ha hb hi).symm.le.trans ((h.left i hi).trans_eq e)
  · intro p hp ne
    obtain ⟨i,hi,rfl⟩ := hb.time hp
    have hp : 0 < i := Nat.pos_of_ne_zero (fun h => ne (h ▸ hb.zero))
    have g := h.right (len a+i) (by omega) (by omega)
    rw [e,y_right ha hb hi] at g
    change 0 < y b i
    omega
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := hb.time hp
    have g := hw.high (len a+i)
    rw [join_tip _ hb.walk,Prod.snd_add,y_right ha hb hi] at g
    exact le_of_add_le_add_left g

theorem arch_split (hw : Arch w) (hi : Cut w i) :
    ∃ a b, Arch a ∧ Arch b ∧ len a = i ∧ join a b = w := by
  obtain ⟨a,b,ha,hb,rfl,rfl⟩ := split_at hw.1 hi.le
  obtain ⟨h₁,h₂⟩ := cut_arch ha hb hw hi
  exact ⟨a,b,h₁,h₂,rfl,rfl⟩

theorem mem_renew : i ∈ renew w ↔ i < len w ∧ Cut w i := by
  simp only [renew,mem_filter,mem_range]

theorem cut_left (ha : Arch a) (hb : Arch b) (hi : i ≤ len a) :
    Cut (join a b) i ↔ Cut a i := by
  have g := cut_join ha hb
  have e := len_join ha.1 hb.1
  have hh := y_left ha.1 hb.1 hi
  constructor
  · intro h
    refine ⟨hi,fun j hj => ?_,fun j hj hj' => ?_⟩
    · rw [← hh,← y_left ha.1 hb.1 (hj.trans hi)]
      exact h.left j hj
    · rw [← hh,← y_left ha.1 hb.1 hj']
      exact h.right j hj (by omega)
  · intro h
    refine ⟨by omega,fun j hj => ?_,fun j hj hj' => ?_⟩
    · rw [hh,y_left ha.1 hb.1 (hj.trans hi)]
      exact h.left j hj
    · by_cases h' : j ≤ len a
      · rw [hh,y_left ha.1 hb.1 h']
        exact h.right j hj h'
      · exact (g.left i hi).trans_lt (g.right j (by omega) hj')

theorem cut_right (ha : Arch a) (hb : Arch b) (hi : i ≤ len b) :
    Cut (join a b) (len a+i) ↔ Cut b i := by
  have g := cut_join ha hb
  have e := len_join ha.1 hb.1
  have hh := y_right ha.1 hb.1 hi
  constructor
  · intro h
    refine ⟨hi,fun j hj => ?_,fun j hj hj' => ?_⟩
    · have h' := h.left (len a+j) (by omega)
      rw [hh,y_right ha.1 hb.1 (hj.trans hi)] at h'
      exact le_of_add_le_add_left h'
    · have h' := h.right (len a+j) (by omega) (by omega)
      rw [hh,y_right ha.1 hb.1 hj'] at h'
      exact lt_of_add_lt_add_left h'
  · intro h
    refine ⟨by omega,fun j hj => ?_,fun j hj hj' => ?_⟩
    · by_cases h' : len a ≤ j
      · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h'
        rw [hh,y_right ha.1 hb.1 (by omega)]
        exact add_le_add le_rfl (h.left k (by omega))
      · apply (g.left j (by omega)).trans
        rcases Nat.eq_zero_or_pos i with rfl|h₀
        · exact le_rfl
        · exact (g.right _ (by omega) (by omega)).le
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show len a ≤ j by omega)
      rw [hh,y_right ha.1 hb.1 (by omega)]
      exact add_lt_add_right (h.right _ (by omega) (by omega)) _

theorem renew_join (ha : Arch a) (hb : Arch b) :
    renew (join a b) = renew a ∪ (renew b).image (len a + ·) := by
  ext i
  simp only [mem_union,mem_image,mem_renew,len_join ha.1 hb.1]
  constructor
  · rintro ⟨hi,h⟩
    by_cases h' : i < len a
    · exact Or.inl ⟨h',(cut_left ha hb h'.le).mp h⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h')
    exact Or.inr ⟨j,⟨by omega,(cut_right ha hb (by omega)).mp h⟩,rfl⟩
  · rintro (⟨hi,h⟩|⟨j,⟨hj,h⟩,rfl⟩)
    · exact ⟨by omega,(cut_left ha hb hi.le).mpr h⟩
    · exact ⟨by omega,(cut_right ha hb hj.le).mpr h⟩

theorem renew_count (ha : Arch a) (hb : Arch b) :
    (renew (join a b)).card = (renew a).card + (renew b).card := by
  rw [renew_join ha hb,card_union_of_disjoint,card_image_of_injective _ (add_right_injective _)]
  rw [disjoint_left]
  intro i hi h
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  have := (mem_renew.mp hi).1
  omega

end
end MarbleWalk.Bridges
