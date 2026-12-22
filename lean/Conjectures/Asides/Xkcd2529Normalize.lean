import Conjectures.Asides.Xkcd2529Placed

/-! # Exactly one placement has its spatial minimum at rank zero -/

namespace MarbleWalk.Sweep
open Finset Perfect
noncomputable section

def alignedWith (v : Point) (N k : ℕ) (w : Path) :=
  ∀ p ∈ beads N k w, ∀ q ∈ beads N k w, parallel v (p-q)

instance (v : Point) (N k : ℕ) (w : Path) : Decidable (alignedWith v N k w) := by
  unfold alignedWith
  infer_instance

namespace Axis
variable (d : Axis) {k i j r : ℕ} {w : Path}

def ranks (k : ℕ) (w : Path) (l r : ℕ) :=
  (Icc l r).filter fun i => d.fits (Icc l r) k i w

theorem small {p : Point} (hw : SAW (d.N*(k+1)) w) (h : alignedWith d.v d.N (k+1) w)
    (hp : p ∈ beads d.N (k+1) w) :
    ∃ t : ℤ, -3*k ≤ t ∧ t ≤ 3*k ∧ p-tip w = along d.v t := by
  induction k generalizing w with
  | zero =>
    have he : p = tip w := by simpa [beads,marks,tip] using hp
    exact ⟨0,by simp,by simp,by simp [he,along];rfl⟩
  | succ k ih =>
    obtain ⟨a,b,ha,hb,rfl⟩ := cut (show SAW (d.N*(k+1)+d.N) w by rw [← Nat.mul_succ]; exact hw)
    unfold alignedWith at h
    rw [Short.beads_step d.positive ha hb hw] at hp h
    have hm := d.last_bead k a
    have he : parallel d.v (tip b) := by
      simpa using h _ (mem_insert_self _ _) _ (mem_insert_of_mem hm)
    obtain ⟨u,hu1,hu2,hu⟩ := d.jump_size (tip_class hb) he
    rw [join_tip _ hb]
    rcases mem_insert.mp hp with rfl|hp
    · exact ⟨0,by omega,by omega,by simp [along];rfl⟩
    obtain ⟨t,ht1,ht2,ht⟩ := ih ha
      (fun _ hx _ hy => h _ (mem_insert_of_mem hx) _ (mem_insert_of_mem hy)) hp
    exact ⟨t-u,by omega,by omega,by rw [along_sub,← ht,← hu];abel⟩

theorem possible (hw : SAW (d.N*(k+1)) w) (hr : 6*k ≤ r) :
    (d.ranks (k+1) w 0 r).Nonempty ↔ alignedWith d.v d.N (k+1) w := by
  constructor
  · rintro ⟨i,hi⟩ p hp q hq
    have h := (mem_filter.mp hi).2
    obtain ⟨u,_,hu⟩ := h p hp
    obtain ⟨t,_,ht⟩ := h q hq
    have e : p-q = along d.v ((u:ℤ)-t) := by
      rw [along_sub]
      change p-q = d.pos u - d.pos t
      rw [← hu,← ht];abel
    rw [e]
    exact along_parallel _ _
  intro h
  refine ⟨3*k,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩⟩
  intro p hp
  obtain ⟨t,ht1,ht2,ht⟩ := d.small hw h hp
  refine ⟨(3*(k:ℤ)+t).toNat,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  rw [sub_add_eq_add_sub,show d.pos (3*k) + p - tip w =
    d.pos (3*k) + (p - tip w) by abel,ht,pos,pos,← along_add]
  congr 1
  omega

theorem nested : d.ranks k w 1 r ⊆ d.ranks k w 0 r := by
  intro i hi
  obtain ⟨hi,h⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨Icc_subset_Icc_left (by decide) hi,?_⟩
  intro p hp
  obtain ⟨j,hj,e⟩ := h p hp
  exact ⟨j,Icc_subset_Icc_left (by decide) hj,e⟩

theorem right_of (hi : i ∈ d.ranks k w 0 r) (hj : j ∈ d.ranks k w 0 r) (he : i < j) :
    j ∈ d.ranks k w 1 r := by
  obtain ⟨hl,hf⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,(mem_Icc.mp hl).2⟩,?_⟩
  intro p hp
  obtain ⟨u,_,hu⟩ := (mem_filter.mp hi).2 p hp
  obtain ⟨t,ht,et⟩ := hf p hp
  have e : t+i = u+j := by
    apply d.unique
    rw [pos_add,pos_add,← hu,← et];abel
  exact ⟨t,mem_Icc.mpr ⟨by omega,(mem_Icc.mp ht).2⟩,et⟩

theorem lower (hi : i ∈ d.ranks k w 1 r) : i-1 ∈ d.ranks k w 0 r ∧ i-1 < i := by
  obtain ⟨hi,h⟩ := mem_filter.mp hi
  rw [mem_Icc] at hi
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩,by omega⟩
  intro p hp
  obtain ⟨j,hj,e⟩ := h p hp
  rw [mem_Icc] at hj
  refine ⟨j-1,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  apply add_right_cancel (b := d.pos 1)
  calc
    _ = (d.pos (i-1)+d.pos 1) - tip w + p := by abel
    _ = _ := by rw [← pos_add,← pos_add,Nat.sub_add_cancel hi.1,Nat.sub_add_cancel hj.1,e]

theorem rank_count (hw : SAW (d.N*(k+1)) w) (hr : 6*k ≤ r) :
    (d.ranks (k+1) w 0 r).card = (if alignedWith d.v d.N (k+1) w then 1 else 0) +
      (d.ranks (k+1) w 1 r).card := by
  let t := d.ranks (k+1) w 0 r
  let u := d.ranks (k+1) w 1 r
  simp only [← d.possible hw hr]
  change t.card = (if t.Nonempty then 1 else 0) + u.card
  by_cases h : t.Nonempty
  · let i := t.min' h
    have hi : i ∈ t := min'_mem t h
    have hm : ∀ j ∈ t, i ≤ j := fun j hj => min'_le t j hj
    have hu : i ∉ u := fun hx => (d.lower hx).2.not_ge (hm _ (d.lower hx).1)
    have he : t = insert i u := by
      ext j
      rw [mem_insert]
      exact ⟨fun hj => (hm _ hj).eq_or_lt.imp Eq.symm (d.right_of hi hj),
        fun hj => hj.elim (fun e => e.symm ▸ hi) (fun h' => d.nested h')⟩
    rw [ite_eq_left h,he,card_insert_of_notMem hu,add_comm]
  have hz := not_nonempty_iff_eq_empty.mp h
  have hu : u = ∅ := not_nonempty_iff_eq_empty.mp (fun hx => h (hx.mono d.nested))
  rw [ite_eq_right h,hz,hu,card_empty,add_zero]

end Axis
end
end MarbleWalk.Sweep
