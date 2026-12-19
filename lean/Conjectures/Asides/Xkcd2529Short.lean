import Conjectures.Asides.Xkcd2529Preserve

/-! # The cost of undoing one short unfolding -/

namespace MarbleWalk.Bridges
open Finset
open scoped Classical
noncomputable section

def shortZ (L : ℕ) (w : Path) := (zig w).filter fun p => p.2-p.1 < L

def groupZ (a : ℝ) (j n : ℕ) (w : Path) :=
  Bridge w ∧ 2*a*n + j ≤ ((zig w).card:ℝ)

variable {w : Path} {a : ℝ} {n L j : ℕ}

theorem short_count (hL : 1 ≤ a*L) (hw : SAW n w) (hg : groupZ a j n w) :
    a*n ≤ ((shortZ L w).card:ℝ) := by
  let S := (zig w).filter fun p => ¬p.2-p.1 < L
  have h : S.card*L ≤ n := by
    have hh : ∑ p ∈ S, (p.2-p.1) ≤ len w :=
      (sum_le_sum_of_subset (filter_subset _ _)).trans (zig_length w)
    rw [len_eq hw] at hh
    apply le_trans _ hh
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun _ hp => le_of_not_gt (mem_filter.mp hp).2
  have h₀ : (S.card:ℝ)*L ≤ n := by exact_mod_cast h
  have e : (shortZ L w).card + S.card = (zig w).card :=
    card_filter_add_card_filter_not _
  have e' : ((shortZ L w).card:ℝ) + S.card = (zig w).card := by exact_mod_cast e
  have ha : 0 < a := pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one hL) (Nat.cast_nonneg L)
  linarith [hg.2,mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α := ℝ) S.card),
    mul_le_mul_of_nonneg_left h₀ ha.le,Nat.cast_nonneg (α := ℝ) j]

theorem Zig.next {p : Interval} (h : Zig w p) (hw : SAW n w) (hg : groupZ a (j+1) n w) :
    SAW n (liftZ w p) ∧ groupZ a j n (liftZ w p) := by
  have ha := h.arch ⟨valid hw,hg.1⟩
  have hsub : (zig w).erase p ⊆ zig (liftZ w p) := by
    intro q hq
    obtain ⟨ne,hq⟩ := mem_erase.mp hq
    exact mem_zig.mpr (h.keep (mem_zig.mp hq) (Ne.symm ne))
  have h' : ((zig w).card:ℝ) ≤ ((zig (liftZ w p)).card:ℝ) + 1 := by
    exact_mod_cast (card_erase_add_one (mem_zig.mpr h)).symm.le.trans
      (Nat.add_le_add_right (card_le_card hsub) 1)
  have hv := ha.1.walk
  rw [len_lift,len_eq hw] at hv
  refine ⟨hv,ha.2,?_⟩
  have := hg.2
  rw [Nat.cast_succ] at this
  linarith

theorem unfold_count (a : ℝ) (j n L : ℕ) :
    ∑ w ∈ (space n).filter (groupZ a (j+1) n), (shortZ L w).card ≤
      ∑ w ∈ (space n).filter (groupZ a j n), (renew w).card * L := by
  let X := (space n).filter (groupZ a (j+1) n)
  let Y := (space n).filter (groupZ a j n)
  let S : Finset (Σ _ : Path, Interval) := X.sigma (shortZ L)
  let T : Finset (Σ _ : Path, Interval) := Y.sigma fun v => renew v ×ˢ range L
  have e₁ : S.card = ∑ w ∈ X, (shortZ L w).card := card_sigma _ _
  have e₂ : T.card = ∑ w ∈ Y, (renew w).card * L := by simp [T,card_sigma,card_product]
  change (∑ w ∈ X, _) ≤ ∑ w ∈ Y, _
  rw [← e₁,← e₂]
  let f : (Σ _ : Path, Interval) → (Σ _ : Path, Interval) :=
    fun x => ⟨liftZ x.1 x.2,x.2.1,x.2.2-x.2.1⟩
  let g : (Σ _ : Path, Interval) → (Σ _ : Path, Interval) :=
    fun x => let p := (x.2.1,x.2.1+x.2.2)
             ⟨liftZ x.1 p,p⟩
  have left (x : Σ _ : Path, Interval) (hx : x ∈ S) : g (f x) = x := by
    obtain ⟨w,⟨i,j⟩⟩ := x
    obtain ⟨hw,hp⟩ := mem_sigma.mp hx
    have h := mem_zig.mp (mem_filter.mp hp).1
    have he : i ≤ j := h.lt.le
    simp only [g,f,Nat.add_sub_of_le he]
    rw [h.undo (valid (mem_space.mp (mem_filter.mp hw).1))]
  apply card_le_card_of_injOn f
  · intro x hx
    obtain ⟨hw,hp⟩ := mem_sigma.mp hx
    obtain ⟨hs,hg⟩ := mem_filter.mp hw
    have h := mem_zig.mp (mem_filter.mp hp).1
    obtain ⟨hv,hv'⟩ := h.next (mem_space.mp hs) hg
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_space.mpr hv,hv'⟩,
      mem_product.mpr ⟨h.renew,mem_range.mpr (mem_filter.mp hp).2⟩⟩
  · intro x hx y hy e
    exact (left x hx).symm.trans ((congrArg g e).trans (left y hy))

end
end MarbleWalk.Bridges
