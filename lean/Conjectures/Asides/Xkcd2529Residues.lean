import Conjectures.Asides.Xkcd2529Spaced

/-! # Partition the marks into well-spaced subsequences -/

namespace MarbleWalk.Quantitative
open Finset Blocks
open scoped Classical
noncomputable section

def sectionAt (k s r : ℕ) := (range k).filter fun i => i%s = r

variable {N k s r m : ℕ}

theorem section_card (hs : k ≤ s*m) : (sectionAt k s r).card ≤ m := by
  let f := fun i => r+s*i
  have h : sectionAt k s r ⊆ (range m).image f := by
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    refine mem_image.mpr ⟨i/s,mem_range.mpr ?_,by unfold f;rw [← he,Nat.mod_add_div]⟩
    by_contra! h
    have h' := Nat.mul_le_mul_left s h
    have := Nat.mul_div_le i s
    have := mem_range.mp hi
    omega
  exact (card_le_card h).trans (card_image_le.trans_eq (card_range _))

theorem section_gap {i j : ℕ} (hi : i ∈ sectionAt k s r) (hj : j ∈ sectionAt k s r)
    (h : i < j) : i+s ≤ j := by
  have e := (mem_filter.mp hi).2
  have f := (mem_filter.mp hj).2
  have a := Nat.mod_add_div i s
  have b := Nat.mod_add_div j s
  have ht : i/s < j/s := by
    by_contra! hn
    have := Nat.mul_le_mul_left s hn
    omega
  have he := Nat.mul_le_mul_left s ht
  rw [Nat.mul_succ] at he
  omega

def hasTriple (N : ℕ) (T : Finset ℕ) (w : Path) :=
  ∃ i ∈ T, ∃ j ∈ T, ∃ q ∈ T, i < j ∧ j < q ∧ inlineAt (N*i) (N*j) (N*q) w

private theorem three_indices (T : Finset ℕ) (h : 2 < T.card) :
    ∃ i ∈ T, ∃ j ∈ T, ∃ q ∈ T, i < j ∧ j < q := by
  have ht := card_pos.mp (show 0 < T.card by omega)
  let i := T.min' ht
  let q := T.max' ht
  have hb : (T.erase i).card + 1 = T.card := card_erase_add_one (min'_mem T ht)
  have hc : (T.erase i).card ≤ ((T.erase i).erase q).card + 1 := by
    conv_rhs => rw [card_erase_eq_ite]
    split <;> omega
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < ((T.erase i).erase q).card by omega)
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  obtain ⟨hne',hj⟩ := mem_erase.mp hj
  exact ⟨i,min'_mem T ht,j,hj,q,max'_mem T ht,
    lt_of_le_of_ne (min'_le T _ hj) (Ne.symm hne'),lt_of_le_of_ne (le_max' T _ hj) hne⟩

theorem section_score (hN : 0 < N) (hs : k ≤ s*m) (r : ℕ) {w : Path} (hw : SAW (N*k) w)
    (l : Line) :
    (((sectionAt k s r).filter fun i => l.On (mark N i w)).card:ℝ) ≤
      2 + m * bit (hasTriple N (sectionAt k s r) w) := by
  let T := (sectionAt k s r).filter fun i => l.On (mark N i w)
  by_cases h : 2 < T.card
  · obtain ⟨i,hi,j,hj,q,hq,hij,hjq⟩ := three_indices T h
    obtain ⟨hi,hl⟩ := mem_filter.mp hi
    obtain ⟨hj,hl'⟩ := mem_filter.mp hj
    obtain ⟨hq,hl''⟩ := mem_filter.mp hq
    have inside {a} (ha : a ∈ sectionAt k s r) : N*a < w.length := by
      rw [hw.1]
      exact Nat.lt_succ_of_le (Nat.mul_le_mul_left N (mem_range.mp (mem_filter.mp ha).1).le)
    have hne : mark N i w ≠ mark N q w := fun he => (hij.trans hjq).ne
      (Nat.eq_of_mul_eq_mul_left hN (site_inj hw.2.2 (inside hi) (inside hq) he))
    have e : hasTriple N (sectionAt k s r) w :=
      ⟨i,hi,j,hj,q,hq,hij,hjq,(exists_line (mark N i w) (mark N q w)).choose_spec _
        (Line.aligned_of_on hne hl hl'' hl')⟩
    rw [bit_true e,mul_one]
    have he : T.card ≤ m := (card_filter_le _ _).trans (section_card hs)
    exact (Nat.cast_le.mpr he).trans (le_add_of_nonneg_left (by norm_num))
  rw [show (2:ℝ) = (↑(2:ℕ):ℝ) by norm_num]
  exact (Nat.cast_le.mpr (not_lt.mp h)).trans
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (bit_nonneg _)))

theorem combined (hN : 0 < N) (hs : k ≤ s*m) (hp : 0 < s) {w : Path} (hw : SAW (N*k) w) :
    (maximum N k w:ℝ) ≤ ∑ r ∈ range s, (2 + m * bit (hasTriple N (sectionAt k s r) w)) := by
  obtain ⟨l,hl⟩ := (score_spec (beads N k w)).2
  let W := fun r => (sectionAt k s r).filter fun i => l.On (mark N i w)
  have e : l.trace (beads N k w) ⊆ (range s).biUnion fun r => (W r).image (fun i => mark N i w) := by
    intro p hp'
    obtain ⟨hp',hpl⟩ := Line.mem_trace.mp hp'
    rw [beads_eq hw] at hp'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp'
    exact mem_biUnion.mpr ⟨i%s,mem_range.mpr (Nat.mod_lt _ hp),
      mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨hi,rfl⟩,hpl⟩,rfl⟩⟩
  have ht : maximum N k w ≤ ∑ r ∈ range s, (W r).card := by
    rw [maximum,← hl]
    exact (card_le_card e).trans ((card_biUnion_le).trans (sum_le_sum fun _ _ => card_image_le))
  apply (Nat.cast_le (α := ℝ) |>.mpr ht).trans
  rw [Nat.cast_sum]
  exact sum_le_sum fun r _ => section_score hN hs r hw l

end
end MarbleWalk.Quantitative
