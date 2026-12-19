import Conjectures.Asides.Xkcd2529BridgeCost

/-! # Displacement classes and the power-mean bound used for a perfect line -/

namespace MarbleWalk.Perfect
open Finset Bridges
open scoped Classical
noncomputable section

def classes (N : ℕ) : Finset Point :=
  (range (N+1) ×ˢ range (N+1)).image fun (i,j) => ((i:ℤ)+j-N,(i:ℤ)-j)

theorem classes_le (N : ℕ) : (classes N).card ≤ (N+1)^2 := by
  unfold classes
  exact card_image_le.trans_eq (by rw [card_product,card_range,sq])

theorem classes_pos (N : ℕ) : 0 < (classes N).card := by
  apply card_pos.mpr
  exact ⟨_,mem_image.mpr ⟨(0,0),by simp,rfl⟩⟩

theorem tip_class {N : ℕ} {w : Path} (hw : SAW N w) : tip w ∈ classes N := by
  induction N generalizing w with
  | zero =>
    rw [← mem_walks,walks,List.mem_singleton] at hw
    subst w
    exact mem_image.mpr ⟨(0,0),by simp,rfl⟩
  | succ n ih =>
    cases w with
    | nil => have := hw.1; simp at this
    | cons p w =>
      rw [← mem_walks,walks,mem_step,mem_walks] at hw
      obtain ⟨⟨i,j⟩,hij,e⟩ := mem_image.mp (ih hw.1)
      simp only [mem_product,mem_range] at hij
      have ha : Adj (tip w) p := hw.2.1
      rw [← e,← mem_neighbors] at ha
      simp only [neighbors,List.mem_cons,List.not_mem_nil,or_false] at ha
      change p ∈ classes (n+1)
      apply mem_image.mpr
      rcases ha with rfl|rfl|rfl|rfl
      · exact ⟨(i+1,j+1),by simp; omega,Prod.ext (by dsimp; omega) (by dsimp; omega)⟩
      · exact ⟨(i,j),by simp; omega,Prod.ext (by dsimp; omega) rfl⟩
      · exact ⟨(i+1,j),by simp; omega,Prod.ext (by dsimp; omega) (by dsimp; omega)⟩
      · exact ⟨(i,j+1),by simp; omega,Prod.ext (by dsimp; omega) (by dsimp; omega)⟩

def group (N : ℕ) (v : Point) := (bridges N).filter fun w => tip w = v

theorem group_sum (N : ℕ) :
    (bridges N).card = ∑ v ∈ classes N, (group N v).card :=
  card_eq_sum_card_fiberwise (f := tip) fun _ hw => tip_class (mem_space.mp (mem_filter.mp hw).1)

private theorem supporting (r : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (r+1:ℝ) * x * y^r ≤ x^(r+1) + r * y^(r+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    push_cast
    have h := mul_le_mul_of_nonneg_left ih hx
    have e : 0 ≤ (r+1:ℝ)*y^r*(x-y)^2 := by positivity
    simp only [pow_succ] at h ⊢
    linarith

theorem power_mean {α : Type} (s : Finset α) (hs : 0 < s.card) (f : α → ℕ) (r : ℕ) :
    (∑ i ∈ s, f i)^(r+1) ≤ s.card^r * ∑ i ∈ s, (f i)^(r+1) := by
  let d : ℝ := s.card
  let b : ℝ := ∑ i ∈ s, (f i:ℝ)
  have hd : 0 < d := by unfold d; exact_mod_cast hs
  have hb : 0 ≤ b := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h := sum_le_sum (s := s) fun i _ =>
    supporting r (show 0 ≤ d*(f i:ℝ) by positivity) hb
  simp only [mul_pow,sum_add_distrib,← sum_mul,← mul_sum,sum_const,nsmul_eq_mul] at h
  change (r+1:ℝ)*(d*b)*b^r ≤ d^(r+1) * (∑ i ∈ s, (f i:ℝ)^(r+1)) + d*r*b^(r+1) at h
  have he : b^(r+1) ≤ d^r * ∑ i ∈ s, (f i:ℝ)^(r+1) := by
    apply le_of_mul_le_mul_left _ hd
    simp only [pow_succ] at h ⊢
    linarith
  unfold b d at he
  exact_mod_cast he

end
end MarbleWalk.Perfect
