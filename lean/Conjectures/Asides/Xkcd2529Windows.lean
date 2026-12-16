import Conjectures.Asides.Xkcd2529Risk

/-! # Comparing a segment of a walk with a walk in isolation -/

namespace MarbleWalk
open Finset
open scoped Classical
noncomputable section

variable {a b : Path} {n m : ℕ}

theorem piece_right (hb : SAW m b) (a : Path) (i l : ℕ) :
    piece (join a b) (m+i) l = piece a i l := by
  have len : (shift (tip a) b.dropLast).length = m := by rw [shift_length,hb.body_length]
  rw [join,piece,← List.drop_drop,List.drop_left' len]
  rfl

theorem piece_left (ha : SAW n a) (hb : SAW m b) :
    piece (join a b) 0 (m+1) = shift (tip a) b := by
  have len : (shift (tip a) b).length = m+1 := by rw [shift_length,hb.1]
  obtain ⟨t,e⟩ := List.head?_eq_some_iff.mp ha.first
  have eq : join a b = shift (tip a) b ++ t := by
    rw [join]
    conv => rhs; arg 1; arg 2; rw [← hb.recover]
    simp only [shift, List.map_append, List.map_singleton, origin_zero, add_zero,
      List.append_assoc,List.singleton_append]
    exact congrArg (_ ++ ·) e
  rw [eq,piece,List.drop_zero,List.take_left' len]

theorem piece_of_left (ha : SAW n a) (hb : SAW m b) {i l : ℕ} (h : i+l ≤ m+1) :
    piece (join a b) i l = shift (tip a) (piece b i l) := by
  have e := piece_piece (join a b) (i := 0) h
  rw [piece_left ha hb,piece_shift,zero_add] at e
  exact e.symm

theorem split_weight {P Q R : Path → Prop}
    (h : ∀ a b, SAW n a → SAW m b → P (join a b) → Q a ∧ R b) :
    weight (n+m) P ≤ weight n Q * weight m R := by
  have e : (space (n+m)).filter P ⊆
      (((space n).filter Q) ×ˢ ((space m).filter R)).image fun p => join p.1 p.2 := by
    intro w hw
    obtain ⟨hw,hp⟩ := mem_filter.mp hw
    obtain ⟨a,b,ha,hb,rfl⟩ := cut (mem_space.mp hw)
    obtain ⟨hq,hr⟩ := h a b ha hb hp
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨mem_filter.mpr ⟨mem_space.mpr ha,hq⟩,
      mem_filter.mpr ⟨mem_space.mpr hb,hr⟩⟩,rfl⟩
  have hv : volume (n+m) P ≤ volume n Q * volume m R := by
    rw [volume_eq, volume_eq,volume_eq]
    exact_mod_cast (card_le_card e).trans (card_image_le.trans_eq (card_product _ _))
  unfold weight
  rw [Nat.cast_add,neg_add,add_mul,Real.exp_add,mul_mul_mul_comm
    (Real.exp (-(n:ℝ)*Real.log μ)) (volume n Q)]
  exact mul_le_mul_of_nonneg_left hv (by positivity)

def LocalEvent (P : Path → Prop) := ∀ v x, P (shift x v) → P v

theorem window_weight {s t j : ℕ} {P Q : Path → Prop}
    (size : n = s + t + j) (localQ : LocalEvent Q)
    (h : ∀ w, P w → Q (piece w s (t+1))) :
    weight n P ≤ weight j (fun _ => True) * weight t Q * weight s (fun _ => True) := by
  rw [size,show s+t+j = j+t+s by omega]
  refine split_weight (Q := fun a => Q (piece a 0 (t+1))) (R := fun _ => True) ?_ |>.trans ?_
  · intro a b _ hb hp
    have e := h _ hp
    rw [← Nat.add_zero s, piece_right hb] at e
    exact ⟨e,trivial⟩
  · apply mul_le_mul_of_nonneg_right _ (weight_nonneg _ _)
    apply split_weight
    intro a b ha hb hp
    rw [piece_left ha hb] at hp
    exact ⟨trivial,localQ b _ hp⟩

/-- Uniform control on all pieces no longer than N. -/
def Excess (N : ℕ) (u : ℝ) :=
  ∀ j ≤ N, logCount j - j * Real.log μ ≤ u

theorem Excess.bound {N : ℕ} {u : ℝ} (ex : Excess N u) {j : ℕ} (hj : j ≤ N) :
    weight j (fun _ => True) ≤ Real.exp u := by
  rw [weight_all,Real.exp_le_exp]
  exact ex j hj

theorem window_chance {s t : ℕ} {u z : ℝ} (ex : Excess n u) (size : s+t ≤ n)
    {P Q : Path → Prop} (localQ : LocalEvent Q) (h : ∀ w, P w → Q (piece w s (t+1)))
    (hp : chance t Q ≤ Real.exp z) :
    chance n P ≤ Real.exp (3*u+z) := by
  apply (chance_le_weight n P).trans
  apply (window_weight (j := n-(s+t)) (by omega) localQ h).trans
  have e : weight t Q ≤ Real.exp u * Real.exp z := by
    rw [weight_eq t Q]
    exact mul_le_mul (ex.bound (by omega)) hp (chance_nonneg _ _) (Real.exp_pos _).le
  apply (mul_le_mul (mul_le_mul (ex.bound (Nat.sub_le _ _)) e (weight_nonneg _ _)
    (Real.exp_pos _).le) (ex.bound (by omega : s ≤ n)) (weight_nonneg _ _) (by positivity)).trans
  simp only [← Real.exp_add,Real.exp_le_exp]
  linarith

end
end MarbleWalk
