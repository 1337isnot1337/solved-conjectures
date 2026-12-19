import Conjectures.StrongSixSlopeCount
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Projection fibers when the carries have no effect

A nonzero row of the projection tests a linear combination of the
coordinates and their squared norm. Fixing all but a suitable coordinate
reduces each fiber to at most two choices for the remaining coordinate.
-/

namespace StrongSixShift
open Finset Matrix
open scoped Classical
noncomputable section

variable {H K U F : Type} {A b h p : ℕ} [Field F]

private theorem roots [CharP F p] (ha : A ≤ p) {a u : F} (h : a ≠ 0 ∨ u ≠ 0)
    (T : Finset (Fin A))
    (ht : ∀ x ∈ T, ∀ y ∈ T, a*(x.val : F)^2 + u*x.val = a*(y.val : F)^2 + u*y.val) :
    T.card ≤ 2 := by
  have diff (x y : Fin A) (h : x ≠ y) : (x.val : F) ≠ y.val := by
    intro eq
    exact h (Fin.ext ((CharP.natCast_injOn_Iio F p)
      (x.isLt.trans_le ha) (y.isLt.trans_le ha) eq))
  have pair (x y) (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y) :
      a*((x.val : F)+y.val) + u = 0 := by
    have eq : ((x.val : F)-y.val) * (a*(x.val+y.val) + u) = 0 := by
      calc
        _ = (a*(x.val : F)^2 + u*x.val) - (a*(y.val : F)^2 + u*y.val) := by
          ring
        _ = 0 := sub_eq_zero.mpr (ht _ hx _ hy)
    exact (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr (diff _ _ hne))
  by_contra! hbig
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := two_lt_card_iff.mp hbig
  have e₁ := pair x y hx hy hxy
  have e₂ := pair x z hx hz hxz
  have e : a*((y.val : F)-z.val) = 0 := by
    calc
      _ = (a*((x.val : F)+y.val)+u) - (a*((x.val : F)+z.val)+u) := by ring
      _ = 0 := by rw [e₁,e₂,sub_self]
  have ha' := (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr (diff _ _ hyz))
  exact (h.resolve_left (not_not.mpr ha')) (by simpa [ha'] using e₁)

variable [Fintype H] [DecidableEq H]

/-- If every coordinate line in direction i meets G at most twice,
then G has density at most 2/A. -/
theorem line_bound (G : Finset (H → Fin A)) (i : H)
    (h : ∀ z : H → Fin A, (univ.filter fun t : Fin A => Function.update z i t ∈ G).card ≤ 2) :
    G.card * A ≤ 2 * Fintype.card (H → Fin A) := by
  let T (z : H → Fin A) := univ.filter fun t : Fin A => Function.update z i t ∈ G
  let swap (x : (H → Fin A) × Fin A) : Σ _ : H → Fin A, Fin A :=
    ⟨Function.update x.1 i x.2,x.1 i⟩
  let undo (x : Σ _ : H → Fin A, Fin A) := (Function.update x.1 i x.2,x.1 i)
  have inv : Function.LeftInverse undo swap := by
    rintro ⟨x,t⟩
    simp [undo,swap,Function.update_eq_self]
  have bound : (G ×ˢ (univ : Finset (Fin A))).card ≤ (univ.sigma T).card := by
    apply card_le_card_of_injOn swap _ inv.injective.injOn
    rintro ⟨x,t⟩ hx
    have hx' := (mem_product.mp hx).1
    simp [swap,T,Function.update_eq_self,hx']
  rw [card_product,card_univ,Fintype.card_fin,card_sigma] at bound
  exact bound.trans ((sum_le_sum (fun z _ => h z)).trans_eq (by simp [mul_comm]))

def quadratic (a : F) (u : H → F) (z : H → Fin A) :=
  ∑ i : H, (a*((z i).val : F)^2 + u i * (z i).val)

/-- A nonconstant diagonal quadratic equation on the parameter grid. -/
theorem quadratic_bound [CharP F p] (ha : A ≤ p) (a : F) (u : H → F)
    (hne : ∃ i, a ≠ 0 ∨ u i ≠ 0) (w : F) :
    (univ.filter fun z : H → Fin A => quadratic a u z = w).card * A ≤
      2 * Fintype.card (H → Fin A) := by
  obtain ⟨i,hi⟩ := hne
  apply line_bound _ i
  intro z
  apply roots ha hi
  intro x hx y hy
  let q (j : H) (v : Fin A) := a*(v.val : F)^2 + u j * v.val
  have eval (t : Fin A) : quadratic a u (Function.update z i t) =
      (∑ j ∈ univ.erase i, q j (z j)) + q i t := by
    rw [quadratic,← sum_erase_add _ _ (mem_univ i)]
    congr 1
    · exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    · rw [Function.update_self]
  simp only [mem_filter,mem_univ,true_and,eval] at hx hy
  exact add_left_cancel (hx.trans hy.symm)

omit [DecidableEq H] in
private theorem digit_sum (c : Carries H A b h) (aux : (H → Fin A) → U → F)
    (hb : 0 < b) (z : H → Fin A) (j : Option H)
    (fit : 0 ≤ encoded (coordinates z) j ∧
      encoded (coordinates z) j < (b : ℤ)^blockLength h j) :
    ∑ i : Fin (blockLength h j), (b : F)^i.val * slopeTable c aux z (.inl ⟨j,i⟩) =
      (encoded (coordinates z) j : F) := by
  let d := ordinary b (encoded (coordinates z) j)
  let e := blockCarry (n := blockLength h j) (c z j)
  have eq : ∑ i ∈ range (blockLength h j), (b : ℤ)^i*signed b d e i =
      encoded (coordinates z) j := by
    rw [recombine b (by simp [e,blockCarry]) (by simp [e,blockCarry])]
    exact ordinary_recombine (Int.ofNat_lt.mpr hb) fit.1 fit.2
  rw [← Fin.sum_univ_eq_sum_range] at eq
  have he := congrArg (fun v : ℤ => (v : F)) eq
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast] at he
  exact he

/-- The coefficient of each interior carry in each projected row is zero. -/
def KillsCarries (b : ℕ) (L : Matrix K (Blocks H h ⊕ U) F) : Prop :=
  ∀ k j i (hi : i+1 < blockLength h j),
    L k (.inl ⟨j,⟨i+1,hi⟩⟩) = (b : F)*L k (.inl ⟨j,⟨i,by omega⟩⟩)

omit [Fintype H] [DecidableEq H] in
private theorem geometric (L : Matrix K (Blocks H h ⊕ U) F) (hl : L ≠ 0)
    (tail : ∀ k u, L k (.inr u) = 0) (hh : 0 < h) (kill : KillsCarries b L) :
    ∃ (k : K) (a : Option H → F), (∃ j, a j ≠ 0) ∧
      ∀ j (i : Fin (blockLength h j)), L k (.inl ⟨j,i⟩) = a j * (b : F)^i.val := by
  have pos (j : Option H) : 0 < blockLength h j := by
    cases j <;> simp only [blockLength] <;> omega
  let a (k : K) (j : Option H) := L k (.inl ⟨j,⟨0,pos j⟩⟩)
  have col (k : K) (j : Option H) (i : Fin (blockLength h j)) :
      L k (.inl ⟨j,i⟩) = a k j * (b : F)^i.val := by
    obtain ⟨i,hi⟩ := i
    induction i with
    | zero => simp [a]
    | succ i ih =>
      rw [kill _ _ _ hi,ih (by omega)]
      simp only [pow_succ]
      ac_rfl
  by_contra bad
  apply hl
  ext k t
  cases t with
  | inr u => exact tail k u
  | inl s =>
    obtain ⟨j,i⟩ := s
    have hz : a k j = 0 := by
      by_contra h
      exact bad ⟨k,a k,⟨j,h⟩,col k⟩
    rw [col,hz,zero_mul]
    rfl

omit [DecidableEq H] in
private theorem row_eval [Fintype U] (c : Carries H A b h) (aux : (H → Fin A) → U → F)
    (hb : 0 < b) (fit : ∀ z : H → Fin A, ∀ j, 0 ≤ encoded (coordinates z) j ∧
      encoded (coordinates z) j < (b : ℤ)^blockLength h j)
    (L : Matrix K (Blocks H h ⊕ U) F) (k : K) (a : Option H → F)
    (tail : ∀ u, L k (.inr u) = 0)
    (col : ∀ j (i : Fin (blockLength h j)), L k (.inl ⟨j,i⟩) = a j * (b : F)^i.val)
    (z : H → Fin A) :
    (L *ᵥ slopeTable c aux z) k = quadratic (a none) (fun j => a (some j)) z := by
  rw [mulVec,dotProduct,Fintype.sum_sum_type]
  simp_rw [tail,zero_mul,sum_const_zero,add_zero,Fintype.sum_sigma,col,mul_assoc,← mul_sum]
  simp_rw [fun j => digit_sum c aux hb z j (fit z j)]
  rw [Fintype.sum_option]
  simp only [encoded,coordinates,Int.cast_sum,Int.cast_pow,Int.cast_natCast,
    quadratic,mul_sum,sum_add_distrib]

/-- For any frozen table, a nonzero projection that kills the auxiliary
columns and all carries takes any prescribed value on at most 2/A of
the parameters. The finite statement uses integer cardinalities. -/
theorem fixed_projection [Fintype U] [Nonempty H] [CharP F p]
    (c : Carries H A b h) (aux : (H → Fin A) → U → F)
    (hb : 0 < b) (hh : 0 < h) (ha : A ≤ p)
    (fit : ∀ z : H → Fin A, ∀ j, 0 ≤ encoded (coordinates z) j ∧
      encoded (coordinates z) j < (b : ℤ)^blockLength h j)
    (L : Matrix K (Blocks H h ⊕ U) F) (hl : L ≠ 0)
    (tail : ∀ k u, L k (.inr u) = 0) (kill : KillsCarries b L) (w : K → F) :
    (univ.filter fun z => L *ᵥ slopeTable c aux z = w).card * A ≤
      2 * Fintype.card (H → Fin A) := by
  obtain ⟨k,a,⟨j,hj⟩,col⟩ := geometric L hl tail hh kill
  have hne : ∃ i, a none ≠ 0 ∨ a (some i) ≠ 0 := by
    cases j with
    | none => exact ⟨Classical.arbitrary H,.inl hj⟩
    | some i => exact ⟨i,.inr hj⟩
  refine le_trans (Nat.mul_le_mul_right A (card_le_card ?_))
    (quadratic_bound ha (a none) (fun i => a (some i)) hne (w k))
  intro z hz
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [← row_eval c aux hb fit L k a (tail k) col,(mem_filter.mp hz).2]

end
end StrongSixShift
