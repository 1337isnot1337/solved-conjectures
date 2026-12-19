import Conjectures.PerturbedSquaresDifferences
import Conjectures.PerturbedSquaresFinite

/-! Rounding the two summands with at most one carry. -/

namespace PerturbedSquares
open Finset
noncomputable section

open scoped Classical

def cut (A : Set ℕ) (X : ℕ) : Finset ℕ := (range (X+1)).filter fun s => s ∈ A

@[simp] theorem mem_cut {A : Set ℕ} {s X : ℕ} :
    s ∈ cut A X ↔ s ≤ X ∧ s ∈ A := by simp [cut]

def sums (A B : Set ℕ) : Set ℕ := {s | ∃ a ∈ A, ∃ b ∈ B, a+b = s}

theorem sums_comm (A B : Set ℕ) : sums A B = sums B A := by
  ext s
  constructor <;> rintro ⟨a,ha,b,hb,he⟩ <;> exact ⟨b,hb,a,ha,(add_comm _ _).trans he⟩

lemma gap {i j H : ℕ} (h : i < j) (hi : H ≤ i) : i^2 + 2*H < j^2 := by
  have h' := Nat.pow_le_pow_left (show i+1 ≤ j from h) 2
  nlinarith only [h',hi]

lemma div_window (x : ℕ) {H : ℕ} (hH : 0 < H) :
    H*(x/H) ≤ x ∧ x < H*(x/H)+H := by
  have he := Nat.mod_add_div x H
  have hl := Nat.mod_lt x hH
  omega

lemma round_window (x y : ℕ) {H : ℕ} (hH : 0 < H) :
    H*(x/H+y/H) ≤ x+y ∧ x+y < H*(x/H+y/H)+2*H := by
  rw [Nat.mul_add]
  have hx := div_window x hH
  have hy := div_window y hH
  omega

lemma carry {x k H : ℕ} (hH : 0 < H)
    (h : H*k ≤ x ∧ x < H*k + 2*H) : k = x/H ∨ k+1 = x/H := by
  have ha := (Nat.le_div_iff_mul_le hH).mpr (by rw [mul_comm]; exact h.1 : k*H ≤ x)
  have hb : x/H < k+2 := (Nat.div_lt_iff_lt_mul hH).mpr (by
    rw [add_mul, mul_comm k]; exact h.2)
  omega

def expand (T : Finset ℕ) : Finset (ℕ × ℕ) := T ×ˢ range 2

lemma expand_card (T : Finset ℕ) : (expand T).card = 2*T.card := by
  simp [expand, mul_comm]

def cover (T : Finset ℕ) (H : ℕ) : Finset ℕ :=
  (expand T).image fun p => p.1/H - p.2

lemma cover_sum {x y H : ℕ} {R : Finset ℕ} (hH : 0 < H) (h : x+y ∈ R) :
    x/H + y/H ∈ cover R H := by
  refine mem_image.mpr ⟨(x+y,(x+y)/H-(x/H+y/H)),?_,?_⟩
  · exact mem_product.mpr ⟨h,mem_range.mpr (by have := carry hH (round_window x y hH); omega)⟩
  · dsimp
    apply Nat.sub_sub_self
    rcases carry hH (round_window x y hH) with h|h <;> omega

lemma cells_bound {U R : Finset ℕ} {B : Set ℕ} {H : ℕ} (hH : 0 < H)
    (ha : ∀ i ∈ U, ∃ x : ℕ, x/H = i ∧ ∀ y ∈ cut B H, x+y ∈ R) :
    U.card * (cut B H).card ≤ 2*R.card := by
  choose! a ha' using ha
  let x (p : ℕ × ℕ) := a p.1 + p.2
  let f (p : ℕ × ℕ) := (x p,x p/H - p.1)
  have aux : ∀ p ∈ U ×ˢ cut B H, p.1 = x p/H ∨ p.1+1 = x p/H := by
    intro p hp
    obtain ⟨hi,hy⟩ := mem_product.mp hp
    have hy' := (mem_cut.mp hy).1
    have h := div_window (a p.1) hH
    rw [(ha' _ hi).1] at h
    exact carry hH (by unfold x; omega)
  rw [← card_product, ← expand_card]
  refine card_le_card_of_injOn f ?_ ?_
  · intro p hp
    obtain ⟨hi,hy⟩ := mem_product.mp hp
    have e := aux _ hp
    exact mem_product.mpr ⟨(ha' _ hi).2 _ hy, mem_range.mpr (by dsimp [f]; omega)⟩
  · intro p hp q hq eq
    obtain ⟨hx,he⟩ := Prod.mk.inj eq
    have ep := aux _ hp
    have eq' := aux _ hq
    rw [hx] at ep he
    have h : p.1 = q.1 := by omega
    unfold x at hx
    rw [h] at hx
    exact Prod.ext h (Nat.add_left_cancel hx)

lemma images_bound {E : Finset ℕ} {X H D : ℕ} {a b : ℕ → ℕ} {A B : Set ℕ}
    (hH : 0 < H) (hd : 1 ≤ D) (hD : DivisorBound X D)
    (ha : ∀ i ∈ E, a i ∈ A) (hb : ∀ i ∈ E, b i ∈ B)
    (he : ∀ i ∈ E, a i + b i = i^2)
    (hx : ∀ i ∈ E, H ≤ i ∧ i^2+H ≤ X)
    (hp : ∀ i ∈ E, ∀ j ∈ E, a i + b j ≤ X) :
    ∃ u v : ℕ, u * (cut B H).card ≤ 2*(cut (sums A B) X).card ∧
      v * (cut A H).card ≤ 2*(cut (sums A B) X).card ∧
      (E.card-u-v)^10 ≤ 4^10*((2*H)^2*D)^5*(2*(cut (sums A B) X).card)^9 := by
  let R := cut (sums A B) X
  let U := E.image fun i => a i/H
  let V := E.image fun i => b i/H
  let f (i : ℕ) := a i/H + b i/H
  let S := E.image f
  refine ⟨U.card,V.card,cells_bound hH ?_,cells_bound hH ?_,?_⟩
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    refine ⟨a i,rfl,fun y hy => mem_cut.mpr ⟨?_,a i,ha _ hi,y,(mem_cut.mp hy).2,rfl⟩⟩
    have := (hx i hi).2
    have := he i hi
    have := (mem_cut.mp hy).1
    omega
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    refine ⟨b i,rfl,fun y hy => mem_cut.mpr ⟨?_,y,(mem_cut.mp hy).2,b i,hb _ hi,add_comm _ _⟩⟩
    have := (hx i hi).2
    have := he i hi
    have := (mem_cut.mp hy).1
    omega
  have hw : ∀ i ∈ E, H*f i ≤ i^2 ∧ i^2 < H*f i+2*H := by
    intro i hi
    rw [← he i hi]
    exact round_window _ _ hH
  have inj : Set.InjOn f ↑E := by
    intro i hi j hj heq
    have h₁ := hw i hi
    have h₂ := hw j hj
    rw [heq] at h₁
    rcases lt_trichotomy i j with h|h|h
    · have := gap h (hx i hi).1
      omega
    · exact h
    · have := gap h (hx j hj).1
      omega
  have hh : ∀ s ∈ S, ∃ i ∈ E, f i = s := fun s hs => mem_image.mp hs
  choose! r hr hr' using hh
  have hrinj : Set.InjOn r ↑S := fun _ hs _ ht eq =>
    (hr' _ hs).symm.trans ((congrArg f eq).trans (hr' _ ht))
  have hd' := rounded_sparse (S := S) (H := H) hD r hrinj
    (fun s hs => (Nat.le_add_right _ H).trans (hx _ (hr _ hs)).2)
    (fun s hs => by simpa only [hr' _ hs] using hw _ (hr _ hs))
  have hcov : (cover R H).card ≤ 2*R.card := card_image_le.trans_eq (expand_card _)
  rw [← card_image_of_injOn inj]
  refine (table_bound (U := U) (V := V) (C := cover R H) hd' (show 0 < (2*H)^2*D by positivity) ?_ ?_).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcov 9))
  · intro s hs
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    exact ⟨a i/H,mem_image_of_mem _ hi,b i/H,mem_image_of_mem _ hi,rfl⟩
  · intro u hu v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact cover_sum hH (mem_cut.mpr ⟨hp _ hi _ hj,a i,ha _ hi,b j,hb _ hj,rfl⟩)

end
end PerturbedSquares
