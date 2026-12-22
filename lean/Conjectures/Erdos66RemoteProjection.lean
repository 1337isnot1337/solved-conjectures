module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteProjection.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteLocal

/-! Earlier words inside one later position. Restricted digits enter
whole. A run of free bits may be clipped from above by zero bits. -/

@[expose] public section

open Finset Real
open scoped Classical

noncomputable section

namespace Erdos66.Remote

open Digit

/-- Earlier q X X₀ H d u k describes respectively the old projection, the
projection with all free bits zero, and the old variable's fiber. The
free-bit value is d, u counts the free strings, and k charges each earlier
restricted digit by sqrt(lambda). -/
inductive Earlier :
    ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℕ → ℝ → ℝ → Prop where
  | restricted {q : ℕ} {D H : Finset ℕ} (hq : 0 < q)
      (hd : ∀ x ∈ D, x < q) (hh : H ⊆ D) (hl : q ≤ D.card ^ 2) :
      Earlier q D D H 0 1 √((D.card : ℝ)^2 / q)
  | clipped {q r d : ℕ} (hr : r ≤ q) (hd : d < r) :
      Earlier q (range r) {0} {d} d r 1
  | join {q m : ℕ} {X X₀ H Y Y₀ J : Finset ℕ} {d e : ℕ} {u v k l : ℝ}
      (lo : Earlier q X X₀ H d u k) (hi : Earlier m Y Y₀ J e v l) :
      Earlier (q*m) (packSet q X Y) (packSet q X₀ Y₀) (packSet q H J)
        (d+q*e) (u*v) (k*l)

namespace Earlier

variable {q m : ℕ} {X X₀ H Y Y₀ J : Finset ℕ} {d e : ℕ} {u v k l : ℝ}

theorem pack_mono {X' Y' : Finset ℕ} (q : ℕ) (hx : X ⊆ X') (hy : Y ⊆ Y') :
    packSet q X Y ⊆ packSet q X' Y' :=
  image_subset_image (product_subset_product hx hy)

theorem pack_shift (q : ℕ)
    (hx : H ⊆ X₀.image (· + d)) (hy : J ⊆ Y₀.image (· + e)) :
    packSet q H J ⊆ (packSet q X₀ Y₀).image (· + (d+q*e)) := by
  intro z hz
  obtain ⟨⟨x,y⟩, hp, rfl⟩ := mem_image.mp hz
  obtain ⟨a, ha, rfl⟩ := mem_image.mp (hx (mem_product.mp hp).1)
  obtain ⟨b, hb, rfl⟩ := mem_image.mp (hy (mem_product.mp hp).2)
  refine mem_image.mpr ⟨pack q (a,b), mem_image.mpr ⟨(a,b), mk_mem_product ha hb, rfl⟩, ?_⟩
  simp only [pack]
  ring

theorem pack_size (hq : 0 ≤ u) (hk : 0 ≤ k)
    (hx : ∀ x ∈ X, x < q) (ha : (X.card : ℝ) ≤ k * √((q : ℝ)*u))
    (hb : (Y.card : ℝ) ≤ l * √((m : ℝ)*v)) :
    ((packSet q X Y).card : ℝ) ≤ (k*l) * √(((q*m : ℕ) : ℝ)*(u*v)) := by
  rw [card_packSet hx, Nat.cast_mul, Nat.cast_mul]
  refine (mul_le_mul ha hb (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
  rw [show (q : ℝ)*m*(u*v) = (q*u)*(m*v) by ring, Real.sqrt_mul (x := (q : ℝ)*u) (by positivity)]
  ring

structure Facts (q : ℕ) (X X₀ H : Finset ℕ) (d : ℕ) (u k : ℝ) : Prop where
  pos : 0 < q
  free_one : 1 ≤ u
  loss_one : 1 ≤ k
  valid : ∀ x ∈ X, x < q
  zero_sub : X₀ ⊆ X
  fixed_sub : H ⊆ X
  shift : H ⊆ X₀.image (· + d)
  size : (X.card : ℝ) ≤ k * √((q : ℝ)*u)
  zero_size : (X₀.card : ℝ) ≤ k * √(q : ℝ)

theorem facts (h : Earlier q X X₀ H d u k) : Facts q X X₀ H d u k := by
  induction h with
  | @restricted q D H hq hd hh hl =>
    have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
    have hl' : (q : ℝ) ≤ (D.card : ℝ)^2 := by exact_mod_cast hl
    have hsize : (D.card : ℝ) = √((D.card : ℝ)^2/q) * √(q : ℝ) := by
      rw [← Real.sqrt_mul' _ hq'.le, div_mul_cancel₀ _ hq'.ne',
        Real.sqrt_sq (Nat.cast_nonneg _)]
    refine ⟨hq, le_rfl, Real.one_le_sqrt.mpr ((one_le_div hq').mpr hl'), hd,
      Subset.refl _, hh, ?_, ?_, hsize.le⟩
    · simpa using hh
    · rw [mul_one]
      exact hsize.le
  | @clipped q r d hr hd =>
    have hq : 0 < q := (Nat.zero_lt_of_lt hd).trans_le hr
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_of_lt (Nat.zero_lt_of_lt hd)
    refine ⟨hq, hr', le_rfl, fun _ hx ↦ (mem_range.mp hx).trans_le hr, ?_, ?_, ?_, ?_, ?_⟩
    · exact singleton_subset_iff.mpr (mem_range.mpr (Nat.zero_lt_of_lt hd))
    · exact singleton_subset_iff.mpr (mem_range.mpr hd)
    · simp
    · rw [card_range, one_mul]
      simpa only [Real.sqrt_mul_self (Nat.cast_nonneg r)] using
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr hr : (r : ℝ) ≤ q) (Nat.cast_nonneg r))
    · rw [card_singleton, Nat.cast_one, one_mul]
      exact Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_of_lt hq)
  | @join q m X X₀ H Y Y₀ J d e u v k l _ _ a b =>
    have hu := zero_le_one.trans a.free_one
    have hk := zero_le_one.trans a.loss_one
    refine ⟨Nat.mul_pos a.pos b.pos,
      one_le_mul_of_one_le_of_one_le a.free_one b.free_one,
      one_le_mul_of_one_le_of_one_le a.loss_one b.loss_one,
      fun _ hx ↦ lt_packSet a.valid b.valid hx,
      pack_mono q a.zero_sub b.zero_sub, pack_mono q a.fixed_sub b.fixed_sub,
      pack_shift q a.shift b.shift, pack_size hu hk a.valid a.size b.size, ?_⟩
    have hx : ∀ x ∈ X₀, x < q := fun x hx ↦ a.valid x (a.zero_sub hx)
    have hsize := pack_size (q := q) (m := m) (Y := Y₀) (l := l)
      (u := 1) (v := 1) zero_le_one hk hx
      (by simpa using a.zero_size) (by simpa using b.zero_size)
    simpa using hsize

/-- Bounds at a newly imposed restriction. The two supplied tests use
the same old data as in the construction, not the later selected set. -/
theorem new_restriction {A : Position} {B P T C D Tq : ℝ}
    (h : Earlier A.q A.old X₀ A.oldFixed d u k)
    (hold : A.Tested A.old C D Tq) (hzero : A.Tested X₀ C D Tq)
    (hC : 0 ≤ C) (hB : 2*C ≤ B) (hD : 0 ≤ D) (hP : D+20 ≤ P)
    (hT : 1 ≤ T) (hTq : T ≤ Tq) :
    A.Bounds B P k u 1 T :=
  Position.restricted hold hzero h.facts.shift h.facts.size h.facts.zero_size
    hC hB hD hP h.facts.loss_one h.facts.free_one hT hTq

theorem free_position {A : Position} {B P T : ℝ}
    (h : Earlier A.q A.old X₀ A.oldFixed d u k)
    (hB : 1 ≤ B) (hP : 1 ≤ P) (hT : 1 ≤ T)
    (hnew : A.freshFixed.card ≤ 1) : A.Bounds B P k u A.q T := by
  have hs : A.oldFixed.card ≤ X₀.card := (card_le_card h.facts.shift).trans card_image_le
  exact Position.free hB hP h.facts.loss_one hT
    (by rw [mul_comm u]; exact h.facts.size) ((Nat.cast_le.mpr hs).trans h.facts.zero_size)
    (by exact_mod_cast hnew)

end Earlier

/-- At the later top all old bits are free or zero. A later variable
identifies its entire top, so the new upper bound uses W₀ rather than W. -/
theorem top_position {A : Position} {B P T : ℝ} {W₀ : ℕ}
    (hW : 0 < W₀) (ho : A.old ⊆ range W₀) (hold : A.oldFixed.card ≤ 1)
    (hnew : A.freshFixed.card ≤ 1) (hB : 1 ≤ B) (hP : 1 ≤ P) (hT : 1 ≤ T) :
    A.Bounds B P 1 W₀ W₀ T := by
  refine Position.free hB hP le_rfl hT ?_ ?_ (by exact_mod_cast hnew)
  · rw [one_mul, Real.sqrt_mul_self (Nat.cast_nonneg W₀)]
    exact Nat.cast_le.mpr ((card_le_card ho).trans_eq (card_range W₀))
  · rw [one_mul]
    refine (show (A.oldFixed.card : ℝ) ≤ 1 by exact_mod_cast hold).trans ?_
    exact Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_of_lt hW)

end Erdos66.Remote
