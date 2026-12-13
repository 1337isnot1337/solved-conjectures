import Conjectures.RuzsaUniformColoringDigits
import Conjectures.RuzsaBlocksColor

/-! Concrete finite encoding of all digits and their bounded palette. -/

noncomputable section
namespace RuzsaUniform.Blocks
open Coloring

variable {H m n q : ℕ} [NeZero q]

omit [NeZero q] in
private theorem digit_inj (hq : 0 < q) (l : ℕ) (x y : ℤ)
    (hx : 0 ≤ x ∧ x < (q : ℤ)^l) (hy : 0 ≤ y ∧ y < (q : ℤ)^l)
    (h : ∀ p < l, digit q p x = digit q p y) : x = y := by
  induction l generalizing x y with
  | zero => simp only [pow_zero] at hx hy; omega
  | succ l ih =>
    have he := h 0 (by omega)
    rw [digit_zero, digit_zero] at he
    have ht (z : ℤ) (hz : 0 ≤ z ∧ z < (q : ℤ)^(l+1)) :
        0 ≤ z / q ∧ z / q < (q : ℤ)^l := by
      exact ⟨Int.ediv_nonneg hz.1 (by positivity),
        (Int.ediv_lt_iff_lt_mul (by positivity : (0 : ℤ) < q)).mpr (by rw [← pow_succ]; exact hz.2)⟩
    have e := ih _ _ (ht x hx) (ht y hy) (fun p hp => by
      simpa only [digit_succ] using h (p+1) (by omega))
    exact (Int.emod_add_mul_ediv x q).symm.trans (by rw [he, e, Int.emod_add_mul_ediv])

def place (i : Fin m) (j : Fin n) := i.val*n + j.val

theorem place_lt (i : Fin m) (j : Fin n) : place i j < m*n := by
  have h := Nat.mul_le_mul_right n i.isLt
  unfold place
  rw [Nat.succ_mul] at h
  omega

theorem all_places (p : ℕ) (hp : p < m*n) :
    ∃ i : Fin m, ∃ j : Fin n, place i j = p := by
  have hn : 0 < n := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hp
  exact ⟨⟨p/n,(Nat.div_lt_iff_lt_mul hn).mpr hp⟩, ⟨p%n,Nat.mod_lt _ hn⟩,
    by simp [place, Nat.div_add_mod, mul_comm]⟩

theorem digit_bounds (q : ℕ) [NeZero q] (p : ℕ) (x : ℤ) :
    0 ≤ digit q p x ∧ digit q p x < q :=
  ⟨Int.emod_nonneg _ (by exact_mod_cast NeZero.ne q),
   Int.emod_lt_of_pos _ (Int.natCast_pos.mpr (NeZero.pos q))⟩

def word (m n q : ℕ) [NeZero q] (x : ℤ) : Word m n q :=
  fun i j => ⟨(digit q (place i j) x).toNat, by have := digit_bounds q (place i j) x; omega⟩

theorem word_val (x : ℤ) (i : Fin m) (j : Fin n) :
    ((word m n q x i j).val : ℤ) = digit q (place i j) x :=
  Int.toNat_of_nonneg (digit_bounds _ _ _).1

theorem word_inj {x y : ℤ} (hx : 0 ≤ x ∧ x < (q : ℤ)^(m*n))
    (hy : 0 ≤ y ∧ y < (q : ℤ)^(m*n))
    (he : word m n q x = word m n q y) : x = y := by
  apply digit_inj (NeZero.pos q) _ _ _ hx hy
  intro p hp
  obtain ⟨i,j,rfl⟩ := all_places p hp
  rw [← word_val, ← word_val, he]

abbrev Shade (H : ℕ) := Fin H.factorial × Fin (4*H+1) × Fin (bmod H) × Fin (bmod H)

def shade (H q : ℕ) [NeZero q] (p : ℕ) (x : ℤ) : Shade H :=
  let z := digit q p x
  (⟨(z % (H.factorial : ℤ)).toNat, by
      have := Int.emod_lt_of_pos z (Int.natCast_pos.mpr (Nat.factorial_pos H))
      have := Nat.factorial_pos H
      omega⟩,
    ⟨(4 * (H : ℤ) * z / q).toNat, by
      have h := digit_bounds q p x
      have he : 4 * (H : ℤ) * z / q < 4 * (H : ℤ) + 1 :=
        (Int.ediv_lt_iff_lt_mul (Int.natCast_pos.mpr (NeZero.pos q))).mpr
          (by unfold z; nlinarith)
      omega⟩,
    ⟨flog H (z+1).toNat % bmod H, Nat.mod_lt _ (by unfold bmod; omega)⟩,
    ⟨flog H ((q : ℤ)-z).toNat % bmod H, Nat.mod_lt _ (by unfold bmod; omega)⟩)

theorem shade_spec (H q : ℕ) [NeZero q] (p : ℕ) (x : ℤ) :
    let s := shade H q p x
    ((s.1.val : ℤ), (s.2.1.val : ℤ), s.2.2.1.val, s.2.2.2.val) =
      dcolor H q (digit q p x) := by
  have h := (digit_bounds q p x).1
  simp only [shade, dcolor, Int.toNat_of_nonneg (Int.emod_nonneg _
    (by exact_mod_cast (Nat.factorial_pos H).ne' : (H.factorial : ℤ) ≠ 0)),
    Int.toNat_of_nonneg (Int.ediv_nonneg (by positivity :
      0 ≤ 4 * (H : ℤ) * digit q p x) (Int.natCast_nonneg q))]

theorem shades_equal {x y : ℤ}
    (he : (fun p : Fin (m*n) => shade H q p x) = (fun p : Fin (m*n) => shade H q p y))
    (p : ℕ) (hp : p < m*n) :
    dcolor H q (digit q p x) = dcolor H q (digit q p y) := by
  have h : shade H q p x = shade H q p y := congrFun he ⟨p,hp⟩
  rw [← shade_spec, ← shade_spec, h]

end RuzsaUniform.Blocks
