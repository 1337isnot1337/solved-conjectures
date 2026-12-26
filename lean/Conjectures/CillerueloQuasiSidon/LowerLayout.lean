import Conjectures.CillerueloQuasiSidon.Packing
import Conjectures.CillerueloQuasiSidon.LabelPositions
import Conjectures.CillerueloQuasiSidon.StageInject

/-!
# The packed lower positions (positions.md)

The lower part of a mark packs its positions in mixed radix, lowest first (`pack`). A point
`(u, v)` of a plane over `𝔽_p` is packed as `u + 2 p v` with least nonnegative representatives
(`ptPack`), in a position of size `(2p)^2`. Twice a packed point is below `(2p)^2` (the "lower
half" of positions.md), so two packed points add without carry and the integer sum gives the sum
of the points (`ptPack_add_decode`).

The layout used here has the label position at index `0` (the label point `(x, x^2)` of the
principal label, `x = f lab`), the active plane at index `1` (a point `pt` of `𝔽_P^2`) and further
positions `2 ≤ k < T` with digits `other k`, each with `2 · digit < radix` (`lowerOf`).

* `lower_decode`: equal sums of two lower parts give the unordered pair of principal labels, the
  sum of the two plane points and every further digit sum.
* `ordered_of_unordered`, `classes_of_unordered`: the unordered pair of labels gives the labels in
  order when both pairs are listed by increasing label (inside a stage), or when the two labels
  come from disjoint classes (two consecutive stages, positions.md).
* `two_mul_lowerOf_lt`: twice a lower part is below the modulus `∏_{k<T} rad k`.
-/

open Finset

namespace CillerueloQuasiSidon

/-- A point of `𝔽_p^2` packed as `u + 2 p v`. -/
def ptPack (p : ℕ) (pt : ZMod p × ZMod p) : ℕ := pt.1.val + 2 * p * pt.2.val

lemma ptPack_double_lt {p : ℕ} [NeZero p] (pt : ZMod p × ZMod p) :
    2 * ptPack p pt < 4 * p ^ 2 := by
  have h1 := pt.1.val_lt
  have h2 := pt.2.val_lt
  unfold ptPack
  have : pt.2.val + 1 ≤ p := h2
  nlinarith

/-- The integer sum of two packed points gives the sum of the points. -/
theorem ptPack_add_decode {p : ℕ} [NeZero p] {a b a' b' : ZMod p × ZMod p}
    (h : ptPack p a + ptPack p b = ptPack p a' + ptPack p b') : a + b = a' + b' := by
  have ha := a.1.val_lt; have hb := b.1.val_lt; have ha' := a'.1.val_lt; have hb' := b'.1.val_lt
  have e : 2 * p * (a.2.val + b.2.val) + (a.1.val + b.1.val) =
      2 * p * (a'.2.val + b'.2.val) + (a'.1.val + b'.1.val) := by
    unfold ptPack at h; linarith
  obtain ⟨h2, h1⟩ := split_sum (U₂ := 2 * p) (by omega) (by omega) e
  have c1 := congrArg (fun n : ℕ => (n : ZMod p)) h1
  have c2 := congrArg (fun n : ℕ => (n : ZMod p)) h2
  simp only [Nat.cast_add, ZMod.natCast_zmod_val] at c1 c2
  ext
  · simpa using c1
  · simpa using c2

/-- The label point `(x, x^2)`. -/
def labelPt {p : ℕ} (x : ZMod p) : ZMod p × ZMod p := (x, x ^ 2)

/-- The sum of two label points gives the unordered pair of labels, for an injective labelling. -/
theorem labelPt_decode {p : ℕ} [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0) (f : ℕ → ZMod p)
    (s : Set ℕ) (hf : Set.InjOn f s) {a b a' b' : ℕ} (ha : a ∈ s) (hb : b ∈ s) (ha' : a' ∈ s)
    (hb' : b' ∈ s) (h : labelPt (f a) + labelPt (f b) = labelPt (f a') + labelPt (f b')) :
    (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  have e1 := congrArg Prod.fst h
  have e2 := congrArg Prod.snd h
  simp only [labelPt, Prod.fst_add, Prod.snd_add] at e1 e2
  rcases label_pair_decode h2 e1 e2 with ⟨x1, x2⟩ | ⟨x1, x2⟩
  · exact Or.inl ⟨hf ha ha' x1, hf hb hb' x2⟩
  · exact Or.inr ⟨hf ha hb' x1, hf hb ha' x2⟩

/-- Inside a stage both pairs are listed by increasing label. -/
lemma ordered_of_unordered {a b a' b' : ℕ} (hab : a < b) (hab' : a' < b')
    (h : (a = a' ∧ b = b') ∨ (a = b' ∧ b = a')) : a = a' ∧ b = b' := by
  rcases h with h | ⟨h1, h2⟩
  · exact h
  · omega

/-- At a change of stage the older labels and the younger labels form disjoint classes. -/
lemma classes_of_unordered (s₁ s₂ : Set ℕ) (hdisj : Disjoint s₁ s₂) {a b a' b' : ℕ}
    (ha : a ∈ s₁) (_hb : b ∈ s₂) (_ha' : a' ∈ s₁) (hb' : b' ∈ s₂)
    (h : (a = a' ∧ b = b') ∨ (a = b' ∧ b = a')) : a = a' ∧ b = b' := by
  rcases h with h | ⟨h1, _⟩
  · exact h
  · subst h1
    exact absurd (Set.disjoint_left.1 hdisj ha) (not_not.2 hb')

/-- The digits of the lower positions: the label point at `0`, the plane point at `1`, the
further digits above. -/
def lowerDigits (p P : ℕ) (x : ZMod p) (pt : ZMod P × ZMod P) (other : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k = 0 then ptPack p (labelPt x) else if k = 1 then ptPack P pt else other k

/-- The packed lower part. -/
def lowerOf (rad : ℕ → ℕ) (T p P : ℕ) (x : ZMod p) (pt : ZMod P × ZMod P) (other : ℕ → ℕ) : ℕ :=
  pack rad (lowerDigits p P x pt other) T

/-- The radices of a layout: `(2p)^2` at `0`, `(2P)^2` at `1`, and twice every further digit
below its radix. -/
def LayoutOK (rad : ℕ → ℕ) (T p P : ℕ) (other : ℕ → ℕ) : Prop :=
  rad 0 = 4 * p ^ 2 ∧ rad 1 = 4 * P ^ 2 ∧ ∀ k, 2 ≤ k → k < T → 2 * other k < rad k

lemma lowerDigits_double_lt {rad : ℕ → ℕ} {T p P : ℕ} [NeZero p] [NeZero P] {other : ℕ → ℕ}
    (h : LayoutOK rad T p P other) (x : ZMod p) (pt : ZMod P × ZMod P) :
    ∀ k < T, 2 * lowerDigits p P x pt other k < rad k := by
  intro k hk
  obtain ⟨h0, h1, h2⟩ := h
  unfold lowerDigits
  split_ifs with e0 e1
  · subst e0; rw [h0]; exact ptPack_double_lt _
  · subst e1; rw [h1]; exact ptPack_double_lt _
  · exact h2 k (by omega) hk

/-- Twice a lower part is below the modulus. -/
theorem two_mul_lowerOf_lt {rad : ℕ → ℕ} {T p P : ℕ} [NeZero p] [NeZero P] {other : ℕ → ℕ}
    (h : LayoutOK rad T p P other) (x : ZMod p) (pt : ZMod P × ZMod P) :
    2 * lowerOf rad T p P x pt other < ∏ j ∈ range T, rad j := by
  unfold lowerOf
  rw [two_mul, pack_add]
  apply pack_lt
  intro k hk
  have := lowerDigits_double_lt h x pt k hk
  omega

/-- **Decoding the lower positions.** Equal sums of lower parts give the unordered pair of
principal labels, the sum of the plane points and every further digit sum. -/
theorem lower_decode {rad : ℕ → ℕ} {T p P : ℕ} [Fact p.Prime] [NeZero P] (hT : 2 ≤ T)
    (h2 : (2 : ZMod p) ≠ 0) (f : ℕ → ZMod p) (s : Set ℕ) (hf : Set.InjOn f s)
    {a b a' b' : ℕ} (ha : a ∈ s) (hb : b ∈ s) (ha' : a' ∈ s) (hb' : b' ∈ s)
    {q r q' r' : ZMod P × ZMod P} {o₁ o₂ o₁' o₂' : ℕ → ℕ}
    (h₁ : LayoutOK rad T p P o₁) (h₂ : LayoutOK rad T p P o₂)
    (h₁' : LayoutOK rad T p P o₁') (h₂' : LayoutOK rad T p P o₂')
    (heq : lowerOf rad T p P (f a) q o₁ + lowerOf rad T p P (f b) r o₂ =
      lowerOf rad T p P (f a') q' o₁' + lowerOf rad T p P (f b') r' o₂') :
    ((a = a' ∧ b = b') ∨ (a = b' ∧ b = a')) ∧ q + r = q' + r' ∧
      ∀ k, 2 ≤ k → k < T → o₁ k + o₂ k = o₁' k + o₂' k := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hd := pack_add_digits rad _ _ _ _ T
    (fun k hk => by
      have := lowerDigits_double_lt h₁ (f a) q k hk
      have := lowerDigits_double_lt h₂ (f b) r k hk
      omega)
    (fun k hk => by
      have := lowerDigits_double_lt h₁' (f a') q' k hk
      have := lowerDigits_double_lt h₂' (f b') r' k hk
      omega) heq
  refine ⟨?_, ?_, ?_⟩
  · have := hd 0 (by omega)
    simp only [lowerDigits, ↓reduceIte] at this
    exact labelPt_decode h2 f s hf ha hb ha' hb' (ptPack_add_decode this)
  · have := hd 1 (by omega)
    simp only [lowerDigits, one_ne_zero, ↓reduceIte] at this
    exact ptPack_add_decode this
  · intro k hk0 hkT
    have := hd k hkT
    simpa only [lowerDigits, show k ≠ 0 by omega, show k ≠ 1 by omega, ↓reduceIte] using this

end CillerueloQuasiSidon
