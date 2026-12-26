import Conjectures.CillerueloQuasiSidon.RolesAlgebra
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Data.ZMod.Basic

/-!
# Separating two assignments of tags (roles.md)

Use a prime `l ≡ 3 (mod 4)` with `l > H` and a generator `g` of `𝔽_l^×`. In the group
`ℤ/(l-1) × 𝔽_l × 𝔽_l^2 × ℤ/2` the two roles use the points
`(h, u, B_i u + D_i g^h, h mod 2)` and `(r, v, B_j v + D_j g^{-r}, 0)`, where
`B_i = (i, i^2)`, `D_i = (1, 2i)`, and `h, r, u, v` are free.

* `tag_swap`: for distinct tags `i ≠ j` (distinct in `𝔽_l`), the sum cannot also come from the
  swapped assignment of tags, as long as `h + r ≠ 0`.
* `tag_recover`: with the tags known in order, the sum determines both points, as long as
  `h + r ≠ 0`.
* `card_XTag`, `card_YTag`, `card_YTag_filter`: both roles have `(l-1) l` points, and the first
  coordinate of the second role takes each value `l` times.
-/

namespace CillerueloQuasiSidon

open Finset

variable {l : ℕ} [Fact l.Prime] [NeZero (l - 1)] (g : (ZMod l)ˣ)

/-- The tag group `ℤ/(l-1) × 𝔽_l × 𝔽_l^2 × ℤ/2`. -/
abbrev TagGrp (l : ℕ) := ZMod (l - 1) × (ZMod l × ((ZMod l × ZMod l) × ZMod 2))

/-- `g^h` for `h ∈ ℤ/(l-1)`. -/
def pw (h : ZMod (l - 1)) : ZMod l := ((g ^ h.val : (ZMod l)ˣ) : ZMod l)

/-- The parity of `h ∈ ℤ/(l-1)`. -/
def par (h : ZMod (l - 1)) : ZMod 2 := (h.val : ZMod 2)

/-- The points of the first role with tag `i`. -/
def XTag (i : ℕ) : Finset (TagGrp l) :=
  univ.image fun hu : ZMod (l - 1) × ZMod l =>
    (hu.1, (hu.2, (((i : ZMod l) * hu.2 + pw g hu.1,
      (i : ZMod l) ^ 2 * hu.2 + 2 * (i : ZMod l) * pw g hu.1), par hu.1)))

/-- The points of the second role with tag `j`. -/
def YTag (j : ℕ) : Finset (TagGrp l) :=
  univ.image fun rv : ZMod (l - 1) × ZMod l =>
    (rv.1, (rv.2, (((j : ZMod l) * rv.2 + pw g (-rv.1),
      (j : ZMod l) ^ 2 * rv.2 + 2 * (j : ZMod l) * pw g (-rv.1)), 0)))

section Gen

variable {g} (hg : orderOf g = l - 1)
include hg

lemma pw_add (a b : ZMod (l - 1)) : pw g (a + b) = pw g a * pw g b := by
  unfold pw
  rw [← Units.val_mul, ← pow_add, ZMod.val_add]
  have := pow_mod_orderOf g (a.val + b.val)
  rw [hg] at this
  rw [this]

lemma pw_inj {a b : ZMod (l - 1)} (h : pw g a = pw g b) : a = b := by
  unfold pw at h
  have h' : g ^ a.val = g ^ b.val := Units.val_injective h
  have := pow_injOn_Iio_orderOf (x := g) (by rw [Set.mem_Iio, hg]; exact ZMod.val_lt a)
    (by rw [Set.mem_Iio, hg]; exact ZMod.val_lt b) h'
  exact ZMod.val_injective _ this

omit [NeZero (l - 1)] hg in
lemma pw_zero : pw g (0 : ZMod (l - 1)) = 1 := by simp [pw]

omit [NeZero (l - 1)] hg in
lemma pw_ne_zero (a : ZMod (l - 1)) : pw g a ≠ 0 := Units.ne_zero _

lemma pw_ne_one {a : ZMod (l - 1)} (ha : a ≠ 0) : pw g a ≠ 1 := by
  intro h; exact ha (pw_inj hg (h.trans ((pw_zero (g := g))).symm))

/-- `g^{h + (l-1)/2} = -g^h`. -/
lemma pw_add_half (h3 : 3 ≤ l) (a : ZMod (l - 1)) :
    pw g (a + (((l - 1) / 2 : ℕ) : ZMod (l - 1))) = -pw g a := by
  rw [pw_add hg]
  have hm : ((((l - 1) / 2 : ℕ) : ZMod (l - 1))).val = (l - 1) / 2 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  set z : ZMod l := pw g (((l - 1) / 2 : ℕ) : ZMod (l - 1)) with hz
  have hz2 : z * z = 1 := by
    rw [hz, ← pw_add hg]
    have : (((l - 1) / 2 : ℕ) : ZMod (l - 1)) + (((l - 1) / 2 : ℕ) : ZMod (l - 1)) =
        ((2 * ((l - 1) / 2) : ℕ) : ZMod (l - 1)) := by push_cast; ring
    rw [this]
    rcases Nat.even_or_odd (l - 1) with ⟨t, ht⟩ | ⟨t, ht⟩
    · have : 2 * ((l - 1) / 2) = l - 1 := by omega
      rw [this, ZMod.natCast_self, (pw_zero (g := g))]
    · -- `l` is an odd prime here, so `l - 1` is even
      exfalso
      have hodd : Odd l := (Fact.out : l.Prime).odd_of_ne_two (by omega)
      obtain ⟨s, hs⟩ := hodd
      omega
  have hz1 : z ≠ 1 := by
    intro h
    have h' : g ^ ((l - 1) / 2) = g ^ 0 := by
      apply Units.val_injective
      rw [pow_zero, Units.val_one, ← h, hz, pw, hm]
    have := pow_injOn_Iio_orderOf (x := g) (by rw [Set.mem_Iio, hg]; omega)
      (by rw [Set.mem_Iio, hg]; omega) h'
    omega
  have : (z - 1) * (z + 1) = 0 := by linear_combination hz2
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h) hz1
  · rw [eq_neg_of_add_eq_zero_left h]; ring

end Gen

omit [Fact l.Prime] in
/-- Adding `(l-1)/2` changes the parity when `l ≡ 3 (mod 4)`. -/
lemma par_add_half (hl4 : l % 4 = 3) (a : ZMod (l - 1)) :
    par (a + (((l - 1) / 2 : ℕ) : ZMod (l - 1))) = par a + 1 := by
  unfold par
  have hm : ((((l - 1) / 2 : ℕ) : ZMod (l - 1))).val = (l - 1) / 2 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := NeZero.ne (l - 1); omega)]
  rw [ZMod.val_add, hm]
  have h2 : (2 : ℕ) ∣ l - 1 := ⟨(l - 1) / 2, by omega⟩
  have key : (((a.val + (l - 1) / 2) % (l - 1) : ℕ) : ZMod 2) =
      ((a.val + (l - 1) / 2 : ℕ) : ZMod 2) := by
    rw [ZMod.natCast_eq_natCast_iff']
    exact Nat.mod_mod_of_dvd _ h2
  rw [key, Nat.cast_add]
  congr 1
  have : (l - 1) / 2 = 2 * (l / 4) + 1 := by omega
  rw [this]
  push_cast
  rw [show (2 : ZMod 2) = 0 from rfl]
  ring

section Decode

variable {g} (hg : orderOf g = l - 1)
include hg

omit [NeZero (l - 1)] hg in
/-- The tag identity specialised to the tag points. -/
lemma tag_eq {i j : ℕ} {h r : ZMod (l - 1)} {u v : ZMod l} :
    ((i : ZMod l) ^ 2 * u + 2 * i * pw g h + ((j : ZMod l) ^ 2 * v + 2 * j * pw g (-r))) -
        ((i : ZMod l) + j) * ((i * u + pw g h) + (j * v + pw g (-r))) + (i : ZMod l) * j * (u + v) =
      ((i : ZMod l) - j) * (pw g h - pw g (-r)) := by ring

/-- `g^h = g^{h + r} g^{-r}`. -/
lemma pw_split (h r : ZMod (l - 1)) : pw g h = pw g (h + r) * pw g (-r) := by
  rw [← pw_add hg]; ring_nf

/-- **The swapped assignment of tags is impossible.** -/
theorem tag_swap (hl4 : l % 4 = 3) {i j : ℕ} (hij : (i : ZMod l) ≠ j) {X Y X' Y' : TagGrp l}
    (hX : X ∈ XTag g i) (hY : Y ∈ YTag g j) (hX' : X' ∈ XTag g j) (hY' : Y' ∈ YTag g i)
    (h : X + Y = X' + Y') (hs : X.1 + Y.1 ≠ 0) : False := by
  have h3 : 3 ≤ l := by omega
  obtain ⟨⟨a, u⟩, -, rfl⟩ := mem_image.1 hX
  obtain ⟨⟨r, v⟩, -, rfl⟩ := mem_image.1 hY
  obtain ⟨⟨a', u'⟩, -, rfl⟩ := mem_image.1 hX'
  obtain ⟨⟨r', v'⟩, -, rfl⟩ := mem_image.1 hY'
  simp only [Prod.mk_add_mk, Prod.mk.injEq, add_zero] at h hs
  obtain ⟨hs1, hw, ⟨ht1, ht2⟩, hpar⟩ := h
  -- the identity in both configurations
  have e1 := tag_eq (g := g) (i := i) (j := j) (h := a) (r := r) (u := u) (v := v)
  have e2 := tag_eq (g := g) (i := j) (j := i) (h := a') (r := r') (u := u') (v := v')
  have hdiff : (pw g a - pw g (-r)) = -(pw g a' - pw g (-r')) := by
    have hij' : (i : ZMod l) - j ≠ 0 := sub_ne_zero.2 hij
    apply mul_left_cancel₀ hij'
    have : ((i : ZMod l) ^ 2 * u + 2 * i * pw g a + ((j : ZMod l) ^ 2 * v + 2 * j * pw g (-r))) -
        ((i : ZMod l) + j) * ((i * u + pw g a) + (j * v + pw g (-r))) + (i : ZMod l) * j * (u + v)
        = ((j : ZMod l) ^ 2 * u' + 2 * j * pw g a' + ((i : ZMod l) ^ 2 * v' + 2 * i * pw g (-r'))) -
        ((j : ZMod l) + i) * ((j * u' + pw g a') + (i * v' + pw g (-r'))) +
          (j : ZMod l) * i * (u' + v') := by
      rw [ht1, ht2, hw]; ring
    rw [e1, e2] at this
    linear_combination this
  have hρ := pw_ne_one hg hs
  have ha := pw_split hg a r
  have ha' := pw_split hg a' r'
  rw [← hs1] at ha'
  have hneg : pw g a' = -pw g a := by
    have h1 : (pw g (a + r) - 1) * (pw g (-r) + pw g (-r')) = 0 := by
      rw [ha, ha'] at hdiff; linear_combination hdiff
    rcases mul_eq_zero.1 h1 with h1 | h1
    · exact absurd (sub_eq_zero.1 h1) hρ
    · rw [ha, ha', eq_neg_of_add_eq_zero_right h1]; ring
  rw [← pw_add_half hg h3] at hneg
  have := pw_inj hg hneg
  rw [this, par_add_half hl4] at hpar
  have h01 : (0 : ZMod 2) = 1 := by linear_combination hpar
  exact absurd h01 (by decide)

/-- **Recovery of the tag points with known tags.** -/
theorem tag_recover {i j : ℕ} (hij : (i : ZMod l) ≠ j) {X Y X' Y' : TagGrp l}
    (hX : X ∈ XTag g i) (hY : Y ∈ YTag g j) (hX' : X' ∈ XTag g i) (hY' : Y' ∈ YTag g j)
    (h : X + Y = X' + Y') (hs : X.1 + Y.1 ≠ 0) : X = X' ∧ Y = Y' := by
  obtain ⟨⟨a, u⟩, -, rfl⟩ := mem_image.1 hX
  obtain ⟨⟨r, v⟩, -, rfl⟩ := mem_image.1 hY
  obtain ⟨⟨a', u'⟩, -, rfl⟩ := mem_image.1 hX'
  obtain ⟨⟨r', v'⟩, -, rfl⟩ := mem_image.1 hY'
  simp only [Prod.mk_add_mk, Prod.mk.injEq, add_zero] at h hs
  obtain ⟨hs1, hw, ⟨ht1, ht2⟩, -⟩ := h
  have e1 := tag_eq (g := g) (i := i) (j := j) (h := a) (r := r) (u := u) (v := v)
  have e2 := tag_eq (g := g) (i := i) (j := j) (h := a') (r := r') (u := u') (v := v')
  have hij' : (i : ZMod l) - j ≠ 0 := sub_ne_zero.2 hij
  have hdiff : pw g a - pw g (-r) = pw g a' - pw g (-r') := by
    apply mul_left_cancel₀ hij'
    rw [← e1, ← e2, ht1, ht2, hw]
  have hρ := pw_ne_one hg hs
  have ha := pw_split hg a r
  have ha' := pw_split hg a' r'
  rw [← hs1] at ha'
  have hr : pw g (-r) = pw g (-r') := by
    have h1 : (pw g (a + r) - 1) * (pw g (-r) - pw g (-r')) = 0 := by
      rw [ha, ha'] at hdiff; linear_combination hdiff
    rcases mul_eq_zero.1 h1 with h1 | h1
    · exact absurd (sub_eq_zero.1 h1) hρ
    · exact sub_eq_zero.1 h1
  have hrr : r = r' := neg_injective (pw_inj hg hr)
  subst hrr
  have haa : a = a' := add_right_cancel hs1
  subst haa
  have hu : u = u' := by
    apply mul_left_cancel₀ hij'
    linear_combination ht1 - (j : ZMod l) * hw
  subst hu
  have hv : v = v' := add_left_cancel hw
  subst hv
  exact ⟨rfl, rfl⟩

end Decode

/-! ### Counting -/

lemma card_XTag (i : ℕ) : (XTag g i).card = (l - 1) * l := by
  rw [XTag, card_image_of_injective]
  · simp [ZMod.card]
  · rintro ⟨a, u⟩ ⟨a', u'⟩ h
    simp only [Prod.mk.injEq] at h
    rw [h.1, h.2.1]

lemma card_YTag (j : ℕ) : (YTag g j).card = (l - 1) * l := by
  rw [YTag, card_image_of_injective]
  · simp [ZMod.card]
  · rintro ⟨a, u⟩ ⟨a', u'⟩ h
    simp only [Prod.mk.injEq] at h
    rw [h.1, h.2.1]

lemma card_YTag_filter (j : ℕ) (r₀ : ZMod (l - 1)) :
    ((YTag g j).filter fun Y => Y.1 = r₀).card = l := by
  have : (YTag g j).filter (fun Y => Y.1 = r₀) =
      (univ : Finset (ZMod l)).image fun v =>
        ((r₀, (v, (((j : ZMod l) * v + pw g (-r₀),
          (j : ZMod l) ^ 2 * v + 2 * (j : ZMod l) * pw g (-r₀)), 0))) : TagGrp l) := by
    ext Y
    simp only [YTag, mem_filter, mem_image, mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨⟨a, v, rfl⟩, rfl⟩; exact ⟨v, rfl⟩
    · rintro ⟨v, rfl⟩; exact ⟨⟨r₀, v, rfl⟩, rfl⟩
  rw [this, card_image_of_injective]
  · simp [ZMod.card]
  · intro v v' h
    simp only [Prod.mk.injEq] at h
    exact h.2.1

lemma card_TagGrp : Fintype.card (TagGrp l) = (l - 1) * (l * ((l * l) * 2)) := by
  simp [ZMod.card]

end CillerueloQuasiSidon
