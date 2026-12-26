import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Even
import Mathlib.Tactic

/-!
# Algebraic identities of the role-separating code (roles.md)

These are the field computations of [roles.md](../../../results/cilleruelo-infinite-quasi-sidon/roles.md).
They are stated over an arbitrary field; the hypothesis `2 ≠ 0` is added where it is used.

* `parabola_character_test`: with `q` a nonsquare and `c, d` given by `2c = 1 + q`,
  `2dq = -(1 + q)` (that is, `c = (1+q)/2` and `d = -(1+q⁻¹)/2`), an equality `P_c(u) + P_{-1}(y) = P_1(x) + P_d(v)` forces `v = -q u`, `x = -y`, `2y = v - u`.
* `parabola_pair_preimages`: for `α + β ≠ 0`, the pairs with the same values of `x + y` and
  `α x^2 + β y^2` are the pair itself and the explicit second preimage `secondPreimage`,
  which is an involution (`secondPreimage_involutive`) and is fixed exactly when
  `α x = β y` (`secondPreimage_eq_self_iff`, with `2 ≠ 0`).
* `parabola_one_neg_one`: `P_1(x) + P_{-1}(y)` determines `(x, y)` when `x + y ≠ 0`.
* `tag_identity`: the tag calculation used to assign two tags.
* `exists_not_mem_two_addSubgroups`: two proper additive subgroups never cover the group.
-/

namespace CillerueloQuasiSidon

section Field

variable {F : Type*} [Field F]

/-- The quadratic character test separating the two assignments of the larger scale.
Here `c = (1+q)/2` and `d = -(1+q⁻¹)/2` are given by the equations `2c = 1+q`, `2dq = -(1+q)`. -/
theorem parabola_character_test {q c d : F} (hq : ¬ IsSquare q)
    (hc : 2 * c = 1 + q) (hd : 2 * d * q = -(1 + q)) {u v x y : F}
    (h1 : u + y = x + v) (hsq : c * u ^ 2 - y ^ 2 = x ^ 2 + d * v ^ 2) :
    v = -q * u ∧ x = -y ∧ 2 * y = v - u := by
  have hsq' : q * (1 + q) * u ^ 2 - 2 * q * y ^ 2 = 2 * q * x ^ 2 - (q + 1) * v ^ 2 := by
    linear_combination (2 * q) * hsq - q * u ^ 2 * hc + v ^ 2 * hd
  have key : (q * u + v) ^ 2 = q * (x + y) ^ 2 := by
    linear_combination hsq' - q * (x - y + u - v) * h1
  have hxy : x + y = 0 := by
    by_contra hne
    exact hq ⟨(q * u + v) / (x + y), by field_simp; linear_combination -key⟩
  have hz : (q * u + v) ^ 2 = 0 := by rw [key, hxy]; ring
  have hz' : q * u + v = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hz
  refine ⟨by linear_combination hz', by linear_combination hxy, ?_⟩
  linear_combination h1 + hxy

/-- The second preimage of a sum on the pair of parabolas `P_α`, `P_β`. -/
noncomputable def secondPreimage (α β x y : F) : F × F :=
  (2 * β / (α + β) * (x + y) - x, 2 * α / (α + β) * (x + y) - y)

/-- Fixing `x + y` and `α x^2 + β y^2` leaves only the pair itself and its second preimage. -/
theorem parabola_pair_preimages {α β x y x' y' : F} (hab : α + β ≠ 0)
    (hs : x + y = x' + y') (hq : α * x ^ 2 + β * y ^ 2 = α * x' ^ 2 + β * y' ^ 2) :
    (x', y') = (x, y) ∨ (x', y') = secondPreimage α β x y := by
  have hy : y = x' + y' - x := by linear_combination hs
  have hq' := hq
  rw [hy] at hq'
  have hfac : (x - x') * ((α + β) * (x + x') - 2 * β * (x + y)) = 0 := by
    rw [hs]; linear_combination hq'
  rcases mul_eq_zero.1 hfac with h | h
  · left
    have : x = x' := by linear_combination h
    subst this
    have : y = y' := by linear_combination hs
    rw [this]
  · right
    unfold secondPreimage
    have hx' : x' = 2 * β / (α + β) * (x + y) - x := by
      field_simp; linear_combination h
    ext
    · exact hx'
    · simp only
      rw [hx'] at hs
      field_simp
      field_simp at hs
      linear_combination -hs

/-- The second preimage has the same values of both invariants. -/
theorem secondPreimage_invariants {α β x y : F} (hab : α + β ≠ 0) :
    (secondPreimage α β x y).1 + (secondPreimage α β x y).2 = x + y ∧
    α * (secondPreimage α β x y).1 ^ 2 + β * (secondPreimage α β x y).2 ^ 2 =
      α * x ^ 2 + β * y ^ 2 := by
  unfold secondPreimage
  constructor
  · field_simp; ring
  · field_simp; ring

/-- The second preimage is an involution. -/
theorem secondPreimage_involutive {α β : F} (hab : α + β ≠ 0) (x y : F) :
    secondPreimage α β (secondPreimage α β x y).1 (secondPreimage α β x y).2 = (x, y) := by
  have hs := (secondPreimage_invariants (x := x) (y := y) hab).1
  unfold secondPreimage at hs ⊢
  simp only at hs ⊢
  rw [hs]
  ext <;> ring

/-- The pair is fixed by the second preimage exactly when `α x = β y`. -/
theorem secondPreimage_eq_self_iff (h2 : (2 : F) ≠ 0) {α β x y : F} (hab : α + β ≠ 0) :
    secondPreimage α β x y = (x, y) ↔ α * x = β * y := by
  unfold secondPreimage
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    simp only at h1
    field_simp at h1
    have h3 : (2 : F) * (α * x - β * y) = 0 := by linear_combination -h1
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 h2
    · linear_combination h4
  · intro h
    ext
    · simp only; field_simp; linear_combination (-2 : F) * h
    · simp only; field_simp; linear_combination (2 : F) * h

/-- The pair `P_1(x) + P_{-1}(y)` determines `(x, y)` when `x + y ≠ 0`. -/
theorem parabola_one_neg_one (h2 : (2 : F) ≠ 0) {x y x' y' : F} (hne : x + y ≠ 0)
    (hs : x + y = x' + y') (hq : x ^ 2 - y ^ 2 = x' ^ 2 - y' ^ 2) : x = x' ∧ y = y' := by
  have hd : (x + y) * ((x - y) - (x' - y')) = 0 := by
    have : x ^ 2 - y ^ 2 = (x + y) * (x - y) := by ring
    have h' : x' ^ 2 - y' ^ 2 = (x' + y') * (x' - y') := by ring
    rw [this, h', ← hs] at hq
    linear_combination hq
  rcases mul_eq_zero.1 hd with h | h
  · exact absurd h hne
  · constructor
    · exact mul_left_cancel₀ h2 (by linear_combination hs + h)
    · exact mul_left_cancel₀ h2 (by linear_combination hs - h)

end Field

section Tags

variable {R : Type*} [CommRing R]

/-- The tag calculation: with `B_i = (i, i^2)`, `D_i = (1, 2i)`, points
`B_i u + D_i G` and `B_j v + D_j H` sum to `(t₁, t₂)` with
`t₂ - (i+j) t₁ + i j (u+v) = (i - j)(G - H)`. -/
theorem tag_identity (i j u v G H : R) :
    let t₁ := (i * u + G) + (j * v + H)
    let t₂ := (i ^ 2 * u + 2 * i * G) + (j ^ 2 * v + 2 * j * H)
    t₂ - (i + j) * t₁ + i * j * (u + v) = (i - j) * (G - H) := by
  intro t₁ t₂
  simp only [t₁, t₂]
  ring

end Tags

/-- Two proper additive subgroups never cover the whole group (also over `𝔽₂`). -/
theorem exists_not_mem_two_addSubgroups {G : Type*} [AddGroup G] {H K : AddSubgroup G}
    (hH : H ≠ ⊤) (hK : K ≠ ⊤) : ∃ g : G, g ∉ H ∧ g ∉ K := by
  obtain ⟨a, ha⟩ : ∃ a, a ∉ H := by
    by_contra h; push Not at h; exact hH (eq_top_iff.2 fun x _ => h x)
  obtain ⟨b, hb⟩ : ∃ b, b ∉ K := by
    by_contra h; push Not at h; exact hK (eq_top_iff.2 fun x _ => h x)
  by_cases haK : a ∈ K
  · by_cases hbH : b ∈ H
    · refine ⟨a + b, fun h => ha ?_, fun h => hb ?_⟩
      · simpa using H.sub_mem h hbH
      · simpa using K.sub_mem (K.neg_mem haK |> fun t => K.add_mem t h) (K.zero_mem)
    · exact ⟨b, hbH, hb⟩
  · exact ⟨a, ha, haK⟩

end CillerueloQuasiSidon
