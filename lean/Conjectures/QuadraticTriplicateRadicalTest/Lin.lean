import Conjectures.QuadraticTriplicate.Radicals
import Mathlib.Tactic.Module
import Mathlib.Tactic.ReduceModChar

/-!
# Subgroups of binary spaces

Counting facts about additive subgroups of a finite binary vector space, used by the
formalization of the radical test of `results/quadratic-triplicate-functions/RADICALS.md`.
A subgroup is represented by a `Finset` containing zero and closed under addition.
-/

set_option linter.unusedSectionVars false

namespace QuadraticTriplicateRadicalTest

open Finset Conjectures.QuadraticTriplicate

lemma zs {Y : Type*} [AddCommGroup Y] [Module (ZMod 2) Y] (n : ℤ) (x : Y) :
    n • x = ((n : ZMod 2)) • x := by
  rw [← Int.cast_smul_eq_zsmul (ZMod 2)]

/-- Normalize an identity between `ZMod 2`-linear combinations, reducing coefficients mod 2. -/
macro "c2" : tactic => `(tactic| first
  | (match_scalars <;> (try ring_nf) <;> (try reduce_mod_char)); done
  | (abel_nf <;> (try simp only [zs]) <;> (try reduce_mod_char) <;> (try simp)); done)

/-- The polar form is symmetric (no finiteness needed). -/
lemma polar_comm' {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (K : X → Y) (a b : X) :
    polar K a b = polar K b a := by
  unfold polar; rw [add_comm a b]; abel

section lin

variable {X : Type*} [AddCommGroup X] [Module (ZMod 2) X] [Fintype X] [DecidableEq X]

/-- `x + x = 0` in a binary space (no finiteness needed). -/
lemma a2 {Y : Type*} [AddCommGroup Y] [Module (ZMod 2) Y] (x : Y) : x + x = 0 :=
  ZModModule.add_self x

lemma smul_cases {Y : Type*} [AddCommGroup Y] [Module (ZMod 2) Y] (t : ZMod 2) (v : Y) : t • v = 0 ∨ t • v = v := by
  rcases zmod2_cases t with rfl | rfl
  · left; exact zero_smul _ _
  · right; exact one_smul _ _

lemma smul_eq_zero_iff' {Y : Type*} [AddCommGroup Y] [Module (ZMod 2) Y] {t : ZMod 2} {v : Y}
    (hv : v ≠ 0) : t • v = 0 ↔ t = 0 := by
  rcases zmod2_cases t with rfl | rfl
  · simp
  · simp [hv]

lemma eq_iff_add_eq_zero {Y : Type*} [AddCommGroup Y] [Module (ZMod 2) Y] {a b : Y} :
    a = b ↔ a + b = 0 := by
  constructor
  · rintro rfl; exact a2 a
  · intro h
    have := congrArg (· + b) h
    simpa [add_assoc, a2] using this

/-- A finite set that is an additive subgroup. -/
def IsSub (S : Finset X) : Prop := (0 : X) ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S

/-- The additive subgroup with the given elements. -/
def IsSub.toAddSubgroup {S : Finset X} (h : IsSub S) : AddSubgroup X where
  carrier := ↑S
  add_mem' := fun ha hb => h.2 _ ha _ hb
  zero_mem' := h.1
  neg_mem' := fun {a} ha => by simpa [ZModModule.neg_eq_self] using ha

/-- The submodule with the given elements. -/
def IsSub.toSubmodule {S : Finset X} (h : IsSub S) : Submodule (ZMod 2) X where
  carrier := ↑S
  add_mem' := fun ha hb => h.2 _ ha _ hb
  zero_mem' := h.1
  smul_mem' := fun c {a} ha => by
    rcases zmod2_cases c with rfl | rfl
    · simpa using h.1
    · simpa using ha

lemma IsSub.card_dvd {S : Finset X} (h : IsSub S) : S.card ∣ Fintype.card X := by
  have h1 := AddSubgroup.card_addSubgroup_dvd_card h.toAddSubgroup
  have h2 : Nat.card h.toAddSubgroup = S.card := by
    change Nat.card (↑S : Set X) = S.card
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rwa [h2, Nat.card_eq_fintype_card] at h1

lemma IsSub.exists_pow {S : Finset X} (h : IsSub S) {d : ℕ} (hX : Fintype.card X = 2 ^ d) :
    ∃ i ≤ d, S.card = 2 ^ i := by
  have := h.card_dvd
  rw [hX] at this
  exact (Nat.dvd_prime_pow Nat.prime_two).1 this

lemma IsSub.eq_univ {S : Finset X} (h : IsSub S) (hbig : Fintype.card X < 2 * S.card) :
    S = univ := by
  obtain ⟨k, hk⟩ := h.card_dvd
  apply Finset.eq_univ_of_card
  have hpos : 0 < S.card := Finset.card_pos.2 ⟨0, h.1⟩
  rcases k with _ | _ | k
  · exfalso; rw [mul_zero] at hk; have := Fintype.card_pos (α := X); omega
  · simp only [zero_add, mul_one] at hk; exact hk.symm
  · exfalso
    have : 2 * S.card ≤ S.card * (k + 1 + 1) := by nlinarith
    omega

lemma IsSub.half {S : Finset X} (h : IsSub S) {d : ℕ} (hX : Fintype.card X = 2 ^ d)
    (hne : S ≠ univ) : 2 * S.card ≤ 2 ^ d := by
  by_contra hc
  exact hne (h.eq_univ (by omega))

/-- The product formula `|S| |S'| ≤ |S ∩ S'| |X|`. -/
lemma IsSub.card_mul_le {S S' : Finset X} (h : IsSub S) (h' : IsSub S') :
    S.card * S'.card ≤ (S ∩ S').card * Fintype.card X := by
  rw [← Finset.card_product]
  refine (Finset.card_le_mul_card_image (S ×ˢ S') (S ∩ S').card (f := fun p => p.1 + p.2)
    ?_).trans (Nat.mul_le_mul_left _ (Finset.card_le_univ _))
  intro w hw
  obtain ⟨p0, hp0, hp0w⟩ := Finset.mem_image.1 hw
  rw [Finset.mem_product] at hp0
  refine Finset.card_le_card_of_injOn (fun p => p.1 + p0.1) ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
    rw [Finset.mem_coe, Finset.mem_inter]
    refine ⟨h.2 _ hp.1.1 _ hp0.1, ?_⟩
    have e : p.1 + p0.1 = p.2 + p0.2 := by
      have h1 : p.1 + p.2 = p0.1 + p0.2 := by rw [hp.2, hp0w]
      rw [eq_iff_add_eq_zero] at h1 ⊢
      rw [← h1]; c2
    show p.1 + p0.1 ∈ S'
    rw [e]; exact h'.2 _ hp.1.2 _ hp0.2
  · intro p hp q hq hpq
    simp only [Finset.coe_filter, Finset.mem_product] at hp hq
    have e1 : p.1 = q.1 := by simpa using hpq
    have e2 : p.2 = q.2 := by
      have := hp.2.trans hq.2.symm
      rw [e1] at this
      exact add_left_cancel this
    exact Prod.ext e1 e2

lemma pow_two_cases {i d : ℕ} (hi : i < d) : 2 * 2 ^ i = 2 ^ d ∨ 4 * 2 ^ i ≤ 2 ^ d := by
  rcases (show i + 1 = d ∨ i + 2 ≤ d by omega) with h | h
  · left; rw [← h, pow_succ]; ring
  · right
    calc 4 * 2 ^ i = 2 ^ (i + 2) := by rw [pow_add]; ring
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) h

/-- Two proper subgroups: `2 |S ∪ S'| ≤ |X| + 2 |S ∩ S'|`, and in case of equality one of them
has index two. -/
lemma IsSub.union_le {S S' : Finset X} (h : IsSub S) (h' : IsSub S') {d : ℕ}
    (hX : Fintype.card X = 2 ^ d) (hS : S ≠ univ) (hS' : S' ≠ univ) :
    2 * (S ∪ S').card ≤ 2 ^ d + 2 * (S ∩ S').card ∧
      (2 * (S ∪ S').card = 2 ^ d + 2 * (S ∩ S').card →
        2 * S.card = 2 ^ d ∨ 2 * S'.card = 2 ^ d) := by
  have hu := Finset.card_union_add_card_inter S S'
  have hm := h.card_mul_le h'
  rw [hX] at hm
  have hs : 1 ≤ (S ∩ S').card := Finset.card_pos.2 ⟨0, mem_inter.2 ⟨h.1, h'.1⟩⟩
  obtain ⟨i, hi, hSi⟩ := h.exists_pow hX
  obtain ⟨j, hj, hSj⟩ := h'.exists_pow hX
  have hi' : i < d := by
    rcases lt_or_eq_of_le hi with h1 | h1
    · exact h1
    · exfalso; apply hS; apply h.eq_univ; rw [hX, hSi, h1]
      have : 0 < 2 ^ d := by positivity
      omega
  have hj' : j < d := by
    rcases lt_or_eq_of_le hj with h1 | h1
    · exact h1
    · exfalso; apply hS'; apply h'.eq_univ; rw [hX, hSj, h1]
      have : 0 < 2 ^ d := by positivity
      omega
  set s := (S ∩ S').card
  rw [hSi, hSj] at hu hm
  rcases pow_two_cases hi' with ci | ci <;> rcases pow_two_cases hj' with cj | cj
  · have : 2 ^ i * 2 ^ j * 2 ≤ s * 2 ^ d * 1 * 2 := by nlinarith
    have hpos : 0 < 2 ^ i := by positivity
    have hb : 2 ^ j ≤ 2 * s := by
      have h1 : 2 ^ i * 2 ^ j ≤ 2 ^ i * (2 * s) := by nlinarith
      exact Nat.le_of_mul_le_mul_left h1 hpos
    constructor
    · rw [hSi] at *; omega
    · intro _; left; rw [hSi]; exact ci
  · have hpos : 0 < 2 ^ i := by positivity
    have hb : 2 ^ j ≤ 2 * s := by
      have h1 : 2 ^ i * 2 ^ j ≤ 2 ^ i * (2 * s) := by nlinarith
      exact Nat.le_of_mul_le_mul_left h1 hpos
    constructor
    · omega
    · intro _; left; rw [hSi]; exact ci
  · have hpos : 0 < 2 ^ j := by positivity
    have hb : 2 ^ i ≤ 2 * s := by
      have h1 : 2 ^ j * 2 ^ i ≤ 2 ^ j * (2 * s) := by nlinarith
      exact Nat.le_of_mul_le_mul_left h1 hpos
    constructor
    · omega
    · intro _; right; rw [hSj]; exact cj
  · constructor
    · omega
    · intro _; omega

/-- A nonzero functional takes the value one on exactly half of the space. -/
lemma card_hom_ne_zero (g : X →+ ZMod 2) (hg : g ≠ 0) :
    2 * (univ.filter fun z => g z ≠ 0).card = Fintype.card X := by
  have h1 := sum_sg_hom g
  simp only [hg, ↓reduceIte] at h1
  have h2 := sum_sg_eq_wt (g : X → ZMod 2)
  rw [h1] at h2
  unfold wt at h2
  omega

/-- A functional vanishing on more than half of the space is zero. -/
lemma hom_eq_zero_of_card (g : X →+ ZMod 2)
    (h : Fintype.card X < 2 * (univ.filter fun z => g z = 0).card) : g = 0 := by
  by_contra hg
  have h1 := card_hom_ne_zero g hg
  have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset X))
    (fun z => g z = 0)
  simp only [card_univ] at h2
  have h3 : (univ.filter fun z => ¬ g z = 0) = univ.filter fun z => g z ≠ 0 := rfl
  rw [h3] at h2
  omega

/-- The kernel of an additive map. -/
lemma isSub_ker {Y : Type*} [AddCommGroup Y] [DecidableEq Y] (M : X →+ Y) :
    IsSub (univ.filter fun z => M z = 0) :=
  ⟨by simp, fun a ha b hb => by
    simp only [mem_filter, mem_univ, true_and] at ha hb ⊢
    rw [map_add, ha, hb, add_zero]⟩

/-- The preimage of `{0, w}` under an additive map into a binary space. -/
lemma isSub_pre {Y : Type*} [AddCommGroup Y] [Module (ZMod 2) Y] [DecidableEq Y]
    (M : X →+ Y) (w : Y) : IsSub (univ.filter fun z => M z = 0 ∨ M z = w) := by
  refine ⟨by simp, fun a ha b hb => ?_⟩
  simp only [mem_filter, mem_univ, true_and] at ha hb ⊢
  rw [map_add]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
  · left; simp
  · right; simp
  · right; simp
  · left; exact a2 w

/-- An additive map with values in `{0, w}`, `w ≠ 0`, is a functional times `w`. -/
lemma exists_coeff {Y : Type*} [AddCommGroup Y] [Module (ZMod 2) Y] [DecidableEq Y]
    (M : X →+ Y) {w : Y} (hw : w ≠ 0) (h : ∀ z, M z = 0 ∨ M z = w) :
    ∃ ν : X →+ ZMod 2, ∀ z, M z = ν z • w := by
  classical
  let f : X → ZMod 2 := fun z => if M z = 0 then 0 else 1
  have hf : ∀ z, M z = f z • w := by
    intro z
    rcases h z with hz | hz
    · simp [f, hz]
    · simp [f, hz, hw]
  have hadd : ∀ a b, f (a + b) = f a + f b := by
    intro a b
    have e : (f (a + b)) • w = (f a + f b) • w := by
      rw [← hf, map_add, hf a, hf b, add_smul]
    have : (f (a + b) + (f a + f b)) • w = 0 := by
      rw [add_smul, e, a2]
    rw [smul_eq_zero_iff' hw] at this
    exact eq_iff_add_eq_zero.2 this
  exact ⟨AddMonoidHom.mk' f hadd, hf⟩

/-- Inside a subgroup `H`, a subgroup `D` of index two contains the sum of any two elements of
`H` outside `D`. -/
lemma IsSub.add_mem_of_index_two {D H : Finset X} (hD : IsSub D) (hH : IsSub H) (hDH : D ⊆ H)
    (hcard : 2 * D.card = H.card) {a b : X} (ha : a ∈ H) (hb : b ∈ H) (ha' : a ∉ D)
    (hb' : b ∉ D) : a + b ∈ D := by
  by_contra hab
  have hdisj : Disjoint D (D.image (· + a)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx'
    apply ha'
    have := hD.2 _ hx _ hy
    rwa [add_comm y a, add_assoc, a2, add_zero] at this
  have hsub : D ∪ D.image (· + a) ⊆ H := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact hDH hx
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact hH.2 _ (hDH hy) _ ha
  have hcard' : (D ∪ D.image (· + a)).card = H.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (add_left_injective a)]
    omega
  have heq := Finset.eq_of_subset_of_card_le hsub hcard'.ge
  have hbm : b ∈ D ∪ D.image (· + a) := by rw [heq]; exact hb
  rcases Finset.mem_union.1 hbm with h1 | h1
  · exact hb' h1
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h1
    apply hab
    rwa [add_comm a, add_assoc, a2, add_zero]

/-- The indicator of the complement of an index-two subgroup is a functional. -/
lemma IsSub.exists_hom_of_index_two {D : Finset X} (hD : IsSub D)
    (hcard : 2 * D.card = Fintype.card X) :
    ∃ h : X →+ ZMod 2, ∀ z, (h z = 0 ↔ z ∈ D) := by
  classical
  let f : X → ZMod 2 := fun z => if z ∈ D then 0 else 1
  have hadd : ∀ a b, f (a + b) = f a + f b := by
    intro a b
    by_cases ha : a ∈ D <;> by_cases hb : b ∈ D
    · simp [f, ha, hb, hD.2 _ ha _ hb]
    · have : a + b ∉ D := fun h => hb (by
        have := hD.2 _ ha _ h
        rwa [← add_assoc, a2, zero_add] at this)
      simp [f, ha, hb, this]
    · have : a + b ∉ D := fun h => ha (by
        have := hD.2 _ h _ hb
        rwa [add_assoc, a2, add_zero] at this)
      simp [f, ha, hb, this]
    · have := hD.add_mem_of_index_two (H := univ) ⟨mem_univ _, fun _ _ _ _ => mem_univ _⟩
        (subset_univ _) (by simpa using hcard) (mem_univ a) (mem_univ b) ha hb
      simp only [f, ha, hb, this, ↓reduceIte]
      decide
  refine ⟨AddMonoidHom.mk' f hadd, fun z => ?_⟩
  show f z = 0 ↔ z ∈ D
  by_cases hz : z ∈ D <;> simp [f, hz]

end lin

end QuadraticTriplicateRadicalTest
