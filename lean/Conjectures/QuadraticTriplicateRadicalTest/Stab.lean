import Conjectures.QuadraticTriplicateRadicalTest.Lin

/-!
# Degree-two maps that are almost scalar: the polar form

First part of the stability lemma of `results/quadratic-triplicate-functions/RADICALS.md`.
For a binary space `X`, an injective additive map `ψ : X → Y` and a map `K : X → Y` of degree
at most two with `K 0 = 0`, we study the inputs with `K z ∈ {0, ψ z}`.
-/

set_option linter.unusedSectionVars false

namespace QuadraticTriplicateRadicalTest

open Finset Conjectures.QuadraticTriplicate

section stab

variable {X Y : Type*} [AddCommGroup X] [Module (ZMod 2) X] [Fintype X] [DecidableEq X]
  [AddCommGroup Y] [Module (ZMod 2) Y] [DecidableEq Y]

/-- `K` has degree at most two: its polar form is additive in the first argument. -/
def IsQuad (K : X → Y) : Prop := ∀ a b c, polar K (a + b) c = polar K a c + polar K b c

/-- The exceptional inputs, those with `K z ∉ {0, ψ z}`. -/
def exc (ψ : X →+ Y) (K : X → Y) : Finset X := univ.filter fun z => K z ≠ 0 ∧ K z ≠ ψ z

lemma notMem_exc {ψ : X →+ Y} {K : X → Y} {z : X} :
    z ∉ exc ψ K ↔ ∃ a : ZMod 2, K z = a • ψ z := by
  simp only [exc, mem_filter, mem_univ, true_and, not_and_or, not_not]
  constructor
  · rintro (h | h)
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
  · rintro ⟨a, ha⟩
    rcases zmod2_cases a with rfl | rfl
    · left; simpa using ha
    · right; simpa using ha

namespace IsQuad

variable {K : X → Y} (hK : IsQuad K)
include hK

lemma polar_add_right (a b c : X) : polar K a (b + c) = polar K a b + polar K a c := by
  rw [polar_comm', hK, polar_comm' K b, polar_comm' K c]

lemma polar_zero_left (a : X) : polar K 0 a = 0 := by
  have h := hK 0 0 a
  rw [add_zero, a2] at h
  exact h

lemma polar_zero_right (a : X) : polar K a 0 = 0 := by
  rw [polar_comm']; exact hK.polar_zero_left a

/-- The polar form as an additive map in the second argument. -/
def P (a : X) : X →+ Y := AddMonoidHom.mk' (polar K a) (hK.polar_add_right a)

@[simp] lemma P_apply (a b : X) : hK.P a b = polar K a b := rfl

lemma map_add (a b : X) : K (a + b) = K a + K b + polar K a b := by
  unfold polar; c2

lemma polar_self (hK0 : K 0 = 0) (a : X) : polar K a a = 0 := by
  unfold polar; rw [a2, hK0, zero_add, a2]

lemma add {K' : X → Y} (hK' : IsQuad K') : IsQuad fun z => K z + K' z := by
  intro a b c
  have e : ∀ x y, polar (fun z => K z + K' z) x y = polar K x y + polar K' x y := by
    intro x y; simp only [polar]; abel
  rw [e, e, e, hK, hK']; abel

end IsQuad

/-- The map `z ↦ (ε + μ z) ψ z` has degree two, with polar form `μ a ψ b + μ b ψ a`. -/
lemma polar_scal (ψ : X →+ Y) (ε : ZMod 2) (μ : X →+ ZMod 2) (a b : X) :
    polar (fun z => (ε + μ z) • ψ z) a b = μ a • ψ b + μ b • ψ a := by
  simp only [polar]; rw [map_add, map_add]; c2

lemma isQuad_scal (ψ : X →+ Y) (ε : ZMod 2) (μ : X →+ ZMod 2) :
    IsQuad fun z => (ε + μ z) • ψ z := by
  intro a b c
  rw [polar_scal, polar_scal, polar_scal, map_add, map_add]; c2

/-- Adding `(ε + μ z) ψ z` does not change the exceptional set. -/
lemma exc_add_scal (ψ : X →+ Y) (K : X → Y) (ε : ZMod 2) (μ : X →+ ZMod 2) :
    exc ψ (fun z => K z + (ε + μ z) • ψ z) = exc ψ K := by
  ext z
  rw [← not_iff_not, notMem_exc, notMem_exc]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a + (ε + μ z), ?_⟩
    have : K z = K z + (ε + μ z) • ψ z + (ε + μ z) • ψ z := by
      rw [add_assoc, a2, add_zero]
    rw [this, ha]; c2
  · rintro ⟨a, ha⟩
    exact ⟨a + (ε + μ z), by rw [ha]; c2⟩

variable (ψ : X →+ Y) (hψ : Function.Injective ψ) {K : X → Y} (hK : IsQuad K) (hK0 : K 0 = 0)

include hψ in
lemma psi_ne_zero {y : X} (hy : y ≠ 0) : ψ y ≠ 0 := by
  intro h; apply hy; apply hψ; rw [h, map_zero]

/-- The inputs `z` with `B_K(y, z) ∈ {0, ψ y}`. -/
def S0 (K : X → Y) (y : X) : Finset X :=
  univ.filter fun z => polar K y z = 0 ∨ polar K y z = ψ y

/-- The inputs `z` with `B_K(y, z) + ψ z ∈ {0, ψ y}`. -/
def S1 (K : X → Y) (y : X) : Finset X :=
  univ.filter fun z => polar K y z + ψ z = 0 ∨ polar K y z + ψ z = ψ y

include hK

lemma isSub_S0 (y : X) : IsSub (S0 ψ K y) := isSub_pre (hK.P y) (ψ y)

lemma isSub_S1 (y : X) : IsSub (S1 ψ K y) := isSub_pre (hK.P y + ψ) (ψ y)

include hψ hK0

lemma inter_S (y : X) (hy : y ≠ 0) : S0 ψ K y ∩ S1 ψ K y = {0, y} := by
  ext z
  simp only [S0, S1, mem_inter, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h0, h1⟩
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rw [h0] at h1
    · left; apply hψ; rw [map_zero]; simpa using h1
    · right; apply hψ; simpa using h1
    · right; apply hψ; rw [eq_iff_add_eq_zero, add_comm]; exact h1
    · left; apply hψ; rw [map_zero]
      have := congrArg (ψ y + ·) h1
      simpa [← add_assoc, a2] using this
  · rintro (rfl | rfl)
    · simp [hK.polar_zero_right]
    · simp [hK.polar_self hK0]

lemma card_inter_S (y : X) (hy : y ≠ 0) : (S0 ψ K y ∩ S1 ψ K y).card = 2 := by
  rw [inter_S ψ hψ hK hK0 y hy, card_pair (Ne.symm hy)]

omit hψ hK0 in
/-- The inputs `z` such that `z` and `y + z` are not exceptional. -/
def G (ψ : X →+ Y) (K : X → Y) (y : X) : Finset X :=
  univ.filter fun z => z ∉ exc ψ K ∧ y + z ∉ exc ψ K

omit hψ hK hK0 in
lemma card_G (y : X) : Fintype.card X ≤ (G ψ K y).card + 2 * (exc ψ K).card := by
  have hsub : (univ : Finset X) ⊆ G ψ K y ∪ (exc ψ K ∪ (exc ψ K).image (y + ·)) := by
    intro z _
    by_cases h1 : z ∈ exc ψ K
    · exact mem_union_right _ (mem_union_left _ h1)
    · by_cases h2 : y + z ∈ exc ψ K
      · refine mem_union_right _ (mem_union_right _ (mem_image.2 ⟨y + z, h2, ?_⟩))
        rw [← add_assoc, a2, zero_add]
      · exact mem_union_left _ (by simp [G, h1, h2])
  have := card_le_card hsub
  rw [card_univ] at this
  refine this.trans ((card_union_le _ _).trans ?_)
  have := card_union_le (exc ψ K) ((exc ψ K).image (y + ·))
  have := card_image_le (s := exc ψ K) (f := (y + ·))
  omega

lemma G_sub (y : X) (hy : y ∉ exc ψ K) : G ψ K y ⊆ S0 ψ K y ∪ S1 ψ K y := by
  intro z hz
  simp only [G, mem_filter, mem_univ, true_and] at hz
  obtain ⟨a, ha⟩ := notMem_exc.1 hy
  obtain ⟨b, hb⟩ := notMem_exc.1 hz.1
  obtain ⟨c, hc⟩ := notMem_exc.1 hz.2
  have e : polar K y z = (a + c) • ψ y + (b + c) • ψ z := by
    unfold polar; rw [hc, ha, hb, map_add]; c2
  rcases zmod2_cases (b + c) with h | h
  · apply mem_union_left
    simp only [S0, mem_filter, mem_univ, true_and]
    rw [e, h, zero_smul, add_zero]
    exact smul_cases _ _
  · apply mem_union_right
    simp only [S1, mem_filter, mem_univ, true_and]
    rw [e, h, one_smul, add_assoc, a2, add_zero]
    exact smul_cases _ _

omit hψ hK hK0 in
/-- The polar form at `y` is `ε ψ z + ν(z) ψ y`. -/
def Nice (ψ : X →+ Y) (K : X → Y) (y : X) : Prop :=
  ∃ ε : ZMod 2, ∃ ν : X →+ ZMod 2, ∀ z, polar K y z = ε • ψ z + ν z • ψ y

lemma nice_of_S0 {y : X} (hy : y ≠ 0) (h : S0 ψ K y = univ) : Nice ψ K y := by
  have hm : ∀ z, hK.P y z = 0 ∨ hK.P y z = ψ y := by
    intro z
    have : z ∈ S0 ψ K y := by rw [h]; exact mem_univ z
    simpa [S0] using this
  obtain ⟨ν, hν⟩ := exists_coeff (hK.P y) (psi_ne_zero ψ hψ hy) hm
  exact ⟨0, ν, fun z => by rw [zero_smul, zero_add]; exact hν z⟩

lemma nice_of_S1 {y : X} (hy : y ≠ 0) (h : S1 ψ K y = univ) : Nice ψ K y := by
  have hm : ∀ z, (hK.P y + ψ) z = 0 ∨ (hK.P y + ψ) z = ψ y := by
    intro z
    have : z ∈ S1 ψ K y := by rw [h]; exact mem_univ z
    simpa [S1] using this
  obtain ⟨ν, hν⟩ := exists_coeff (hK.P y + ψ) (psi_ne_zero ψ hψ hy) hm
  refine ⟨1, ν, fun z => ?_⟩
  have := hν z
  simp only [AddMonoidHom.add_apply, IsQuad.P_apply] at this
  rw [← this, one_smul, add_comm (polar K y z), ← add_assoc, a2, zero_add]

/-- The dichotomy at a non-exceptional input `y`. -/
lemma nice_or {d : ℕ} (hX : Fintype.card X = 2 ^ d) {y : X} (hy : y ≠ 0) :
    Nice ψ K y ∨ (2 * (S0 ψ K y ∪ S1 ψ K y).card ≤ 2 ^ d + 4 ∧
      (2 * (S0 ψ K y ∪ S1 ψ K y).card = 2 ^ d + 4 →
        2 * (S0 ψ K y).card = 2 ^ d ∨ 2 * (S1 ψ K y).card = 2 ^ d)) := by
  by_cases h0 : S0 ψ K y = univ
  · exact Or.inl (nice_of_S0 ψ hψ hK hK0 hy h0)
  by_cases h1 : S1 ψ K y = univ
  · exact Or.inl (nice_of_S1 ψ hψ hK hK0 hy h1)
  right
  have := (isSub_S0 ψ hK y).union_le (isSub_S1 ψ hK y) hX h0 h1
  rw [card_inter_S ψ hψ hK hK0 y hy] at this
  exact this

lemma nice_of_big {d : ℕ} (hX : Fintype.card X = 2 ^ d) {y : X} (hy : y ≠ 0)
    (hyE : y ∉ exc ψ K) (hbig : 2 ^ d + 4 < 2 * (G ψ K y).card) : Nice ψ K y := by
  rcases nice_or ψ hψ hK hK0 hX hy with h | ⟨h, -⟩
  · exact h
  · have := card_le_card (G_sub ψ hψ hK hK0 y hyE)
    omega

/-- At a non-exceptional `y`, either the polar form is nice or some subgroup of index two
avoids the exceptional set. -/
lemma nice_or_hyperplane {d : ℕ} (hd : 2 ≤ d) (hX : Fintype.card X = 2 ^ d) {y : X} (hy : y ≠ 0)
    (hyE : y ∉ exc ψ K) (hE : 4 * (exc ψ K).card < 2 ^ d) :
    Nice ψ K y ∨ ∃ H : Finset X, IsSub H ∧ 2 * H.card = 2 ^ d ∧ ∀ z ∈ H, z ∉ exc ψ K := by
  rcases nice_or ψ hψ hK hK0 hX hy with h | ⟨hle, heq⟩
  · exact Or.inl h
  right
  have hG := card_G ψ y (K := K)
  have hGs := G_sub ψ hψ hK hK0 y hyE
  have hGc := card_le_card hGs
  have h4 : 4 ∣ 2 ^ d := by
    have : 2 ^ 2 ∣ 2 ^ d := Nat.pow_dvd_pow 2 hd
    simpa using this
  have hE' : 4 * (exc ψ K).card + 4 ≤ 2 ^ d := by
    obtain ⟨k, hk⟩ := h4; omega
  rw [hX] at hG
  have hu : 2 * (S0 ψ K y ∪ S1 ψ K y).card = 2 ^ d + 4 := by omega
  have hGeq : G ψ K y = S0 ψ K y ∪ S1 ψ K y :=
    eq_of_subset_of_card_le hGs (by omega)
  rcases heq hu with h | h
  · refine ⟨S0 ψ K y, isSub_S0 ψ hK y, h, fun z hz => ?_⟩
    have : z ∈ G ψ K y := by rw [hGeq]; exact mem_union_left _ hz
    exact (mem_filter.1 this).2.1
  · refine ⟨S1 ψ K y, isSub_S1 ψ hK y, h, fun z hz => ?_⟩
    have : z ∈ G ψ K y := by rw [hGeq]; exact mem_union_right _ hz
    exact (mem_filter.1 this).2.1

omit hK hK0 in
/-- Two distinct nonzero inputs have independent images. -/
lemma indep {y y' : X} (hy : y ≠ 0) (hy' : y' ≠ 0) (hne : y ≠ y') {a b : ZMod 2}
    (h : a • ψ y + b • ψ y' = 0) : a = 0 ∧ b = 0 := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exfalso; simp at h; exact psi_ne_zero ψ hψ hy' h
  · exfalso; simp at h; exact psi_ne_zero ψ hψ hy h
  · exfalso; simp only [one_smul] at h
    apply hne; apply hψ; exact eq_iff_add_eq_zero.2 h

/-- **Assembly.** If the polar form is nice at every non-exceptional input and the exceptional
set is small, then `K z = ℓ(z) ψ(z)` for an affine `ℓ`. -/
theorem assemble {d : ℕ} (hX : Fintype.card X = 2 ^ d) (hE : 2 * (exc ψ K).card + 2 < 2 ^ d)
    (hnice : ∀ y, y ≠ 0 → y ∉ exc ψ K → Nice ψ K y) :
    ∃ (ε : ZMod 2) (μ : X →+ ZMod 2), ∀ z, K z = (ε + μ z) • ψ z := by
  classical
  set E := exc ψ K with hEdef
  choose! ε ν hεν using hnice
  have h0E : (0 : X) ∉ E := notMem_exc.2 ⟨0, by rw [hK0, zero_smul]⟩
  -- comparison of two nice inputs
  have hself : ∀ y, y ≠ 0 → y ∉ E → ε y = ν y y := by
    intro y hy hyE
    have h := hεν y hy hyE y
    rw [hK.polar_self hK0, ← add_smul, eq_comm, smul_eq_zero_iff' (psi_ne_zero ψ hψ hy)] at h
    exact eq_iff_add_eq_zero.2 h
  have hcmp : ∀ y z, y ≠ 0 → y ∉ E → z ≠ 0 → z ∉ E → ν y z = ε z := by
    intro y z hy hyE hz hzE
    by_cases hyz : y = z
    · subst hyz; exact (hself y hy hyE).symm
    have h1 := hεν y hy hyE z
    have h2 := hεν z hz hzE y
    rw [polar_comm' K z y, h1] at h2
    have h3 : (ν y z + ε z) • ψ y + (ε y + ν z y) • ψ z = 0 := by
      rw [eq_iff_add_eq_zero] at h2
      rw [← h2]; c2
    exact eq_iff_add_eq_zero.2 (indep ψ hψ hy hz hyz h3).1
  -- a nice input exists
  have hgood : ((univ.filter fun z => z ∉ E).erase 0).Nonempty := by
    rw [← card_pos, card_erase_of_mem (by simpa using h0E)]
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset X)) (fun z => z ∈ E)
    have hf : (univ.filter fun z => z ∈ E) = E := by ext; simp
    rw [hf, card_univ, hX] at this
    omega
  obtain ⟨y0, hy0⟩ := hgood
  simp only [mem_erase, mem_filter, mem_univ, true_and] at hy0
  obtain ⟨hy00, hy0E⟩ := hy0
  set μ := ν y0 with hμ
  have hcardgood : Fintype.card X ≤ (univ.filter fun z => z ∉ E).card + E.card := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset X)) (fun z => z ∉ E)
    have hf : (univ.filter fun z => ¬ z ∉ E) = E := by ext; simp
    rw [hf, card_univ] at this
    omega
  -- all the `ν y` agree with `μ`
  have hagree : ∀ y, y ≠ 0 → y ∉ E → ν y = μ := by
    intro y hy hyE
    have : ν y - μ = 0 := by
      apply hom_eq_zero_of_card
      have hsub : (univ.filter fun z => z ∉ E) ⊆ univ.filter fun z => (ν y - μ) z = 0 := by
        intro z hz
        simp only [mem_filter, mem_univ, true_and] at hz ⊢
        rw [AddMonoidHom.sub_apply, sub_eq_zero]
        by_cases hz0 : z = 0
        · subst hz0; simp
        · rw [hcmp y z hy hyE hz0 hz, hμ, hcmp y0 z hy00 hy0E hz0 hz]
      have := card_le_card hsub
      omega
    exact sub_eq_zero.1 this
  -- the polar form is `μ a ψ b + μ b ψ a`
  set T := univ.filter fun y => ∀ z, polar K y z = μ y • ψ z + μ z • ψ y with hT
  have hTsub : IsSub T := by
    refine ⟨by simp [hT, hK.polar_zero_left], fun a ha b hb => ?_⟩
    simp only [hT, mem_filter, mem_univ, true_and] at ha hb ⊢
    intro z
    rw [hK, ha z, hb z, map_add, map_add]; c2
  have hTuniv : T = univ := by
    apply hTsub.eq_univ
    have hsub : (univ.filter fun z => z ∉ E) ⊆ T := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      simp only [hT, mem_filter, mem_univ, true_and]
      by_cases hy0 : y = 0
      · subst hy0; intro z; simp [hK.polar_zero_left]
      intro z
      rw [hεν y hy0 hy z, hagree y hy0 hy, hself y hy0 hy, hagree y hy0 hy]
    have := card_le_card hsub
    omega
  have hpol : ∀ a b, polar K a b = μ a • ψ b + μ b • ψ a := by
    intro a b
    have : a ∈ T := by rw [hTuniv]; exact mem_univ a
    exact (mem_filter.1 this).2 b
  -- the corrected map is additive
  let K' : X → Y := fun z => K z + μ z • ψ z
  have hK'add : ∀ a b, K' (a + b) = K' a + K' b := by
    intro a b
    simp only [K']
    rw [hK.map_add, hpol, map_add, map_add]; c2
  let Kh : X →+ Y := AddMonoidHom.mk' K' hK'add
  have hS0 := isSub_ker Kh
  have hS1 := isSub_ker (Kh + ψ)
  have hint : ((univ.filter fun z => Kh z = 0) ∩ univ.filter fun z => (Kh + ψ) z = 0).card = 1 := by
    rw [card_eq_one]
    refine ⟨0, ?_⟩
    ext z
    simp only [mem_inter, mem_filter, mem_univ, true_and, AddMonoidHom.add_apply, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      rw [h1, zero_add] at h2
      apply hψ; rw [h2, map_zero]
    · rintro rfl; simp
  have hcov : (univ.filter fun z => z ∉ E) ⊆
      (univ.filter fun z => Kh z = 0) ∪ univ.filter fun z => (Kh + ψ) z = 0 := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    obtain ⟨a, ha⟩ := notMem_exc.1 hz
    have e : Kh z = (a + μ z) • ψ z := by
      show K z + μ z • ψ z = _
      rw [ha, add_smul]
    rcases zmod2_cases (a + μ z) with h | h
    · apply mem_union_left; simp [e, h]
    · apply mem_union_right; simp [e, h, a2]
  by_cases hu0 : (univ.filter fun z => Kh z = 0) = univ
  · refine ⟨0, μ, fun z => ?_⟩
    have : z ∈ univ.filter fun z => Kh z = 0 := by rw [hu0]; exact mem_univ z
    have h : K z + μ z • ψ z = 0 := (mem_filter.1 this).2
    rw [zero_add]
    exact eq_iff_add_eq_zero.2 h
  by_cases hu1 : (univ.filter fun z => (Kh + ψ) z = 0) = univ
  · refine ⟨1, μ, fun z => ?_⟩
    have : z ∈ univ.filter fun z => (Kh + ψ) z = 0 := by rw [hu1]; exact mem_univ z
    have h : K z + μ z • ψ z + ψ z = 0 := (mem_filter.1 this).2
    rw [eq_iff_add_eq_zero, ← h]; c2
  exfalso
  have := (hS0.union_le hS1 hX hu0 hu1).1
  rw [hint] at this
  have := card_le_card hcov
  omega

end stab

end QuadraticTriplicateRadicalTest
