import Conjectures.CantorMahlerKoksma.Defs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Finsupp.Basic

/-!
# Short lists of signed digit corrections

A finite sum `∑ C_e b^(e·v)` over distinct exponent vectors `e ∈ ℤ³` is realized, up to the factor
`c`, by changing finitely many digits of a periodic sequence with digits in `A`. The vector `v` runs
over a residue class modulo the period.
-/

namespace CantorMahlerKoksma

open Finset

noncomputable section

/-- The value of a sequence of integer digits; the first digit has index one. -/
def val (b : ℕ) (e : ℕ → ℝ) : ℝ := ∑' i : ℕ, e (i + 1) / (b : ℝ) ^ (i + 1)

theorem summable_digits {b : ℕ} (hb : 2 ≤ b) {e : ℕ → ℝ} {C : ℝ} (he : ∀ i, |e i| ≤ C) :
    Summable fun i : ℕ => e (i + 1) / (b : ℝ) ^ (i + 1) := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have h1 : Summable fun i : ℕ => C * ((b : ℝ)⁻¹) ^ (i + 1) := by
    refine Summable.mul_left _ ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one
      (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))))
  refine h1.of_norm_bounded fun i => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (b : ℝ) ^ (i + 1)), inv_pow,
    div_eq_mul_inv]
  gcongr
  exact he _

/-- Every integer is a finite sum `∑ d_i b^i` with `d_i ∈ 𝒟`. -/
theorem exists_expansion {b c : ℕ} {A : Finset ℕ} (h : DigitCondition b A c) (C : ℤ) :
    ∃ (n : ℕ) (d : ℕ → ℤ), (∀ i, d i ∈ digitDiffs A c) ∧
      C = ∑ i ∈ range n, d i * (b : ℤ) ^ i := by
  have hb := h.two_le
  have hzero : (0 : ℤ) ∈ digitDiffs A c := by
    obtain ⟨a, ha, a', ha', _⟩ := h.one_mem
    exact ⟨a, ha, a, ha, by simp⟩
  have hneg : (-1 : ℤ) ∈ digitDiffs A c := by
    obtain ⟨a, ha, a', ha', e⟩ := h.one_mem
    exact ⟨a', ha', a, ha, by linarith⟩
  have hbound : ∀ d ∈ digitDiffs A c, |d| ≤ b - 1 := by
    rintro d ⟨a, ha, a', ha', e⟩
    have h1 := h.subset a ha
    have h2 := h.subset a' ha'
    have h3 : |(c : ℤ) * d| ≤ b - 1 := by rw [e, abs_le]; omega
    rw [abs_mul, Nat.abs_cast] at h3
    have h4 : (1 : ℤ) ≤ c := by exact_mod_cast h.pos
    nlinarith [abs_nonneg d]
  have single : ∀ e ∈ digitDiffs A c, ∃ (n : ℕ) (d : ℕ → ℤ), (∀ i, d i ∈ digitDiffs A c) ∧
      e = ∑ i ∈ range n, d i * (b : ℤ) ^ i := fun e he => ⟨1, fun _ => e, fun _ => he, by simp⟩
  induction hN : C.natAbs using Nat.strong_induction_on generalizing C with
  | _ N ih =>
    subst hN
    by_cases hC : C.natAbs ≤ 1
    · rcases (by omega : C = 0 ∨ C = 1 ∨ C = -1) with rfl | rfl | rfl
      · exact single _ hzero
      · exact single _ h.one_mem
      · exact single _ hneg
    · obtain ⟨d0, hd0, hr⟩ := h.residues C
      obtain ⟨C', hC'⟩ := hr.dvd
      have h1 := hbound d0 hd0
      have hlt : C'.natAbs < C.natAbs := by
        have h2 : (b : ℤ) * |C'| ≤ |C| + (b - 1) := by
          have : (b : ℤ) * C' = C - d0 := hC'.symm
          rw [← Nat.abs_cast b, ← abs_mul, this, Nat.abs_cast]
          exact (abs_sub _ _).trans (by linarith)
        have h3 : (2 : ℤ) ≤ |C| := by rw [Int.abs_eq_natAbs]; omega
        have h4 : (2 : ℤ) ≤ b := by exact_mod_cast hb
        have h5 : |C'| < |C| := by
          by_contra hcon
          rw [not_lt] at hcon
          nlinarith
        rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at h5
        exact_mod_cast h5
      obtain ⟨n, d, hd, he⟩ := ih _ hlt C' rfl
      refine ⟨n + 1, fun i => if i = 0 then d0 else d (i - 1), fun i => ?_, ?_⟩
      · dsimp only; split_ifs
        · exact hd0
        · exact hd _
      · rw [sum_range_succ', show C = d0 + b * C' by linarith, he, mul_sum]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel,
          ite_true, pow_zero, mul_one]
        rw [add_comm]
        congr 1
        exact sum_congr rfl fun i _ => by ring

/-- The value of the exponent vector `e` at `v`. -/
def dot (e v : ℤ × ℤ × ℤ) : ℤ := e.1 * v.1 + e.2.1 * v.2.1 + e.2.2 * v.2.2

theorem dot_sub (e e' v : ℤ × ℤ × ℤ) : dot (e - e') v = dot e v - dot e' v := by
  simp [dot]; ring

/-- A vector with nonzero products against finitely many nonzero vectors. -/
theorem exists_generic (T : Finset (ℤ × ℤ × ℤ)) (h0 : (0 : ℤ × ℤ × ℤ) ∉ T) :
    ∃ N : ℕ, 0 < N ∧ ∀ e ∈ T, dot e ((N : ℤ) ^ 2, (N : ℤ), 1) ≠ 0 := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ e ∈ T, e.1.natAbs + e.2.1.natAbs + e.2.2.natAbs ≤ B :=
    ⟨T.sup fun e => e.1.natAbs + e.2.1.natAbs + e.2.2.natAbs,
      fun e he => le_sup (f := fun e : ℤ × ℤ × ℤ => e.1.natAbs + e.2.1.natAbs + e.2.2.natAbs) he⟩
  refine ⟨2 * B + 2, by omega, fun e he h => ?_⟩
  have hb := hB e he
  obtain ⟨p, q, r⟩ := e
  simp only [dot, mul_one] at h hb
  set N : ℤ := ((2 * B + 2 : ℕ) : ℤ) with hN
  have hN' : N = 2 * B + 2 := by rw [hN]; push_cast; ring
  have hp : |p| ≤ B := by rw [Int.abs_eq_natAbs]; omega
  have hq : |q| ≤ B := by rw [Int.abs_eq_natAbs]; omega
  have hr : |r| ≤ B := by rw [Int.abs_eq_natAbs]; omega
  have small : ∀ s r : ℤ, |r| ≤ B → s * N + r = 0 → s = 0 ∧ r = 0 := by
    intro s r hr hs
    have : s = 0 := by
      by_contra hne
      have h1 : 1 ≤ |s| := Int.one_le_abs hne
      have h2 : |s| * N = |r| := by
        rw [← abs_of_pos (by omega : 0 < N), ← abs_mul, show s * N = -r by linarith, abs_neg]
      nlinarith
    exact ⟨this, by rw [this] at hs; linarith⟩
  obtain ⟨h1, h2⟩ := small (p * N + q) r hr (by linarith)
  obtain ⟨h3, h4⟩ := small p q hq h1
  exact h0 (by rw [h3, h4, h2] at he; exact he)

/-- **The digit corrections.** -/
theorem exists_digits {b c : ℕ} {A : Finset ℕ} (h : DigitCondition b A c) {E : ℕ} (hE : 0 < E)
    (T : Finset (ℤ × ℤ × ℤ)) (C : ℤ × ℤ × ℤ → ℤ) (h0 : (0 : ℤ × ℤ × ℤ) ∉ T) :
    ∃ (L : ℕ) (bg : ℕ → ℕ) (dg : ℤ × ℤ × ℤ → ℕ → ℕ) (x0 y0 z0 K : ℕ), 0 < L ∧ E ∣ L ∧ E ∣ y0 ∧
      (∀ i, bg i ∈ A) ∧ (∀ i, bg (i + L) = bg i) ∧ bg 0 + c ∈ A ∧
      ∀ x y z : ℕ, x ≡ x0 [MOD L] → y ≡ y0 [MOD L] → z ≡ z0 [MOD L] →
        (∀ e ∈ T, (K : ℤ) < -dot e (x, y, z)) →
        (∀ i, dg (x, y, z) i ∈ A) ∧
        (∀ i, dg (x, y, z) i ≠ bg i → ∃ e ∈ T, -dot e (x, y, z) - K ≤ i ∧ i ≤ -dot e (x, y, z)) ∧
        val b (fun i => (dg (x, y, z) i : ℝ) - bg i) =
          c * ∑ e ∈ T, (C e : ℝ) * (b : ℝ) ^ (dot e (x, y, z)) := by
  classical
  have hb := h.two_le
  have hb0 : (b : ℝ) ≠ 0 := by have : b ≠ 0 := by omega
                               exact_mod_cast this
  choose n d hd hC using fun e => exists_expansion h (C e)
  choose lo hlo hi_ hhi hdiff using fun (e : ℤ × ℤ × ℤ) (l : ℕ) => hd e l
  obtain ⟨hi1, hhi1, lo1, hlo1, h1⟩ := h.one_mem
  set K : ℕ := T.sup n with hK
  have hnK : ∀ e ∈ T, n e ≤ K := fun e he => le_sup he
  set T2 : Finset (ℤ × ℤ × ℤ) := T ∪ ((T ×ˢ T).image fun p => p.1 - p.2).erase 0 with hT2
  obtain ⟨N, hN, hgen⟩ := exists_generic T2 (by simp [hT2, h0])
  set W : ℕ := E * (2 * K + 2) with hW
  have hWK : 2 * K + 2 ≤ W := Nat.le_mul_of_pos_left _ hE
  set v0 : ℤ × ℤ × ℤ := ((W * N ^ 2 : ℕ), (W * N : ℕ), (W : ℕ)) with hv0
  have hdot : ∀ e, dot e v0 = W * dot e ((N : ℤ) ^ 2, (N : ℤ), 1) := by
    intro e; simp only [dot, hv0]; push_cast; ring
  have hbig : ∀ e ∈ T2, (W : ℤ) ≤ |dot e v0| := by
    intro e he
    rw [hdot, abs_mul, Nat.abs_cast]
    exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs (hgen e he))
  -- the index set of all corrections
  set J : Finset ((ℤ × ℤ × ℤ) × ℕ) := T ×ˢ range K with hJ
  set S : ℕ := T.sup fun e => (dot e v0).natAbs with hS
  set L : ℕ := E * (2 * S + 2 * K + 2) with hL
  have hLS : 2 * S + 2 * K + 2 ≤ L := Nat.le_mul_of_pos_left _ hE
  have hTS : ∀ e ∈ T, |dot e v0| ≤ S := fun e he => by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast le_sup (f := fun e => (dot e v0).natAbs) he
  have small : ∀ r : ℤ, |r| < L → (L : ℤ) ∣ r → r = 0 := fun r h1 h2 => by
    by_contra hne
    have := Int.le_of_dvd (abs_pos.2 hne) ((dvd_abs _ _).2 h2)
    omega
  -- residues are distinct and nonzero
  have hinj : ∀ p ∈ J, ∀ p' ∈ J, (L : ℤ) ∣ (-dot p.1 v0 - p.2) - (-dot p'.1 v0 - p'.2) →
      p = p' := by
    rintro ⟨e, l⟩ hp ⟨e', l'⟩ hp' hdvd
    simp only [hJ, mem_product, mem_range] at hp hp'
    have a1 := abs_le.1 (hTS e hp.1)
    have a2 := abs_le.1 (hTS e' hp'.1)
    have hz := small _ (by simp only; rw [abs_lt]; constructor <;> omega) hdvd
    simp only at hz
    have hee : e = e' := by
      by_contra hne
      have := hbig (e - e') (by
        rw [hT2]
        refine mem_union_right _ (mem_erase.2 ⟨sub_ne_zero.2 hne, mem_image.2 ⟨(e, e'), ?_, rfl⟩⟩)
        exact mem_product.2 ⟨hp.1, hp'.1⟩)
      rw [dot_sub, show dot e v0 - dot e' v0 = l' - l by linarith] at this
      have h3 : |(l' : ℤ) - l| < K := by rw [abs_lt]; constructor <;> omega
      omega
    subst hee
    have : l = l' := by omega
    rw [this]
  have hne0 : ∀ p ∈ J, ¬ (L : ℤ) ∣ (-dot p.1 v0 - p.2) := by
    rintro ⟨e, l⟩ hp hdvd
    simp only [hJ, mem_product, mem_range] at hp
    have a1 := abs_le.1 (hTS e hp.1)
    have hz := small _ (by simp only; rw [abs_lt]; constructor <;> omega) hdvd
    have := hbig e (mem_union_left _ hp.1)
    simp only at hz
    rw [show dot e v0 = -l by linarith, abs_neg, Nat.abs_cast] at this
    omega
  -- the background
  let bg : ℕ → ℕ := fun i => if hx : ∃ p ∈ J, (L : ℤ) ∣ i - (-dot p.1 v0 - p.2) then
    (if hx.choose.2 < n hx.choose.1 then hi_ hx.choose.1 hx.choose.2 else lo1) else lo1
  let dg : ℤ × ℤ × ℤ → ℕ → ℕ := fun v i =>
    if hx : ∃ p ∈ J, (i : ℤ) = -dot p.1 v - p.2 then
      (if hx.choose.2 < n hx.choose.1 then lo hx.choose.1 hx.choose.2 else lo1) else bg i
  have bgJ : ∀ (i : ℕ) (p) (_ : p ∈ J) (_ : (L : ℤ) ∣ i - (-dot p.1 v0 - p.2)),
      bg i = if p.2 < n p.1 then hi_ p.1 p.2 else lo1 := by
    intro i p hp hd
    have hx : ∃ p ∈ J, (L : ℤ) ∣ i - (-dot p.1 v0 - p.2) := ⟨p, hp, hd⟩
    have hs := hx.choose_spec
    have : hx.choose = p := hinj _ hs.1 _ hp (by
      have := dvd_sub hd hs.2
      rwa [sub_sub_sub_cancel_left] at this)
    simp only [bg]
    rw [dite_eq_left hx, this]
  have bgA : ∀ i, bg i ∈ A := by
    intro i
    simp only [bg]
    split_ifs
    · exact hhi _ _
    · exact hlo1
    · exact hlo1
  refine ⟨L, bg, dg, W * N ^ 2, W * N, W, K, by positivity, Dvd.intro _ rfl,
    Dvd.dvd.mul_right (Dvd.intro _ rfl) _, bgA, ?_, ?_, ?_⟩
  · intro i
    by_cases hx : ∃ p ∈ J, (L : ℤ) ∣ i - (-dot p.1 v0 - p.2)
    · obtain ⟨p, hp, hd'⟩ := hx
      rw [bgJ i p hp hd', bgJ (i + L) p hp (by
        have := dvd_add hd' (dvd_refl (L : ℤ))
        push_cast; rwa [show (i : ℤ) + L - (-dot p.1 v0 - p.2) = i - (-dot p.1 v0 - p.2) + L by ring])]
    · have hx' : ¬ ∃ p ∈ J, (L : ℤ) ∣ ((i + L : ℕ) : ℤ) - (-dot p.1 v0 - p.2) := by
        rintro ⟨p, hp, hd'⟩
        refine hx ⟨p, hp, ?_⟩
        have := dvd_sub hd' (dvd_refl (L : ℤ))
        push_cast at this
        rwa [show (i : ℤ) + L - (-dot p.1 v0 - p.2) - L = i - (-dot p.1 v0 - p.2) by ring] at this
      simp only [bg]
      rw [dite_eq_right hx, dite_eq_right hx']
  · have hx : ¬ ∃ p ∈ J, (L : ℤ) ∣ ((0 : ℕ) : ℤ) - (-dot p.1 v0 - p.2) := by
      rintro ⟨p, hp, hd'⟩
      refine hne0 p hp ?_
      rw [Nat.cast_zero, zero_sub] at hd'
      exact (dvd_neg.1 hd')
    simp only [bg]
    rw [dite_eq_right hx]
    have : lo1 + c = hi1 := by zify; linarith
    rw [this]; exact hhi1
  · intro x y z hx hy hz hpos
    set v : ℤ × ℤ × ℤ := (x, y, z) with hv
    have hmod : ∀ e, (L : ℤ) ∣ dot e v - dot e v0 := by
      intro e
      have h1 := (Int.natCast_modEq_iff.2 hx).symm.dvd
      have h2 := (Int.natCast_modEq_iff.2 hy).symm.dvd
      have h3 := (Int.natCast_modEq_iff.2 hz).symm.dvd
      have : dot e v - dot e v0 = e.1 * (x - (W * N ^ 2 : ℕ)) + e.2.1 * (y - (W * N : ℕ)) +
          e.2.2 * (z - (W : ℕ)) := by simp only [dot, hv, hv0]; ring
      rw [this]
      exact dvd_add (dvd_add (h1.mul_left _) (h2.mul_left _)) (h3.mul_left _)
    have hres : ∀ (i : ℕ) (p : (ℤ × ℤ × ℤ) × ℕ), (i : ℤ) = -dot p.1 v - p.2 →
        (L : ℤ) ∣ i - (-dot p.1 v0 - p.2) := by
      intro i p hi
      rw [hi, show -dot p.1 v - (p.2 : ℤ) - (-dot p.1 v0 - p.2) = -(dot p.1 v - dot p.1 v0) by ring]
      exact dvd_neg.2 (hmod _)
    have hinj' : ∀ (i : ℕ), ∀ p ∈ J, ∀ p' ∈ J, (i : ℤ) = -dot p.1 v - p.2 →
        (i : ℤ) = -dot p'.1 v - p'.2 → p = p' := by
      intro i p hp p' hp' h1 h2
      refine hinj p hp p' hp' ?_
      have := dvd_sub (hres i p' h2) (hres i p h1)
      rwa [sub_sub_sub_cancel_left] at this
    have dgJ : ∀ (i : ℕ) (p) (_ : p ∈ J) (_ : (i : ℤ) = -dot p.1 v - p.2),
        dg v i = if p.2 < n p.1 then lo p.1 p.2 else lo1 := by
      intro i p hp hi
      have hx : ∃ p ∈ J, (i : ℤ) = -dot p.1 v - p.2 := ⟨p, hp, hi⟩
      have hs := hx.choose_spec
      have : hx.choose = p := hinj' i _ hs.1 _ hp hs.2 hi
      simp only [dg]
      rw [dite_eq_left hx, this]
    refine ⟨fun i => ?_, fun i hi => ?_, ?_⟩
    · simp only [dg]
      split_ifs
      · exact hlo _ _
      · exact hlo1
      · exact bgA i
    · by_contra hcon
      push Not at hcon
      refine hi ?_
      simp only [dg]
      refine dite_eq_right ?_
      rintro ⟨p, hp, hi'⟩
      simp only [hJ, mem_product, mem_range] at hp
      exact absurd (hcon p.1 hp.1 (by omega)) (by omega)
    · have hterm : ∀ i : ℕ, ((dg v i : ℝ) - bg i) = ∑ p ∈ J, if (i : ℤ) = -dot p.1 v - p.2 then
          (if p.2 < n p.1 then (c : ℝ) * d p.1 p.2 else 0) else 0 := by
        intro i
        by_cases hx : ∃ p ∈ J, (i : ℤ) = -dot p.1 v - p.2
        · obtain ⟨p, hp, hi⟩ := hx
          rw [dgJ i p hp hi, bgJ i p hp (hres i p hi), sum_eq_single_of_mem p hp, ite_eq_left hi]
          · split_ifs
            · have := hdiff p.1 p.2
              have h2 : (c : ℝ) * d p.1 p.2 = lo p.1 p.2 - hi_ p.1 p.2 := by exact_mod_cast this
              rw [h2]
            · simp
          · intro p' hp' hne
            exact ite_eq_right fun h' => hne (hinj' i _ hp' _ hp h' hi)
        · rw [sum_eq_zero, show dg v i = bg i from dite_eq_right hx, sub_self]
          intro p hp
          exact ite_eq_right fun h' => hx ⟨p, hp, h'⟩
      have hsingle : ∀ p ∈ J, HasSum (fun i : ℕ => (if ((i + 1 : ℕ) : ℤ) = -dot p.1 v - p.2 then
          (if p.2 < n p.1 then (c : ℝ) * d p.1 p.2 else 0) else 0) / (b : ℝ) ^ (i + 1))
          ((if p.2 < n p.1 then (c : ℝ) * d p.1 p.2 else 0) * (b : ℝ) ^ (dot p.1 v + p.2)) := by
        intro p hp
        simp only [hJ, mem_product, mem_range] at hp
        have h1 := hpos p.1 hp.1
        obtain ⟨i0, hi0⟩ : ∃ i0 : ℕ, ((i0 + 1 : ℕ) : ℤ) = -dot p.1 v - p.2 :=
          ⟨(-dot p.1 v - p.2 - 1).toNat, by push_cast; omega⟩
        have h2 := hasSum_ite_eq i0 ((if p.2 < n p.1 then (c : ℝ) * d p.1 p.2 else 0) *
          (b : ℝ) ^ (dot p.1 v + p.2))
        refine h2.congr_fun ?_
        intro i
        by_cases hii : i = i0
        · rw [ite_eq_left hii, hii, ite_eq_left hi0, div_eq_mul_inv, ← zpow_natCast, ← zpow_neg]
          congr 2; rw [hi0]; ring
        · rw [ite_eq_right hii, ite_eq_right (by rw [← hi0]; omega), zero_div]
      have hval : val b (fun i => (dg v i : ℝ) - bg i) = ∑ p ∈ J,
          (if p.2 < n p.1 then (c : ℝ) * d p.1 p.2 else 0) * (b : ℝ) ^ (dot p.1 v + p.2) := by
        rw [← (hasSum_sum hsingle).tsum_eq]
        refine tsum_congr fun i => ?_
        dsimp only
        rw [hterm, sum_div]
      rw [hval, hJ, sum_product, mul_sum]
      refine sum_congr rfl fun e he => ?_
      dsimp only
      rw [hC e]
      push_cast
      rw [sum_mul, mul_sum, ← sum_filter_add_sum_filter_not (range K) (fun l => l < n e)]
      have hf : (range K).filter (fun l => l < n e) = range (n e) := by
        ext l; have := hnK e he; simp; omega
      rw [hf]
      rw [sum_eq_zero (s := (range K).filter fun l => ¬ l < n e), add_zero]
      · refine sum_congr rfl fun l hl => ?_
        rw [ite_eq_left (mem_range.1 hl), zpow_add₀ hb0, zpow_natCast]; ring
      · intro l hl
        rw [ite_eq_right (mem_filter.1 hl).2, zero_mul]

end

end CantorMahlerKoksma
