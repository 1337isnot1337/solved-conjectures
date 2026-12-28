import Conjectures.JSetsPrescribedDifferences.Build
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Infinite

/-!
# A set with prescribed residues at both ends of selected differences

The construction in Section 3 of the written proof. The bands `{M j, 2 M j, …, j M j}` are given by
fast growing scales `M (j + 1) = M j * p j` with distinct primes `p j`. A set is built from finite
blocks so that, whenever two of its elements differ by a member of band `j`, both have residues
modulo `p j` close to `θ p j`.
-/

open Finset

namespace EssentialCrMatrixPreimages

/-- The distance from `x` to the nearest integer. -/
noncomputable def distInt (x : ℝ) : ℝ := ‖(x : UnitAddCircle)‖

theorem distInt_eq (x : ℝ) : distInt x = |x - round x| := UnitAddCircle.norm_eq

theorem distInt_add_le (x y : ℝ) : distInt (x + y) ≤ distInt x + distInt y := by
  simp only [distInt, AddCircle.coe_add]
  exact norm_add_le _ _

theorem distInt_le_abs (x : ℝ) : distInt x ≤ |x| := by
  rw [distInt_eq]
  simpa using round_le x 0

theorem distInt_add_int (x : ℝ) (m : ℤ) : distInt (x + m) = distInt x := by
  rw [distInt_eq, distInt_eq, round_add_intCast]
  congr 1
  push_cast
  ring

theorem distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  simp only [distInt, AddCircle.coe_neg, norm_neg]

/-- Fast growing scales `M j` with primes `p j`. -/
structure Scales (η : ℝ) (M p : ℕ → ℕ) : Prop where
  zero : M 0 = 16
  succ : ∀ j, M (j + 1) = M j * p j
  prime : ∀ j, (p j).Prime
  big : ∀ j, 10 * M j < p j
  small : ∀ j : ℕ, (j : ℝ) + 1 < η * p j

theorem exists_scales {η : ℝ} (hη : 0 < η) : ∃ M p, Scales η M p := by
  obtain ⟨M, h0, -, h⟩ := JSetsPrescribedDifferences.exists_run (σ := ℕ) (fun _ => True)
    (fun j m m' => ∃ q : ℕ, m' = m * q ∧ q.Prime ∧ 10 * m < q ∧ (j : ℝ) + 1 < η * q) 16 trivial
    fun j m _ => by
      obtain ⟨q, hq, hq'⟩ := Nat.exists_infinite_primes (10 * m + 1 + ⌈((j : ℝ) + 2) / η⌉₊)
      refine ⟨m * q, trivial, q, rfl, hq', by omega, ?_⟩
      have h1 := Nat.le_ceil (((j : ℝ) + 2) / η)
      have h2 : ((⌈((j : ℝ) + 2) / η⌉₊ : ℕ) : ℝ) ≤ q := Nat.cast_le.2 (by omega)
      have h3 := h1.trans h2
      rw [div_le_iff₀ hη] at h3
      linarith
  choose p h1 h2 h3 h4 using h
  exact ⟨M, p, h0, h1, h2, h3, h4⟩

/-- `d` belongs to the band `{M j, 2 M j, …, j M j}`. -/
def InBand (M : ℕ → ℕ) (j d : ℕ) : Prop := ∃ i, 1 ≤ i ∧ i ≤ j ∧ d = i * M j

namespace Scales

variable {η : ℝ} {M p : ℕ → ℕ} (hS : Scales η M p)

include hS

theorem M_le (j : ℕ) : M j + M j * M j + 1 ≤ M (j + 1) := by
  have h1 := hS.big j
  have h2 : 0 < M j := by
    induction j with
    | zero => rw [hS.zero]; norm_num
    | succ j ih =>
      rw [hS.succ]
      exact Nat.mul_pos (ih (hS.big j)) (hS.prime j).pos
  rw [hS.succ]
  nlinarith

theorem lt_M (j : ℕ) : j < M j := by
  induction j with
  | zero => rw [hS.zero]; norm_num
  | succ j ih => have := hS.M_le j; have := Nat.zero_le (M j * M j); omega

theorem M_dvd {i j : ℕ} (h : i ≤ j) : M i ∣ M j := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ j _ ih => rw [hS.succ]; exact ih.mul_right _

theorem p_dvd {i j : ℕ} (h : i < j) : p i ∣ M j :=
  (show p i ∣ M (i + 1) by rw [hS.succ]; exact dvd_mul_left _ _).trans (hS.M_dvd h)

theorem M_mono {i j : ℕ} (h : i ≤ j) : M i ≤ M j :=
  Nat.le_of_dvd (by have := hS.lt_M j; omega) (hS.M_dvd h)

theorem mul_M_lt {a b : ℕ} (h : a < b) : a * M a + b < M b := by
  induction b, h using Nat.le_induction with
  | base =>
    have h1 := hS.M_le a
    have h2 := hS.lt_M a
    have h3 := Nat.mul_le_mul_right (M a) h2.le
    change a * M a + (a + 1) < M (a + 1)
    omega
  | succ b _ ih =>
    have h1 := hS.M_le b
    have h2 := Nat.zero_le (M b * M b)
    omega

theorem mul_M_mono {a b : ℕ} (h : a ≤ b) : a * M a ≤ b * M b := Nat.mul_le_mul h (hS.M_mono h)

omit hS in
theorem band_dvd {j d : ℕ} (h : InBand M j d) : M j ∣ d := by
  obtain ⟨i, -, -, rfl⟩ := h
  exact dvd_mul_left _ _

omit hS in
theorem band_le {j d : ℕ} (h : InBand M j d) : d ≤ j * M j := by
  obtain ⟨i, -, h, rfl⟩ := h
  exact Nat.mul_le_mul_right _ h

omit hS in
theorem le_band {j d : ℕ} (h : InBand M j d) : M j ≤ d := by
  obtain ⟨i, h, -, rfl⟩ := h
  exact Nat.le_mul_of_pos_left _ h

theorem band_pos {j d : ℕ} (h : InBand M j d) : 0 < d := by
  have := le_band h
  have := hS.lt_M j
  omega

/-- The bands are disjoint. -/
theorem band_unique {a b d : ℕ} (ha : InBand M a d) (hb : InBand M b d) : a = b := by
  have h1 := band_le ha
  have h2 := band_le hb
  have h3 := le_band ha
  have h4 := le_band hb
  rcases lt_trichotomy a b with h | h | h
  · have := hS.mul_M_lt h
    omega
  · exact h
  · have := hS.mul_M_lt h
    omega

/-- If two members of bands have their sum in a band, all three bands agree. -/
theorem band_add {a b c d e : ℕ} (ha : InBand M a d) (hb : InBand M b e)
    (hc : InBand M c (d + e)) : a = b ∧ b = c := by
  wlog hab : a ≤ b generalizing a b d e
  · obtain ⟨h1, h2⟩ := this hb ha (by rwa [add_comm]) (by omega)
    exact ⟨h1.symm, by omega⟩
  have h1 := band_le ha
  have h2 := band_le hb
  have h3 := le_band ha
  have h4 := le_band hb
  have h5 := le_band hc
  have h6 := band_le hc
  have h7 := hS.mul_M_mono hab
  have hbc : b = c := by
    rcases lt_trichotomy b c with h | h | h
    · exfalso
      have h8 := hS.M_mono h
      change M (b + 1) ≤ _ at h8
      rw [hS.succ] at h8
      have h9 := hS.big b
      have h10 := hS.lt_M b
      nlinarith
    · exact h
    · have := hS.mul_M_lt h
      omega
  refine ⟨?_, hbc⟩
  by_contra hne
  have h8 : M b ∣ d := (Nat.dvd_add_left (band_dvd hb)).1 (hbc ▸ band_dvd hc)
  have h9 := Nat.le_of_dvd (hS.band_pos ha) h8
  have := hS.mul_M_lt (lt_of_le_of_ne hab hne)
  omega

theorem p_injective {i j : ℕ} (h : p i = p j) : i = j := by
  have key : ∀ i j, i < j → p i < p j := fun i j h => by
    have h1 := Nat.le_of_dvd (by have := hS.lt_M j; omega) (hS.p_dvd h)
    have := hS.big j
    omega
  rcases lt_trichotomy i j with h1 | h1 | h1
  · have := key _ _ h1; omega
  · exact h1
  · have := key _ _ h1; omega

theorem coprime {h j : ℕ} (hj : h ≤ j) : Nat.Coprime (p j) (M h) := by
  rw [(hS.prime j).coprime_iff_not_dvd]
  intro h1
  have h2 := Nat.le_of_dvd (by have := hS.lt_M h; omega) h1
  have h3 := hS.big j
  have h4 := hS.M_mono hj
  omega

/-- A position for a new block, with prescribed residues and far from all bands. -/
theorem exists_position (θ : ℝ) (J : Finset ℕ) (h : ℕ) (hJ : ∀ j ∈ J, h ≤ j)
    (N b : ℕ) : ∃ T, N < T ∧ M h ∣ T ∧ (∀ j ∈ J, distInt ((T : ℝ) / p j - θ) < η) ∧
      ∀ j d, InBand M j d → T ≤ d + N → d ≤ T + b → False := by
  classical
  let r : ℕ → ℕ := fun j => (round (p j * θ) % (p j : ℤ)).toNat
  obtain ⟨k₁, hk₁⟩ := Nat.chineseRemainderOfFinset r p J (fun j _ => (hS.prime j).ne_zero)
    fun i _ j _ hij => (Nat.coprime_primes (hS.prime i) (hS.prime j)).2
      fun h => hij (hS.p_injective h)
  have hco : Nat.Coprime (M h) (∏ j ∈ J, p j) :=
    Nat.Coprime.prod_right fun j hj => (hS.coprime (hJ j hj)).symm
  obtain ⟨T₀, h0, h1⟩ := Nat.chineseRemainder hco 0 k₁
  let Q := M h * ∏ j ∈ J, p j
  have hQ : 0 < Q := Nat.mul_pos (by have := hS.lt_M h; omega)
    (prod_pos fun j _ => (hS.prime j).pos)
  let k := T₀ + Q + 2 * N + b + 1
  let X := k * M k + N
  let T := T₀ + Q * (X / Q + 1)
  have hX1 : X < Q * (X / Q + 1) := Nat.lt_mul_div_succ X hQ
  have hX2 : Q * (X / Q) ≤ X := Nat.mul_div_le X Q
  have hT2 : T ≤ T₀ + Q + X := by
    simp only [T]
    rw [Nat.mul_add]
    omega
  have hk := hS.mul_M_lt (Nat.lt_succ_self k)
  have hk' : k * M k + T₀ + Q + 2 * N + b < M (k + 1) := by
    have h1 := hS.M_le k
    have h2 := hS.lt_M k
    have h3 := Nat.mul_le_mul_right (M k) h2.le
    omega
  refine ⟨T, by omega, ?_, fun j hj => ?_, fun j d hd hT1 hT3 => ?_⟩
  · exact dvd_add ((Nat.modEq_zero_iff_dvd).1 h0) ((dvd_mul_right _ _).mul_right _)
  · have hp : (0 : ℝ) < p j := Nat.cast_pos.2 (hS.prime j).pos
    have hpQ : p j ∣ Q := (dvd_prod_of_mem p hj).mul_left _
    have h2 : (T : ℤ) ≡ round (p j * θ) [ZMOD p j] := by
      have h3 : T ≡ r j [MOD p j] := by
        have h4 : T ≡ T₀ [MOD p j] := by
          have := (Nat.modEq_zero_iff_dvd).2 (hpQ.mul_right (X / Q + 1))
          exact (Nat.ModEq.refl T₀).add this
        exact h4.trans ((h1.of_dvd (dvd_prod_of_mem p hj)).trans (hk₁ j hj))
      have h5 : ((r j : ℕ) : ℤ) = round (p j * θ) % (p j : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (hS.prime j).ne_zero))
      have h6 := (Int.natCast_modEq_iff).2 h3
      rw [h5] at h6
      exact h6.trans (Int.mod_modEq _ _)
    obtain ⟨m, hm⟩ := h2.symm.dvd
    have h7 : (T : ℝ) = round (p j * θ) + p j * m := by
      have : (T : ℤ) = round (p j * θ) + p j * m := by linarith
      exact_mod_cast this
    have h8 : (T : ℝ) / p j - θ = (round (p j * θ) - p j * θ) / p j + m := by
      rw [h7]
      field_simp
      ring
    rw [h8, distInt_add_int]
    refine (distInt_le_abs _).trans_lt ?_
    rw [abs_div, abs_of_pos hp, div_lt_iff₀ hp, abs_sub_comm]
    have h9 := abs_sub_round ((p j : ℝ) * θ)
    have h10 := hS.small j
    have h11 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  · rcases le_or_gt j k with hj | hj
    · have h2 := band_le hd
      have h3 := hS.mul_M_mono hj
      omega
    · have h2 := le_band hd
      have h3 := hS.M_mono (show k + 1 ≤ j from hj)
      omega

end Scales

/-! ### Patterns and stages -/

/-- Band `j` is active for `P`: two elements of `P` differ by a member of this band. -/
def Active (M : ℕ → ℕ) (j : ℕ) (P : Finset ℕ) : Prop := ∃ a ∈ P, ∃ d, InBand M j d ∧ a + d ∈ P

/-- The accepted patterns of weight `h`. -/
structure Accepted (η : ℝ) (M p : ℕ → ℕ) (h : ℕ) (P : Finset ℕ) : Prop where
  zero : 0 ∈ P
  dvd : ∀ b ∈ P, M h ∣ b
  near : ∀ j, h ≤ j → Active M j P → ∀ b ∈ P, distInt ((b : ℝ) / p j) < η

/-- The property of the finite stages and of their union. -/
structure Stage (η θ : ℝ) (M p : ℕ → ℕ) (B : Set ℕ) : Prop where
  pos : ∀ x ∈ B, 0 < x
  notBand : ∀ x ∈ B, ∀ j, ¬ InBand M j x
  near : ∀ x ∈ B, ∀ j d, InBand M j d → x + d ∈ B →
    distInt ((x : ℝ) / p j - θ) < 3 * η ∧ distInt (((x + d : ℕ) : ℝ) / p j - θ) < 3 * η

/-- The admissible offsets at a stage. -/
def Offset (B : Set ℕ) (h u : ℕ) : Prop := u = 0 ∨ u ∈ B ∧ u ≤ h

/-- Adding one block for an accepted pattern. -/
theorem Stage.add {η θ : ℝ} {M p : ℕ → ℕ} (hS : Scales η M p) {B : Finset ℕ}
    (hB : Stage η θ M p B) {h : ℕ} {P : Finset ℕ} (hP : Accepted η M p h P) (N : ℕ) :
    ∃ (T : ℕ) (B' : Finset ℕ), N < T ∧ Stage η θ M p B' ∧ B ⊆ B' ∧
      ∀ b ∈ P, ∀ u, Offset B h u → T + b + u ∈ B' := by
  classical
  let J := (range (P.sup id + 1)).filter fun j => h ≤ j ∧ Active M j P
  have hJ : ∀ j, h ≤ j → Active M j P → j ∈ J := by
    intro j hj hA
    refine mem_filter.2 ⟨mem_range.2 ?_, hj, hA⟩
    obtain ⟨a, -, d, hd, had⟩ := hA
    have h1 : a + d ≤ P.sup id := Finset.le_sup (f := id) had
    have h2 := Scales.le_band hd
    have h3 := hS.lt_M j
    omega
  obtain ⟨T, hT, hTd, hTJ, hTb⟩ := hS.exists_position θ J h (fun j hj => (mem_filter.1 hj).2.1)
    (N + B.sup id) (P.sup id + h)
  let U := insert 0 (B.filter (· ≤ h))
  let B₁ := (P ×ˢ U).image fun q => T + q.1 + q.2
  have hU : ∀ u, u ∈ U ↔ Offset B h u := fun u => by simp [U, Offset]
  have hB₁ : ∀ x ∈ B₁, ∃ b ∈ P, ∃ u, Offset B h u ∧ x = T + b + u := by
    intro x hx
    obtain ⟨⟨b, u⟩, hq, rfl⟩ := mem_image.1 hx
    exact ⟨b, (mem_product.1 hq).1, u, (hU u).1 (mem_product.1 hq).2, rfl⟩
  have hle : ∀ x ∈ B, x ≤ B.sup id := fun x hx => Finset.le_sup (f := id) hx
  have hPle : ∀ x ∈ P, x ≤ P.sup id := fun x hx => Finset.le_sup (f := id) hx
  have hOle : ∀ u, Offset B h u → u ≤ h := by
    rintro u (rfl | hu)
    exacts [Nat.zero_le _, hu.2]
  refine ⟨T, B ∪ B₁, by omega, ⟨?_, ?_, ?_⟩, subset_union_left, fun b hb u hu =>
    mem_union_right _ (mem_image.2 ⟨(b, u), mem_product.2 ⟨hb, (hU u).2 hu⟩, rfl⟩)⟩
  · intro x hx
    rcases mem_union.1 (mem_coe.1 hx) with hx | hx
    · exact hB.pos x hx
    · obtain ⟨b, -, u, -, rfl⟩ := hB₁ x hx
      omega
  · intro x hx j hj
    rcases mem_union.1 (mem_coe.1 hx) with hx | hx
    · exact hB.notBand x hx j hj
    · obtain ⟨b, hb, u, hu, rfl⟩ := hB₁ x hx
      have := hPle b hb
      have := hOle u hu
      exact hTb j _ hj (by omega) (by omega)
  · intro x hx j d hd hxd
    rcases mem_union.1 (mem_coe.1 hx) with hx | hx <;>
      rcases mem_union.1 (mem_coe.1 hxd) with hxd | hxd
    · exact hB.near x hx j d hd hxd
    · obtain ⟨b, hb, u, hu, h1⟩ := hB₁ _ hxd
      have := hPle b hb
      have := hOle u hu
      have := hle x hx
      exact (hTb j _ hd (by omega) (by omega)).elim
    · obtain ⟨b, hb, u, hu, h1⟩ := hB₁ _ hx
      have := hle _ hxd
      omega
    · obtain ⟨b, hb, u, hu, rfl⟩ := hB₁ _ hx
      obtain ⟨b', hb', u', hu', h1⟩ := hB₁ _ hxd
      have huh := hOle u hu
      have huh' := hOle u' hu'
      have hpj : (0 : ℝ) < p j := Nat.cast_pos.2 (hS.prime j).pos
      rcases le_or_gt h j with hj | hj
      · -- the offsets agree and the band is active
        have hMd : M h ∣ d := (hS.M_dvd hj).trans (Scales.band_dvd hd)
        have huu : u = u' := by
          have h2 : u ≡ u' [MOD M h] := by
            have e1 : b + d + u ≡ u [MOD M h] := by
              simpa using ((Nat.modEq_zero_iff_dvd).2 (dvd_add (hP.dvd b hb) hMd)).add_right u
            have e2 : b' + u' ≡ u' [MOD M h] := by
              simpa using ((Nat.modEq_zero_iff_dvd).2 (hP.dvd b' hb')).add_right u'
            have e3 : b + d + u = b' + u' := by omega
            exact e1.symm.trans (e3 ▸ e2)
          have := hS.lt_M h
          exact h2.eq_of_lt_of_lt (by omega) (by omega)
        subst huu
        have hbd : b + d = b' := by omega
        have hA : Active M j P := ⟨b, hb, d, hd, hbd ▸ hb'⟩
        have h3 := hTJ j (hJ j hj hA)
        have h4 : distInt ((u : ℝ) / p j) < η := by
          refine (distInt_le_abs _).trans_lt ?_
          rw [abs_of_nonneg (by positivity), div_lt_iff₀ hpj]
          have h5 := hS.small j
          have h6 : (u : ℝ) ≤ j := by exact_mod_cast huh.trans hj
          linarith
        have key : ∀ c ∈ P, distInt (((T + c + u : ℕ) : ℝ) / p j - θ) < 3 * η := by
          intro c hc
          have h5 := hP.near j hj hA c hc
          have h6 : ((T + c + u : ℕ) : ℝ) / p j - θ =
              ((T : ℝ) / p j - θ) + ((c : ℝ) / p j + (u : ℝ) / p j) := by
            push_cast
            ring
          rw [h6]
          have h7 := distInt_add_le ((T : ℝ) / p j - θ) ((c : ℝ) / p j + (u : ℝ) / p j)
          have h8 := distInt_add_le ((c : ℝ) / p j) ((u : ℝ) / p j)
          linarith
        exact ⟨key b hb, h1 ▸ key b' hb'⟩
      · -- the pattern elements agree
        have h2 := hS.mul_M_lt hj
        have h3 := Scales.band_le hd
        have hbb : b = b' := by
          by_contra hne
          obtain ⟨c, hc⟩ := hP.dvd b hb
          obtain ⟨c', hc'⟩ := hP.dvd b' hb'
          rcases lt_trichotomy c c' with h4 | h4 | h4
          · have := Nat.mul_le_mul_left (M h) (show c + 1 ≤ c' from h4)
            rw [Nat.mul_add] at this
            omega
          · exact hne (by rw [hc, hc', h4])
          · have := Nat.mul_le_mul_left (M h) (show c' + 1 ≤ c from h4)
            rw [Nat.mul_add] at this
            omega
        subst hbb
        have hud : u + d = u' := by omega
        have hu'B : u' ∈ (B : Set ℕ) := by
          rcases hu' with h4 | h4
          · have := hS.band_pos hd
            omega
          · exact h4.1
        have huB : u ∈ (B : Set ℕ) := by
          rcases hu with h4 | h4
          · subst h4
            rw [zero_add] at hud
            exact (hB.notBand u' hu'B j (hud ▸ hd)).elim
          · exact h4.1
        obtain ⟨h4, h5⟩ := hB.near u huB j d hd (hud ▸ hu'B)
        obtain ⟨m, hm⟩ : p j ∣ T + b := (hS.p_dvd hj).trans (dvd_add hTd (hP.dvd b hb))
        have key : ∀ c : ℕ, distInt (((T + b + c : ℕ) : ℝ) / p j - θ) =
            distInt ((c : ℝ) / p j - θ) := by
          intro c
          rw [← distInt_add_int ((c : ℝ) / p j - θ) m, hm]
          congr 1
          push_cast
          field_simp
          ring
        refine ⟨by rw [key]; exact h4, ?_⟩
        rw [add_assoc (T + b), key]
        exact h5

/-- The set of the lemma in Section 3, together with the stages of its construction. -/
theorem exists_construction {η : ℝ} (θ : ℝ) {M p : ℕ → ℕ} (hS : Scales η M p) :
    ∃ (B : ℕ → Finset ℕ) (w T : ℕ → ℕ) (P : ℕ → Finset ℕ), Monotone B ∧
      Stage η θ M p (⋃ n, (B n : Set ℕ)) ∧
      (∀ n, Accepted η M p (w n) (P n) → n < T n ∧
        ∀ b ∈ P n, ∀ u, Offset (B n) (w n) u → T n + b + u ∈ B (n + 1)) ∧
      ∀ h Q N, ∃ n, N ≤ n ∧ w n = h ∧ P n = Q := by
  classical
  obtain ⟨e, he⟩ := JSetsPrescribedDifferences.exists_list (ℕ × Finset ℕ)
  obtain ⟨B, -, hB, hR⟩ := JSetsPrescribedDifferences.exists_run (σ := Finset ℕ)
    (fun B => Stage η θ M p B)
    (fun n B B' => B ⊆ B' ∧ ∃ T, Accepted η M p (e n).1 (e n).2 → n < T ∧
      ∀ b ∈ (e n).2, ∀ u, Offset B (e n).1 u → T + b + u ∈ B') ∅
    ⟨by simp, by simp, by simp⟩ (fun n B hB => by
      by_cases hP : Accepted η M p (e n).1 (e n).2
      · obtain ⟨T, B', h1, h2, h3, h4⟩ := hB.add hS hP n
        exact ⟨B', h2, h3, T, fun _ => ⟨h1, h4⟩⟩
      · exact ⟨B, hB, Subset.rfl, 0, fun h => absurd h hP⟩)
  choose hsub T hT using hR
  have hm : Monotone B := monotone_nat_of_le_succ hsub
  refine ⟨B, fun n => (e n).1, T, fun n => (e n).2, hm, ⟨?_, ?_, ?_⟩, hT, fun h Q N => ?_⟩
  · intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
    exact (hB n).pos x hn
  · intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
    exact (hB n).notBand x hn
  · intro x hx j d hd hxd
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
    obtain ⟨m, hm'⟩ := Set.mem_iUnion.1 hxd
    exact (hB (max n m)).near x (hm (le_max_left n m) hn) j d hd (hm (le_max_right n m) hm')
  · obtain ⟨n, hn, h1⟩ := he (h, Q) N
    exact ⟨n, hn, congrArg Prod.fst h1, congrArg Prod.snd h1⟩

end EssentialCrMatrixPreimages
