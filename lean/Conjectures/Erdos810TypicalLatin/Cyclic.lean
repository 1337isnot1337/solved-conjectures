import Conjectures.Erdos810TypicalLatin.Sixth
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Data.ZMod.Basic

/-!
# Progression-free templates and `σ ≥ 5`

Section 1 of `LATIN-DEVIATIONS.md` and of `LATIN-EXPONENT.md`.  In a finite abelian group `G`
take a set `D` without nontrivial three-term progressions and the template
`y = x + z, z ∈ D`.  A repeated diagonal forces both cross differences to equal the diagonal
difference, so the pattern counts are exactly `|G| |D|`:
`q = |D|/|G|^2`, `h = |D|/|G|^6` and the intercalate density is `|D|/|G|^5`
(`q_cyc`, `h_cyc`, `hI_cyc`).  With Behrend's progression-free sets (Mathlib's
`Behrend.roth_lower_bound`) the ratio `log h / log q` tends to five, so `σ ≥ 5`.
-/

namespace Erdos810TypicalLatin

open Finset

section Indicator

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

lemma ex_boole {f : Ω → ℝ} (S : Finset Ω) (hf : ∀ ω, f ω = if ω ∈ S then 1 else 0) :
    ex f = S.card / Fintype.card Ω := by
  unfold ex
  rw [Fintype.sum_congr _ _ hf, Finset.sum_boole]
  simp

end Indicator

lemma hterm_of {X Y Z : Type*} {F : Set (X × Y × Z)} {x u : X} {y v : Y} {z w t : Z}
    (hc : (x, y, z) ∈ F ∧ (u, v, z) ∈ F ∧ (x, v, w) ∈ F ∧ (u, y, t) ∈ F) :
    hterm F x u y v z w t = 1 := by
  simp [hterm, ind_of_mem hc.1, ind_of_mem hc.2.1, ind_of_mem hc.2.2.1, ind_of_mem hc.2.2.2]

lemma hterm_of_not {X Y Z : Type*} {F : Set (X × Y × Z)} {x u : X} {y v : Y} {z w t : Z}
    (hc : ¬ ((x, y, z) ∈ F ∧ (u, v, z) ∈ F ∧ (x, v, w) ∈ F ∧ (u, y, t) ∈ F)) :
    hterm F x u y v z w t = 0 := by
  unfold hterm
  by_cases h1 : (x, y, z) ∈ F
  · by_cases h2 : (u, v, z) ∈ F
    · by_cases h3 : (x, v, w) ∈ F
      · rw [ind_of_not_mem (fun h4 => hc ⟨h1, h2, h3, h4⟩)]; ring
      · rw [ind_of_not_mem h3]; ring
    · rw [ind_of_not_mem h2]; ring
  · rw [ind_of_not_mem h1]; ring

section Group

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The progression-free template: `(x, y, z)` with `y = x + z` and `z ∈ D`. -/
def cyc (D : Finset G) : Set (G × G × G) := {p | p.2.1 = p.1 + p.2.2 ∧ p.2.2 ∈ D}

omit [Fintype G] [DecidableEq G] in
lemma mem_cyc {D : Finset G} {x y z : G} : (x, y, z) ∈ cyc D ↔ y = x + z ∧ z ∈ D := Iff.rfl

omit [Fintype G] [DecidableEq G] in
/-- A repeated diagonal forces the two cross differences to equal the diagonal difference. -/
lemma cross_eq {D : Finset G} (hD : ThreeAPFree (D : Set G)) {x u y v z w t : G}
    (h1 : y = x + z) (h2 : v = u + z) (h3 : v = x + w) (h4 : y = u + t) (hz : z ∈ D)
    (hw : w ∈ D) (ht : t ∈ D) : u = x ∧ w = z ∧ t = z := by
  have e1 : x + w = u + z := h3.symm.trans h2
  have e2 : u + t = x + z := h4.symm.trans h1
  have hs : w + t = z + z := by
    calc w + t = (x + w) + (u + t) - x - u := by abel
      _ = (u + z) + (x + z) - x - u := by rw [e1, e2]
      _ = z + z := by abel
  have hwz : w = z := hD (Finset.mem_coe.2 hw) (Finset.mem_coe.2 hz) (Finset.mem_coe.2 ht) hs
  subst hwz
  have htz : t = w := add_left_cancel hs
  refine ⟨?_, rfl, htz⟩
  exact (add_right_cancel e1).symm

omit [AddCommGroup G] [DecidableEq G] in
lemma card_cyc_image (D : Finset G) {α : Type*} [DecidableEq α] (φ : G × G → α)
    (hφ : Function.Injective φ) :
    ((univ ×ˢ D).image φ).card = Fintype.card G * D.card := by
  rw [Finset.card_image_of_injective _ hφ, Finset.card_product, card_univ]

/-- `q = |D| / |G|^2`. -/
theorem q_cyc (D : Finset G) :
    q (cyc D) = D.card / (Fintype.card G : ℝ) ^ 2 := by
  classical
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  let φ : G × G → G × G × G := fun p => (p.1, p.1 + p.2, p.2)
  have hφ : Function.Injective φ := by
    intro a b hab
    simp only [φ, Prod.mk.injEq] at hab
    exact Prod.ext hab.1 hab.2.2
  unfold q
  rw [ex_boole ((univ ×ˢ D).image φ), card_cyc_image D φ hφ]
  · simp only [Fintype.card_prod, Nat.cast_mul]
    field_simp
  · rintro ⟨x, y, z⟩
    by_cases hm : y = x + z ∧ z ∈ D
    · rw [ind_of_mem (mem_cyc.2 hm)]
      split_ifs with hm'
      · rfl
      · exact absurd (Finset.mem_image.2 ⟨(x, z), Finset.mem_product.2 ⟨mem_univ _, hm.2⟩, by
          simp [φ, hm.1]⟩) hm'
    · rw [ind_of_not_mem (fun h => hm (mem_cyc.1 h))]
      split_ifs with hmem
      swap; · rfl
      exfalso
      obtain ⟨⟨a, c⟩, hac, he⟩ := Finset.mem_image.1 hmem
      simp only [φ, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact hm ⟨rfl, (Finset.mem_product.1 hac).2⟩

omit [DecidableEq G] in
/-- `h = |D| / |G|^6`. -/
theorem h_cyc (D : Finset G) (hD : ThreeAPFree (D : Set G)) :
    h (cyc D) = D.card / (Fintype.card G : ℝ) ^ 6 := by
  classical
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  let φ : G × G → G × G × G × G × G × G × G :=
    fun p => (p.1, p.1, p.1 + p.2, p.1 + p.2, p.2, p.2, p.2)
  have hφ : Function.Injective φ := by
    intro a b hab
    simp only [φ, Prod.mk.injEq] at hab
    exact Prod.ext hab.1 hab.2.2.2.2.1
  unfold h
  rw [ex_boole ((univ ×ˢ D).image φ), card_cyc_image D φ hφ]
  · simp only [Fintype.card_prod, Nat.cast_mul]
    field_simp
  · rintro ⟨x, u, y, v, z, w, t⟩
    by_cases hc : (x, y, z) ∈ cyc D ∧ (u, v, z) ∈ cyc D ∧ (x, v, w) ∈ cyc D ∧ (u, y, t) ∈ cyc D
    · rw [hterm_of hc]
      obtain ⟨⟨h1, hz⟩, ⟨h2, -⟩, ⟨h3, hw⟩, ⟨h4, ht⟩⟩ := (show _ ∧ _ ∧ _ ∧ _ from
        ⟨mem_cyc.1 hc.1, mem_cyc.1 hc.2.1, mem_cyc.1 hc.2.2.1, mem_cyc.1 hc.2.2.2⟩)
      obtain ⟨hu, hw', ht'⟩ := cross_eq hD h1 h2 h3 h4 hz hw ht
      split_ifs with hm
      · rfl
      · exact absurd (Finset.mem_image.2 ⟨(x, z), Finset.mem_product.2 ⟨mem_univ _, hz⟩, by
          simp [φ, hu, hw', ht', h1, h2]⟩) hm
    · rw [hterm_of_not hc]
      split_ifs with hmem
      swap; · rfl
      exfalso
      obtain ⟨⟨a, c⟩, hac, he⟩ := Finset.mem_image.1 hmem
      simp only [φ, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
      have hc' := (Finset.mem_product.1 hac).2
      exact hc ⟨⟨rfl, hc'⟩, ⟨rfl, hc'⟩, ⟨rfl, hc'⟩, ⟨rfl, hc'⟩⟩

/-- The intercalate density is `|D| / |G|^5`. -/
theorem hI_cyc (D : Finset G) (hD : ThreeAPFree (D : Set G)) :
    hI (cyc D) = D.card / (Fintype.card G : ℝ) ^ 5 := by
  classical
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  let φ : G × G → G × G × G × G × G × G :=
    fun p => (p.1, p.1, p.1 + p.2, p.1 + p.2, p.2, p.2)
  have hφ : Function.Injective φ := by
    intro a b hab
    simp only [φ, Prod.mk.injEq] at hab
    exact Prod.ext hab.1 hab.2.2.2.2.1
  unfold hI
  rw [ex_boole ((univ ×ˢ D).image φ), card_cyc_image D φ hφ]
  · simp only [Fintype.card_prod, Nat.cast_mul]
    field_simp
  · rintro ⟨x, u, y, v, z, w⟩
    by_cases hc : (x, y, z) ∈ cyc D ∧ (u, v, z) ∈ cyc D ∧ (x, v, w) ∈ cyc D ∧ (u, y, w) ∈ cyc D
    · rw [hterm_of hc]
      obtain ⟨⟨h1, hz⟩, ⟨h2, -⟩, ⟨h3, hw⟩, ⟨h4, -⟩⟩ := (show _ ∧ _ ∧ _ ∧ _ from
        ⟨mem_cyc.1 hc.1, mem_cyc.1 hc.2.1, mem_cyc.1 hc.2.2.1, mem_cyc.1 hc.2.2.2⟩)
      obtain ⟨hu, hw', -⟩ := cross_eq hD h1 h2 h3 h4 hz hw hw
      split_ifs with hm
      · rfl
      · exact absurd (Finset.mem_image.2 ⟨(x, z), Finset.mem_product.2 ⟨mem_univ _, hz⟩, by
          simp [φ, hu, hw', h1, h2]⟩) hm
    · rw [hterm_of_not hc]
      split_ifs with hmem
      swap; · rfl
      exfalso
      obtain ⟨⟨a, c⟩, hac, he⟩ := Finset.mem_image.1 hmem
      simp only [φ, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
      have hc' := (Finset.mem_product.1 hac).2
      exact hc ⟨⟨rfl, hc'⟩, ⟨rfl, hc'⟩, ⟨rfl, hc'⟩, ⟨rfl, hc'⟩⟩

end Group

/-- A progression-free subset of `ℤ/Mℤ` of size `r_3(N)` when `3N ≤ M`: reduce a progression-free
subset of `{0, …, N-1}`; a congruence between sums below `M` is an equality. -/
theorem exists_apFree_zmod (M N : ℕ) [NeZero M] (hMN : 3 * N ≤ M) :
    ∃ D : Finset (ZMod M), ThreeAPFree (D : Set (ZMod M)) ∧ D.card = rothNumberNat N := by
  classical
  obtain ⟨A, hA, hcard, hfree⟩ := rothNumberNat_spec N
  have hlt : ∀ a ∈ A, a < N := fun a ha => Finset.mem_range.1 (hA ha)
  have hinj : Set.InjOn (fun a : ℕ => (a : ZMod M)) A := by
    intro a ha b hb hab
    have := (ZMod.natCast_eq_natCast_iff' a b M).1 hab
    rwa [Nat.mod_eq_of_lt (by have := hlt a ha; omega),
      Nat.mod_eq_of_lt (by have := hlt b hb; omega)] at this
  refine ⟨A.image (fun a : ℕ => (a : ZMod M)), ?_, ?_⟩
  · intro x hx y hy z hz hxyz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    have hcast : ((a + c : ℕ) : ZMod M) = ((b + b : ℕ) : ZMod M) := by push_cast; exact hxyz
    have := (ZMod.natCast_eq_natCast_iff' _ _ M).1 hcast
    have ha' := hlt a ha
    have hb' := hlt b hb
    have hc' := hlt c hc
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    have hab : a = b := hfree (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb) (Finset.mem_coe.2 hc) this
    simp [hab]
  · rw [Finset.card_image_of_injOn hinj, hcard]

/-- For every `ε > 0` some progression-free template has `log h / log q ≥ 5 - ε`. -/
theorem exists_ratio_ge (ε : ℝ) (hε : 0 < ε) : ∃ r ∈ ratios, 5 - ε ≤ r := by
  -- choose `N` with `√(log N) ≥ 24/ε + 1`
  set K : ℝ := 24 / ε + 1 with hK
  have hK1 : 1 ≤ K := by have : 0 < 24 / ε := by positivity
                         linarith
  set N : ℕ := ⌈Real.exp (K ^ 2)⌉₊ with hNdef
  have hNpos : (0 : ℝ) < N :=
    lt_of_lt_of_le (Real.exp_pos _) (Nat.le_ceil _)
  have hN1 : 1 ≤ N := by exact_mod_cast hNpos
  have hlogN : K ^ 2 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hNpos]; exact Nat.le_ceil _
  set s := Real.sqrt (Real.log N) with hs
  have hsK : K ≤ s := by
    rw [hs]; exact Real.le_sqrt_of_sq_le hlogN
  have hs1 : 1 ≤ s := hK1.trans hsK
  have hs2 : s ^ 2 = Real.log N := Real.sq_sqrt (by nlinarith)
  -- the template
  set M : ℕ := 3 * N with hM
  have : NeZero M := ⟨by omega⟩
  obtain ⟨D, hD, hDc⟩ := exists_apFree_zmod M N (le_refl _)
  have hroth := Behrend.roth_lower_bound (N := N)
  rw [← hDc] at hroth
  set d : ℝ := (D.card : ℝ) with hd
  have hMr : (Fintype.card (ZMod M) : ℝ) = 3 * N := by rw [ZMod.card]; push_cast [hM]; ring
  have hdpos : 0 < d := lt_of_lt_of_le (by positivity) hroth
  have hdN : d ≤ N := by
    rw [hd]; exact_mod_cast hDc ▸ rothNumberNat_le N
  have hq := q_cyc D
  have hh := h_cyc D hD
  rw [hMr] at hq hh
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hq0 : 0 < q (cyc D) := by rw [hq]; positivity
  have hq1 : q (cyc D) < 1 := by
    rw [hq, div_lt_one (by positivity)]; nlinarith
  refine ⟨_, ⟨ZMod M, ZMod M, ZMod M, inferInstance, inferInstance, inferInstance, cyc D, hq0,
    hq1, rfl⟩, ?_⟩
  set L := Real.log (3 * N) with hL
  set l := Real.log d with hl
  have hlogq : Real.log (q (cyc D)) = l - 2 * L := by
    rw [hq, Real.log_div hdpos.ne' (by positivity), Real.log_pow]; push_cast; ring
  have hlogh : Real.log (h (cyc D)) = l - 6 * L := by
    rw [hh, Real.log_div hdpos.ne' (by positivity), Real.log_pow]; push_cast; ring
  have hlL : l ≤ L := Real.log_le_log hdpos (by linarith)
  have hLN : Real.log N ≤ L := Real.log_le_log hNpos (by linarith)
  have hL3 : L = Real.log 3 + Real.log N := by
    rw [hL, Real.log_mul (by norm_num) hNpos.ne']
  have hlow : Real.log N - 4 * s ≤ l := by
    have := Real.log_le_log (by positivity) hroth
    rw [Real.log_mul hNpos.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    rw [hl]; linarith
  have hlog3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have hgap : 4 * (L - l) ≤ ε * L := by
    have h1 : L - l ≤ 6 * s := by rw [hL3]; nlinarith
    have h2 : 24 / ε ≤ s := by linarith
    have h3 : 24 ≤ ε * s := by rwa [div_le_iff₀ hε, mul_comm] at h2
    have h4 : 24 * s ≤ ε * s ^ 2 := by nlinarith
    nlinarith
  rw [hlogq, hlogh]
  have hneg : l - 2 * L < 0 := by
    have : 0 < Real.log N := by nlinarith
    linarith
  rw [le_div_iff_of_neg hneg]
  nlinarith

/-- `σ ≥ 5`. -/
theorem five_le_sigma : 5 ≤ sigma := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨r, hr, hle⟩ := exists_ratio_ge (ε / 2) (by positivity)
  have := le_csSup ratios_bddAbove hr
  unfold sigma
  linarith

/-- **Range of the invariant** (`LATIN-EXPONENT.md`, Section 1): `5 ≤ σ ≤ 6`. -/
theorem sigma_mem : 5 ≤ sigma ∧ sigma ≤ 6 := ⟨five_le_sigma, sigma_le_six⟩

/-- `7/4 ≤ β ≤ 9/5`. -/
theorem beta_mem : 7 / 4 ≤ beta ∧ beta ≤ 9 / 5 := by
  obtain ⟨h5, h6⟩ := sigma_mem
  unfold beta
  have h4 : 0 < sigma - 1 := by linarith
  constructor
  · have : 1 / (sigma - 1) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ h4 (by norm_num)]; linarith
    linarith
  · have : 1 / 5 ≤ 1 / (sigma - 1) := by
      rw [div_le_div_iff₀ (by norm_num) h4]; linarith
    linarith

end Erdos810TypicalLatin
