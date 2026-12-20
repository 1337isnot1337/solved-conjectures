import Conjectures.APNInverseDistance.Counting

/-! # The triple lower bound (Mihaila–Thornburgh, Theorem 6.3)

Every off-graph collection `𝒯(x, g)` has at least `ℓ = ⌈(Q - 5 - M)/6⌉` triples, where
`M = max_{v ≠ 0} |∑_{z ≠ 0} χ(v z + 1/z)|`.  The proof is the Möbius substitution that sends
the two poles of the incidence function to `0` and `∞`, turning its character sum into a
Kloosterman sum.  This is the cited Theorem 6.3; it is proved here, not assumed.
-/

set_option linter.unusedSectionVars false

namespace APNInverseDistance

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {n : ℕ}

/-- The Kloosterman sum `K(v) = ∑_{z ∈ F^×} χ(v z + 1/z)` (zero term omitted). -/
def kloosterman (n : ℕ) (v : F) : ℤ := ∑ z ∈ univ.erase (0 : F), chi n (v * z + z⁻¹)

/-- `M = max_{v ∈ F^×} |K(v)|`. -/
def Mmax (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) : ℕ :=
  (univ.erase (0 : F)).sup (fun v => (kloosterman n v).natAbs)

/-- `ℓ = ⌈(Q - 5 - M)/6⌉`, the lower bound of Mihaila–Thornburgh, Theorem 1.3. -/
def ell (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) : ℤ :=
  ⌈((Fintype.card F : ℚ) - 5 - Mmax F n) / 6⌉

theorem abs_kloosterman_le {v : F} (hv : v ≠ 0) : |kloosterman n v| ≤ Mmax F n := by
  have : (kloosterman n v).natAbs ≤ Mmax F n :=
    le_sup (f := fun v => (kloosterman n v).natAbs) (mem_erase.mpr ⟨hv, mem_univ v⟩)
  rw [Int.abs_eq_natAbs]; exact_mod_cast this

theorem chi_eq_or (y : F) : chi n y = 1 ∨ chi n y = -1 := by
  unfold chi; split_ifs <;> simp

/-- Reindexing a sum along a map that is injective and lands in a set of at most the same
size. -/
theorem sum_comp_of_injOn {Gen Tgt : Finset F} (i : F → F) (hi : ∀ z ∈ Gen, i z ∈ Tgt)
    (hinj : Set.InjOn i Gen) (hc : Tgt.card ≤ Gen.card) (f : F → ℤ) :
    ∑ z ∈ Gen, f (i z) = ∑ w ∈ Tgt, f w := by
  rw [← sum_image hinj]
  congr 1
  refine eq_of_subset_of_card_le (fun w hw => ?_) ?_
  · obtain ⟨z, hz, rfl⟩ := mem_image.mp hw
    exact hi z hz
  · rw [card_image_of_injOn hinj]; exact hc

/-- Twice the incidence count dominates the character sum over generic inputs. -/
theorem card_add_sum_le (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) {x g : F}
    (hg : g ≠ x⁻¹) (Gen : Finset F) (hGen : ∀ z ∈ Gen, z ≠ 0 ∧ z ∉ poles x g) :
    (Gen.card : ℤ) + ∑ z ∈ Gen, chi n ((x + z) * (g + z⁻¹))⁻¹ ≤ 2 * (E x g).card := by
  have hpt : ∀ z ∈ Gen, 1 + chi n ((x + z) * (g + z⁻¹))⁻¹ ≤
      2 * (if z ∈ E x g then (1 : ℤ) else 0) := by
    intro z hz
    obtain ⟨hz0, hzp⟩ := hGen z hz
    unfold chi
    split_ifs with htr hm hm
    · norm_num
    · exact absurd ((mem_E_iff hcard hn hg z).mpr (Or.inr ⟨incid_ne_zero hz0 hzp, htr⟩)) hm
    · norm_num
    · norm_num
  have h1 : (Gen.card : ℤ) + ∑ z ∈ Gen, chi n ((x + z) * (g + z⁻¹))⁻¹ =
      ∑ z ∈ Gen, (1 + chi n ((x + z) * (g + z⁻¹))⁻¹) := by
    rw [sum_add_distrib]; simp
  rw [h1]
  refine (sum_le_sum hpt).trans ?_
  rw [← mul_sum, sum_boole]
  have : (Gen.filter (fun z => z ∈ E x g)).card ≤ (E x g).card :=
    card_le_card fun z hz => (mem_filter.mp hz).2
  have : ((Gen.filter (fun z => z ∈ E x g)).card : ℤ) ≤ (E x g).card := by exact_mod_cast this
  linarith

theorem sum_chi_erase_zero_one (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) :
    ∑ w ∈ (univ.erase (0 : F)).erase 1, chi n w = 0 := by
  have h := sum_chi_eq_zero (F := F) hcard hn
  rw [← add_sum_erase _ _ (mem_univ (0 : F)),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨one_ne_zero, mem_univ (1 : F)⟩),
    chi_zero, chi_one hn] at h
  linarith

theorem card_erase_erase {a b : F} (hab : a ≠ b) :
    (((univ.erase a).erase b).card : ℤ) = Fintype.card F - 2 := by
  have h1 := card_erase_add_one (mem_erase.mpr ⟨Ne.symm hab, mem_univ b⟩)
  have h2 := card_erase_add_one (mem_univ a)
  rw [card_univ] at h2
  omega

theorem card_erase_erase_erase {a b c : F} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ((((univ.erase a).erase b).erase c).card : ℤ) = Fintype.card F - 3 := by
  have h1 := card_erase_add_one
    (mem_erase.mpr ⟨Ne.symm hbc, mem_erase.mpr ⟨Ne.symm hac, mem_univ c⟩⟩)
  have h2 := card_erase_erase (F := F) hab
  omega

/-- Case `g = 0`. -/
theorem generic_bound_g0 (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) {x : F} (hx : x ≠ 0) :
    (Fintype.card F : ℤ) - 2 ≤ 2 * (E x 0).card := by
  have hg : (0 : F) ≠ x⁻¹ := (inv_ne_zero hx).symm
  set Gen := (univ.erase (0 : F)).erase x
  have hGen : ∀ z ∈ Gen, z ≠ 0 ∧ z ∉ poles x 0 := by
    intro z hz
    have hz0 : z ≠ 0 := by intro h; simp [Gen, h] at hz
    have hzx : z ≠ x := by intro h; simp [Gen, h] at hz
    refine ⟨hz0, ?_⟩
    rw [mem_poles]; simp [hzx]
  have h := card_add_sum_le hcard hn hg Gen hGen
  have hsum : ∑ z ∈ Gen, chi n ((x + z) * (0 + z⁻¹))⁻¹ = 0 := by
    rw [← sum_chi_erase_zero_one hcard hn]
    refine sum_comp_of_injOn (fun z => ((x + z) * (0 + z⁻¹))⁻¹) ?_ ?_ ?_ (chi n)
    · intro z hz
      have hz0 : z ≠ 0 := by intro h; simp [Gen, h] at hz
      have hzx : z ≠ x := by intro h; simp [Gen, h] at hz
      have hxz : x + z ≠ 0 := fun h => hzx (eq_of_add_eq_zero' h).symm
      simp only [mem_erase, mem_univ, and_true, zero_add, ne_eq]
      refine ⟨?_, ?_⟩
      · intro h1
        have : z = x + z := by field_simp at h1; exact h1
        apply hx; rw [show x = x + z + z by rw [add_assoc, two_add_self, add_zero], ← this,
          two_add_self]
      · simp [hz0, hxz]
    · intro z hz z' hz' he
      have hz0 : z ≠ 0 := by intro h; simp [Gen, h] at hz
      have hzx : z ≠ x := by intro h; simp [Gen, h] at hz
      have hz0' : z' ≠ 0 := by intro h; simp [Gen, h] at hz'
      have hzx' : z' ≠ x := by intro h; simp [Gen, h] at hz'
      have hxz : x + z ≠ 0 := fun h => hzx (eq_of_add_eq_zero' h).symm
      have hxz' : x + z' ≠ 0 := fun h => hzx' (eq_of_add_eq_zero' h).symm
      simp only [zero_add] at he
      field_simp at he
      have : x * (z + z') = 0 := by
        linear_combination he + x * z' * (CharTwo.two_eq_zero (R := F))
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hx
      · exact eq_of_add_eq_zero' h
    · have := card_erase_erase (F := F) (zero_ne_one (α := F))
      have : (Gen.card : ℤ) = Fintype.card F - 2 := card_erase_erase (F := F) hx.symm
      omega
  have hc : (Gen.card : ℤ) = Fintype.card F - 2 := card_erase_erase (F := F) hx.symm
  rw [hsum] at h
  linarith

/-- Case `x = 0`. -/
theorem generic_bound_x0 (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) {g : F} (hg0 : g ≠ 0) :
    (Fintype.card F : ℤ) - 2 ≤ 2 * (E 0 g).card := by
  have hg : g ≠ (0 : F)⁻¹ := by simpa using hg0
  set Gen := (univ.erase (0 : F)).erase g⁻¹
  have hGen : ∀ z ∈ Gen, z ≠ 0 ∧ z ∉ poles 0 g := by
    intro z hz
    have hz0 : z ≠ 0 := by intro h; simp [Gen, h] at hz
    have hzg : z ≠ g⁻¹ := by intro h; simp [Gen, h] at hz
    refine ⟨hz0, ?_⟩
    rw [poles_zero hg0]; simpa using hzg
  have h := card_add_sum_le hcard hn hg Gen hGen
  have hsum : ∑ z ∈ Gen, chi n ((0 + z) * (g + z⁻¹))⁻¹ = 0 := by
    rw [← sum_chi_erase_zero_one hcard hn]
    refine sum_comp_of_injOn (fun z => ((0 + z) * (g + z⁻¹))⁻¹) ?_ ?_ ?_ (chi n)
    · intro z hz
      have hz0 : z ≠ 0 := by intro h; simp [Gen, h] at hz
      have hzg : z ≠ g⁻¹ := by intro h; simp [Gen, h] at hz
      have hgz : g * z + 1 ≠ 0 := by
        intro h; apply hzg
        have := eq_of_add_eq_zero' h
        field_simp; rw [mul_comm]; exact this
      have e : ((0 + z) * (g + z⁻¹))⁻¹ = (g * z + 1)⁻¹ := by
        rw [zero_add]; congr 1; field_simp
      simp only [mem_erase, mem_univ, and_true, ne_eq, e]
      refine ⟨?_, inv_ne_zero hgz⟩
      intro h1
      rw [inv_eq_one] at h1
      have : g * z = 0 := by rw [← add_eq_zero_iff'.mpr h1]; ring_nf; reduce_mod_char!
      rcases mul_eq_zero.mp this with h | h
      · exact hg0 h
      · exact hz0 h
    · intro z hz z' hz' he
      have hz0 : z ≠ 0 := by intro h; simp [Gen, h] at hz
      have hzg : z ≠ g⁻¹ := by intro h; simp [Gen, h] at hz
      have hz0' : z' ≠ 0 := by intro h; simp [Gen, h] at hz'
      have hzg' : z' ≠ g⁻¹ := by intro h; simp [Gen, h] at hz'
      have e : ∀ z : F, z ≠ 0 → ((0 + z) * (g + z⁻¹))⁻¹ = (g * z + 1)⁻¹ := fun z hz => by
        rw [zero_add]; congr 1; field_simp
      simp only at he
      rw [e z hz0, e z' hz0'] at he
      have := inv_injective he
      have : g * (z + z') = 0 := by
        linear_combination this + g * z' * (CharTwo.two_eq_zero (R := F))
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hg0
      · exact eq_of_add_eq_zero' h
    · have := card_erase_erase (F := F) (zero_ne_one (α := F))
      have : (Gen.card : ℤ) = Fintype.card F - 2 := card_erase_erase (F := F) (inv_ne_zero hg0).symm
      omega
  have hc : (Gen.card : ℤ) = Fintype.card F - 2 :=
    card_erase_erase (F := F) (inv_ne_zero hg0).symm
  rw [hsum] at h
  linarith

/-- The Möbius substitution `z ↦ s` sending the poles `x, 1/g` to `0, ∞`. -/
def mobius (x g z : F) : F := (z + x) * (1 + x * g) ^ 2 / ((g * z + 1) * x)

section Mobius

variable {x g z : F} (hx : x ≠ 0) (hg0 : g ≠ 0) (hk : 1 + x * g ≠ 0)

include hx hk in
theorem mobius_identity (hz0 : z ≠ 0) (d1 : g * z + 1 ≠ 0) (d2 : z + x ≠ 0) :
    ((x + z) * (g + z⁻¹))⁻¹ = (1 + x * g)⁻¹ +
      (g * x / (1 + x * g) ^ 4 * mobius x g z + (mobius x g z)⁻¹) := by
  have d3 : x + z ≠ 0 := by rwa [add_comm]
  have d4 : 1 + z * g ≠ 0 := by rwa [add_comm, mul_comm]
  have d5 : z * g + 1 ≠ 0 := by rwa [mul_comm]
  have d6 : x * g + 1 ≠ 0 := by rwa [add_comm]
  unfold mobius
  field_simp
  ring_nf; reduce_mod_char!

include hx hk in
theorem mobius_ne_zero (d1 : g * z + 1 ≠ 0) (d2 : z + x ≠ 0) : mobius x g z ≠ 0 :=
  div_ne_zero (mul_ne_zero d2 (pow_ne_zero 2 hk)) (mul_ne_zero d1 hx)

include hx hk in
theorem mobius_ne_s1 (hz0 : z ≠ 0) (d1 : g * z + 1 ≠ 0) : mobius x g z ≠ (1 + x * g) ^ 2 := by
  intro h
  unfold mobius at h
  rw [div_eq_iff (mul_ne_zero d1 hx)] at h
  have e : (1 + x * g) ^ 2 * (z * (1 + x * g)) = 0 := by
    linear_combination (norm := (ring_nf; reduce_mod_char!)) h
  rcases mul_eq_zero.mp e with h1 | h1
  · exact pow_ne_zero 2 hk h1
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact hz0 h2
  · exact hk h2

include hx hg0 hk in
theorem mobius_ne_s2 (hxg : x * g ≠ 1) (d1 : g * z + 1 ≠ 0) :
    mobius x g z ≠ (1 + x * g) ^ 2 / (g * x) := by
  intro h
  unfold mobius at h
  rw [div_eq_div_iff (mul_ne_zero d1 hx) (mul_ne_zero hg0 hx)] at h
  have e : (1 + x * g) ^ 2 * x * (x * g + 1) = 0 := by
    linear_combination (norm := (ring_nf; reduce_mod_char!)) h
  rcases mul_eq_zero.mp e with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact pow_ne_zero 2 hk h2
    · exact hx h2
  · exact hxg (eq_of_add_eq_zero' h1)

include hx hk in
theorem mobius_injective {z' : F} (d1 : g * z + 1 ≠ 0) (d1' : g * z' + 1 ≠ 0)
    (h : mobius x g z = mobius x g z') : z = z' := by
  unfold mobius at h
  rw [div_eq_div_iff (mul_ne_zero d1 hx) (mul_ne_zero d1' hx)] at h
  have e : (1 + x * g) ^ 2 * x * ((z + z') * (1 + x * g)) = 0 := by
    linear_combination (norm := (ring_nf; reduce_mod_char!)) h
  rcases mul_eq_zero.mp e with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 (pow_ne_zero 2 hk)
    · exact absurd h2 hx
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact eq_of_add_eq_zero' h2
  · exact absurd h2 hk

end Mobius

/-- Case `x ≠ 0`, `g ≠ 0`: the Möbius substitution to a Kloosterman sum. -/
theorem generic_bound_main (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) {x g : F}
    (hx : x ≠ 0) (hg0 : g ≠ 0) (hxg : x * g ≠ 1) :
    (Fintype.card F : ℤ) - 5 - Mmax F n ≤ 2 * (E x g).card := by
  have hg : g ≠ x⁻¹ := by
    intro h; apply hxg; rw [h, mul_inv_cancel₀ hx]
  have hk0 : 1 + x * g ≠ 0 := by
    intro h; apply hxg; have := eq_of_add_eq_zero' h; exact this.symm
  have hgx : g * x ≠ 0 := mul_ne_zero hg0 hx
  have hgx1 : g * x ≠ 1 := by rwa [mul_comm]
  obtain ⟨v, hv⟩ : ∃ v : F, v = g * x / (1 + x * g) ^ 4 := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s : F, s = (1 + x * g) ^ 2 := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ s : F, s = (1 + x * g) ^ 2 / (g * x) := ⟨_, rfl⟩
  obtain ⟨Gen, hGen_def⟩ : ∃ S : Finset F, S = ((univ.erase (0 : F)).erase x).erase g⁻¹ :=
    ⟨_, rfl⟩
  obtain ⟨Tgt, hTgt_def⟩ : ∃ S : Finset F, S = ((univ.erase (0 : F)).erase s1).erase s2 :=
    ⟨_, rfl⟩
  have hv0 : v ≠ 0 := by rw [hv]; exact div_ne_zero hgx (pow_ne_zero _ hk0)
  have hs10 : s1 ≠ 0 := by rw [hs1]; exact pow_ne_zero _ hk0
  have hs20 : s2 ≠ 0 := by rw [hs2]; exact div_ne_zero (pow_ne_zero _ hk0) hgx
  have hs12 : s1 ≠ s2 := by
    intro h
    apply hgx1
    rw [hs1, hs2, eq_div_iff hgx] at h
    have := mul_left_cancel₀ (pow_ne_zero 2 hk0) (h.trans (mul_one _).symm).symm
    exact this.symm
  have hxginv : x ≠ g⁻¹ := offgraph_ne hg hx hg0
  have memGen : ∀ z ∈ Gen, z ≠ 0 ∧ z ≠ x ∧ z ≠ g⁻¹ := by
    intro z hz
    rw [hGen_def] at hz
    refine ⟨?_, ?_, ?_⟩
    · intro h; simp [h] at hz
    · intro h; simp [h] at hz
    · intro h; simp [h] at hz
  have den1 : ∀ z : F, z ≠ g⁻¹ → g * z + 1 ≠ 0 := by
    intro z hz h; apply hz
    have := eq_of_add_eq_zero' h
    field_simp; rw [mul_comm]; exact this
  have den2 : ∀ z : F, z ≠ x → z + x ≠ 0 := fun z hz h => hz (eq_of_add_eq_zero' h)
  have hGen : ∀ z ∈ Gen, z ≠ 0 ∧ z ∉ poles x g := by
    intro z hz
    obtain ⟨h0, h1, h2⟩ := memGen z hz
    refine ⟨h0, ?_⟩
    rw [mem_poles]; simp [h1, h2]
  have hsumGen : ∑ z ∈ Gen, chi n ((x + z) * (g + z⁻¹))⁻¹ =
      chi n (1 + x * g)⁻¹ * ∑ s ∈ Tgt, chi n (v * s + s⁻¹) := by
    rw [mul_sum]
    rw [sum_congr rfl (fun z hz => by
      obtain ⟨h0, h1, h2⟩ := memGen z hz
      rw [mobius_identity hx hk0 h0 (den1 z h2) (den2 z h1), ← chi_mul hcard, ← hv])]
    rw [← mul_sum, ← mul_sum]
    congr 1
    refine sum_comp_of_injOn (mobius x g) ?_ ?_ ?_ (fun s => chi n (v * s + s⁻¹))
    · intro z hz
      obtain ⟨h0, h1, h2⟩ := memGen z hz
      rw [hTgt_def]
      simp only [mem_erase, mem_univ, and_true, ne_eq]
      refine ⟨?_, ?_, ?_⟩
      · rw [hs2]; exact mobius_ne_s2 hx hg0 hk0 hxg (den1 z h2)
      · rw [hs1]; exact mobius_ne_s1 hx hk0 h0 (den1 z h2)
      · exact mobius_ne_zero hx hk0 (den1 z h2) (den2 z h1)
    · intro z hz z' hz' he
      exact mobius_injective hx hk0 (den1 z (memGen z hz).2.2) (den1 z' (memGen z' hz').2.2) he
    · have e1 := card_erase_erase_erase (F := F) hs10.symm hs20.symm hs12
      have e2 := card_erase_erase_erase (F := F) hx.symm (inv_ne_zero hg0).symm hxginv
      have : (Tgt.card : ℤ) ≤ Gen.card := by rw [hTgt_def, hGen_def, e1, e2]
      exact_mod_cast this
  -- the Kloosterman sum
  have hK : kloosterman n v = chi n (v * s1 + s1⁻¹) + chi n (v * s2 + s2⁻¹) +
      ∑ s ∈ Tgt, chi n (v * s + s⁻¹) := by
    unfold kloosterman
    rw [← add_sum_erase _ _ (mem_erase.mpr ⟨hs10, mem_univ s1⟩),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨hs12.symm, mem_erase.mpr ⟨hs20, mem_univ s2⟩⟩),
      hTgt_def]
    ring
  have hKb := abs_kloosterman_le (n := n) hv0
  have hTb : -(Mmax F n : ℤ) - 2 ≤ chi n (1 + x * g)⁻¹ * ∑ s ∈ Tgt, chi n (v * s + s⁻¹) := by
    have hc1 := chi_eq_or (n := n) (v * s1 + s1⁻¹)
    have hc2 := chi_eq_or (n := n) (v * s2 + s2⁻¹)
    have hab := abs_le.mp hKb
    rcases chi_eq_or (n := n) (1 + x * g)⁻¹ with h | h <;> rw [h] <;>
      rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2 <;> rw [h1, h2] at hK <;> omega
  have h := card_add_sum_le hcard hn hg Gen hGen
  have hc := card_erase_erase_erase (F := F) hx.symm (inv_ne_zero hg0).symm hxginv
  rw [hsumGen] at h
  rw [← hGen_def] at hc
  linarith

/-- **Theorem 6.3 of Mihaila–Thornburgh** (proved here): every off-graph collection has at
least `ℓ` triples. -/
theorem ell_le_card_T (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) {x g : F}
    (hg : g ≠ x⁻¹) : ell F n ≤ (T x g).card := by
  have hE : (Fintype.card F : ℤ) - 5 - Mmax F n ≤ 2 * (E x g).card := by
    by_cases hx : x = 0
    · subst hx
      have hg0 : g ≠ 0 := by simpa using hg
      have := generic_bound_x0 hcard hn hg0
      linarith
    by_cases hg0 : g = 0
    · subst hg0
      have := generic_bound_g0 hcard hn hx
      linarith
    have hxg : x * g ≠ 1 := by
      intro h; apply hg; exact eq_inv_of_mul_eq_one_right h
    exact generic_bound_main hcard hn hx hg0 hxg
  rw [card_E hcard hn] at hE
  unfold ell
  rw [Int.ceil_le]
  push_cast at hE ⊢
  have : ((Fintype.card F : ℤ) : ℚ) - 5 - (Mmax F n : ℚ) ≤ 6 * ((T x g).card : ℚ) := by
    exact_mod_cast (by linarith : (Fintype.card F : ℤ) - 5 - Mmax F n ≤ 6 * (T x g).card)
  push_cast at this
  linarith

end APNInverseDistance
