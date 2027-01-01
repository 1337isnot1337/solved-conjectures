import Conjectures.QuadraticTriplicateRadicalTest.FourTwo

/-!
# Counting witnesses

Section "Counting witnesses" of `results/quadratic-triplicate-functions/RADICALS.md`: every
failing pair has exactly `Q` witnessing mask triples, the spectral identity
`∑_{S_{a,b,c} = 0} |R_{a,b,c}| = 2 Q ∑_x E_x`, and the alternative that this sum is zero or at
least `Q^2 (Q - 1) / 2`.
-/

set_option linter.unusedSectionVars false

namespace QuadraticTriplicateRadicalTest

open Finset Conjectures.QuadraticTriplicate

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
  [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

/-- The mask triples witnessing failure of the pair `(x, y)`. -/
noncomputable def Wit (F : V → W) (x y : V) :
    Finset ((W →+ ZMod 2) × (W →+ ZMod 2) × (W →+ ZMod 2)) :=
  open Classical in
  univ.filter fun t => (x, y) ∈ radg (Hq F t.1 t.2.1 t.2.2) ∧ Hq F t.1 t.2.1 t.2.2 (x, y) ≠ 0

/-- The sum of the radical sizes over all balanced mask triples. -/
noncomputable def specSum (F : V → W) : ℕ :=
  open Classical in
  ∑ t ∈ (univ : Finset ((W →+ ZMod 2) × (W →+ ZMod 2) × (W →+ ZMod 2))).filter
    (fun t => Sq F t.1 t.2.1 t.2.2 = 0), (radg (Hq F t.1 t.2.1 t.2.2)).card

lemma hom_add_self (a : W →+ ZMod 2) : a + a = 0 :=
  AddMonoidHom.ext fun w => by rw [AddMonoidHom.add_apply, a2, AddMonoidHom.zero_apply]

lemma mem_Wit {F : V → W} {x y : V} {t : (W →+ ZMod 2) × (W →+ ZMod 2) × (W →+ ZMod 2)} :
    t ∈ Wit F x y ↔
      (x, y) ∈ radg (Hq F t.1 t.2.1 t.2.2) ∧ Hq F t.1 t.2.1 t.2.2 (x, y) ≠ 0 := by
  simp [Wit]

namespace RadTest

variable {F : V → W} {m : ℕ} (hF : Triplicate F m)
include hF

/-- For `x ≠ 0` and `φ(x) = 0`, exactly two masks `a` have `a ∘ B(x, ·) = φ`. -/
lemma card_fibre_B {x : V} (hx : x ≠ 0) (φ : V →+ ZMod 2) (hφ : φ x = 0) :
    (univ.filter fun a : W →+ ZMod 2 => ∀ v, a (polar F x v) = φ v).card = 2 := by
  classical
  obtain ⟨a0, ha0⟩ := exists_comp_eq (hF.B x) φ (by
    intro d hd
    rcases hF.apn hx hd with rfl | rfl
    · exact map_zero φ
    · exact hφ)
  refine Eq.trans ?_ (card_ann_B hF hx)
  apply card_nbij' (· + a0) (· + a0)
  · intro a ha
    simp only [mem_coe, mem_filter, mem_univ, true_and] at ha ⊢
    intro v
    rw [AddMonoidHom.add_apply, Triplicate.B_apply, ha v]
    have := ha0 v
    rw [Triplicate.B_apply] at this
    rw [this, a2]
  · intro a ha
    simp only [mem_coe, mem_filter, mem_univ, true_and] at ha ⊢
    intro v
    have := ha v
    rw [Triplicate.B_apply] at this
    rw [AddMonoidHom.add_apply, this, zero_add]; exact ha0 v
  · intro a _; simp only; rw [add_assoc, hom_add_self, add_zero]
  · intro a _; simp only; rw [add_assoc, hom_add_self, add_zero]

/-- **Each failing pair has exactly `Q` witnessing mask triples.** -/
theorem card_Wit {x y : V} (hf : Fail F x y) : (Wit F x y).card = 4 ^ m := by
  classical
  have hx : x ≠ 0 := by rintro rfl; exact not_fail_zero_left hF y hf
  have hy : y ≠ 0 := by rintro rfl; exact not_fail_zero_right hF x hf
  obtain ⟨u, hu⟩ := hF.exists_u hx
  obtain ⟨u', hu'⟩ := hF.exists_u hy
  set D := polar F u y + polar F x u' with hD
  obtain ⟨hD0, hD1⟩ := (fail_iff hF hx hy hu hu').1 hf
  have hB0 : polar F x y ≠ 0 := by
    intro h
    rcases hF.apn hx h with rfl | rfl
    · exact hy rfl
    · apply hD0
      rw [polar_comm F u, hu, hu', a2]
  -- the characterization of witnesses
  have hchar : ∀ t : (W →+ ZMod 2) × (W →+ ZMod 2) × (W →+ ZMod 2), t ∈ Wit F x y ↔
      ((∀ v, t.1 (polar F x v) = t.2.2 (polar F y v)) ∧
        (∀ v, t.2.1 (polar F y v) = t.2.2 (polar F x v))) ∧ t.2.2 (polar F x y) = 0 ∧
        t.2.2 D = 1 := by
    intro t
    rw [mem_Wit, mem_radg_iff hF]
    constructor
    · rintro ⟨hr, hne⟩
      have hc : t.2.2 (polar F x y) = 0 := by
        have := hr.1 x
        rw [hF.polar_self, map_zero, polar_comm] at this
        exact this.symm
      refine ⟨hr, hc, ?_⟩
      rw [Hq_of_mem hF ((mem_radg_iff hF _ _ _ x y).2 hr) hu hu', map_add, hc, add_zero] at hne
      exact zmod2_ne_zero hne
    · rintro ⟨hr, hc, hd⟩
      refine ⟨hr, ?_⟩
      rw [Hq_of_mem hF ((mem_radg_iff hF _ _ _ x y).2 hr) hu hu', map_add, hc, add_zero, ← hD,
        hd]
      exact one_ne_zero
  set C := univ.filter fun c : W →+ ZMod 2 => c (polar F x y) = 0 ∧ c D = 1 with hC
  have hCcard : 4 * C.card = 4 ^ m := by
    rw [hC, card_sep hB0 hD0 (Ne.symm hD1), hF.cardW]
  have hfib : ∀ c ∈ C, ((Wit F x y).filter fun t => t.2.2 = c).card = 4 := by
    intro c hc
    rw [hC, mem_filter] at hc
    set A := univ.filter fun a : W →+ ZMod 2 => ∀ v, a (polar F x v) = c (polar F y v)
    set Bs := univ.filter fun b : W →+ ZMod 2 => ∀ v, b (polar F y v) = c (polar F x v)
    have hA : A.card = 2 := card_fibre_B hF hx (c.comp (hF.B y)) (by
      simp only [AddMonoidHom.comp_apply, Triplicate.B_apply]; rw [polar_comm]; exact hc.2.1)
    have hB : Bs.card = 2 := card_fibre_B hF hy (c.comp (hF.B x)) (by
      simp only [AddMonoidHom.comp_apply, Triplicate.B_apply]; exact hc.2.1)
    have : ((Wit F x y).filter fun t => t.2.2 = c).card = (A ×ˢ Bs).card := by
      symm
      apply card_nbij' (fun p => (p.1, p.2, c)) (fun t => (t.1, t.2.1))
      · intro p hp
        simp only [mem_coe, mem_product, A, Bs, mem_filter, mem_univ, true_and] at hp
        simp only [mem_coe, mem_filter, hchar]
        exact ⟨⟨⟨hp.1, hp.2⟩, hc.2.1, hc.2.2⟩, trivial⟩
      · intro t ht
        simp only [mem_coe, mem_filter, hchar] at ht
        simp only [mem_coe, mem_product, A, Bs, mem_filter, mem_univ, true_and]
        obtain ⟨⟨⟨h1, h2⟩, -, -⟩, rfl⟩ := ht
        exact ⟨h1, h2⟩
      · intro p _; rfl
      · intro t ht
        simp only [mem_coe, mem_filter] at ht
        simp only [← ht.2]
    rw [this, card_product, hA, hB]
  rw [card_eq_sum_card_fiberwise (f := fun t => t.2.2) (t := C) (fun t ht => by
    rw [mem_coe, hchar] at ht
    simp only [coe_filter, hC, mem_univ, true_and]
    exact ⟨ht.2.1, ht.2.2⟩)]
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm]
  exact hCcard

open Classical in
lemma card_Wit_eq (x y : V) : (Wit F x y).card = if Fail F x y then 4 ^ m else 0 := by
  classical
  split_ifs with h
  · exact card_Wit hF h
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro t ht
    rw [mem_Wit] at ht
    exact h ⟨t.1, t.2.1, t.2.2, ht.1, ht.2⟩

/-- A balanced form is nonzero on exactly half of its radical. -/
lemma card_radg_of_Sq_zero (a b c : W →+ ZMod 2) (h : Sq F a b c = 0) :
    (radg (Hq F a b c)).card =
      2 * ((radg (Hq F a b c)).filter fun p => Hq F a b c p ≠ 0).card := by
  classical
  set g := Hq F a b c with hg
  set R := radg g with hR
  obtain ⟨z0, hz0, hne⟩ := (hF.Sq_zero_iff a b c).1 h
  have hmemR : ∀ z, z ∈ R ↔ ∀ y, polar g z y = 0 := fun z => by simp [hR, radg]
  have hadd : ∀ z, z ∈ R → z + z0 ∈ R := by
    intro z hz
    rw [hmemR] at hz hz0 ⊢
    intro y
    rw [hF.Hq_quad, hz, hz0, add_zero]
  have hval : ∀ z, z ∈ R → g (z + z0) = g z + g z0 := by
    intro z hz
    have := (hmemR z).1 hz z0
    unfold polar at this
    calc g (z + z0) = (g (z + z0) + g z + g z0) + g z + g z0 := by c2
      _ = g z + g z0 := by rw [this, zero_add]
  have hz01 : g z0 = 1 := zmod2_ne_zero hne
  have hs := card_filter_add_card_filter_not (s := R) (fun p => g p ≠ 0)
  have heq : (R.filter fun p => ¬ g p ≠ 0).card = (R.filter fun p => g p ≠ 0).card := by
    apply card_nbij' (· + z0) (· + z0)
    · intro z hz
      simp only [mem_coe, mem_filter, not_not] at hz ⊢
      refine ⟨hadd z hz.1, ?_⟩
      rw [hval z hz.1, hz.2, hz01]; exact one_ne_zero
    · intro z hz
      simp only [mem_coe, mem_filter, not_not] at hz ⊢
      refine ⟨hadd z hz.1, ?_⟩
      rw [hval z hz.1, zmod2_ne_zero hz.2, hz01, a2]
    · intro z _; simp only; rw [add_assoc, a2, add_zero]
    · intro z _; simp only; rw [add_assoc, a2, add_zero]
  omega

/-- **The spectral identity** `∑_{S_{a,b,c} = 0} |R_{a,b,c}| = 2 Q ∑_x E_x`. -/
theorem specSum_eq : specSum F = 2 * 4 ^ m * ∑ x, Ex F x := by
  classical
  have h1 : specSum F = ∑ t : (W →+ ZMod 2) × (W →+ ZMod 2) × (W →+ ZMod 2),
      2 * ((radg (Hq F t.1 t.2.1 t.2.2)).filter fun p => Hq F t.1 t.2.1 t.2.2 p ≠ 0).card := by
    unfold specSum
    rw [sum_filter]
    refine sum_congr rfl fun t _ => ?_
    split_ifs with h
    · exact card_radg_of_Sq_zero hF _ _ _ h
    · have : ((radg (Hq F t.1 t.2.1 t.2.2)).filter fun p => Hq F t.1 t.2.1 t.2.2 p ≠ 0) = ∅ := by
        rw [filter_eq_empty_iff]
        intro p hp hne
        exact h ((hF.Sq_zero_iff _ _ _).2 ⟨p, hp, hne⟩)
      rw [this, card_empty]
      rfl
  have h2 : ∀ t : (W →+ ZMod 2) × (W →+ ZMod 2) × (W →+ ZMod 2),
      ((radg (Hq F t.1 t.2.1 t.2.2)).filter fun p => Hq F t.1 t.2.1 t.2.2 p ≠ 0).card
        = ∑ p : V × V, if t ∈ Wit F p.1 p.2 then 1 else 0 := by
    intro t
    rw [← card_filter]
    congr 1
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_Wit]
  rw [h1]
  simp_rw [h2, ← mul_sum]
  rw [sum_comm]
  simp_rw [← card_filter, filter_mem_eq_inter, univ_inter, card_Wit_eq hF]
  rw [Fintype.sum_prod_type]
  simp only [Ex]
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul]
  ring

/-- The spectral sum is zero or at least `Q^2 (Q - 1) / 2`. -/
theorem specSum_zero_or (hm : 3 ≤ m) :
    specSum F = 0 ∨ 4 ^ m * 4 ^ m * (4 ^ m - 1) ≤ 2 * specSum F := by
  classical
  rw [specSum_eq hF]
  by_cases h2 : Cond2 F
  · left
    have hno := hF.no_fail_iff.1 (hF.cond2_imp_cond3 h2)
    have : ∀ x, Ex F x = 0 := by
      intro x
      unfold Ex
      rw [card_eq_zero, filter_eq_empty_iff]
      exact fun y _ => hno x y
    simp [this]
  · right
    have hq := fun x (hx : x ≠ 0) => quarter_of_not_cond2 hF hm h2 hx
    have hsum : (4 ^ m - 1) * 4 ^ m ≤ 4 * ∑ x, Ex F x := by
      have e1 : ∑ x ∈ univ.erase (0 : V), 4 ^ m ≤ ∑ x ∈ univ.erase (0 : V), 4 * Ex F x :=
        sum_le_sum fun x hx => hq x (ne_of_mem_erase hx)
      rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, hF.cardV, smul_eq_mul,
        ← mul_sum] at e1
      have e2 : ∑ x ∈ univ.erase (0 : V), Ex F x ≤ ∑ x, Ex F x :=
        sum_le_sum_of_subset (subset_univ _)
      omega
    calc 4 ^ m * 4 ^ m * (4 ^ m - 1) = 4 ^ m * ((4 ^ m - 1) * 4 ^ m) := by ring
      _ ≤ 4 ^ m * (4 * ∑ x, Ex F x) := Nat.mul_le_mul_left _ hsum
      _ = 2 * (2 * 4 ^ m * ∑ x, Ex F x) := by ring

end RadTest

end QuadraticTriplicateRadicalTest
