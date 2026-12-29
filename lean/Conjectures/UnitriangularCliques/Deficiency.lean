import Conjectures.UnitriangularCliques.Collinear

/-!
# A superlinear deficiency for partial ovoids in odd order

Let `I` be a large pairwise nonorthogonal set of vectors with `|I| = q² + 1 - b`. Off a small set
of exceptions, a vector `z` has a good polar section: its deficit `t = q + 1 - m(z)` satisfies
`(4t)⁸ ≤ q` and at most `q/100` points of the section lie on trisecants. Counting pairs `(z, p)`
with `p` a simple point of a good section, some point `p` is a simple point of good sections at
`z` and `z + κ p` with `κ ≠ 0`, which is impossible. This needs `b` of order at most `q^(9/8)`.
-/

namespace UnitriangularCliques

open Finset

universe u

open Classical in
/-- **The combinatorial core.** -/
theorem core_contradiction : ∃ Q : ℕ, ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
    (2 : F) ≠ 0 → Q ≤ Fintype.card F → ∀ (I : Finset (Fin 4 → F)) (T b : ℕ),
    (I : Set (Fin 4 → F)).Pairwise (fun a b => symp a b ≠ 0) → (∀ v ∈ I, v ≠ 0) →
    I.card + b = Fintype.card F ^ 2 + 1 → (4 * T) ^ 8 ≤ Fintype.card F →
    8 * (Fintype.card F ^ 2 * b * (2 * Fintype.card F + b)) ≤ (T + 1) ^ 2 * Fintype.card F ^ 4 →
    1600 * b ^ 2 ≤ Fintype.card F ^ 3 → False := by
  obtain ⟨Q₀, hQ₀⟩ := no_common_ray.{u}
  refine ⟨max Q₀ 100, fun F _ _ _ h2 hq I T b hI hI0 hb hT hbt hbn => ?_⟩
  have hq100 : 100 ≤ Fintype.card F := (le_max_right _ _).trans hq
  let R := (univ \ cone I).erase 0
  let ns : (Fin 4 → F) → ℕ := fun z => (I.filter fun v => NonSimple I z v).card
  have hmR : ∀ z ∈ R, mult I z ≤ Fintype.card F + 1 := fun z hz => mult_le hI (ne_of_mem_erase hz)
  let G := R.filter fun z => Good I z
  let Bt := R.filter fun z => T < Fintype.card F + 1 - mult I z
  let Bn := univ.filter fun z => Fintype.card F < 100 * ns z
  -- the exceptions
  have hRG : R ⊆ G ∪ Bt ∪ Bn := by
    intro z hz
    by_cases h1 : T < Fintype.card F + 1 - mult I z
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hz, h1⟩))
    by_cases h3 : Fintype.card F < 100 * ns z
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h3⟩)
    refine mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hz, Fintype.card F + 1 - mult I z, ?_, ?_, ?_⟩))
    · have := hmR z hz
      convert (show mult I z + (Fintype.card F + 1 - mult I z) = Fintype.card F + 1 by omega)
        using 2
      simp only [mult]
      congr
    · exact (Nat.pow_le_pow_left (by omega) 8).trans hT
    · exact not_lt.1 h3
  have hRc : (R.card : ℤ) = Fintype.card F ^ 4 - 1 - I.card * (Fintype.card F - 1) := by
    have h1 : R.card = (univ \ cone I).card - 1 :=
      card_erase_of_mem (mem_sdiff.2 ⟨mem_univ _, zero_notMem_cone hI0⟩)
    have h3 := card_sdiff_add_card_inter univ (cone I)
    rw [univ_inter, card_univ, card_vec, card_cone hI hI0] at h3
    have h4 : 0 < (univ \ cone I).card := card_pos.2 ⟨0, mem_sdiff.2 ⟨mem_univ _,
      zero_notMem_cone hI0⟩⟩
    have h5 : 1 ≤ Fintype.card F := by omega
    have h3' : (((univ \ cone I).card + I.card * (Fintype.card F - 1) : ℕ) : ℤ) =
        ((Fintype.card F ^ 4 : ℕ) : ℤ) := by rw [h3]
    push_cast [Nat.cast_sub h5] at h3'
    rw [h1]
    push_cast [Nat.cast_sub (show 1 ≤ (univ \ cone I).card from h4)]
    linarith
  -- the deficits
  have hBt : 8 * Bt.card ≤ Fintype.card F ^ 4 := by
    have h1 := sum_deficit_sq hI hI0
    have h3 : ∀ z ∈ R, ((Fintype.card F : ℤ) + 1 - mult I z) ^ 2 = (((Fintype.card F + 1 - mult I z) ^ 2 : ℕ) : ℤ) := by
      intro z hz; push_cast [hmR z hz]; ring
    rw [sum_congr rfl h3] at h1
    have h4 : ∑ z ∈ R, (Fintype.card F + 1 - mult I z) ^ 2 ≤ Fintype.card F ^ 2 * b * (2 * Fintype.card F + b) := by
      have hbZ : ((Fintype.card F : ℤ) ^ 2 + 1 - I.card) = b := by
        have : ((I.card + b : ℕ) : ℤ) = ((Fintype.card F ^ 2 + 1 : ℕ) : ℤ) := by rw [hb]
        push_cast at this; linarith
      rw [hbZ, ← Nat.cast_sum] at h1
      have h5 : ((∑ z ∈ R, (Fintype.card F + 1 - mult I z) ^ 2 : ℕ) : ℤ) ≤ (Fintype.card F : ℤ) ^ 2 * b * (2 * Fintype.card F + b) := by
        rw [h1]; nlinarith [sq_nonneg (Fintype.card F : ℤ)]
      exact_mod_cast h5
    have h5 : Bt.card * (T + 1) ^ 2 ≤ ∑ z ∈ R, (Fintype.card F + 1 - mult I z) ^ 2 := by
      calc Bt.card * (T + 1) ^ 2 = ∑ z ∈ Bt, (T + 1) ^ 2 := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ z ∈ Bt, (Fintype.card F + 1 - mult I z) ^ 2 :=
          sum_le_sum fun z hz => Nat.pow_le_pow_left (mem_filter.1 hz).2 2
        _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
    have h6 : 0 < (T + 1) ^ 2 := by positivity
    have h7 : 8 * Bt.card * (T + 1) ^ 2 ≤ Fintype.card F ^ 4 * (T + 1) ^ 2 := by
      calc 8 * Bt.card * (T + 1) ^ 2 = 8 * (Bt.card * (T + 1) ^ 2) := by ring
        _ ≤ 8 * (Fintype.card F ^ 2 * b * (2 * Fintype.card F + b)) := Nat.mul_le_mul_left _ (h5.trans h4)
        _ ≤ _ := by rw [mul_comm (Fintype.card F ^ 4)]; exact hbt
    exact Nat.le_of_mul_le_mul_right h7 h6
  -- the points on trisecants
  have hBn : 8 * Bn.card ≤ Fintype.card F ^ 4 := by
    have h1 := sum_nonSimple_le hI hI0
    have hbZ : ((Fintype.card F : ℤ) ^ 2 - I.card) = b - 1 := by
      have : (I.card : ℤ) + b = Fintype.card F ^ 2 + 1 := by exact_mod_cast hb
      linarith
    rw [hbZ] at h1
    have h3 : Fintype.card F * Bn.card ≤ 100 * ∑ z, ns z := by
      calc Fintype.card F * Bn.card = ∑ z ∈ Bn, Fintype.card F := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ z ∈ Bn, 100 * ns z := sum_le_sum fun z hz => (mem_filter.1 hz).2.le
        _ ≤ ∑ z, 100 * ns z := sum_le_sum_of_subset (subset_univ _)
        _ = _ := by rw [mul_sum]
    have h4 : ((Fintype.card F * Bn.card : ℕ) : ℤ) ≤
        100 * ((∑ z, (I.filter fun v => NonSimple I z v).card : ℕ) : ℤ) := by exact_mod_cast h3
    have h5 : ((1600 * b ^ 2 : ℕ) : ℤ) ≤ ((Fintype.card F ^ 3 : ℕ) : ℤ) := by exact_mod_cast hbn
    push_cast at h1 h4 h5
    have h6 : (0 : ℤ) ≤ Fintype.card F := by positivity
    have h10 : (2 : ℤ) * (Fintype.card F * Bn.card) ≤
        300 * ((Fintype.card F : ℤ) ^ 2 * (((b : ℤ) - 1) ^ 2 + ((b : ℤ) - 1))) := by linarith
    have h11 : (Fintype.card F : ℤ) ^ 2 * (((b : ℤ) - 1) ^ 2 + ((b : ℤ) - 1)) ≤
        (Fintype.card F : ℤ) ^ 2 * (b : ℤ) ^ 2 := by
      have : ((b : ℤ) - 1) ^ 2 + ((b : ℤ) - 1) ≤ (b : ℤ) ^ 2 := by
        have : (0 : ℤ) ≤ b := by positivity
        nlinarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h12 : 1600 * ((Fintype.card F : ℤ) ^ 2 * (b : ℤ) ^ 2) ≤ (Fintype.card F : ℤ) ^ 5 := by
      have := mul_le_mul_of_nonneg_left h5 (show (0 : ℤ) ≤ (Fintype.card F : ℤ) ^ 2 by positivity)
      nlinarith
    have h7 : (8 * Bn.card : ℤ) * Fintype.card F ≤ Fintype.card F ^ 4 * Fintype.card F := by
      nlinarith
    have h9 : (8 * Bn.card : ℤ) ≤ Fintype.card F ^ 4 := le_of_mul_le_mul_right h7 (by positivity)
    exact_mod_cast h9
  -- many good vectors
  have hG : 5 * Fintype.card F ^ 4 ≤ 8 * G.card := by
    have h1 := (card_le_card hRG).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    have h3 : I.card ≤ Fintype.card F ^ 2 + 1 := by omega
    have h4 : 8 * ((I.card : ℤ) * (Fintype.card F - 1) + 1) ≤ (Fintype.card F : ℤ) ^ 4 := by
      have h5 : (I.card : ℤ) ≤ Fintype.card F ^ 2 + 1 := by exact_mod_cast h3
      have h6 : (100 : ℤ) ≤ Fintype.card F := by exact_mod_cast hq100
      have h7 : (I.card : ℤ) * (Fintype.card F - 1) ≤ (Fintype.card F ^ 2 + 1) * (Fintype.card F - 1) :=
        mul_le_mul_of_nonneg_right h5 (by linarith)
      nlinarith
    have h5 : (R.card : ℤ) ≤ G.card + Bt.card + Bn.card := by exact_mod_cast h1
    have h6 : (8 * Bt.card : ℤ) ≤ Fintype.card F ^ 4 := by exact_mod_cast hBt
    have h7 : (8 * Bn.card : ℤ) ≤ Fintype.card F ^ 4 := by exact_mod_cast hBn
    have h9 : (5 * Fintype.card F ^ 4 : ℤ) ≤ 8 * G.card := by
      rw [hRc] at h5
      linarith
    exact_mod_cast h9
  -- simple points of good sections
  let Sz : (Fin 4 → F) → Finset (Fin 4 → F) := fun z =>
    I.filter fun p => symp z p = 0 ∧ ¬ NonSimple I z p
  have hS : ∀ z ∈ G, Fintype.card F ≤ 2 * (Sz z).card := by
    intro z hz
    obtain ⟨hzR, t, ht, htq, hns⟩ := mem_filter.1 hz
    replace ht : mult I z + t = Fintype.card F + 1 := by
      convert ht using 2
      simp only [mult]
      congr
    have h4t : 4 * t ≤ Fintype.card F := (Nat.le_self_pow (by norm_num) _).trans htq
    have hsub : I.filter (fun v => symp z v = 0) ⊆ Sz z ∪ I.filter fun v => NonSimple I z v := by
      intro v hv
      obtain ⟨hvI, hv⟩ := mem_filter.1 hv
      by_cases hn : NonSimple I z v
      · exact mem_union_right _ (mem_filter.2 ⟨hvI, hn⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨hvI, hv, hn⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    rw [← mult] at h1
    omega
  -- each point is a simple point of few good sections
  have hZ : ∀ p ∈ I, (G.filter fun z => symp z p = 0 ∧ ¬ NonSimple I z p).card ≤ Fintype.card F ^ 2 := by
    intro p hp
    have hp0 := hI0 p hp
    set Zp := G.filter fun z => symp z p = 0 ∧ ¬ NonSimple I z p
    have hsub : Zp.biUnion (fun z => (univ : Finset F).image fun κ => z + κ • p) ⊆
        univ.filter fun w => symp w p = 0 := by
      refine biUnion_subset.2 fun z hz => ?_
      intro w hw
      obtain ⟨κ, -, rfl⟩ := mem_image.1 hw
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [symp_add_left, symp_smul_left, symp_self, mul_zero, add_zero]
      exact (mem_filter.1 hz).2.1
    have h1 := card_le_card hsub
    rw [card_perp hp0, card_biUnion] at h1
    · rw [sum_congr rfl fun z _ => card_image_of_injective (univ : Finset F)
        (show Function.Injective fun κ : F => z + κ • p from
          fun a b e => smul_left_injective F hp0 (add_left_cancel e)), card_univ, sum_const,
        smul_eq_mul] at h1
      have h3 : Zp.card * Fintype.card F ≤ Fintype.card F ^ 2 * Fintype.card F := by rw [← pow_succ]; exact h1
      exact Nat.le_of_mul_le_mul_right h3 (by omega)
    · intro z hz z' hz' hzz'
      rw [Function.onFun, disjoint_left]
      intro w hw hw'
      obtain ⟨κ, -, rfl⟩ := mem_image.1 hw
      obtain ⟨κ', -, e⟩ := mem_image.1 hw'
      obtain ⟨hzG, hzp, hzs⟩ := mem_filter.1 hz
      obtain ⟨hzG', hzp', hzs'⟩ := mem_filter.1 hz'
      obtain ⟨hzR, hzg⟩ := mem_filter.1 hzG
      obtain ⟨hzR', hzg'⟩ := mem_filter.1 hzG'
      have hz' : z' = z + (κ - κ') • p := by
        rw [sub_smul, ← add_sub_assoc, ← e, add_sub_cancel_right]
      have hκ : κ - κ' ≠ 0 := by
        intro h0; apply hzz'; rw [hz', h0, zero_smul, add_zero]
      obtain ⟨hz0, hzc⟩ := mem_erase.1 hzR
      have hzc : z ∉ cone I := (mem_sdiff.1 hzc).2
      refine hQ₀ F h2 ((le_max_left _ _).trans hq) I z p (κ - κ') hI hp hp0 hκ (fun c hc => ?_)
        hzp hzg hzs (hz' ▸ hzg') (hz' ▸ hzs')
      by_cases hc0 : c = 0
      · exact hz0 (by rw [hc, hc0, zero_smul])
      · exact hzc (mem_cone.2 ⟨p, hp, c, hc0, hc.symm⟩)
  -- double counting
  have hdouble : ∑ z ∈ G, (Sz z).card =
      ∑ p ∈ I, (G.filter fun z => symp z p = 0 ∧ ¬ NonSimple I z p).card := by
    simp only [Sz, card_filter]
    exact sum_comm
  have h1 : Fintype.card F * G.card ≤ 2 * ∑ z ∈ G, (Sz z).card := by
    rw [mul_sum, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum hS
  rw [hdouble] at h1
  have h3 : ∑ p ∈ I, (G.filter fun z => symp z p = 0 ∧ ¬ NonSimple I z p).card ≤
      I.card * Fintype.card F ^ 2 := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum hZ
  have h4 : I.card ≤ Fintype.card F ^ 2 + 1 := by omega
  have h5 : 5 * Fintype.card F ^ 5 ≤ 16 * (Fintype.card F ^ 2 + 1) * Fintype.card F ^ 2 := by
    calc 5 * Fintype.card F ^ 5 = Fintype.card F * (5 * Fintype.card F ^ 4) := by ring
      _ ≤ Fintype.card F * (8 * G.card) := Nat.mul_le_mul_left _ hG
      _ = 8 * (Fintype.card F * G.card) := by ring
      _ ≤ 8 * (2 * (I.card * Fintype.card F ^ 2)) := Nat.mul_le_mul_left _ (h1.trans
          (Nat.mul_le_mul_left _ h3))
      _ ≤ 8 * (2 * ((Fintype.card F ^ 2 + 1) * Fintype.card F ^ 2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h4))
      _ = _ := by ring
  have h6 : (5 * Fintype.card F ^ 5 : ℤ) ≤ 16 * (Fintype.card F ^ 2 + 1) * Fintype.card F ^ 2 := by exact_mod_cast h5
  have h7 : (100 : ℤ) ≤ Fintype.card F := by exact_mod_cast hq100
  nlinarith [sq_nonneg ((Fintype.card F : ℤ) ^ 2)]

end UnitriangularCliques
