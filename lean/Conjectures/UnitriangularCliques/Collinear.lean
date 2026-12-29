import Conjectures.UnitriangularCliques.Lines

/-!
# Few points of a partial ovoid on trisecants of polar planes

With `k_L = |I ∩ L|` for the nondegenerate lines `L`, polarity gives
`∑ (k_L - 1)(k_L - 2) ≤ (q² - n)² + (q² - n)` for `n = |I|`. Consequently the number of pairs
`(z, v)` such that `v ∈ I` lies on a line of the polar plane of `z` with two further points of
`I` is at most `(3/2) q² ((q² - n)² + (q² - n))`.
-/

namespace UnitriangularCliques

open Finset

universe u

variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]

/-- The number of points of `I` on `L`. -/
def incid (I L : Finset (Fin 4 → F)) : ℕ := (I.filter (· ∈ L)).card

variable {I : Finset (Fin 4 → F)}

/-- **At least `q²` lines through a nonzero vector.** -/
theorem card_lines_through {v : Fin 4 → F} (hv : v ≠ 0) :
    Fintype.card F ^ 2 ≤ ((lines F).filter (v ∈ ·)).card := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hS := card_nonperp hv
  have h := card_le_mul_card_image_of_maps_to (f := fun y => line v y)
    (s := univ.filter fun y => symp v y ≠ 0) (t := (lines F).filter (v ∈ ·))
    (fun y hy => mem_filter.2 ⟨line_mem_lines (mem_filter.1 hy).2, left_mem_line⟩)
    (Fintype.card F ^ 2 - Fintype.card F) (by
      intro L hL
      obtain ⟨hL, hvL⟩ := mem_filter.1 hL
      obtain ⟨x, y, hxy, rfl⟩ := mem_lines.1 hL
      have h1 : ((univ.filter fun y => symp v y ≠ 0).filter fun w => line v w = line x y) ⊆
          (line x y).filter fun w => ¬ symp v w = 0 := by
        intro w hw
        obtain ⟨hw, e⟩ := mem_filter.1 hw
        exact mem_filter.2 ⟨e ▸ right_mem_line, (mem_filter.1 hw).2⟩
      have h2 : (univ : Finset F).image (fun c => c • v) ⊆
          (line x y).filter fun w => symp v w = 0 := by
        intro w hw
        obtain ⟨c, -, rfl⟩ := mem_image.1 hw
        refine mem_filter.2 ⟨?_, by rw [symp_smul_right, symp_self, mul_zero]⟩
        obtain ⟨a, b, rfl⟩ := mem_line.1 hvL
        exact mem_line.2 ⟨c * a, c * b, by module⟩
      have h3 := card_le_card h2
      rw [card_image_of_injective _ (smul_left_injective F hv), card_univ] at h3
      have h4 := card_filter_add_card_filter_not (s := line x y) (fun w => symp v w = 0)
      rw [card_line hxy] at h4
      have h5 := card_le_card h1
      omega)
  rw [hS] at h
  have hq2 : Fintype.card F < Fintype.card F ^ 2 := lt_self_pow₀ hq (by norm_num)
  have e : Fintype.card F ^ 4 - Fintype.card F ^ 3 =
      (Fintype.card F ^ 2 - Fintype.card F) * Fintype.card F ^ 2 := by
    have h4 : Fintype.card F ^ 3 ≤ Fintype.card F ^ 4 :=
      Nat.pow_le_pow_right (by omega) (by norm_num)
    zify [hq2.le, h4]; ring
  rw [e] at h
  exact Nat.le_of_mul_le_mul_left h (by omega)

theorem sum_incid (hI0 : ∀ v ∈ I, v ≠ 0) :
    I.card * Fintype.card F ^ 2 ≤ ∑ L ∈ lines F, incid I L := by
  have e : ∑ L ∈ lines F, incid I L = ∑ v ∈ I, ((lines F).filter (v ∈ ·)).card := by
    simp only [incid, card_filter]
    exact sum_comm
  rw [e]
  calc I.card * Fintype.card F ^ 2 = ∑ v ∈ I, Fintype.card F ^ 2 := by
        rw [sum_const, smul_eq_mul]
    _ ≤ _ := sum_le_sum fun v hv => card_lines_through (hI0 v hv)

/-- Pairs of points of `I` counted by the line they span. -/
theorem sum_offDiag (hI : (I : Set (Fin 4 → F)).Pairwise fun a b => symp a b ≠ 0) (g : ℕ → ℕ) :
    ∑ p ∈ I.offDiag, g (incid I (line p.1 p.2)) =
      ∑ L ∈ lines F, (incid I L * incid I L - incid I L) * g (incid I L) := by
  rw [← sum_fiberwise_of_maps_to (g := fun p => line p.1 p.2) (t := lines F) fun p hp => by
    obtain ⟨h1, h2, h3⟩ := mem_offDiag.1 hp
    exact line_mem_lines (hI h1 h2 h3)]
  refine sum_congr rfl fun L hL => ?_
  obtain ⟨x, y, hxy, rfl⟩ := mem_lines.1 hL
  have e : (I.offDiag.filter fun p => line p.1 p.2 = line x y) =
      (I.filter (· ∈ line x y)).offDiag := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_offDiag]
    constructor
    · rintro ⟨⟨ha, hb, hab⟩, e⟩
      exact ⟨⟨ha, e ▸ left_mem_line⟩, ⟨hb, e ▸ right_mem_line⟩, hab⟩
    · rintro ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, hab⟩
      exact ⟨⟨ha, hb, hab⟩, line_eq hxy ha' hb' (hI ha hb hab)⟩
  rw [sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2], sum_const, e, offDiag_card,
    smul_eq_mul]
  rfl

/-- A line meeting `I` has polar line missing `I`. -/
theorem incid_perp (hI : (I : Set (Fin 4 → F)).Pairwise fun a b => symp a b ≠ 0)
    (hI0 : ∀ v ∈ I, v ≠ 0) {L : Finset (Fin 4 → F)} (hL : L ∈ lines F) (hk : 0 < incid I L) :
    incid I (perp L) = 0 := by
  obtain ⟨v, hv⟩ := card_pos.1 hk
  obtain ⟨hvI, hvL⟩ := mem_filter.1 hv
  rw [incid, card_eq_zero, filter_eq_empty_iff]
  intro w hwI hw
  have h1 := (mem_filter.1 hw).2 v hvL
  have hwv : w = v := by
    by_contra hne
    exact hI hwI hvI hne h1
  subst hwv
  obtain ⟨x, y, hxy, rfl⟩ := mem_lines.1 hL
  obtain ⟨u, hu, hwu⟩ := exists_symp_line hxy hvL (hI0 w hvI)
  exact hwu ((mem_filter.1 hw).2 u hu)

/-- **Polarity**: at most half of the lines meet `I`. -/
theorem two_mul_card_meet_le (hI : (I : Set (Fin 4 → F)).Pairwise fun a b => symp a b ≠ 0)
    (hI0 : ∀ v ∈ I, v ≠ 0) :
    2 * ((lines F).filter (0 < incid I ·)).card ≤ (lines F).card := by
  set A := (lines F).filter (0 < incid I ·)
  have hinj : Set.InjOn perp (A : Set (Finset (Fin 4 → F))) := by
    intro L hL L' hL' e
    obtain ⟨x, y, hxy, rfl⟩ := mem_lines.1 (mem_filter.1 hL).1
    obtain ⟨x', y', hxy', rfl⟩ := mem_lines.1 (mem_filter.1 hL').1
    rw [← perp_perp hxy, e, perp_perp hxy']
  have hdisj : Disjoint A (A.image perp) := by
    rw [disjoint_left]
    intro L hL hL'
    obtain ⟨M, hM, rfl⟩ := mem_image.1 hL'
    have := incid_perp hI hI0 (mem_filter.1 hM).1 (mem_filter.1 hM).2
    have := (mem_filter.1 hL).2
    omega
  have hsub : A ∪ A.image perp ⊆ lines F := by
    intro L hL
    rcases mem_union.1 hL with hL | hL
    · exact (mem_filter.1 hL).1
    · obtain ⟨M, hM, rfl⟩ := mem_image.1 hL
      exact perp_mem_lines (mem_filter.1 hM).1
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_image_of_injOn hinj] at this
  omega

theorem nat_identity (k : ℕ) :
    (k - 1) * (k - 2) + 2 * k = (k * k - k) + 2 * (if 0 < k then 1 else 0) := by
  rcases k with _ | _ | k
  · simp
  · simp
  · have e : (k + 2) * (k + 2) - (k + 2) = (k + 2) * (k + 1) := by
      rw [← Nat.mul_sub_one]; rfl
    simp only [show 0 < k + 2 by omega, ↓reduceIte]
    rw [e, show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
    ring

/-- **Collinear triples**: `∑ (k_L - 1)(k_L - 2) ≤ (q² - n)² + (q² - n)`. -/
theorem sum_collinear_le (hI : (I : Set (Fin 4 → F)).Pairwise fun a b => symp a b ≠ 0)
    (hI0 : ∀ v ∈ I, v ≠ 0) :
    ((∑ L ∈ lines F, (incid I L - 1) * (incid I L - 2) : ℕ) : ℤ) ≤
      ((Fintype.card F : ℤ) ^ 2 - I.card) ^ 2 + ((Fintype.card F : ℤ) ^ 2 - I.card) := by
  have h1 := sum_congr rfl fun L (_ : L ∈ lines F) => nat_identity (incid I L)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_boole] at h1
  have h2 := sum_offDiag hI fun _ => 1
  simp only [mul_one, sum_const, offDiag_card, smul_eq_mul] at h2
  rw [← h2] at h1
  have h3 := two_mul_card_meet_le hI hI0
  have h4 := card_lines_le (F := F)
  have h5 := sum_incid hI0
  have h6 : I.card ≤ I.card * I.card := Nat.le_mul_self _
  have h7 : ((I.card * I.card - I.card : ℕ) : ℤ) = I.card * I.card - I.card := by
    push_cast [h6]; ring
  have h9 : ∑ L ∈ lines F, (incid I L - 1) * (incid I L - 2) + 2 * (I.card * Fintype.card F ^ 2) ≤
      (I.card * I.card - I.card) + Fintype.card F ^ 2 * (Fintype.card F ^ 2 + 1) := by
    simp only [Nat.cast_id] at h1
    omega
  have h10 : ((∑ L ∈ lines F, (incid I L - 1) * (incid I L - 2) : ℕ) : ℤ) +
      2 * (I.card * Fintype.card F ^ 2) ≤
      (I.card * I.card - I.card) + Fintype.card F ^ 2 * (Fintype.card F ^ 2 + 1) := by
    rw [← h7]; exact_mod_cast h9
  nlinarith

open Classical in
/-- **Points on trisecants of polar planes.** -/
theorem sum_nonSimple_le (hI : (I : Set (Fin 4 → F)).Pairwise fun a b => symp a b ≠ 0)
    (hI0 : ∀ v ∈ I, v ≠ 0) :
    2 * ((∑ z, (I.filter fun v => NonSimple I z v).card : ℕ) : ℤ) ≤
      3 * (Fintype.card F : ℤ) ^ 2 *
        (((Fintype.card F : ℤ) ^ 2 - I.card) ^ 2 + ((Fintype.card F : ℤ) ^ 2 - I.card)) := by
  let Pairs : (Fin 4 → F) → Finset ((Fin 4 → F) × (Fin 4 → F)) := fun z =>
    I.offDiag.filter fun p => symp z p.1 = 0 ∧ symp z p.2 = 0 ∧ 3 ≤ incid I (line p.1 p.2)
  -- each point on a trisecant gives two pairs
  have hz : ∀ z, 2 * (I.filter fun v => NonSimple I z v).card ≤ (Pairs z).card := by
    intro z
    set N := I.filter fun v => NonSimple I z v
    have hsub : N.biUnion (fun v => (Pairs z).filter (·.1 = v)) ⊆ Pairs z :=
      biUnion_subset.2 fun v _ => filter_subset _ _
    have hcard := card_le_card hsub
    rw [card_biUnion (fun v _ w _ hvw => by
      rw [Function.onFun, disjoint_left]
      intro p hp hp'
      exact hvw ((mem_filter.1 hp).2.symm.trans (mem_filter.1 hp').2))] at hcard
    refine le_trans ?_ hcard
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun v hv => ?_
    obtain ⟨hvI, hvz, a, haI, b, hbI, hav, hbv, hab, haz, hbz, hspan⟩ := (mem_filter.1 hv).2
    have hva := hI hvI haI (Ne.symm hav)
    have hvb := hI hvI hbI (Ne.symm hbv)
    obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.1 hspan
    have hb : b ∈ line v a := mem_line.2 ⟨c, d, hcd⟩
    have hk : 3 ≤ incid I (line v a) := by
      have : ({v, a, b} : Finset (Fin 4 → F)) ⊆ I.filter (· ∈ line v a) := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact mem_filter.2 ⟨hvI, left_mem_line⟩
        · exact mem_filter.2 ⟨haI, right_mem_line⟩
        · exact mem_filter.2 ⟨hbI, hb⟩
      have h2 := card_le_card this
      rwa [card_insert_of_notMem (by simp [Ne.symm hav, Ne.symm hbv]),
        card_insert_of_notMem (by simp [hab]), card_singleton] at h2
    have hlb : line v b = line v a := line_eq hva left_mem_line hb hvb
    refine one_lt_card.2 ⟨(v, a), ?_, (v, b), ?_, by simp [hab]⟩
    · exact mem_filter.2 ⟨mem_filter.2 ⟨mem_offDiag.2 ⟨hvI, haI, Ne.symm hav⟩, hvz, haz, hk⟩, rfl⟩
    · exact mem_filter.2 ⟨mem_filter.2 ⟨mem_offDiag.2 ⟨hvI, hbI, Ne.symm hbv⟩, hvz, hbz,
        hlb ▸ hk⟩, rfl⟩
  -- sum over `z`
  have hsum : ∑ z, (Pairs z).card = Fintype.card F ^ 2 *
      ∑ p ∈ I.offDiag, (if 3 ≤ incid I (line p.1 p.2) then 1 else 0) := by
    simp only [Pairs, card_filter]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨h1, h2, h3⟩ := mem_offDiag.1 hp
    split_ifs with h
    · simp only [h, and_true, mul_one]
      rw [← card_filter, ← card_perp_two (hI h1 h2 h3)]
    · simp [h]
  have h1 := sum_offDiag hI fun k => if 3 ≤ k then 1 else 0
  have h2 : ∀ L ∈ lines F, (incid I L * incid I L - incid I L) *
      (if 3 ≤ incid I L then 1 else 0) ≤ 3 * ((incid I L - 1) * (incid I L - 2)) := by
    intro L _
    split_ifs with h
    · obtain ⟨j, hj⟩ : ∃ j, incid I L = j + 3 := ⟨incid I L - 3, by omega⟩
      rw [hj, show j + 3 - 1 = j + 2 by omega, show j + 3 - 2 = j + 1 by omega,
        ← Nat.mul_sub_one, show j + 3 - 1 = j + 2 by omega]
      nlinarith
    · simp
  have h3 := sum_le_sum h2
  rw [← mul_sum, ← h1] at h3
  have h4 := sum_le_sum fun z (_ : z ∈ (univ : Finset (Fin 4 → F))) => hz z
  rw [← mul_sum, hsum] at h4
  have h5 := sum_collinear_le hI hI0
  have h6 : 2 * ∑ z, (I.filter fun v => NonSimple I z v).card ≤
      Fintype.card F ^ 2 * (3 * ∑ L ∈ lines F, (incid I L - 1) * (incid I L - 2)) :=
    h4.trans (Nat.mul_le_mul_left _ h3)
  have h7 : (2 * ((∑ z, (I.filter fun v => NonSimple I z v).card : ℕ) : ℤ)) ≤
      (Fintype.card F : ℤ) ^ 2 * (3 * ((∑ L ∈ lines F, (incid I L - 1) * (incid I L - 2) : ℕ) : ℤ)) := by
    exact_mod_cast h6
  have h8 : (0 : ℤ) ≤ (Fintype.card F : ℤ) ^ 2 := by positivity
  nlinarith

end UnitriangularCliques
