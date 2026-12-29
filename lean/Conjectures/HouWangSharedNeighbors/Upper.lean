import Conjectures.HouWangSharedNeighbors.Final

/-!
# The upper bound

For large `n`, a family without the expanded tree that is at least as large as both constructions
is one of them.
-/

open Finset

namespace HouWangSharedNeighbors

open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

lemma coef_le (K r : ℕ) (hr : 4 ≤ r) : ∃ n₀, ∀ n ≥ n₀, ∀ a b : ℕ,
    a * n.choose (r - 2) ≤ b * n.choose (r - 2) + K * n ^ (r - 3) → a ≤ b := by
  obtain ⟨n₀, h⟩ := pow_lt_choose K (r - 3) 0
  refine ⟨n₀, fun n hn a b hab => ?_⟩
  have h1 := h n hn
  rw [show r - 3 + 1 = r - 2 by omega, Nat.sub_zero] at h1
  by_contra hcon; push Not at hcon
  have h2 := Nat.mul_le_mul_right (n.choose (r - 2)) (show b + 1 ≤ a from hcon)
  rw [add_mul, one_mul] at h2; omega

/-- The leading term of the count off `W`. -/
lemma lead {r l q n : ℕ} (hr : 4 ≤ r) (hl : 1 ≤ l) (hn : q + 4 * l + 3 ≤ n) :
    (2 * l * (2 * l) + l) * n.choose (r - 2) ≤ fCore r l false (n - q - (4 * l + 1)) +
      (2 * l * (2 * l) + 2 * l) * (q + 4 * l + 2) * n ^ (r - 3) ∧
    (2 * l * (2 * l) + 2 * l) * n.choose (r - 2) ≤ fCore r l true (n - q - (4 * l + 2)) +
      (2 * l * (2 * l) + 2 * l) * (q + 4 * l + 2) * n ^ (r - 3) := by
  have h1 := choose_shift n (q + (4 * l + 1)) (r - 3)
  have h2 := choose_shift n (q + (4 * l + 2)) (r - 3)
  rw [show r - 3 + 1 = r - 2 by omega, ← Nat.sub_sub] at h1 h2
  have h3 := (tsum_expand hr (by omega : 1 ≤ n - q - (4 * l + 1)) (r := r) (first_reg hl).sup).1
  have h4 := (tsum_expand (H := coreGr (2 * l + 1) true (4 * l + 2)) (S := univ) hr
    (by omega : 1 ≤ n - q - (4 * l + 2)) (r := r) (fun _ _ _ => mem_univ _)).1
  rw [(first_reg hl).prs_card] at h3
  rw [second_prs] at h4
  change _ ≤ fCore r l false _ at h3
  change _ ≤ fCore r l true _ at h4
  constructor
  · have k1 := Nat.mul_le_mul_left (2 * l * (2 * l) + l) h1
    have k2 : (2 * l * (2 * l) + l) * ((q + (4 * l + 1)) * n ^ (r - 3)) ≤
        (2 * l * (2 * l) + 2 * l) * (q + 4 * l + 2) * n ^ (r - 3) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
    rw [mul_add] at k1; omega
  · have k1 := Nat.mul_le_mul_left (2 * l * (2 * l) + 2 * l) h2
    have k2 : (2 * l * (2 * l) + 2 * l) * ((q + (4 * l + 2)) * n ^ (r - 3)) =
        (2 * l * (2 * l) + 2 * l) * (q + 4 * l + 2) * n ^ (r - 3) := by ring
    rw [mul_add] at k1; omega

variable {m : ℕ} {T : SimpleGraph (Fin m)} {A : Finset (Fin m)}

/-- **Upper bound.** -/
theorem upper {r l b q : ℕ} (hr : 4 ≤ r) (hl : 1 ≤ l) (hT : TreeData T A l b)
    (hA : A.card = q + 1) : ∃ n₀, ∀ n ≥ n₀, ∀ F : Family n, Free T r F →
      n.choose r - (n - q).choose r + fCore r l false (n - q - (4 * l + 1)) ≤ F.card →
      (1 ≤ b → n.choose r - (n - q).choose r + fCore r l true (n - q - (4 * l + 2)) ≤ F.card +
        (q.choose 2 - q * (b - 1) / 2) * (n - q - (4 * l + 2)).choose (r - 2)) →
      Construction r q (2 * l + 1) b false F ∨
        (1 ≤ b ∧ Construction r q (2 * l + 1) b true F) := by
  have hbq := hT.b_lt hA
  set L := m + 2 * (m * m * r) + r + (4 * l) * (r + 3) + 4 * l + 2 + (2 * l + 2) * (r + 3) with hL
  have hL1 : (2 * l + 2) * (r + 3) ≤ L := by omega
  have hL2 : m + 2 * (m * m * r) ≤ L := by omega
  have hL3 : (2 * l + 1) * (r + 3) ≤ L := (Nat.mul_le_mul_right _ (by omega)).trans hL1
  set Um := 2 * l * (2 * l) + 2 * l with hUm
  obtain ⟨M, hM, hbal⟩ := balance r m L q Um hr
  obtain ⟨C₁, n₁, B₀, hcnt1⟩ := counting_lemma hr hl L hL1 0
  obtain ⟨n₂, C₃, z₁, hbal⟩ := hbal C₁
  obtain ⟨n₃, hstab⟩ := stability hT.acyc hT.bip hr (by omega : 1 ≤ q) hA hL2 (q * q) M hM
  set R := Um * (q + 4 * l + 2) with hR
  obtain ⟨C₂, n₄, B, hcnt2⟩ := counting_lemma hr hl L hL1 (C₃ + R)
  obtain ⟨n₅, hoff⟩ := offsite r l q L B hr hL3
  obtain ⟨x₁, hopt⟩ := first_opt hr hl
  obtain ⟨n₆, hcoef⟩ := coef_le (C₁ + C₃ + R) r hr
  refine ⟨n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + x₁ + B + q + 4 * l + 3 +
    2 * (m + (2 * (2 * l * r) + r) + 1), fun n hn F hF hv1 hv2 => ?_⟩
  have hDc : (n - q).choose r ≤ n.choose r := Nat.choose_le_choose _ (by omega)
  obtain ⟨W, hW, hgood⟩ := hstab n (by omega) F hF (by
    have := meet_ge n q (r - 2)
    rw [show r - 2 + 1 = r - 1 by omega, show r - 2 + 2 = r by omega] at this
    omega)
  have hmeet : (meet r W).card = n.choose r - (n - q).choose r := by rw [meet_card, hW]
  rw [← hmeet] at hv1 hv2
  have hmany : m + (2 * (2 * l * r) + r) + 1 ≤ (goods F L W).card := by
    have := (Nat.mul_le_mul_right (n - (goods F L W).card) hM).trans hgood
    omega
  have C : Sit T A r l q b L F W :=
    ⟨hF, hT, hA, hW, hl, hr, le_rfl, hmany, by omega⟩
  have hoG := (hcnt1 n (by omega) (offGood F L W) Um C.unif C.star (by omega) C.link_le).1
  obtain ⟨-, hBal⟩ := hbal n (by omega) F W hF.1 hW
    (sparse hT.acyc _ (richG_no_copy hF.1 hT.bip hL2 hF)) hgood hoG (by omega)
  obtain ⟨hl1, hl2⟩ := lead (q := q) (n := n) hr hl (by omega)
  rw [← hUm, ← hR] at hl1 hl2
  set z := (bad F L W).card with hz
  set h := (W.powersetCard 2 \ richIn F L W).card with hh
  have hKp : (C₁ + C₃ + R) * n ^ (r - 3) =
      C₁ * n ^ (r - 3) + C₃ * n ^ (r - 3) + R * n ^ (r - 3) := by ring
  have hC'p : (C₃ + R) * n ^ (r - 3) = C₃ * n ^ (r - 3) + R * n ^ (r - 3) := by ring
  have hzh : (z + h) * n.choose (r - 2) = z * n.choose (r - 2) + h * n.choose (r - 2) := by ring
  -- the graph supplied by near equality
  have hgraph : ∀ {H : SimpleGraph (Fin n)} {X : Finset (Fin n)}, X.card ≤ B →
      (∀ v ∉ X, linkG (offGood F L W) L v = H) →
      (∀ v, (nb H v).card ≤ 2 * l) ∧ ¬ HasMatching H (2 * l + 1) := by
    intro H X hX hXH
    obtain ⟨v, hv⟩ : ∃ v, v ∉ X := by
      by_contra hcon; push Not at hcon
      have := card_le_card (show univ ⊆ X from fun v _ => hcon v)
      rw [card_univ, Fintype.card_fin] at this; omega
    rw [← hXH v hv]; exact ⟨C.link_deg v, C.link_match v⟩
  have hfin : ∀ {H : SimpleGraph (Fin n)} {X S : Finset (Fin n)}, X.card ≤ B →
      (∀ v ∉ X, linkG (offGood F L W) L v = H) →
      (∀ x y, H.Adj x y → (richG (offGood F L W) L).Adj x y) → (∀ x y, H.Adj x y → x ∈ S) →
      (∀ v ∈ S, (nb H v).card = 2 * l) → S.card ≤ 4 * l + 2 →
      2 * l * (2 * l) + l ≤ (prs H).card → Disjoint W S ∧
        (offGood F L W).card ≤ (offFam r W S H).card ∧
          ((offGood F L W).card = (offFam r W S H).card → offGood F L W = offFam r W S H) := by
    intro H X S hX hXH hHR hHS hd hS he
    have hWS : Disjoint W S := by
      rw [disjoint_right]; intro x hx
      obtain ⟨y, hy⟩ := card_pos.mp (by rw [hd x hx]; omega : 0 < (nb H x).card)
      exact C.off (hHR _ _ (mem_nb.mp hy))
    exact ⟨hWS, hoff n (by omega) _ W S X H C.unif (fun E hE => (mem_filter.mp hE).2.1) hW hWS hS
      C.star hHR hHS hd (matching_of_many hl (hgraph hX hXH).1 C.hV he) hX hXH⟩
  by_cases hcase : ∃ w₀ ∈ W, b ≤ (inner F L W w₀).card
  · -- first case
    left
    obtain ⟨w₀, hw₀, hb⟩ := hcase
    have hlink := C.link_one hw₀ hb
    have hz0 : z = 0 ∧ h = 0 := by
      by_cases hzl : z ≤ l
      · have h1 := (hcnt1 n (by omega) (offGood F L W) (2 * l * (2 * l) + l + (z - 1)) C.unif C.star
          (by omega) hlink).1
        have := hcoef n (by omega) (2 * l * (2 * l) + l + (z + h)) (2 * l * (2 * l) + l + (z - 1)) (by
          rw [add_mul _ (z + h), hKp]; omega)
        omega
      · have := hcoef n (by omega) (2 * l * (2 * l) + l + (z + h)) Um (by
          rw [add_mul _ (z + h), hKp]; omega)
        omega
    have hz' : bad F L W = ∅ := card_eq_zero.mp hz0.1
    obtain ⟨H, he, hHR, X, hX, hXH⟩ := (hcnt2 n (by omega) (offGood F L W) (2 * l * (2 * l) + l)
      C.unif C.star le_rfl (fun v => (hlink v).trans (by omega))).2 (by rw [hC'p]; omega)
    obtain ⟨g1, g2⟩ := hgraph hX hXH
    obtain ⟨S, Rg⟩ := C.core_one hw₀ hb hz' hHR g1 g2 he
    obtain ⟨hWS, hle⟩ := hfin hX hXH hHR Rg.sup Rg.deg (by rw [Rg.card]; omega) he.ge
    exact C.end_one hz' Rg hWS hle (hopt _ (by omega) n H S Rg) hv1
  · -- second case
    right
    push Not at hcase
    obtain ⟨w₀, hw₀⟩ := card_pos.mp (by omega : 0 < W.card)
    have hb1 : 1 ≤ b := by have := hcase w₀ hw₀; omega
    refine ⟨hb1, ?_⟩
    have hv2 := hv2 hb1
    have hJ := C.pairs_le hcase
    set c := q.choose 2 - q * (b - 1) / 2 with hc
    have hJs : richIn F L W ⊆ W.powersetCard 2 := filter_subset _ _
    have hhJ : h + (richIn F L W).card = q.choose 2 := by
      have h1 := card_sdiff_add_card_eq_card hJs
      rw [card_powersetCard, hW] at h1; exact h1
    have hqb : q * (b - 1) / 2 ≤ q.choose 2 := by
      rw [Nat.choose_two_right]
      exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
    have hct : c * (n - q - (4 * l + 2)).choose (r - 2) ≤ c * n.choose (r - 2) :=
      Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))
    have hz0 : z + h ≤ c := by
      have := hcoef n (by omega) (Um + (z + h)) (Um + c) (by
        rw [add_mul _ (z + h), add_mul _ c, hKp]; omega)
      omega
    have hz' : bad F L W = ∅ := card_eq_zero.mp (by omega)
    have hJe : (richIn F L W).card = q * (b - 1) / 2 := by omega
    have hhc : h = c := by omega
    rw [hhc] at hzh hBal
    obtain ⟨H, he, hHR, X, hX, hXH⟩ := (hcnt2 n (by omega) (offGood F L W) Um
      C.unif C.star (by omega) C.link_le).2 (by rw [hC'p]; omega)
    obtain ⟨g1, g2⟩ := hgraph hX hXH
    rcases edge_structure hl g1 g2 C.hV (by omega) with
      ⟨S₁, S₂, hS, h1, h2, hE⟩ | ⟨h, -⟩
    swap
    · omega
    have hE' := complete_parts h1 h2 hE he.ge
    obtain ⟨hd₁, hd₂⟩ := parts_deg hS h1 h2 hE'
    obtain ⟨hWS, hle⟩ := hfin (S := S₁ ∪ S₂) hX hXH hHR
      (fun x y h => mem_union.mpr ((hE x y h).imp And.left And.left))
      (fun v hv => (mem_union.mp hv).elim (fun h => (hd₁ v h).1) fun h => (hd₂ v h).1)
      (by rw [card_union_of_disjoint hS]; omega) (by omega)
    exact C.end_two hcase hz' hJe hHR hS h1 h2 hE' hd₁ hd₂ hWS hle hv2

end

end HouWangSharedNeighbors
