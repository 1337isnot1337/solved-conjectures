import Conjectures.HouWangEvenLinearStars.Exact
import Conjectures.HouWangEvenLinearStars.Lower
import Conjectures.HouWangSharedNeighbors.Upper

/-!
# The upper bounds

The star theorem follows from `star_off` with `W = ∅`. For a tree the stability theorem of
`Conjectures.HouWangSharedNeighbors` supplies `W`. The members off `W` with two good points contain
no star, and the balance of the count leaves no bad point.
-/

open Finset

namespace HouWangEvenLinearStars

open scoped Classical
open HouWangSharedNeighbors

set_option linter.unusedSectionVars false

noncomputable section

/-- **Upper bound for stars.** -/
theorem star_upper {r l : ℕ} (hr : 4 ≤ r) (hl : 1 ≤ l) : ∃ n₀, ∀ n ≥ n₀, ∀ F : Family n,
    StarFree r (2 * l + 2) F → coreSize r (2 * l + 2) n ≤ F.card → StarFamily r (2 * l + 2) F := by
  obtain ⟨n₀, h⟩ := star_off r l 0 _ hr hl le_rfl
  refine ⟨n₀, fun n hn F hF hv => (starFamily_iff hl).mpr ?_⟩
  obtain ⟨h1, h2⟩ := h n hn F ∅ hF.1 (fun _ _ => disjoint_empty_right _) rfl hF.2
  obtain ⟨C, -, hC⟩ := h2 (le_antisymm h1 hv)
  refine ⟨C, ?_⟩
  rw [C.fam_eq, ← hC]
  ext X; simp [meet]

/-- **Upper bound for trees.** -/
theorem tree_upper {m r l q : ℕ} {T : SimpleGraph (Fin m)} {A : Finset (Fin m)} (hr : 4 ≤ r)
    (hl : 1 ≤ l) (hT : T.IsAcyclic) (hp : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (hmin : ∃ x ∈ A, (nb T x).card = 2 * l + 2) (hA : A.card = q + 1) :
    ∃ n₀, ∀ n ≥ n₀, ∀ F : Family n, Free T r F →
      n.choose r - (n - q).choose r + coreSize r (2 * l + 2) (n - q) ≤ F.card →
      TreeFamily r q (2 * l + 2) F := by
  set L := m + 2 * (m * m * r) + (2 * l + 4) * (r + 3) with hL
  have hL1 : (2 * l + 4) * (r + 3) ≤ L := by omega
  have hL2 : m + 2 * (m * m * r) ≤ L := by omega
  obtain ⟨M, hM, hbal⟩ := balance r m L q (ee l) hr
  obtain ⟨C₁, n₁, _, hcnt⟩ := counting r l hr L hL1 0
  obtain ⟨n₂, C₃, _, hbal⟩ := hbal C₁
  have hstab : ∃ n₀, ∀ n ≥ n₀, ∀ F : Family n, Free T r F →
      q * n.choose (r - 1) ≤ F.card + q * q * n ^ (r - 2) →
        ∃ W : Finset (Fin n), W.card = q ∧ M * (n - (goods F L W).card) ≤ n := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · refine ⟨0, fun n _ F _ _ => ⟨∅, rfl, ?_⟩⟩
      have : goods F L (∅ : Finset (Fin n)) = univ :=
        filter_true_of_mem fun x _ => ⟨by simp, by simp⟩
      rw [this, card_univ, Fintype.card_fin, Nat.sub_self]; omega
    · exact stability hT hp hr hq hA hL2 (q * q) M hM
  obtain ⟨n₃, hstab⟩ := hstab
  obtain ⟨n₄, hoff⟩ := star_off r l q L hr hl hL1
  set R := ee l * (q + (4 * l + 3)) with hR
  obtain ⟨n₅, hcoef⟩ := coef_le (C₁ + C₃ + R) r hr
  refine ⟨n₁ + n₂ + n₃ + n₄ + n₅ + q + 4 * l + 3 + 2 * (m + ((2 * l + 2) * r + 1)),
    fun n hn F hF hv => ?_⟩
  have hDc : (n - q).choose r ≤ n.choose r := Nat.choose_le_choose _ (by omega)
  obtain ⟨W, hW, hgood⟩ := hstab n (by omega) F hF (by
    have := meet_ge n q (r - 2)
    rw [show r - 2 + 1 = r - 1 by omega, show r - 2 + 2 = r by omega] at this
    omega)
  have hmeet : (meet r W).card = n.choose r - (n - q).choose r := by rw [meet_card, hW]
  rw [← hmeet] at hv
  have hmany : m + ((2 * l + 2) * r + 1) ≤ (goods F L W).card := by
    have := (Nat.mul_le_mul_right (n - (goods F L W).card) hM).trans hgood
    omega
  have hu : ∀ E ∈ offGood F L W, E.card = r := fun E hE => hF.1 E (mem_filter.mp hE).1
  have hd : ∀ E ∈ offGood F L W, Disjoint E W := fun E hE => (mem_filter.mp hE).2.1
  have hs : ¬ HasLinStar (offGood F L W) (2 * l + 2) := by
    rintro ⟨c, E, h1, h2⟩
    obtain ⟨a₀, ha, hk⟩ := hmin
    exact star_embeds hF.1 hp (by omega) hL2 ha hk (isStar_of_offGood h1 h2)
      (disjoint_left.mp (hd _ (h1 0).1) (h1 0).2) hmany hF
  have hoG := (hcnt n (by omega) (offGood F L W) hu hs).1
  obtain ⟨-, hBal⟩ := hbal n (by omega) F W hF.1 hW
    (sparse hT _ (richG_no_copy hF.1 hp hL2 hF)) hgood hoG (by omega)
  -- there are no bad points
  have hcore := coreSize_ge (r := r) hr hl (show 4 * l + 3 ≤ n - q by omega)
  have hsh := Nat.mul_le_mul_left (ee l) (choose_shift n (q + (4 * l + 3)) (r - 3))
  rw [show r - 3 + 1 = r - 2 by omega, ← Nat.sub_sub, mul_add, ← mul_assoc, ← hR] at hsh
  have hz : (bad F L W).card = 0 := by
    have := hcoef n (by omega)
      (ee l + ((bad F L W).card + (W.powersetCard 2 \ richIn F L W).card)) (ee l) (by
        rw [add_mul (ee l), add_mul (C₁ + C₃), add_mul C₁]
        change _ ≤ ee l * _ + _ at hoG
        omega)
    omega
  have hoB : offBad F L W = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro E hE
    obtain ⟨hE, hd, h⟩ := mem_filter.mp hE
    apply h
    have : E ∩ goods F L W = E := inter_eq_left.mpr fun x hx => by
      rcases mem_cases (F := F) (L := L) (W := W) x with h | h | h
      · exact absurd h (disjoint_left.mp hd hx)
      · rw [card_eq_zero.mp hz] at h; simp at h
      · exact h
    rw [this, hF.1 E hE]; omega
  have hsp := count_split (L := L) (W := W) hF.1
  rw [hoB, card_empty, add_zero] at hsp
  obtain ⟨g1, g2⟩ := hoff n (by omega) (offGood F L W) W hu hd hW hs
  obtain ⟨C, hWS, hC⟩ := g2 (by omega)
  have hms : miss r F W = ∅ := card_eq_zero.mp (by omega)
  have h2 : F ∩ meet r W = meet r W :=
    inter_eq_right.mpr (sdiff_eq_empty_iff_subset.mp hms)
  refine (treeFamily_iff hl).mpr ⟨C, W, hW, hWS, ?_⟩
  rw [C.fam_eq, ← hC, union_comm, ← h2]
  exact meet_split hF.1 hoB

end

end HouWangEvenLinearStars
