import Conjectures.GorensteinHilbertMinima.Segments
import Conjectures.GorensteinHilbertMinima.MonomialAlgebra
import Conjectures.GorensteinHilbertMinima.Formula

/-!
# Realizing the values up to the prescribed entry

An order ideal with the divisor counts of the formula realizes the least entry. Deleting monomials
of largest degree one at a time, and adding pure powers, gives all values up to the
prescribed entry.
-/

namespace GorensteinHilbertMinima

universe u

variable {k : Type u} [Field k] {V : ℕ}

lemma cntLE_eq_sum (O : Finset (Fin V → ℕ)) (a : ℕ) :
    cntLE O a = ∑ l ∈ Finset.range (a + 1), cnt O l := by
  rw [cntLE, Finset.card_eq_sum_card_fiberwise (f := deg) (t := Finset.range (a + 1))]
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [cnt, Finset.filter_filter]
    congr 1
    refine Finset.filter_congr fun m _ ↦ ?_
    rw [Finset.mem_range] at hl
    omega
  · intro m hm
    have := (Finset.mem_filter.1 hm).2
    rw [Finset.mem_coe, Finset.mem_range]
    omega

lemma cntLE_eq_card {O : Finset (Fin V → ℕ)} {D : ℕ} (hD : ∀ m ∈ O, deg m ≤ D) :
    cntLE O D = O.card := by
  rw [cntLE, Finset.filter_true_of_mem hD]

lemma cntLE_erase {O : Finset (Fin V → ℕ)} {m : Fin V → ℕ} (hm : m ∈ O) (a : ℕ) :
    cntLE (O.erase m) a + (if deg m ≤ a then 1 else 0) = cntLE O a := by
  rw [cntLE, cntLE, Finset.filter_erase]
  split_ifs with h
  · exact Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hm, h⟩)
  · rw [Finset.erase_eq_of_notMem (s := O.filter fun T ↦ deg T ≤ a)
      fun h' ↦ h (Finset.mem_filter.1 h').2, add_zero]

/-- Deleting a monomial of largest degree leaves an order ideal. -/
lemma isLowerSet_erase {O : Finset (Fin V → ℕ)} (hO : IsLowerSet (O : Set (Fin V → ℕ)))
    {m : Fin V → ℕ} (hmax : ∀ m' ∈ O, deg m' ≤ deg m) :
    IsLowerSet (O.erase m : Set (Fin V → ℕ)) := by
  refine isLowerSet_of_dec fun a ha j hj ↦ ?_
  rw [Finset.mem_erase] at ha ⊢
  refine ⟨?_, hO (dec_le a j) ha.2⟩
  rintro rfl
  have h1 := deg_dec hj
  have h2 := hmax a ha.2
  omega

/-- Delete monomials of largest degree until `N` are left. -/
lemma exists_trim {m N : ℕ} (n : ℕ) : ∀ O : Finset (Fin V → ℕ), O.card = N + n →
    IsLowerSet (O : Set (Fin V → ℕ)) → cntLE O m ≤ N →
    ∃ O' ⊆ O, IsLowerSet (O' : Set (Fin V → ℕ)) ∧ O'.card = N ∧ ∀ a ≤ m, cntLE O' a = cntLE O a := by
  induction n with
  | zero => exact fun O hc hO _ ↦ ⟨O, subset_rfl, hO, hc, fun _ _ ↦ rfl⟩
  | succ n ih =>
    intro O hc hO hN
    obtain ⟨b, hb, hmax⟩ := O.exists_max_image deg (Finset.card_pos.1 (by omega))
    have hbm : m < deg b := by
      by_contra! h
      have := cntLE_eq_card fun a ha ↦ (hmax a ha).trans h
      omega
    have h1 : ∀ a ≤ m, cntLE (O.erase b) a = cntLE O a := by
      intro a ha
      have := cntLE_erase hb a
      rwa [ite_eq_right (by omega), add_zero] at this
    have h2 := Finset.card_erase_add_one hb
    obtain ⟨O', h3, h4, h5, h6⟩ := ih (O.erase b) (by omega) (isLowerSet_erase hO hmax)
      (by rwa [h1 m le_rfl])
    exact ⟨O', h3.trans (Finset.erase_subset _ _), h4, h5, fun a ha ↦ (h6 a ha).trans (h1 a ha)⟩

/-- Deleting monomials one at a time realizes all smaller drops. -/
lemma exists_drop {i j e : ℕ} (hij : i ≤ j) {δ : ℕ} (n : ℕ) : ∀ O : Finset (Fin V → ℕ), O.card = n →
    IsLowerSet (O : Set (Fin V → ℕ)) →
    δ + cntLE O j + cntLE O (e - j) ≤ cntLE O i + O.card →
    ∃ O' ⊆ O, IsLowerSet (O' : Set (Fin V → ℕ)) ∧
      δ + cntLE O' j + cntLE O' (e - j) = cntLE O' i + O'.card := by
  induction n with
  | zero =>
    intro O hc hO h
    refine ⟨O, subset_rfl, hO, ?_⟩
    have h1 : ∀ a, cntLE O a = 0 := fun a ↦
      Nat.le_zero.1 ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq hc)
    rw [h1, h1, h1] at h ⊢
    omega
  | succ n ih =>
    intro O hc hO h
    rcases h.eq_or_lt with h | h
    · exact ⟨O, subset_rfl, hO, h⟩
    · obtain ⟨b, hb, hmax⟩ := O.exists_max_image deg (Finset.card_pos.1 (by omega))
      have h1 := cntLE_erase hb i
      have h2 := cntLE_erase hb j
      have h3 := cntLE_erase hb (e - j)
      have h4 := Finset.card_erase_add_one hb
      obtain ⟨O', h5, h6, h7⟩ := ih (O.erase b) (by omega) (isLowerSet_erase hO hmax) (by
        split_ifs at h1 h2 h3 <;> omega)
      exact ⟨O', h5.trans (Finset.erase_subset _ _), h6, h7⟩

lemma shad_divs (l n s : ℕ) : shad l (divs (l + 1) n s) = divs l (n + 1) s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [divs, ih, divs, divs, show l + (n + 1) = l + 1 + n by ring, divs]

/-- The order ideal of the formula. -/
lemma exists_optimal {e i j n s : ℕ} (hij : i < j) (hje : 2 * j ≤ e) (hs : 1 ≤ s)
    (hsT : s ≤ gainT e i j n s) (hQT : costQ e i j s ≤ gainT e i j n s) :
    ∃ (V : ℕ) (O : Finset (Fin V → ℕ)), IsLowerSet (O : Set (Fin V → ℕ)) ∧
      (∀ m ∈ O, deg m ≤ e - i) ∧ cntLE O i + O.card ≤ n ∧
      gainT e i j n s - costQ e i j s + cntLE O j + cntLE O (e - j) ≤ cntLE O i + O.card := by
  set m := e - j + 1
  have hm : 1 ≤ m := Nat.succ_pos _
  let x : ℕ → ℕ := fun l ↦ if l ≤ m then divs l (m - l) s else growthFrom m l s
  have hxm : ∀ l, m ≤ l → x l = growthFrom m l s := by
    intro l hl
    rcases hl.eq_or_lt with rfl | hl
    · simp only [x, le_refl, ite_true, Nat.sub_self, divs, growthFrom_self]
    · exact ite_eq_right (by omega)
  have hxl : ∀ l ≤ m, x l = lowCount m l s := fun l hl ↦ by
    rw [lowCount_eq hm hl hs]
    exact ite_eq_left hl
  have hx : ∀ l, shad l (x (l + 1)) ≤ x l := by
    intro l
    rcases Nat.lt_or_ge l m with hl | hl
    · obtain ⟨p, hp⟩ : ∃ p, m = l + 1 + p := ⟨m - (l + 1), by omega⟩
      have h1 : x (l + 1) = divs (l + 1) p s := by
        rw [show p = m - (l + 1) by omega]
        exact ite_eq_left (by omega)
      have h2 : x l = divs l (p + 1) s := by
        rw [show p + 1 = m - l by omega]
        exact ite_eq_left (by omega)
      rw [h1, h2, shad_divs]
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hl
      rw [hxm _ hl, hxm _ (by omega), growthFrom_succ]
      obtain ⟨q, hq⟩ : ∃ q, m + p = q + 1 := ⟨m + p - 1, by omega⟩
      rw [hq, ← le_growth_iff]
  have hx0 : x 0 ≤ 1 := by
    rw [hxl 0 (Nat.zero_le _), lowCount, ite_eq_left rfl]
  obtain ⟨V, O, hO, hD, hcnt⟩ := exists_lowerSet (D := e - i) hx0 fun l _ ↦ hx l
  have hC : ∀ a ≤ m, cntLE O a = ∑ l ∈ Finset.range (a + 1), lowCount m l s := by
    intro a ha
    rw [cntLE_eq_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_range] at hl
    rw [hcnt l (by omega), hxl l (by omega)]
  have hcard : O.card = cntLE O (e - j) + ∑ l ∈ Finset.Icc m (e - i), growthFrom m l s := by
    rw [← cntLE_eq_card hD, cntLE_eq_sum, cntLE_eq_sum,
      ← Finset.sum_range_add_sum_Ico _ (show e - j + 1 ≤ e - i + 1 by omega)]
    congr 1
    refine Finset.sum_congr ?_ fun l hl ↦ ?_
    · ext l
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    · rw [Finset.mem_Icc] at hl
      rw [hcnt l hl.2, hxm l hl.1]
  have hT1 : gainT e i j n s ≤ n - costP e i j s := min_le_left _ _
  have hT2 : gainT e i j n s ≤ ∑ l ∈ Finset.Icc m (e - i), growthFrom m l s := min_le_right _ _
  have hCm : cntLE O m = cntLE O (e - j) + s := by
    rw [hC m le_rfl, hC (e - j) (by omega), Finset.sum_range_succ, lowCount_eq hm le_rfl hs,
      Nat.sub_self, divs]
  have hP : costP e i j s = cntLE O (e - j) + cntLE O i := by
    rw [hC _ (by omega), hC _ (by omega)]
    rfl
  have hQ : cntLE O j = cntLE O i + costQ e i j s := by
    rw [hC _ (by omega), hC _ (by omega),
      ← Finset.sum_range_add_sum_Ico _ (show i + 1 ≤ j + 1 by omega)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext l
    simp only [Finset.mem_Ico, Finset.mem_Ioc]
    omega
  obtain ⟨O', h1, h2, h3, h4⟩ := exists_trim (m := m) (N := cntLE O (e - j) + gainT e i j n s)
    (O.card - (cntLE O (e - j) + gainT e i j n s)) O (by omega) hO (by omega)
  refine ⟨V, O', h2, fun a ha ↦ hD a (h1 ha), ?_, ?_⟩
  · rw [h4 i (by omega), h3]
    omega
  · rw [h4 i (by omega), h4 j (by omega), h4 (e - j) (by omega), h3]
    omega

/-- **All values from the least entry to the prescribed entry occur.** -/
theorem exists_isRank_of_le {e i j n b : ℕ} (hi : 1 ≤ i) (hij : i < j) (hje : 2 * j ≤ e)
    (hb : minEntry e i j n ≤ b) (hbn : b ≤ n) :
    ∃ h, IsRank k e h ∧ h i = n ∧ h j = b := by
  rcases hbn.eq_or_lt with rfl | hlt
  · exact ⟨_, (IsRank.zero e).add b, Nat.zero_add _, Nat.zero_add _⟩
  rw [minEntry] at hb
  obtain ⟨s, hs, hmax⟩ := Finset.exists_mem_eq_sup
    ((Finset.Icc 1 n).filter fun s ↦ s ≤ gainT e i j n s) (by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      have : maxDrop e i j n = 0 := by rw [maxDrop, h0, Finset.sup_empty]; rfl
      omega) fun s ↦ gainT e i j n s - costQ e i j s
  rw [Finset.mem_filter, Finset.mem_Icc] at hs
  change maxDrop e i j n = _ at hmax
  obtain ⟨V, O, hO, hD, hcost, hdrop⟩ := exists_optimal hij hje hs.1.1 hs.2 (by omega)
  obtain ⟨O', h1, h2, h3⟩ := exists_drop (δ := n - b) (e := e) hij.le O.card O rfl hO (by omega)
  have h4 : ∀ a, cntLE O' a ≤ cntLE O a := fun a ↦
    Finset.card_le_card (Finset.filter_subset_filter _ h1)
  have h5 := h4 i
  have h6 := Finset.card_le_card h1
  have h7 := cntLE_eq_card fun a ha ↦ hD a (h1 ha)
  refine ⟨_, (isRank_cntLE h2 fun T hT ↦ by have := hD T (h1 hT); omega).add
    (n - (cntLE O' i + O'.card)), ?_, ?_⟩
  · omega
  · omega

end GorensteinHilbertMinima
