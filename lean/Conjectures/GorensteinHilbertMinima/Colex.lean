import Conjectures.GorensteinHilbertMinima.Formula
import Conjectures.GorensteinHilbertMinima.Segments

/-!
# Divisors of the first monomials in colexicographic order

The numbers `b_l(s)` of the formula count the divisors of degree `l` of the first `s` monomials of
degree `m` in colexicographic order.
-/

namespace GorensteinHilbertMinima

local notation "mc" => Nat.multichoose

variable {V : ℕ}

/-- **Colexicographic order.** The monomial with the smaller exponent at the last variable where the
two differ comes first. -/
def ColexLT (a b : Fin V → ℕ) : Prop := ∃ i, a i < b i ∧ ∀ j, i < j → a j = b j

lemma colexLT_total {a b : Fin V → ℕ} (h : a ≠ b) : ColexLT a b ∨ ColexLT b a := by
  obtain ⟨i, hi, hmax⟩ := (Finset.univ.filter fun i ↦ a i ≠ b i).exists_max_image id (by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact ⟨i, by simpa using hi⟩)
  have h1 : ∀ j, i < j → a j = b j := fun j hj ↦ by
    by_contra h2
    exact absurd (hmax j (by simpa using h2)) (not_le.2 hj)
  rcases lt_or_gt_of_ne (Finset.mem_filter.1 hi).2 with h2 | h2
  · exact Or.inl ⟨i, h2, h1⟩
  · exact Or.inr ⟨i, h2, fun j hj ↦ (h1 j hj).symm⟩

lemma Seg.of_colexLT {l s : ℕ} {m m' : Fin V → ℕ} (h : Seg l s m) (hd : deg m' = l)
    (hlt : ColexLT m' m) : Seg l s m' := by
  induction l generalizing s m m' with
  | zero => exact ⟨h.1, funext fun i ↦ Finset.sum_eq_zero_iff.1 hd i (Finset.mem_univ i)⟩
  | succ l ih =>
    obtain ⟨v, a, rfl, ha⟩ := exists_step l s
    have hv := h.inVars (v := v) (by rw [mc_succ]; omega)
    rw [seg_step ha] at h ⊢
    obtain ⟨i, hi, hj⟩ := hlt
    rcases h with h | ⟨h1, h2, h3⟩
    · refine Or.inl ⟨hd, fun j hj' ↦ ?_⟩
      have hiv : (i : ℕ) < v := by
        by_contra! h4
        rw [h.2 i h4] at hi
        omega
      rw [hj j (Fin.lt_def.2 (by omega)), h.2 j hj']
    · have hiv : (i : ℕ) ≤ v := by
        by_contra! h4
        rw [hv.2 i h4] at hi
        omega
      rcases Nat.eq_zero_or_pos (m' ⟨v, h1⟩) with h4 | h4
      · refine Or.inl ⟨hd, fun j hj' ↦ ?_⟩
        rcases hj'.eq_or_lt with h5 | h5
        · rwa [show j = ⟨v, h1⟩ from Fin.ext h5.symm]
        · rw [hj j (Fin.lt_def.2 (by omega)), hv.2 j h5]
      · have h5 := deg_dec h4
        refine Or.inr ⟨h1, h4, ih h3 (by omega) ⟨i, ?_, fun j hj' ↦ ?_⟩⟩
        · by_cases h6 : i = ⟨v, h1⟩
          · subst h6
            simp only [dec, Function.update_self]
            omega
          · rwa [dec, dec, Function.update_of_ne h6, Function.update_of_ne h6]
        · have h6 := hj j hj'
          have h7 : j ≠ ⟨v, h1⟩ ∨ j = ⟨v, h1⟩ := ne_or_eq _ _
          rcases h7 with h7 | rfl
          · rwa [dec, dec, Function.update_of_ne h7, Function.update_of_ne h7]
          · simp only [dec, Function.update_self, h6]

/-- An initial segment of the monomials of degree `l` consists of the first ones. -/
lemma eq_seg {l : ℕ} {S : Set (Fin V → ℕ)} (hS : ∀ a ∈ S, deg a = l)
    (hinit : ∀ a ∈ S, ∀ b, deg b = l → ColexLT b a → b ∈ S) :
    S.ncard ≤ mc V l ∧ S = {m | Seg l S.ncard m} := by
  have h1 : S.ncard ≤ mc V l := by
    rw [← ncard_inVars l V le_rfl]
    exact Set.ncard_le_ncard (fun a ha ↦ ⟨hS a ha, fun i hi ↦ absurd i.2 (not_lt.2 hi)⟩)
      ((finite_deg l).subset fun m hm ↦ hm.1)
  refine ⟨h1, ?_⟩
  have h2 : S ⊆ {m | Seg l S.ncard m} ∨ {m | Seg l S.ncard m} ⊆ S := by
    by_contra! h
    obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ := And.imp Set.not_subset.1 Set.not_subset.1 h
    rcases colexLT_total (show a ≠ b by rintro rfl; exact hb' ha) with h3 | h3
    · exact ha' (Seg.of_colexLT hb (hS a ha) h3)
    · exact hb' (hinit a ha b hb.deg_eq h3)
  have h3 := ncard_seg h1
  rcases h2 with h2 | h2
  · exact Set.eq_of_subset_of_ncard_le h2 h3.le ((finite_deg l).subset fun m hm ↦ hm.deg_eq)
  · exact (Set.eq_of_subset_of_ncard_le h2 h3.ge ((finite_deg l).subset hS)).symm

lemma dec_add_single {c : Fin V → ℕ} {i : Fin V} (h : 1 ≤ c i) (j : Fin V) :
    dec (c + Pi.single j 1) i = dec c i + Pi.single j 1 := by
  funext t
  by_cases ht : t = i
  · subst ht
    simp only [dec, Function.update_self, Pi.add_apply]
    omega
  · simp only [dec, Function.update_of_ne ht, Pi.add_apply]

lemma deg_add_single (c : Fin V → ℕ) (j : Fin V) : deg (c + Pi.single j 1) = deg c + 1 := by
  simp only [deg, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
    ite_true]

lemma inVars_add_single {l v : ℕ} {c : Fin V → ℕ} (h : InVars l v c) (hv : 0 < v) (hV : 0 < V) :
    InVars (l + 1) v (c + Pi.single ⟨0, hV⟩ 1) := by
  refine ⟨by rw [deg_add_single, h.1], fun i hi ↦ ?_⟩
  have h1 : i ≠ ⟨0, hV⟩ := by
    rintro rfl
    exact absurd hi (not_le.2 hv)
  rw [Pi.add_apply, h.2 i hi, Pi.single_eq_of_ne h1, add_zero]

/-- Every monomial of the smaller segment is a divisor. -/
lemma exists_seg_succ {l s : ℕ} (hs : s ≤ mc V (l + 1)) {c : Fin V → ℕ} (h : Seg l (shad l s) c) :
    ∃ j, Seg (l + 1) s (c + Pi.single j 1) := by
  induction l generalizing s c with
  | zero =>
    have h1 : 1 ≤ s := by
      have := h.1
      simp only [shad] at this
      omega
    rw [Nat.zero_add, Nat.multichoose_one_right] at hs
    have h2 := seg_step (l := 0) (v := s) (a := 0) (by simp) (c + Pi.single ⟨0, by omega⟩ 1)
    rw [Nat.zero_add, Nat.multichoose_one_right, add_zero] at h2
    refine ⟨⟨0, by omega⟩, h2.2 (Or.inl ?_)⟩
    refine inVars_add_single ⟨h.deg_eq, fun i _ ↦ ?_⟩ h1 _
    rw [h.2]
    rfl
  | succ l ih =>
    obtain ⟨v, a, rfl, ha⟩ := exists_step (l + 1) s
    have h0 : shad l a ≤ mc (v + 1) l := by
      cases l with
      | zero => simp [shad]
      | succ l => rw [← le_growth_iff, growth_mc]; exact ha.le
    rw [shad_step ha, seg_step_le h0] at h
    simp only [seg_step ha]
    rcases h with h | ⟨h1, h2, h3⟩
    · rcases Nat.eq_zero_or_pos v with rfl | hv
      · have h1 : deg c = 0 := Finset.sum_eq_zero fun i _ ↦ h.2 i (Nat.zero_le _)
        have := h.1
        omega
      · have hV : 0 < V := by
          by_contra! h4
          obtain rfl : V = 0 := by omega
          have h1 : deg c = 0 := by simp [deg]
          have := h.1
          omega
        exact ⟨⟨0, hV⟩, Or.inl (inVars_add_single h hv hV)⟩
    · obtain ⟨j, hj⟩ := ih (ha.le.trans (mc_mono h1 _)) h3
      refine ⟨j, Or.inr ⟨h1, h2.trans (Nat.le_add_right _ _), ?_⟩⟩
      rwa [dec_add_single h2]

lemma shad_le_mc {l s : ℕ} (hs : s ≤ mc V (l + 1)) : shad l s ≤ mc V l := by
  cases l with
  | zero => simp [shad]
  | succ l => rw [← le_growth_iff, growth_mc]; exact hs

lemma divs_le_mc {l n s : ℕ} (hs : s ≤ mc V (l + n)) : divs l n s ≤ mc V l := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih => exact ih (shad_le_mc hs)

/-- The divisors of an initial segment form an initial segment. -/
lemma seg_divs_iff {l n s : ℕ} (hs : s ≤ mc V (l + n)) (c : Fin V → ℕ) :
    Seg l (divs l n s) c ↔ deg c = l ∧ ∃ a, Seg (l + n) s a ∧ c ≤ a := by
  induction n generalizing s with
  | zero =>
    refine ⟨fun h ↦ ⟨h.deg_eq, c, h, le_rfl⟩, fun ⟨h1, a, h2, h3⟩ ↦ ?_⟩
    have h4 := h2.deg_eq
    have h5 : c = a := funext fun i ↦ (Finset.sum_eq_sum_iff_of_le fun i _ ↦ h3 i).1
      (show deg c = deg a by omega) i (Finset.mem_univ i)
    rwa [h5]
  | succ n ih =>
    rw [divs, ih (shad_le_mc hs)]
    refine and_congr_right fun h0 ↦ ⟨fun ⟨a, h1, h2⟩ ↦ ?_, fun ⟨a, h1, h2⟩ ↦ ?_⟩
    · obtain ⟨j, hj⟩ := exists_seg_succ hs h1
      exact ⟨_, hj, h2.trans fun i ↦ Nat.le_add_right _ _⟩
    · have h3 := h1.deg_eq
      obtain ⟨j, hj⟩ : ∃ j, c j < a j := by
        by_contra! h4
        have : deg a ≤ deg c := Finset.sum_le_sum fun i _ ↦ h4 i
        omega
      refine ⟨dec a j, h1.dec_mem (by omega), fun i ↦ ?_⟩
      by_cases hi : i = j
      · subst hi
        simp only [dec, Function.update_self]
        omega
      · rw [dec, Function.update_of_ne hi]
        exact h2 i

/-- **The numbers `b_l(s)` count divisors.** Let `S` be a nonempty initial segment of the
monomials of degree `m` in colexicographic order. Its members have `b_l(s)` distinct divisors of
degree `l`, where `s` is the number of members. -/
theorem ncard_divisors {m l : ℕ} (hm : 1 ≤ m) (hl : l ≤ m) {S : Set (Fin V → ℕ)} (hne : S.Nonempty)
    (hS : ∀ a ∈ S, ∑ i, a i = m) (hinit : ∀ a ∈ S, ∀ b, ∑ i, b i = m → ColexLT b a → b ∈ S) :
    {c : Fin V → ℕ | ∑ i, c i = l ∧ ∃ a ∈ S, c ≤ a}.ncard = lowCount m l S.ncard := by
  obtain ⟨h1, h2⟩ := eq_seg hS hinit
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [lowCount_eq hm hl ((Set.ncard_pos ((finite_deg _).subset hS)).2 hne), Nat.add_sub_cancel_left]
  rw [← ncard_seg (divs_le_mc h1)]
  congr 1
  ext c
  refine Iff.trans ?_ (seg_divs_iff h1 c).symm
  refine and_congr_right fun _ ↦ exists_congr fun a ↦ and_congr_left fun _ ↦ ?_
  nth_rw 1 [h2]
  rfl

end GorensteinHilbertMinima
