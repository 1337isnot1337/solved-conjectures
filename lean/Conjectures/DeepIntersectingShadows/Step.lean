import Conjectures.DeepIntersectingShadows.Shift
import Conjectures.DeepIntersectingShadows.Binom
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic

/-!
# Eliminating the last coordinate

A family of subsets of `range m` stands for the family of all subsets of a larger ground set whose
trace on `range m` belongs to it. `wt a k N s` is the number of ways to extend a trace of size `s`
by `N` further points to size `a`, minus the number of ways to extend it to size `a + k`.
-/

open Finset

namespace DeepIntersectingShadows

/-- The contribution of a trace of size `s` with `N` free points. -/
def wt (a k N s : ℕ) : ℤ := ch N (a - s) - ch N (a + k - s)

lemma wt_succ (a k N s : ℕ) : wt a k (N + 1) s = wt a k N s + wt a k N (s + 1) := by
  rw [wt, wt, wt, ch_succ, ch_succ]
  push_cast
  rw [show (a : ℤ) - (s + 1) = a - s - 1 by ring, show (a : ℤ) + k - (s + 1) = a + k - s - 1 by ring]
  ring

/-- The score of a family of traces with `N` free points. -/
def W (a k N : ℕ) (T : Finset (Finset ℕ)) : ℤ := ∑ X ∈ T, wt a k N #X

/-- The members that avoid `m`. -/
def low (m : ℕ) (T : Finset (Finset ℕ)) : Finset (Finset ℕ) := T.filter fun X => m ∉ X

/-- The pivotal traces: absent without `m` and present with `m`. -/
def piv (m : ℕ) (T : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  (range m).powerset.filter fun X => X ∉ T ∧ insert m X ∈ T

lemma mem_low {m : ℕ} {T : Finset (Finset ℕ)} {X : Finset ℕ} : X ∈ low m T ↔ X ∈ T ∧ m ∉ X :=
  mem_filter

lemma mem_piv {m : ℕ} {T : Finset (Finset ℕ)} {X : Finset ℕ} :
    X ∈ piv m T ↔ X ⊆ range m ∧ X ∉ T ∧ insert m X ∈ T := by rw [piv, mem_filter, mem_powerset]

lemma notMem_of_subset_range {m : ℕ} {X : Finset ℕ} (h : X ⊆ range m) : m ∉ X := fun hh => by
  simpa using h hh

lemma low_subset {t m : ℕ} {T : Finset (Finset ℕ)} (hT : Adm t (range (m + 1)) T) {X : Finset ℕ}
    (hX : X ∈ low m T) : X ⊆ range m := by
  rw [mem_low] at hX
  intro x hx
  have := hT.sub _ hX.1 hx
  rw [mem_range] at this ⊢
  have : x ≠ m := fun h => hX.2 (h ▸ hx)
  omega

lemma disjoint_low_piv (m : ℕ) (T : Finset (Finset ℕ)) : Disjoint (low m T) (piv m T) :=
  disjoint_left.2 fun _ h1 h2 => (mem_piv.1 h2).2.1 (mem_low.1 h1).1

/-- A sum over the family splits according to the last coordinate. -/
lemma sum_split {t m : ℕ} {T : Finset (Finset ℕ)} (hT : Adm t (range (m + 1)) T)
    {M : Type*} [AddCommMonoid M] (f : Finset ℕ → M) :
    ∑ X ∈ T, f X = ∑ X ∈ low m T, f X +
      (∑ X ∈ low m T, f (insert m X) + ∑ X ∈ piv m T, f (insert m X)) := by
  rw [← sum_union (disjoint_low_piv m T), ← sum_filter_add_sum_filter_not T (fun X => m ∉ X) f]
  congr 1
  symm
  refine sum_nbij' (fun X => insert m X) (fun X => X.erase m) ?_ ?_ ?_ ?_ ?_
  · intro X hX
    rw [mem_union] at hX
    rw [mem_filter]
    refine ⟨?_, by simp⟩
    rcases hX with hX | hX
    · refine hT.up _ (mem_low.1 hX).1 _ (subset_insert _ _) ?_
      exact insert_subset (by simp) ((low_subset hT hX).trans (range_mono (by omega)))
    · exact (mem_piv.1 hX).2.2
  · intro X hX
    rw [mem_filter, not_not] at hX
    rw [mem_union, mem_low, mem_piv, insert_erase hX.2]
    by_cases h : X.erase m ∈ T
    · exact Or.inl ⟨h, by simp⟩
    · refine Or.inr ⟨fun x hx => ?_, h, hX.1⟩
      have := hT.sub _ hX.1 (mem_erase.1 hx).2
      have := (mem_erase.1 hx).1
      simp only [mem_range] at *
      omega
  · intro X hX
    have : m ∉ X := by
      rcases mem_union.1 hX with hX | hX
      · exact (mem_low.1 hX).2
      · exact notMem_of_subset_range (mem_piv.1 hX).1
    exact erase_insert this
  · intro X hX
    rw [mem_filter, not_not] at hX
    exact insert_erase hX.2
  · intro X _; rfl

/-- The gain from making a pivotal trace of size `s` present, or from dropping it. -/
def gam (a k N s : ℕ) (b : Bool) : ℤ := if b then wt a k N s else -wt a k N (s + 1)

/-- The number of changes on level `a` caused by the same two edits. -/
def lam (a N s : ℕ) (b : Bool) : ℤ := if b then ch N (a - s) else ch N (a - s - 1)

/-- The edited family: the pivotal traces with `c X = true` are made present. -/
def edit (m : ℕ) (T : Finset (Finset ℕ)) (c : Finset ℕ → Bool) : Finset (Finset ℕ) :=
  low m T ∪ (piv m T).filter fun X => c X

lemma sum_edit (m : ℕ) (T : Finset (Finset ℕ)) (c : Finset ℕ → Bool)
    {M : Type*} [AddCommMonoid M] (f : Finset ℕ → M) :
    ∑ X ∈ edit m T c, f X = ∑ X ∈ low m T, f X + ∑ X ∈ (piv m T).filter (fun X => c X), f X := by
  rw [edit, sum_union]
  exact disjoint_of_subset_right (filter_subset _ _) (disjoint_low_piv m T)

lemma W_edit {t m a k N : ℕ} {T : Finset (Finset ℕ)} (hT : Adm t (range (m + 1)) T)
    (c : Finset ℕ → Bool) :
    W a k (N + 1) (edit m T c) = W a k N T + ∑ X ∈ piv m T, gam a k N #X (c X) := by
  have h1 : ∀ X ∈ low m T, wt a k N #(insert m X) = wt a k N (#X + 1) := fun X hX => by
    rw [card_insert_of_notMem (mem_low.1 hX).2]
  have h2 : ∀ X ∈ piv m T, wt a k N #(insert m X) = wt a k N (#X + 1) := fun X hX => by
    rw [card_insert_of_notMem (notMem_of_subset_range (mem_piv.1 hX).1)]
  rw [W, W, sum_edit, sum_split hT, sum_congr rfl h1, sum_congr rfl h2, sum_filter]
  simp_rw [wt_succ]
  rw [sum_add_distrib, add_assoc, add_assoc, add_assoc, ← sum_add_distrib]
  congr 2
  refine sum_congr rfl fun X _ => ?_
  rw [gam]
  split_ifs <;> ring

/-- Replacing the last coordinate by a smaller one stays inside the family. -/
def Last (m : ℕ) (T : Finset (Finset ℕ)) : Prop :=
  ∀ X ∈ T, m ∈ X → ∀ p < m, p ∉ X → sw p m X ∈ T

lemma Shifted.last {T : Finset (Finset ℕ)} (h : Shifted T) (m : ℕ) : Last m T :=
  fun X hX hm p hp hpX => h X hX p m hp hm hpX

/-- Two pivotal traces that meet in too few points cover the remaining coordinates. -/
lemma conflict {t m : ℕ} {T : Finset (Finset ℕ)} (hT : Adm t (range (m + 1)) T) (hs : Last m T)
    {X Y : Finset ℕ} (hX : X ∈ piv m T) (hY : Y ∈ piv m T) (h : #(X ∩ Y) < t) :
    X ∪ Y = range m ∧ #(X ∩ Y) + 1 = t := by
  rw [mem_piv] at hX hY
  have hmX := notMem_of_subset_range hX.1
  have hmY := notMem_of_subset_range hY.1
  have h1 := hT.int _ hX.2.2 _ hY.2.2
  rw [← insert_inter_distrib, card_insert_of_notMem (by simp [hmX])] at h1
  refine ⟨Subset.antisymm (union_subset hX.1 hY.1) fun p hp => ?_, by omega⟩
  by_contra hpp
  rw [mem_union, not_or] at hpp
  have hpm : p < m := mem_range.1 hp
  have h2 := hs _ hX.2.2 (mem_insert_self _ _) p hpm (by simp [hpp.1, hpm.ne])
  have h3 := hT.int _ h2 _ hY.2.2
  rw [sw_eq_insert (mem_insert_self _ _) (by simp [hpp.1, hpm.ne]), erase_insert hmX] at h3
  have : insert p X ∩ insert m Y = X ∩ Y := by
    ext x
    simp only [mem_inter, mem_insert]
    constructor
    · rintro ⟨rfl | hx, rfl | hy⟩
      · exact absurd rfl hpm.ne
      · exact absurd hy hpp.2
      · exact absurd hx hmX
      · exact ⟨hx, hy⟩
    · rintro ⟨hx, hy⟩; exact ⟨Or.inr hx, Or.inr hy⟩
  rw [this] at h3
  omega

lemma conflict_card {t m : ℕ} {T : Finset (Finset ℕ)} (hT : Adm t (range (m + 1)) T)
    (hs : Last m T) {X Y : Finset ℕ} (hX : X ∈ piv m T) (hY : Y ∈ piv m T) (h : #(X ∩ Y) < t) :
    #X + #Y + 1 = m + t := by
  obtain ⟨h1, h2⟩ := conflict hT hs hX hY h
  have := card_union_add_card_inter X Y
  rw [h1, card_range] at this
  omega

/-- If the traces made present do not conflict, the edited family is admissible. -/
lemma adm_edit {t m : ℕ} {T : Finset (Finset ℕ)} (hT : Adm t (range (m + 1)) T) (hs : Last m T)
    {c : Finset ℕ → Bool}
    (hc : ∀ X ∈ piv m T, ∀ Y ∈ piv m T, c X → c Y → t ≤ #(X ∩ Y)) :
    Adm t (range m) (edit m T c) := by
  have key : ∀ X ∈ low m T, ∀ Y ∈ piv m T, t ≤ #(X ∩ Y) := fun X hX Y hY => by
    have h1 := hT.int _ (mem_low.1 hX).1 _ (mem_piv.1 hY).2.2
    rwa [inter_insert_of_notMem (mem_low.1 hX).2] at h1
  refine ⟨fun X hX => ?_, fun X hX Y hXY hY => ?_, fun X hX Y hY => ?_⟩
  · rcases mem_union.1 hX with hX | hX
    · exact low_subset hT hX
    · exact (mem_piv.1 (mem_filter.1 hX).1).1
  · have hmY := notMem_of_subset_range hY
    have hY' : Y ⊆ range (m + 1) := hY.trans (range_mono (by omega))
    rw [edit, mem_union] at hX ⊢
    rcases hX with hX | hX
    · exact Or.inl (mem_low.2 ⟨hT.up _ (mem_low.1 hX).1 _ hXY hY', hmY⟩)
    · rcases eq_or_ne X Y with rfl | hne
      · exact Or.inr hX
      · refine Or.inl (mem_low.2 ⟨?_, hmY⟩)
        obtain ⟨p, hpY, hpX⟩ := exists_of_ssubset (hXY.ssubset_of_ne hne)
        obtain ⟨h1, h2, h3⟩ := mem_piv.1 (mem_filter.1 hX).1
        have hmX := notMem_of_subset_range h1
        have hpm : p < m := mem_range.1 (hY hpY)
        have hp' : p ∉ insert m X := by simp [hpX, hpm.ne]
        have h4 := hs _ h3 (mem_insert_self _ _) p hpm hp'
        rw [sw_eq_insert (mem_insert_self _ _) hp', erase_insert hmX] at h4
        exact hT.up _ h4 _ (insert_subset hpY hXY) hY'
  · rw [edit, mem_union, mem_filter] at hX hY
    rcases hX with hX | hX <;> rcases hY with hY | hY
    · exact hT.int _ (mem_low.1 hX).1 _ (mem_low.1 hY).1
    · exact key _ hX _ hY.1
    · rw [inter_comm]; exact key _ hY _ hX.1
    · exact hc _ hX.1 _ hY.1 hX.2 hY.2

/-- Independent choices on the pairs `{s, σ - s}`. -/
lemma exists_sel (σ : ℕ) (F : ℕ → Bool → ℝ)
    (h : ∀ s, 2 * s < σ → 0 ≤ F s true + F (σ - s) false ∨ 0 ≤ F s false + F (σ - s) true) :
    ∃ sel : ℕ → Bool, (∀ s, s ≤ σ → 2 * s ≠ σ → sel s = !sel (σ - s)) ∧
      0 ≤ ∑ s ∈ range (σ + 1), if 2 * s = σ then 0 else F s (sel s) := by
  classical
  let opt : ℕ → Bool := fun s => decide (0 ≤ F s true + F (σ - s) false)
  let sel : ℕ → Bool := fun s => if 2 * s < σ then opt s else !opt (σ - s)
  have hsel : ∀ s, 2 * s < σ → 0 ≤ F s (sel s) + F (σ - s) (sel (σ - s)) := fun s hs => by
    have e1 : sel s = opt s := by simp only [sel]; rw [ite_eq_left hs]
    have e2 : sel (σ - s) = !opt s := by
      simp only [sel]; rw [ite_eq_right (by omega), show σ - (σ - s) = s by omega]
    rw [e1, e2]
    by_cases h' : 0 ≤ F s true + F (σ - s) false
    · simp [opt, h']
    · simpa [opt, h'] using (h s hs).resolve_left h'
  refine ⟨sel, fun s hs hs' => ?_, ?_⟩
  · simp only [sel]
    by_cases h' : 2 * s < σ
    · rw [ite_eq_left h', ite_eq_right (by omega), show σ - (σ - s) = s by omega, Bool.not_not]
    · rw [ite_eq_right h', ite_eq_left (by omega)]
  · set g : ℕ → ℝ := fun s => if 2 * s = σ then 0 else F s (sel s) with hg
    have h1 : ∑ s ∈ range (σ + 1), g (σ - s) = ∑ s ∈ range (σ + 1), g s := by
      have := sum_range_reflect g (σ + 1)
      rw [← this]
      exact sum_congr rfl fun s _ => by congr 1
    have h2 : 0 ≤ ∑ s ∈ range (σ + 1), (g s + g (σ - s)) := by
      refine sum_nonneg fun s hs => ?_
      have hs : s ≤ σ := by simpa [Nat.lt_succ_iff] using hs
      simp only [hg]
      rcases lt_trichotomy (2 * s) σ with h' | h' | h'
      · rw [ite_eq_right h'.ne, ite_eq_right (by omega)]; exact hsel s h'
      · rw [ite_eq_left h', ite_eq_left (by omega)]; simp
      · rw [ite_eq_right h'.ne', ite_eq_right (by omega), add_comm]
        have := hsel (σ - s) (by omega)
        rwa [show σ - (σ - s) = s by omega] at this
    rw [sum_add_distrib, h1] at h2
    linarith

/-- One step of the elimination. The central pivotal traces are treated by a prescribed rule `P`;
the others are treated by one of two choices for each pair of sizes, with a gain of at least `pen`. -/
theorem exists_edit {t m a k N : ℕ} {T : Finset (Finset ℕ)} (ht : 1 ≤ t)
    (hT : Adm t (range (m + 1)) T) (hs : Last m T) (pen : ℕ → Bool → ℝ)
    (hpen : ∀ s, 2 * s + 1 < m + t → ∀ d d' : ℕ,
      0 ≤ d * ((gam a k N s true : ℝ) - pen s true) +
          d' * ((gam a k N (m + t - 1 - s) false : ℝ) - pen (m + t - 1 - s) false) ∨
      0 ≤ d * ((gam a k N s false : ℝ) - pen s false) +
          d' * ((gam a k N (m + t - 1 - s) true : ℝ) - pen (m + t - 1 - s) true))
    (P : Finset ℕ → Bool)
    (hP : ∀ X ∈ piv m T, ∀ Y ∈ piv m T, 2 * #X + 1 = m + t → 2 * #Y + 1 = m + t → P X → P Y →
      t ≤ #(X ∩ Y)) :
    ∃ c : Finset ℕ → Bool, (∀ X, 2 * #X + 1 = m + t → c X = P X) ∧
      (∀ X Y : Finset ℕ, #X = #Y → 2 * #X + 1 ≠ m + t → c X = c Y) ∧
      Adm t (range m) (edit m T c) ∧
      0 ≤ ∑ X ∈ (piv m T).filter (fun X => ¬ 2 * #X + 1 = m + t),
        ((gam a k N #X (c X) : ℝ) - pen #X (c X)) := by
  obtain ⟨sel, h1, h2⟩ := exists_sel (m + t - 1)
    (fun s b => #((piv m T).filter fun X => #X = s) *
      ((gam a k N s b : ℝ) - pen s b)) (fun s hs' => hpen s (by omega) _ _)
  refine ⟨fun X => if 2 * #X + 1 = m + t then P X else sel #X, fun X hX => by simp [hX],
    fun X Y h h' => by simp only; rw [← h, ite_eq_right h', ite_eq_right h'], adm_edit hT hs fun X hX Y hY hcX hcY => ?_, ?_⟩
  · by_contra hlt
    have hc := conflict_card hT hs hX hY (not_le.1 hlt)
    by_cases h' : 2 * #X + 1 = m + t
    · have h'' : 2 * #Y + 1 = m + t := by omega
      rw [ite_eq_left h'] at hcX
      rw [ite_eq_left h''] at hcY
      exact hlt (hP X hX Y hY h' h'' hcX hcY)
    · rw [ite_eq_right h'] at hcX
      rw [ite_eq_right (by omega)] at hcY
      have := h1 #X (by omega) (by omega)
      rw [show m + t - 1 - #X = #Y by omega, hcX, hcY] at this
      simp at this
  · refine h2.trans_eq ?_
    have hmem : ∀ X ∈ (piv m T).filter (fun X => ¬ 2 * #X + 1 = m + t),
        #X ∈ range (m + t - 1 + 1) := fun X hX => by
      have := card_le_card (mem_piv.1 (mem_filter.1 hX).1).1
      rw [card_range] at this
      rw [mem_range]; omega
    rw [← sum_fiberwise_of_maps_to hmem]
    refine sum_congr rfl fun s _ => ?_
    by_cases h' : 2 * s = m + t - 1
    · rw [ite_eq_left h']
      symm
      apply sum_eq_zero
      intro X hX
      simp only [mem_filter] at hX
      omega
    · rw [ite_eq_right h', ← nsmul_eq_mul, ← sum_const]
      have : (piv m T).filter (fun X => #X = s) = ((piv m T).filter
          (fun X => ¬ 2 * #X + 1 = m + t)).filter (fun X => #X = s) := by
        ext X
        simp only [mem_filter]
        constructor
        · rintro ⟨h3, h4⟩; exact ⟨⟨h3, by omega⟩, h4⟩
        · rintro ⟨⟨h3, _⟩, h4⟩; exact ⟨h3, h4⟩
      rw [this]
      refine sum_congr rfl fun X hX => ?_
      simp only [mem_filter] at hX
      beta_reduce
      rw [ite_eq_right hX.1.2, hX.2]

/-- The central pivotal traces. -/
def mid (t m : ℕ) (T : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  (piv m T).filter fun X => 2 * #X + 1 = m + t

lemma mem_mid {t m : ℕ} {T : Finset (Finset ℕ)} {X : Finset ℕ} :
    X ∈ mid t m T ↔ X ∈ piv m T ∧ 2 * #X + 1 = m + t := mem_filter

/-- One step of the elimination, with the average choice of a point for the central traces. The
function `pen` is a lower bound for the gain that the other traces have to give. -/
theorem exists_edit_avg {t m a k N s : ℕ} {T : Finset (Finset ℕ)} (ht : 1 ≤ t) (hm : 0 < m)
    (hT : Adm t (range (m + 1)) T) (hs : Shifted T) (pen : ℕ → Bool → ℝ)
    (hpen : ∀ s, 2 * s + 1 < m + t → ∀ d d' : ℕ,
      0 ≤ d * ((gam a k N s true : ℝ) - pen s true) +
          d' * ((gam a k N (m + t - 1 - s) false : ℝ) - pen (m + t - 1 - s) false) ∨
      0 ≤ d * ((gam a k N s false : ℝ) - pen s false) +
          d' * ((gam a k N (m + t - 1 - s) true : ℝ) - pen (m + t - 1 - s) true))
    (hms : ∀ X ∈ mid t m T, #X = s) :
    ∃ c : Finset ℕ → Bool, Adm t (range m) (edit m T c) ∧
      (m : ℝ) * (W a k N T - W a k (N + 1) (edit m T c) +
        ∑ X ∈ (piv m T).filter (fun X => ¬ 2 * #X + 1 = m + t), pen #X (c X)) ≤
      #(mid t m T) * (s * wt a k N (s + 1) - (m - s) * wt a k N s) := by
  -- the central gain of the choice given by a point
  have hsum : ∑ p ∈ range m, ∑ X ∈ mid t m T, gam a k N s (decide (p ∉ X)) =
      #(mid t m T) * ((m - s) * wt a k N s - s * wt a k N (s + 1)) := by
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun X hX => ?_
    have hXm : X ⊆ range m := (mem_piv.1 (mem_mid.1 hX).1).1
    have h1 : ∀ p, gam a k N s (decide (p ∉ X)) =
        wt a k N s - (if p ∈ X then wt a k N s + wt a k N (s + 1) else 0) := fun p => by
      rw [gam]; by_cases h : p ∈ X <;> simp [h]
    simp_rw [h1]
    rw [sum_sub_distrib, sum_ite_mem, sum_const, sum_const, inter_eq_right.2 hXm, card_range,
      hms X hX, nsmul_eq_mul, nsmul_eq_mul]
    ring
  obtain ⟨p, hp, hpp⟩ : ∃ p ∈ range m, (#(mid t m T) : ℤ) *
      ((m - s) * wt a k N s - s * wt a k N (s + 1)) ≤
        m * ∑ X ∈ mid t m T, gam a k N s (decide (p ∉ X)) := by
    by_contra hcon
    push Not at hcon
    have h1 := sum_lt_sum_of_nonempty (nonempty_range_iff.2 hm.ne') hcon
    rw [← mul_sum, hsum, sum_const, card_range, nsmul_eq_mul] at h1
    exact lt_irrefl _ h1
  obtain ⟨c, h1, -, h2, h3⟩ := exists_edit ht hT (hs.last m) pen hpen (fun X => decide (p ∉ X))
    (fun X hX Y hY _ _ hpX hpY => by
      by_contra hlt
      have := (conflict hT (hs.last m) hX hY (not_le.1 hlt)).1
      rw [← this, mem_union] at hp
      simp at hpX hpY
      exact hp.elim hpX hpY)
  refine ⟨c, h2, ?_⟩
  have h4 := W_edit (a := a) (k := k) (N := N) hT c
  rw [← sum_filter_add_sum_filter_not _ (fun X => 2 * #X + 1 = m + t)] at h4
  have h5 : ∑ X ∈ (piv m T).filter (fun X => 2 * #X + 1 = m + t), gam a k N #X (c X) =
      ∑ X ∈ mid t m T, gam a k N s (decide (p ∉ X)) := by
    refine sum_congr rfl fun X hX => ?_
    rw [h1 X (mem_filter.1 hX).2, hms X hX]
  rw [h5] at h4
  have h4' : (W a k (N + 1) (edit m T c) : ℝ) = W a k N T +
      ((∑ X ∈ mid t m T, gam a k N s (decide (p ∉ X)) : ℤ) +
        ∑ X ∈ (piv m T).filter (fun X => ¬ 2 * #X + 1 = m + t), (gam a k N #X (c X) : ℝ)) := by
    rw [h4]; push_cast; rfl
  rw [sum_sub_distrib] at h3
  have hpp' : (#(mid t m T) : ℝ) * ((m - s) * wt a k N s - s * wt a k N (s + 1)) ≤
        m * (∑ X ∈ mid t m T, gam a k N s (decide (p ∉ X)) : ℤ) := by exact_mod_cast hpp
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [h4']
  nlinarith [mul_nonneg hm'.le h3]

/-- The inequality between binomial differences that settles two classes of pivotal traces. -/
lemma pair_gain {N k : ℕ} {i j : ℤ} (hij : i < j) (h : i + j = N + 1) {d d' : ℤ} (hd : 0 ≤ d)
    (hd' : 0 ≤ d') :
    0 ≤ d * (ch N j - ch N (j + k)) - d' * (ch N (i - 1) - ch N (i - 1 + k)) ∨
    0 ≤ d' * (ch N i - ch N (i + k)) - d * (ch N (j - 1) - ch N (j - 1 + k)) := by
  have e1 : ch N j = ch N (i - 1) := ch_symm' (by omega)
  have e2 : ch N (j + k) = ch N (i - 1 - k) := ch_symm' (by omega)
  have e3 : ch N (j - 1) = ch N i := ch_symm' (by omega)
  have e4 : ch N (j - 1 + k) = ch N (i - k) := ch_symm' (by omega)
  rw [e1, e2, e3, e4]
  have b0 := ch_nonneg N i
  have b1 := ch_nonneg N (i - 1)
  rcases lt_or_ge (i - 1) 0 with hi | hi
  · left
    rw [ch_of_neg _ hi, ch_of_neg _ (by omega : i - 1 - (k : ℤ) < 0)]
    have := mul_nonneg hd' (ch_nonneg N (i - 1 + k))
    linarith
  by_contra hcon
  push Not at hcon
  obtain ⟨g1, g2⟩ := hcon
  have p0 : 0 < ch N i := ch_pos (by omega) (by omega)
  have p1 : 0 < ch N (i - 1) := ch_pos (by omega) (by omega)
  have l1 := ch_logconcave N (x := i) (y := i - 1 + k) (by omega)
  have l2 := ch_logconcave N (x := i - k) (y := i - 1) (by omega)
  rw [show i - 1 + (k : ℤ) + 1 = i + k by ring] at l1
  rw [show i - 1 + 1 = i by ring, show i - (k : ℤ) - 1 = i - 1 - k by ring] at l2
  have f1 := mul_neg_of_pos_of_neg p0 g1
  have f2 := mul_neg_of_pos_of_neg p1 g2
  have f3 := mul_le_mul_of_nonneg_left l1 hd'
  have f4 := mul_le_mul_of_nonneg_left l2 hd
  linarith

end DeepIntersectingShadows
