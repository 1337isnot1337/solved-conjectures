import GapConclusion
import LightLabel.Symmetric
import Mathlib.Data.Finset.Sort

/-!
# Gap excesses for finite probability dice

An optional interface to twinheterodox's *One lighter label in Letac’s dice
problem*, commit 7520f4de1644b031ab164fe6f3b81a6daf8699f5. We use the
normalization, symmetry, and gap bounds through LightLabel.Symmetric. A gap
strictly exceeding the first certifies irregularity by itself.
-/

namespace LetacGapExcess.OL

open Finset LightLabel Letac

/-- Consecutive most likely labels, in the coordinates of the input. -/
def Adj (U : Finset ℤ) (x y : ℤ) : Prop :=
  x ∈ U ∧ y ∈ U ∧ x < y ∧ ∀ z ∈ U, x < z → y ≤ z

private theorem indexing (D : Table) :
    ∃ (m : ℕ) (u : ℕ → ℕ), 0 < m ∧ u 0 = 0 ∧ (u m : ℤ) = D.m ∧
      (∀ i j, i < j → j ≤ m → u i < u j) ∧
      (∀ z : ℤ, z ∈ D.U ↔ ∃ i ≤ m, (u i : ℤ) = z) ∧
      (∀ i ≤ m, u (m - i) + u i = u m) := by
  have hc : 1 < D.U.card := one_lt_card.mpr ⟨_, D.zero, _, D.last, by have := D.light; omega⟩
  let m := D.U.card - 1
  have hm : D.U.card = m + 1 := by omega
  let f := D.U.orderEmbOfFin hm
  let u := fun i : ℕ => if h : i ≤ m then (f ⟨i, Nat.lt_succ_of_le h⟩).toNat else 0
  have hf (i : Fin (m + 1)) : f i ∈ D.U := orderEmbOfFin_mem D.U hm i
  have hu (i : ℕ) (h : i ≤ m) : (u i : ℤ) = f ⟨i, Nat.lt_succ_of_le h⟩ := by
    unfold u
    rw [dite_eq_left h, Int.toNat_of_nonneg (D.first _ (hf _))]
  have hs (i j : ℕ) (h : i < j) (hj : j ≤ m) : u i < u j := by
    have ht : f ⟨i, by omega⟩ < f ⟨j, Nat.lt_succ_of_le hj⟩ := f.strictMono (show i < j from h)
    rw [← hu _ (by omega), ← hu _ hj] at ht
    omega
  have hz (z : ℤ) : z ∈ D.U ↔ ∃ i ≤ m, (u i : ℤ) = z := by
    constructor
    · intro h
      have hr : Set.range f = D.U := range_orderEmbOfFin _ hm
      obtain ⟨i, hi⟩ := (show z ∈ Set.range f by rwa [hr])
      exact ⟨i, Nat.le_of_lt_succ i.isLt, (hu _ (Nat.le_of_lt_succ i.isLt)).trans hi⟩
    rintro ⟨i, hi, rfl⟩
    rw [hu _ hi]
    exact hf _
  have hend : (u m : ℤ) = D.m := by
    obtain ⟨i, hi, he⟩ := (hz _).mp D.last
    rcases hi.eq_or_lt with hh | hh
    · rwa [← hh]
    have := D.upper _ ((hz _).mpr ⟨m, le_rfl, rfl⟩)
    have := hs i m hh le_rfl
    omega
  refine ⟨m, u, by omega, ?_, hend, hs, hz, ?_⟩
  · obtain ⟨i, hi, he⟩ := (hz _).mp D.zero
    by_cases h : i = 0
    · subst i; omega
    have := hs 0 i (by omega) hi
    omega
  intro i hi
  let g := fun j : Fin (m + 1) => D.m - f ⟨m - j, by omega⟩
  have hg : g = f := by
    apply orderEmbOfFin_unique hm (fun _ => D.symmetry _ (hf _))
    intro j k hjk
    have hjk' : j.val < k.val := hjk
    exact sub_lt_sub_left (f.strictMono (show m - k.val < m - j.val by omega)) _
  have hsym := congrFun hg ⟨i, Nat.lt_succ_of_le hi⟩
  change D.m - f ⟨m - i, _⟩ = f ⟨i, Nat.lt_succ_of_le hi⟩ at hsym
  rw [← hu _ (Nat.sub_le _ _), ← hu _ hi] at hsym
  omega

private theorem oriented (D : Table) (ho : D.m ≤ 2 * D.t)
    {r x y : ℤ} (hr : Adj D.U 0 r) (hg : Adj D.U x y) (h : r < y - x)
    (q : ℕ) (hq : ∀ i ≤ q, (i : ℤ) * r ∈ D.U) :
    ∃ S : Setup, q ≤ S.p ∧ (S.r : ℤ) = r ∧ (S.u S.m : ℤ) = D.m ∧
      (∀ z : ℤ, z ∈ D.U ↔ ∃ i ≤ S.m, (S.u i : ℤ) = z) ∧
      (∀ v w, Adj D.U v w → S.Gap (w - v).toNat) ∧
      S.a = D.a ∧ (S.t : ℤ) = D.t ∧ S.b = D.b := by
  obtain ⟨m, u, hm, hu, hend, hs, hz, hsym⟩ := indexing D
  have mem (i : ℕ) (hi : i ≤ m) : (u i : ℤ) ∈ D.U := (hz _).mpr ⟨i, hi, rfl⟩
  have adj (i : ℕ) (hi : i < m) : Adj D.U (u i) (u (i + 1)) := by
    refine ⟨mem i hi.le, mem _ hi, by exact_mod_cast hs i (i + 1) (by omega) hi, ?_⟩
    intro z hzu hzi
    obtain ⟨j, hj, rfl⟩ := (hz z).mp hzu
    rcases lt_trichotomy j (i + 1) with hji | hji | hji
    · by_cases hji' : j = i
      · subst j; omega
      have := hs j i (by omega) hi.le
      omega
    · subst j; exact le_rfl
    exact_mod_cast (hs (i + 1) j hji hj).le
  have locate {v w : ℤ} (ha : Adj D.U v w) :
      ∃ i < m, (u i : ℤ) = v ∧ (u (i + 1) : ℤ) = w := by
    obtain ⟨i, hi, rfl⟩ := (hz _).mp ha.1
    obtain ⟨j, hj, rfl⟩ := (hz _).mp ha.2.1
    have hlt := ha.2.2.1
    have hij : i < j := by
      by_contra! he
      rcases he.eq_or_lt with he | he
      · subst j; omega
      have := hs j i he hi
      omega
    have hi' : i < m := by omega
    have ha' := adj i hi'
    exact ⟨i, hi', rfl, le_antisymm (ha'.2.2.2 _ ha.2.1 hlt)
      (ha.2.2.2 _ ha'.2.1 ha'.2.2.1)⟩
  have hr0 := hr.2.2.1
  have hr1 : (u 1 : ℤ) = r := by
    have ha := adj 0 hm
    rw [hu, Nat.cast_zero] at ha
    exact le_antisymm (ha.2.2.2 _ hr.2.1 hr0) (hr.2.2.2 _ ha.2.1 ha.2.2.1)
  have last := adj (m - 1) (by omega)
  rw [Nat.sub_add_cancel hm, hend] at last
  have hmin (i : ℕ) (hi : i < m) : u i + u 1 ≤ u (i + 1) := by
    have := (gap_bounds (D.dice D.symmetry) r (u (m - 1)) _ _ hr last (adj i hi)).2.1
    omega
  obtain ⟨k, hk, hkx, hky⟩ := locate hg
  have he : ∃ i, i < m ∧ u i + u 1 < u (i + 1) := ⟨k, hk, by omega⟩
  let p := Nat.find he
  have hp : p < m ∧ u p + u 1 < u (p + 1) := Nat.find_spec he
  have hp0 : 0 < p := by
    by_contra! hn
    simp [show p = 0 by omega, hu] at hp
  have hrun (i : ℕ) (hi : i ≤ p) : u i = i * u 1 := by
    induction i with
    | zero => simp [hu]
    | succ i ih =>
      rw [Nat.succ_mul, ← ih (by omega)]
      have hh := hmin i (by omega)
      by_contra hh'
      have : p ≤ i := Nat.find_min' he ⟨by omega, by omega⟩
      omega
  have later (i : ℕ) (hi : p < i) (him : i ≤ m) : i * u 1 < u i := by
    induction i, hi using Nat.le_induction with
    | base =>
      rw [Nat.succ_mul, ← hrun p le_rfl]
      exact hp.2
    | succ i _ ih =>
      rw [Nat.succ_mul]
      exact lt_of_lt_of_le (Nat.add_lt_add_right (ih (by omega)) _) (hmin i him)
  have hlater (i : ℕ) (hi : p < i) (him : i ≤ m) : (p + 1) * u 1 < u i :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hi) (later i hi him)
  have hrun' : p < m - p := by
    by_contra! hle
    have hmirror := hsym p hp.1.le
    rw [hrun _ hle, hrun p le_rfl, ← Nat.add_mul, Nat.sub_add_cancel hp.1.le] at hmirror
    exact (later m hp.1 le_rfl).ne hmirror
  have ht : p * u 1 < D.t.toNat := by
    have hmirror := hsym p hp.1.le
    have hh := hlater (m - p) hrun' (Nat.sub_le _ _)
    rw [hrun p le_rfl] at hmirror
    rw [Nat.succ_mul] at hh
    omega
  have hq' : q ≤ p := by
    by_contra! hq'
    obtain ⟨i, hi, he'⟩ := (hz _).mp (hq (p + 1) hq')
    rw [← hr1, ← Nat.cast_mul, Nat.cast_inj] at he'
    rcases lt_or_ge p i with hi' | hi'
    · exact (hlater _ hi' hi).ne he'.symm
    rw [hrun i hi'] at he'
    have := Nat.mul_lt_mul_of_pos_right (show i < p + 1 by omega) (show 0 < u 1 by omega)
    omega
  have hconv (n : ℤ) : LetacGapExcess.Binary
      ((∑ i ∈ range (m + 1), D.b (n - u i)) + D.a * D.b (n - D.t.toNat)) := by
    have heq : D.U = (range (m + 1)).image (fun i => (u i : ℤ)) := by
      ext z
      simp [hz]
    have hv := D.binary n
    rw [total, heq, sum_image, ← Int.toNat_of_nonneg D.light.1.le] at hv
    · exact hv
    intro i hi j hj he'
    have := mem_range.mp hi
    have := mem_range.mp hj
    change (u i : ℤ) = u j at he'
    rcases lt_trichotomy i j with hij | hij | hij
    · have := hs i j hij (by omega)
      omega
    · exact hij
    have := hs j i hij (by omega)
    omega
  let S : Setup := ⟨m, p, u 1, D.t.toNat, u, D.b, D.a, hp0, hp.1.le, by omega, ht,
    hmin, hrun, hlater, hsym, D.wt.1, D.wt.2, by
      rw [two_mul]
      exact integral_not_half D.integral,
    D.start, D.neg, fun n => (D.bounds n).1, fun n => (D.bounds n).2, hconv⟩
  refine ⟨S, hq', hr1, hend, hz, ?_, rfl, Int.toNat_of_nonneg D.light.1.le, rfl⟩
  intro v w ha
  obtain ⟨i, hi, hv, hw⟩ := locate ha
  refine ⟨i, hi, ?_⟩
  change u (i + 1) = u i + (w - v).toNat
  have := ha.2.2.1
  omega

private theorem shift_adj (A : Die) {x y : ℤ} (h : Adj A.units x y) :
    Adj (shift A A.units) (x - low A) (y - low A) := by
  refine ⟨mem_image_of_mem _ h.1, mem_image_of_mem _ h.2.1,
    sub_lt_sub_right h.2.2.1 _, ?_⟩
  intro z hz hzx
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
  exact sub_le_sub_right (h.2.2.2 _ hw (by omega)) _

/-- The most likely labels retain their original offsets from the minimum.
If reflection was needed, the lighter offset and the partner series are
both reversed. The weights use the normalization of LightLabel. -/
structure Coordinates (A B : Die) (t r : ℤ) (q : ℕ) (S : Setup) : Prop where
  units : ∀ z : ℤ, z ∈ A.units ↔ ∃ i ≤ S.m, low A + S.u i = z
  gaps : ∀ v w, Adj A.units v w → S.Gap (w - v).toNat
  span : (S.u S.m : ℤ) = width A
  first : (S.r : ℤ) = r
  run_le : q ≤ S.p
  weight : S.a = A.weight t
  oriented : width A ≤ 2 * (S.t : ℤ)
  series : ((S.t : ℤ) = t - low A ∧ S.b = B.series) ∨
    ((S.t : ℤ) = A.labels.max' A.nonempty - t ∧ S.b = fun j => B.series (width B - j))

/-- Any gap longer than the first suffices to obtain the full normalized
setup for the gap restrictions. The integer origins of the dice are arbitrary. -/
theorem exists_setup {A B : Die} {t : ℤ} (ht : A.light = {t}) (h : uniform A B)
    {r x y : ℤ} (hr : Adj A.units (low A) (low A + r)) (hg : Adj A.units x y)
    (hl : r < y - x) (q : ℕ) (hq : ∀ i ≤ q, low A + (i : ℤ) * r ∈ A.units) :
    ∃ S : Setup, Coordinates A B t r q S := by
  let D := normalize h ht
  obtain ⟨E, hu, hm, ha, ho, hseries⟩ :
      ∃ E : Table, E.U = shift A A.units ∧ E.m = width A ∧ E.a = A.weight t ∧
        E.m ≤ 2 * E.t ∧ ((E.t = t - low A ∧ E.b = B.series) ∨
          (E.t = A.labels.max' A.nonempty - t ∧ E.b = fun j => B.series (width B - j))) := by
    by_cases hor : D.m ≤ 2 * D.t
    · exact ⟨D, rfl, rfl, rfl, hor, Or.inl ⟨rfl, rfl⟩⟩
    have hflip : D.flip.U = D.U := by
      ext i
      rw [D.flipped]
      exact ⟨fun hi => by simpa using D.symmetry _ hi, D.symmetry _⟩
    refine ⟨D.flip, hflip, rfl, rfl, ?_, Or.inr ⟨?_, rfl⟩⟩
    · change D.m ≤ 2 * (D.m - D.t)
      omega
    change width A - (t - low A) = _
    unfold LightLabel.width
    omega
  have hr' : Adj E.U 0 r := by rw [hu]; simpa using shift_adj A hr
  have hg' : Adj E.U (x - low A) (y - low A) := by rw [hu]; exact shift_adj A hg
  have hq' (i : ℕ) (hi : i ≤ q) : (i : ℤ) * r ∈ E.U := by
    rw [hu]
    exact mem_image.mpr ⟨_, hq _ hi, by omega⟩
  obtain ⟨S, hp, hs, hspan, hz, hadj, hweight, ht', hb⟩ :=
    oriented E ho hr' hg' (by omega) q hq'
  refine ⟨S, ?_, ?_, hspan.trans hm, hs, hp, hweight.trans ha, by omega, ?_⟩
  · intro z
    have hmem : z ∈ A.units ↔ z - low A ∈ E.U := by
      rw [hu]
      refine ⟨mem_image_of_mem _, fun he => ?_⟩
      obtain ⟨v, hv, hvz⟩ := mem_image.mp he
      rwa [show z = v by omega]
    rw [hmem, hz]
    exact exists_congr fun i => and_congr_right fun _ => by omega
  · intro v w had
    have hh := hadj (v - low A) (w - low A) (by rw [hu]; exact shift_adj A had)
    rwa [show w - low A - (v - low A) = w - v by omega] at hh
  rw [ht', hb]
  exact hseries

/-- For a uniform sum and a single lighter label on the first die, let r be
the first gap in the most likely labels. If the multiples 0 through q of r
occur from the left endpoint, every larger gap has excess whose reduced
numerator with respect to r exceeds q. No orientation assumption is needed. -/
theorem gap_excess {A B : Die} {t : ℤ} (ht : A.light = {t}) (h : uniform A B)
    {r x y : ℤ} (hr : Adj A.units (low A) (low A + r)) (hg : Adj A.units x y)
    (hl : r < y - x) (q : ℕ) (hq : ∀ i ≤ q, low A + (i : ℤ) * r ∈ A.units) :
    q < (y - x - r).toNat / Nat.gcd (y - x - r).toNat r.toNat := by
  obtain ⟨S, c⟩ := exists_setup ht h hr hg hl q hq
  have hfirst := c.first
  have he : (y - x - r).toNat ∈ S.D := by
    apply S.excess_of_gap
    rw [show S.r + (y - x - r).toNat = (y - x).toNat by omega]
    exact c.gaps _ _ hg
  rw [show r.toNat = S.r by omega]
  exact lt_of_le_of_lt c.run_le (S.gcd_bound _ he (by omega))

/-- A gap one larger than the first is impossible. -/
theorem no_successor {A B : Die} {t : ℤ} (ht : A.light = {t}) (h : uniform A B)
    {r x y : ℤ} (hr : Adj A.units (low A) (low A + r)) (hg : Adj A.units x y) :
    y - x ≠ r + 1 := by
  intro he
  have hh := gap_excess ht h hr hg (by omega) 1 (by
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simpa using hr.1
    · simpa using hr.2.1)
  exact hh.not_ge ((Nat.div_le_self _ _).trans (by omega))

end LetacGapExcess.OL
