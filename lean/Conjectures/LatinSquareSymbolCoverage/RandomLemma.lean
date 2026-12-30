import Conjectures.LatinSquareSymbolCoverage.Tripartite
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The random square misses many symbols in each fixed rectangle

The lemma of `RECTANGLES.md`, conditional on `BarberKuhnLoOsthusTaylor`.
-/

namespace LatinSquareSymbolCoverage

open Finset Filter

variable {n : ℕ} {m : ℕ} {k : Fin 3} {X Y : Finset (Fin n)}

/-- The marked labels of class `j`: those below `m`. -/
def marked (n m : ℕ) (j : Fin 3) : List (Turn n) :=
  ((List.finRange n).filter fun v => decide (v.val < m)).map fun v => (j, v)

/-- The marked labels of class `k` that no triple yet covers from `X × Y`. -/
def unhit (m : ℕ) (k : Fin 3) (X Y : Finset (Fin n)) (T : Triples n) : Finset (Fin n) :=
  univ.filter fun z => z.val < m ∧ ∀ t ∈ T, t k = z → t (k + 1) ∈ X → t (k + 2) ∉ Y

/-- The labels of `X`, seen as labels of class `j`, that have not been processed. -/
def fresh (P : List (Turn n)) (j : Fin 3) (X : Finset (Fin n)) : Finset (Fin n) :=
  X.filter fun x => (j, x) ∉ P

lemma fresh_mono (P : List (Turn n)) (p : Turn n) (j : Fin 3) (X : Finset (Fin n)) :
    fresh (P ++ [p]) j X ⊆ fresh P j X := fun x hx => by
  obtain ⟨h1, h2⟩ := mem_filter.1 hx
  exact mem_filter.2 ⟨h1, fun h => h2 (List.mem_append_left _ h)⟩

/-- The number of pairs of `X × Y` not yet assigned. -/
def openPairs (P : List (Turn n)) (k : Fin 3) (X Y : Finset (Fin n)) : ℕ :=
  (fresh P (k + 1) X).card * (fresh P (k + 2) Y).card

lemma openPairs_mono (P ts : List (Turn n)) : openPairs (P ++ ts) k X Y ≤ openPairs P k X Y := by
  have : ∀ j (X : Finset (Fin n)), fresh (P ++ ts) j X ⊆ fresh P j X := fun j X x hx => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨h1, fun h => h2 (List.mem_append_left _ h)⟩
  exact Nat.mul_le_mul (card_le_card (this _ _)) (card_le_card (this _ _))

lemma fresh_snoc_same {P : List (Turn n)} {j : Fin 3} {v : Fin n} {X : Finset (Fin n)} :
    fresh (P ++ [(j, v)]) j X = (fresh P j X).erase v := by
  ext x
  simp only [fresh, mem_filter, mem_erase, List.mem_append, List.mem_singleton, Prod.mk.injEq,
    true_and, not_or, ne_eq]
  tauto

lemma fresh_snoc_other {P : List (Turn n)} {i j : Fin 3} (hij : i ≠ j) {v : Fin n}
    {X : Finset (Fin n)} : fresh (P ++ [(j, v)]) i X = fresh P i X := by
  ext x
  simp only [fresh, mem_filter, List.mem_append, List.mem_singleton, Prod.mk.injEq, not_or]
  exact and_congr_right fun _ => and_iff_left fun h => hij h.1

/-- When no turn of class `k` has been played, the unprocessed labels of `X ⊆` class `j ≠ k` are
exactly those still adjacent to a label of another class. -/
lemma filter_nbr_eq_fresh {P : List (Turn n)} {T : Triples n} (h : Inv P T)
    (hP : ∀ p ∈ P, p.1 ≠ k) {i j : Fin 3} {v : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hv : (j, v) ∉ P) (X : Finset (Fin n)) :
    X.filter (fun x => x ∈ nbr T (j, v) i) = fresh P i X := by
  refine filter_congr fun x _ => ⟨fun hx => not_mem_of_mem_nbr h hij hx, fun hx => ?_⟩
  refine mem_nbr.2 fun t ht ⟨e1, e2⟩ => ?_
  obtain ⟨p, hp, e⟩ := h.src t ht
  have hpk := hP p hp
  have h3 : ∀ i j k a : Fin 3, i ≠ j → i ≠ k → j ≠ k → a ≠ k → a = i ∨ a = j := by decide
  rcases h3 i j k p.1 hij hik hjk hpk with h4 | h4
  · apply hx
    rw [h4, e2] at e
    exact (Prod.ext h4 e.symm : p = (i, x)) ▸ hp
  · apply hv
    rw [h4] at e
    have : p.2 = v := e.symm.trans e1
    exact (Prod.ext h4 this : p = (j, v)) ▸ hp

lemma fin3_add (a : Fin 3) :
    a + 1 + 1 = a + 2 ∧ a + 1 + 2 = a ∧ a + 2 + 1 = a ∧ a + 2 + 2 = a + 1 := by
  revert a; decide

/-! ## Before the target class -/

/-- One turn before the target class, in terms of the coupon function. -/
lemma step_before {P : List (Turn n)} {T : Triples n} (h : Inv P T) {j : Fin 3} {v : Fin n}
    (hjk : j ≠ k) (hp : (j, v) ∉ P) (hP : ∀ p ∈ P, p.1 ≠ k) {c D : ℕ} (hD : 0 < D)
    (hPc : P.length ≤ c) (hroom : D + 3 * c + m ≤ n) (hmD : m ≤ D) (h3 : 3 * P.length ≤ n)
    (hX : X.card ≤ m) (hY : Y.card ≤ m) {t : ℝ} (ht : 0 ≤ t) (E : ℕ) :
    avg (mats T (j, v)) (fun M => phi t D E (unhit m k X Y (next T (j, v) M)).card)
      ≤ phi t D (E + (openPairs P k X Y - openPairs (P ++ [(j, v)]) k X Y))
          (unhit m k X Y T).card := by
  have hne := mats_nonempty h hp h3
  have hP0 : (0 : ℝ) < (mats T (j, v)).card := by exact_mod_cast hne.card_pos
  have hdense := dense_turn h (p := (j, v))
  have hdense : Dense (nbr T (j, v) (j + 1)) (nbr T (j, v) (j + 2))
      (Free T (j + 1) (j + 2)) c :=
    ⟨hdense.card, fun x hx S hS h => (hdense.left x hx S hS h).trans hPc,
      fun y hy S hS h => (hdense.right y hy S hS h).trans hPc⟩
  have hsize : ∀ s : Fin 3, s ≠ j → n ≤ (nbr T (j, v) s).card + c := by
    intro s hs
    have h1 := card_nbr h (p := (j, v)) hs
    have h2 := deg3_le h (k := j) (x := v) hp
    change (nbr T (j, v) s).card + deg3 T j v = n at h1
    omega
  have hJ : (unhit m k X Y T).card ≤ D := by
    refine le_trans ?_ hmD
    have : (unhit m k X Y T).card ≤ (range m).card :=
      card_le_card_of_injOn (fun z => z.val)
        (fun z hz => mem_range.2 (mem_filter.1 hz).2.1) (Fin.val_injective.injOn)
    simpa using this
  -- when the turn assigns no pair of `X × Y`
  have idle : (∀ M ∈ mats T (j, v), unhit m k X Y (next T (j, v) M) = unhit m k X Y T) →
      openPairs (P ++ [(j, v)]) k X Y = openPairs P k X Y →
      avg (mats T (j, v)) (fun M => phi t D E (unhit m k X Y (next T (j, v) M)).card)
        ≤ phi t D (E + (openPairs P k X Y - openPairs (P ++ [(j, v)]) k X Y))
            (unhit m k X Y T).card := by
    intro h1 h2
    have h3 : ∀ M ∈ mats T (j, v), phi t D E (unhit m k X Y (next T (j, v) M)).card
        = phi t D E (unhit m k X Y T).card := fun M hM => by rw [h1 M hM]
    rw [avg, sum_congr rfl h3, ← avg, avg_const hne, h2, Nat.sub_self, Nat.add_zero]
  -- membership in the new set of unhit targets
  have hmem : ∀ M : Finset (Fin n × Fin n), ∀ z, z ∈ unhit m k X Y (next T (j, v) M) ↔
      z ∈ unhit m k X Y T ∧ ∀ q ∈ M, tri j v q.1 q.2 k = z → tri j v q.1 q.2 (k + 1) ∈ X →
        tri j v q.1 q.2 (k + 2) ∉ Y := by
    intro M z
    simp only [unhit, mem_filter, mem_univ, true_and, mem_next]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun u hu => h2 u (Or.inl hu)⟩, fun q hq => h2 _ (Or.inr ⟨q, hq, rfl⟩)⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun u hu => ?_⟩
      rcases hu with hu | ⟨q, hq, rfl⟩
      · exact h2 u hu
      · exact h3 q hq
  have hjcases : j = k + 1 ∨ j = k + 2 := by
    rcases fin3_cases k j with h | h | h
    · exact absurd h hjk
    · exact Or.inl h
    · exact Or.inr h
  rcases hjcases with hj | hj
  · -- the label is on the side of `X`
    have e1 : j + 1 = k + 2 := by rw [hj]; exact (fin3_add k).1
    have e2 : j + 2 = k := by rw [hj]; exact (fin3_add k).2.1
    have hk12 : k + 2 ≠ k + 1 := (fin3_ne k).2.2
    have hfy : fresh (P ++ [(j, v)]) (k + 2) Y = fresh P (k + 2) Y :=
      fresh_snoc_other (hj ▸ hk12)
    have htri : ∀ x y : Fin n, tri j v x y k = y ∧ tri j v x y (k + 1) = v ∧
        tri j v x y (k + 2) = x := by
      intro x y
      refine ⟨?_, ?_, ?_⟩
      · rw [← e2, tri_two]
      · rw [← hj, tri_self]
      · rw [← e1, tri_one]
    by_cases hv : v ∈ X
    swap
    · refine idle (fun M _ => ?_) ?_
      · ext z
        rw [hmem]
        refine and_iff_left fun q _ _ h => ?_
        rw [(htri _ _).2.1] at h
        exact absurd h hv
      · have : fresh (P ++ [(j, v)]) (k + 1) X = fresh P (k + 1) X := by
          rw [← hj, fresh_snoc_same, erase_eq_of_notMem]
          exact fun h => hv (mem_filter.1 h).1
        rw [openPairs, openPairs, this, hfy]
    set S := Y.filter (fun y => y ∈ nbr T (j, v) (j + 1)) with hS
    have hSf : S = fresh P (k + 2) Y := by
      rw [hS, e1]
      exact filter_nbr_eq_fresh h hP (hj ▸ hk12) (fin3_ne k).2.1 hjk hp Y
    have hr : openPairs P k X Y - openPairs (P ++ [(j, v)]) k X Y = S.card := by
      have h1 : fresh (P ++ [(j, v)]) (k + 1) X = (fresh P (k + 1) X).erase v := by
        rw [← hj, fresh_snoc_same]
      have h2 : v ∈ fresh P (k + 1) X := mem_filter.2 ⟨hv, hj ▸ hp⟩
      rw [openPairs, openPairs, h1, hfy, card_erase_of_mem h2, hSf, Nat.sub_one_mul]
      have h3 : 0 < (fresh P (k + 1) X).card := card_pos.2 ⟨v, h2⟩
      have h4 := Nat.le_mul_of_pos_left (fresh P (k + 2) Y).card h3
      omega
    rw [hr]
    have hstep : ∀ M ∈ mats T (j, v), unhit m k X Y (next T (j, v) M)
        = unhit m k X Y T \ partners M S := by
      intro M hM
      ext z
      rw [hmem, Finset.mem_sdiff, mem_partners]
      refine and_congr_right fun _ => ⟨fun h1 => ?_, fun h1 q hq h2 _ h3 => h1 ?_⟩
      · rintro ⟨x, hx, hxz⟩
        obtain ⟨hxY, -⟩ := mem_filter.1 hx
        refine h1 (x, z) hxz (htri _ _).1 ?_ ?_
        · rw [(htri _ _).2.1]; exact hv
        · rw [(htri _ _).2.2]; exact hxY
      · rw [(htri _ _).1] at h2
        rw [(htri _ _).2.2] at h3
        exact ⟨q.1, mem_filter.2 ⟨h3, (pm_fst hM hq).1⟩, h2 ▸ hq⟩
    rw [avg, div_le_iff₀ hP0, mul_comm]
    refine le_of_eq_of_le (sum_congr rfl fun M hM => by rw [hstep M hM]) ?_
    have hScard : S.card ≤ m := (card_filter_le _ _).trans hY
    refine sum_phi_partners ht hD S _ _ _ _ E hdense (fun y hy => (mem_filter.1 hy).2) ?_ hJ
    have := hsize (j + 1) (fin3_ne j).1
    change D + 2 * c + S.card ≤ (nbr T (j, v) (j + 1)).card
    omega
  · -- the label is on the side of `Y`
    have e1 : j + 1 = k := by rw [hj]; exact (fin3_add k).2.2.1
    have e2 : j + 2 = k + 1 := by rw [hj]; exact (fin3_add k).2.2.2
    have hk12 : k + 1 ≠ k + 2 := (fin3_ne k).2.2.symm
    have hfx : fresh (P ++ [(j, v)]) (k + 1) X = fresh P (k + 1) X :=
      fresh_snoc_other (hj ▸ hk12)
    have htri : ∀ x y : Fin n, tri j v x y k = x ∧ tri j v x y (k + 1) = y ∧
        tri j v x y (k + 2) = v := by
      intro x y
      refine ⟨?_, ?_, ?_⟩
      · rw [← e1, tri_one]
      · rw [← e2, tri_two]
      · rw [← hj, tri_self]
    by_cases hv : v ∈ Y
    swap
    · refine idle (fun M _ => ?_) ?_
      · ext z
        rw [hmem]
        refine and_iff_left fun q _ _ _ h => ?_
        rw [(htri _ _).2.2] at h
        exact hv h
      · have : fresh (P ++ [(j, v)]) (k + 2) Y = fresh P (k + 2) Y := by
          rw [← hj, fresh_snoc_same, erase_eq_of_notMem]
          exact fun h => hv (mem_filter.1 h).1
        rw [openPairs, openPairs, this, hfx]
    set S := X.filter (fun x => x ∈ nbr T (j, v) (j + 2)) with hS
    have hSf : S = fresh P (k + 1) X := by
      rw [hS, e2]
      exact filter_nbr_eq_fresh h hP (hj ▸ hk12) (fin3_ne k).1 hjk hp X
    have hr : openPairs P k X Y - openPairs (P ++ [(j, v)]) k X Y = S.card := by
      have h1 : fresh (P ++ [(j, v)]) (k + 2) Y = (fresh P (k + 2) Y).erase v := by
        rw [← hj, fresh_snoc_same]
      have h2 : v ∈ fresh P (k + 2) Y := mem_filter.2 ⟨hv, hj ▸ hp⟩
      rw [openPairs, openPairs, h1, hfx, card_erase_of_mem h2, hSf, Nat.mul_sub_one]
      have h3 : 0 < (fresh P (k + 2) Y).card := card_pos.2 ⟨v, h2⟩
      have h4 := Nat.le_mul_of_pos_right (fresh P (k + 1) X).card h3
      omega
    rw [hr]
    have hstep : ∀ M ∈ mats T (j, v), unhit m k X Y (next T (j, v) M)
        = unhit m k X Y T \ partners (M.image Prod.swap) S := by
      intro M hM
      ext z
      have hsw : ∀ a b, (a, b) ∈ M.image Prod.swap ↔ (b, a) ∈ M := fun a b => by
        simp [mem_image]
      rw [hmem, Finset.mem_sdiff, mem_partners]
      refine and_congr_right fun _ => ⟨fun h1 => ?_, fun h1 q hq h2 h3 _ => h1 ?_⟩
      · rintro ⟨y, hy, hyz⟩
        obtain ⟨hyX, -⟩ := mem_filter.1 hy
        refine h1 (z, y) ((hsw _ _).1 hyz) (htri _ _).1 ?_ ?_
        · rw [(htri _ _).2.1]; exact hyX
        · rw [(htri _ _).2.2]; exact hv
      · rw [(htri _ _).1] at h2
        rw [(htri _ _).2.1] at h3
        exact ⟨q.2, mem_filter.2 ⟨h3, (pm_fst hM hq).2⟩, (hsw _ _).2 (h2 ▸ hq)⟩
    rw [avg, div_le_iff₀ hP0, mul_comm]
    refine le_of_eq_of_le (sum_congr rfl fun M hM => by rw [hstep M hM]) ?_
    unfold mats
    rw [sum_pm_swap _ _ _ (fun N => phi t D E (unhit m k X Y T \ partners N S).card),
      ← card_map (s := pm _ _ _) (f := ⟨id, fun _ _ h => h⟩)]
    have hcard : (pm (nbr T (j, v) (j + 1)) (nbr T (j, v) (j + 2))
          (Free T (j + 1) (j + 2))).card
        = (pm (nbr T (j, v) (j + 2)) (nbr T (j, v) (j + 1))
            (fun y x => Free T (j + 1) (j + 2) x y)).card := by
      have h2 := sum_pm_swap (nbr T (j, v) (j + 1)) (nbr T (j, v) (j + 2))
        (Free T (j + 1) (j + 2)) (fun _ => (1 : ℝ))
      rw [sum_const, sum_const, nsmul_one, nsmul_one] at h2
      exact_mod_cast h2
    rw [card_map, hcard]
    have hScard : S.card ≤ m := (card_filter_le _ _).trans hX
    refine sum_phi_partners ht hD S _ _ _ _ E hdense.swap (fun y hy => (mem_filter.1 hy).2) ?_ hJ
    have := hsize (j + 2) (fin3_ne j).2.1
    change D + 2 * c + S.card ≤ (nbr T (j, v) (j + 2)).card
    omega

/-- **The turns before the target class.** -/
lemma run_before {c D : ℕ} (hD : 0 < D) (hroom : D + 3 * c + m ≤ n) (hmD : m ≤ D)
    (hc : 3 * c ≤ n) (hX : X.card ≤ m) (hY : Y.card ≤ m) {t : ℝ} (ht : 0 ≤ t)
    (ts : List (Turn n)) : ∀ (P : List (Turn n)) (T : Triples n) (E : ℕ), Inv P T →
      (P ++ ts).Nodup → (P ++ ts).length ≤ c → (∀ p ∈ P ++ ts, p.1 ≠ k) →
      run ts T (fun U => phi t D E (unhit m k X Y U).card)
        ≤ phi t D (E + (openPairs P k X Y - openPairs (P ++ ts) k X Y))
            (unhit m k X Y T).card := by
  induction ts with
  | nil =>
    intro P T E _ _ _ _
    simp [run]
  | cons p ts ih =>
    intro P T E h hnd hlen hk
    have e : P ++ p :: ts = (P ++ [p]) ++ ts := by simp
    have hp : p ∉ P := fun hp => (List.disjoint_of_nodup_append hnd) hp List.mem_cons_self
    have hPc : P.length ≤ c := by rw [List.length_append] at hlen; omega
    have hsnoc := openPairs_mono (k := k) (X := X) (Y := Y) P [p]
    have htail := openPairs_mono (k := k) (X := X) (Y := Y) (P ++ [p]) ts
    have hne := mats_nonempty h hp (by omega : 3 * P.length ≤ n)
    have hpk := hk p (List.mem_append_right _ List.mem_cons_self)
    rw [e] at hnd hlen hk
    rw [e]
    set E' := E + (openPairs (P ++ [p]) k X Y - openPairs (P ++ [p] ++ ts) k X Y) with hE'
    have h1 : run (p :: ts) T (fun U => phi t D E (unhit m k X Y U).card)
        ≤ avg (mats T p) (fun M => phi t D E' (unhit m k X Y (next T p M)).card) :=
      avg_mono fun M hM => ih _ _ _ (inv_next h hM) hnd hlen hk
    refine h1.trans ?_
    have h2 := step_before (k := k) (X := X) (Y := Y) (m := m) h (j := p.1) (v := p.2) hpk hp
      (fun q hq => hk q (List.mem_append_left _ (List.mem_append_left _ hq))) hD hPc hroom hmD
      (by omega) hX hY ht E'
    refine h2.trans (le_of_eq ?_)
    congr 1
    change E' + (openPairs P k X Y - openPairs (P ++ [p]) k X Y) = _
    omega

/-! ## The target class -/

/-- **The turns of the target class.** Each marked target that is still unhit stays so with
probability at least `p = (1 - v/D)^u`. -/
lemma run_target {c D : ℕ} (hD : 0 < D) (hroom : D + 3 * c + m ≤ n) (hc : 3 * c ≤ n)
    {u v : ℕ} (hu : u ≤ m) (hv : v ≤ D) {t : ℝ} (ht : 0 ≤ t) (zs : List (Fin n)) :
    ∀ (P : List (Turn n)) (T : Triples n), Inv P T →
      (P ++ zs.map fun z => (k, z)).Nodup → (P ++ zs.map fun z => (k, z)).length ≤ c →
      (fresh P (k + 1) X).card ≤ u → (fresh P (k + 2) Y).card ≤ v →
      run (zs.map fun z => (k, z)) T
          (fun U => Real.exp (-t * (zs.toFinset ∩ unhit m k X Y U).card))
        ≤ (1 - (1 - Real.exp (-t)) * (1 - (v : ℝ) / D) ^ u)
            ^ (zs.toFinset ∩ unhit m k X Y T).card := by
  set q : ℝ := (1 - (v : ℝ) / D) ^ u with hq
  set cc : ℝ := 1 - Real.exp (-t) with hcc
  have hq0 : 0 ≤ q := pow_nonneg (coeff_nonneg hv) _
  have hq1 : q ≤ 1 := pow_le_one₀ (coeff_nonneg hv)
    (sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  have hcc0 : 0 ≤ cc := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  have hcc1 : cc ≤ 1 := sub_le_self _ (Real.exp_nonneg _)
  have hbase : 0 ≤ 1 - cc * q := sub_nonneg.2 ((mul_le_mul hcc1 hq1 hq0 zero_le_one).trans_eq (one_mul 1))
  induction zs with
  | nil =>
    intro P T _ _ _ _ _
    simp [run]
  | cons z zs ih =>
    intro P T h hnd hlen hfu hfv
    set p : Turn n := (k, z) with hp
    have e : P ++ (z :: zs).map (fun z => (k, z)) = (P ++ [p]) ++ zs.map fun z => (k, z) := by
      simp [hp]
    have hpP : p ∉ P := fun hpP =>
      (List.disjoint_of_nodup_append hnd) hpP (by simp [hp])
    have hPc : P.length ≤ c := by rw [List.length_append] at hlen; omega
    have hne := mats_nonempty h hpP (by omega : 3 * P.length ≤ n)
    have hP0 : (0 : ℝ) < (mats T p).card := by exact_mod_cast hne.card_pos
    rw [e] at hnd hlen
    have hzs : z ∉ zs := by
      intro hz
      have h1 := (List.nodup_append.1 hnd).2.2 p (List.mem_append_right _
        (List.mem_singleton_self _)) p (List.mem_map.2 ⟨z, hz, rfl⟩)
      exact h1 rfl
    have hfu' : (fresh (P ++ [p]) (k + 1) X).card ≤ u :=
      (card_le_card (fresh_mono _ _ _ _)).trans hfu
    have hfv' : (fresh (P ++ [p]) (k + 2) Y).card ≤ v :=
      (card_le_card (fresh_mono _ _ _ _)).trans hfv
    have htri : ∀ x y : Fin n, tri k z x y k = z ∧ tri k z x y (k + 1) = x ∧
        tri k z x y (k + 2) = y := fun x y => ⟨tri_self _ _ _ _, tri_one _ _ _ _, tri_two _ _ _ _⟩
    have hmem : ∀ M : Finset (Fin n × Fin n), ∀ w, w ∈ unhit m k X Y (next T p M) ↔
        w ∈ unhit m k X Y T ∧ (w = z → ∀ q ∈ M, q.1 ∈ X → q.2 ∉ Y) := by
      intro M w
      simp only [unhit, mem_filter, mem_univ, true_and, mem_next]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, fun u hu => h2 u (Or.inl hu)⟩, fun hwz q' hq' hx => ?_⟩
        have h3 := h2 _ (Or.inr ⟨q', hq', rfl⟩)
        rw [hp] at h3
        rw [(htri _ _).1, (htri _ _).2.1, (htri _ _).2.2] at h3
        exact h3 hwz.symm hx
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, fun t' ht' => ?_⟩
        rcases ht' with ht' | ⟨q', hq', rfl⟩
        · exact h2 t' ht'
        · rw [hp, (htri _ _).1, (htri _ _).2.1, (htri _ _).2.2]
          exact fun hwz hx => h3 hwz.symm q' hq' hx
    have hrest : ∀ M : Finset (Fin n × Fin n), zs.toFinset ∩ unhit m k X Y (next T p M)
        = zs.toFinset ∩ unhit m k X Y T := by
      intro M
      ext w
      rw [mem_inter, mem_inter, hmem]
      exact and_congr_right fun hw => and_iff_left fun hwz =>
        absurd (hwz ▸ List.mem_toFinset.1 hw) hzs
    set N := (zs.toFinset ∩ unhit m k X Y T).card with hN
    -- after the turn of `z` its status is settled
    have hfix : ∀ M ∈ mats T p, run (zs.map fun z => (k, z)) (next T p M)
          (fun U => Real.exp (-t * ((z :: zs).toFinset ∩ unhit m k X Y U).card))
        ≤ (if z ∈ unhit m k X Y (next T p M) then Real.exp (-t) else 1) * (1 - cc * q) ^ N := by
      intro M hM
      set g : ℝ := if z ∈ unhit m k X Y (next T p M) then Real.exp (-t) else 1 with hg
      have hg0 : 0 ≤ g := by rw [hg]; split <;> positivity
      have h1 : run (zs.map fun z => (k, z)) (next T p M)
            (fun U => Real.exp (-t * ((z :: zs).toFinset ∩ unhit m k X Y U).card))
          ≤ run (zs.map fun z => (k, z)) (next T p M)
            (fun U => g * Real.exp (-t * (zs.toFinset ∩ unhit m k X Y U).card)) := by
        refine run_mono (inv_next h hM) hnd fun U _ hsub hnew => le_of_eq ?_
        have hz : z ∈ unhit m k X Y U ↔ z ∈ unhit m k X Y (next T p M) := by
          simp only [unhit, mem_filter, mem_univ, true_and]
          refine and_congr_right fun _ => ⟨fun h1 t' ht' => h1 t' (hsub ht'), fun h1 t' ht' e1 => ?_⟩
          by_cases ht'' : t' ∈ next T p M
          · exact h1 t' ht'' e1
          obtain ⟨p', hp', e2⟩ := hnew t' ht' ht''
          obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hp'
          change t' k = z' at e2
          exact absurd ((e2.symm.trans e1) ▸ hz') hzs
        rw [List.toFinset_cons, hg]
        by_cases hzU : z ∈ unhit m k X Y (next T p M)
        · rw [ite_eq_left hzU, insert_inter_of_mem (hz.2 hzU), card_insert_of_notMem
            (fun h => hzs (List.mem_toFinset.1 (mem_inter.1 h).1)), ← Real.exp_add]
          congr 1; push_cast; ring
        · rw [ite_eq_right hzU, insert_inter_of_notMem (fun h => hzU (hz.1 h)), one_mul]
      rw [run_mul_left] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hg0)
      have h2 := ih _ _ (inv_next h hM) hnd hlen hfu' hfv'
      rwa [hrest] at h2
    change avg (mats T p) (fun M => run (zs.map fun z => (k, z)) (next T p M)
      (fun U => Real.exp (-t * ((z :: zs).toFinset ∩ unhit m k X Y U).card))) ≤ _
    refine (avg_mono hfix).trans ?_
    rw [avg_mul_right, List.toFinset_cons]
    by_cases hzT : z ∈ unhit m k X Y T
    swap
    · have h1 : ∀ M ∈ mats T p,
          (if z ∈ unhit m k X Y (next T p M) then Real.exp (-t) else 1) = 1 := fun M _ =>
        ite_eq_right fun h => hzT ((hmem M z).1 h).1
      rw [avg, sum_congr rfl h1, ← avg, avg_const hne, one_mul, insert_inter_of_notMem hzT]
    rw [insert_inter_of_mem hzT, card_insert_of_notMem
      (fun h => hzs (List.mem_toFinset.1 (mem_inter.1 h).1)), ← hN, pow_succ']
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hbase _)
    -- the probability that the turn of `z` misses it
    have hdense := dense_turn h (p := p)
    have hdense : Dense (nbr T p (k + 1)) (nbr T p (k + 2)) (Free T (k + 1) (k + 2)) c :=
      ⟨hdense.card, fun x hx S hS h => (hdense.left x hx S hS h).trans hPc,
        fun y hy S hS h => (hdense.right y hy S hS h).trans hPc⟩
    set S := X.filter (fun x => x ∈ nbr T p (k + 1)) with hS
    set W := Y.filter (fun y => y ∈ nbr T p (k + 2)) with hW
    have hSu : S.card ≤ u := by
      refine le_trans (card_le_card fun x hx => ?_) hfu
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨h1, not_mem_of_mem_nbr h (p := p) (fin3_ne k).1 h2⟩
    have hWv : W.card ≤ v := by
      refine le_trans (card_le_card fun y hy => ?_) hfv
      obtain ⟨h1, h2⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨h1, not_mem_of_mem_nbr h (p := p) (fin3_ne k).2.1 h2⟩
    have hsize : n ≤ (nbr T p (k + 1)).card + c := by
      have h1 := card_nbr h (p := p) (fin3_ne k).1
      have h2 := deg3_le h (k := k) (x := z) hpP
      change (nbr T p (k + 1)).card + deg3 T k z = n at h1
      omega
    have havoid := le_card_pm_avoid (c := c) (D := D) (w := v) hv hD S _ _ W _ hdense
      (fun x hx => (mem_filter.1 hx).2) (by omega) hWv
    set A := (pm (nbr T p (k + 1)) (nbr T p (k + 2)) (Free T (k + 1) (k + 2))).filter
      (fun M => Disjoint (partners M S) W) with hA
    have hmats : mats T p = pm (nbr T p (k + 1)) (nbr T p (k + 2)) (Free T (k + 1) (k + 2)) := rfl
    have hiff : ∀ M ∈ mats T p, (z ∈ unhit m k X Y (next T p M) ↔ Disjoint (partners M S) W) := by
      intro M hM
      rw [hmem, disjoint_left]
      refine ⟨fun h1 y hy hyW => ?_, fun h1 => ⟨hzT, fun _ q' hq' hx hy => ?_⟩⟩
      · obtain ⟨x, hx, hxy⟩ := mem_partners.1 hy
        exact h1.2 rfl (x, y) hxy (mem_filter.1 hx).1 (mem_filter.1 hyW).1
      · exact h1 (mem_partners.2 ⟨q'.1, mem_filter.2 ⟨hx, (pm_fst hM hq').1⟩, hq'⟩)
          (mem_filter.2 ⟨hy, (pm_fst hM hq').2⟩)
    have hsum : ∑ M ∈ mats T p, (if z ∈ unhit m k X Y (next T p M) then Real.exp (-t) else 1)
        = (mats T p).card - cc * A.card := by
      have h1 : ∀ M ∈ mats T p,
          (if z ∈ unhit m k X Y (next T p M) then Real.exp (-t) else 1)
            = 1 - cc * (if Disjoint (partners M S) W then 1 else 0) := by
        intro M hM
        simp only [hiff M hM, hcc]
        split <;> ring
      rw [sum_congr rfl h1, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, nsmul_one, hA, hmats]
    rw [avg, hsum, div_le_iff₀ hP0]
    have h2 : (mats T p).card * q ≤ (A.card : ℝ) := by
      refine le_trans ?_ havoid
      rw [hmats]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (coeff_nonneg hv)
          (sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hSu)
        (Nat.cast_nonneg _)
    have := mul_le_mul_of_nonneg_left h2 hcc0
    linarith

end LatinSquareSymbolCoverage
