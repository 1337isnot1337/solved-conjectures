import Conjectures.PsEarPurity.CheckFour
import Conjectures.PsEarPurity.CheckThree
import Mathlib.Tactic.FinCases

/-!
# Two families of vectors that are not pure O-sequences
-/

namespace PsEarPurity

open Finset

variable {m : ℕ}

/-- Three monomials can be listed by decreasing values of a function. -/
theorem exists_sorted {d : ℕ} (f : (Fin m → ℕ) → ℕ) {T1 T2 T3 : Fin m → ℕ} (d1 : deg T1 = d)
    (d2 : deg T2 = d) (d3 : deg T3 = d) (h12 : T1 ≠ T2) (h13 : T1 ≠ T3) (h23 : T2 ≠ T3) :
    ∃ S1 S2 S3 : Fin m → ℕ, deg S1 = d ∧ deg S2 = d ∧ deg S3 = d ∧ S1 ≠ S2 ∧ S1 ≠ S3 ∧ S2 ≠ S3 ∧
      f S2 ≤ f S1 ∧ f S3 ≤ f S2 ∧ ∀ j, level [T1, T2, T3] j = level [S1, S2, S3] j := by
  rcases le_total (f T1) (f T2) with a | a <;> rcases le_total (f T1) (f T3) with b | b <;>
    rcases le_total (f T2) (f T3) with c | c
  · exact ⟨T3, T2, T1, d3, d2, d1, h23.symm, h13.symm, h12.symm, c, a,
      level_congr (by simp; tauto)⟩
  · exact ⟨T2, T3, T1, d2, d3, d1, h23, h12.symm, h13.symm, c, b, level_congr (by simp; tauto)⟩
  · exact ⟨T3, T2, T1, d3, d2, d1, h23.symm, h13.symm, h12.symm, c, a,
      level_congr (by simp; tauto)⟩
  · exact ⟨T2, T1, T3, d2, d1, d3, h12.symm, h23, h13, a, b, level_congr (by simp; tauto)⟩
  · exact ⟨T3, T1, T2, d3, d1, d2, h13.symm, h23.symm, h12, b, a, level_congr (by simp; tauto)⟩
  · exact ⟨T3, T1, T2, d3, d1, d2, h13.symm, h23.symm, h12, b, a, level_congr (by simp; tauto)⟩
  · exact ⟨T1, T3, T2, d1, d3, d2, h13, h12, h23.symm, b, c, level_congr (by simp; tauto)⟩
  · exact ⟨T1, T2, T3, d1, d2, d3, h12, h13, h23, a, c, fun _ => rfl⟩

theorem antidiagonalTuple_le {j k : ℕ} (hjk : j ≤ k) :
    ∀ w ∈ List.Nat.antidiagonalTuple m j, ∀ i, w i ≤ k := by
  intro w hw i
  rw [List.Nat.mem_antidiagonalTuple] at hw
  exact ((single_le_sum (fun i _ => Nat.zero_le (w i)) (mem_univ i)).trans hw.le).trans hjk

theorem masks_clip {k : ℕ} {js : List ℕ} (h : ∀ j ∈ js, j ≤ k) (T : Fin m → ℕ) :
    masks js (clip k T) = masks js T :=
  List.map_congr_left fun j hj => mask_clip (antidiagonalTuple_le (h j hj)) T

/-- The number of divisors of degree `j` of `T`, as a function of the exponents cut off at `k`. -/
def lowCount (j : ℕ) (c : Fin m → ℕ) : ℕ :=
  ones (List.Nat.antidiagonalTuple m j).length (mask (List.Nat.antidiagonalTuple m j) c)

theorem card_level_single {j k : ℕ} (hjk : j ≤ k) (T : Fin m → ℕ) :
    #(level [T] j) = lowCount j (clip k T) := by
  rw [lowCount, mask_clip (antidiagonalTuple_le hjk), ones_mask]
  exact card_level_eq_countP [T] j _ fun w => by simp [Pi.le_def]

/-- The divisors of `T` of degree `d - k` correspond to those of degree `k`. -/
theorem card_level_compl {T : Fin m → ℕ} {k e : ℕ} (hT : deg T = e + k) :
    #(level [T] e) = #(level [T] k) := by
  have key : ∀ {a b : ℕ}, deg T = a + b → ∀ v ∈ level [T] a, (T - v) ∈ level [T] b := by
    intro a b hab v hv
    simp only [mem_level, List.mem_singleton, exists_eq_left] at hv ⊢
    have h1 : deg (T - v) + deg v = deg T := by
      rw [deg, deg, deg, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => Nat.sub_add_cancel (hv.2 i)
    exact ⟨by omega, fun i => Nat.sub_le _ _⟩
  have hinv : ∀ {a : ℕ}, ∀ v ∈ level [T] a, T - (T - v) = v := by
    intro a v hv
    simp only [mem_level, List.mem_singleton, exists_eq_left] at hv
    funext i
    exact Nat.sub_sub_self (hv.2 i)
  exact card_nbij' (fun v => T - v) (fun v => T - v) (fun v hv => key hT v hv)
    (fun v hv => key (hT.trans (Nat.add_comm _ _)) v hv) (fun v hv => hinv v hv)
    fun v hv => hinv v hv

/-- Two divisors of the other monomials that do not divide the first add to the count. -/
theorem card_level_add_two {T1 T2 T3 a b : Fin m → ℕ} {j : ℕ} (ha : a ∈ level [T1, T2, T3] j)
    (hb : b ∈ level [T1, T2, T3] j) (hab : a ≠ b) (ha1 : ¬ a ≤ T1) (hb1 : ¬ b ≤ T1) :
    #(level [T1] j) + 2 ≤ #(level [T1, T2, T3] j) := by
  classical
  have h1 : a ∉ level [T1] j := fun h => ha1 (by simpa [mem_level] using (mem_level.1 h).2)
  have h2 : b ∉ level [T1] j := fun h => hb1 (by simpa [mem_level] using (mem_level.1 h).2)
  have h3 : #({a, b} ∪ level [T1] j) = 2 + #(level [T1] j) := by
    rw [card_union_of_disjoint, card_pair hab]
    simp [h1, h2]
  have h4 : {a, b} ∪ level [T1] j ⊆ level [T1, T2, T3] j := by
    intro v hv
    simp only [mem_union, mem_insert, mem_singleton] at hv
    rcases hv with (rfl | rfl) | hv
    · exact ha
    · exact hb
    · rw [mem_level] at hv ⊢
      exact ⟨hv.1, T1, by simp, by simpa using hv.2⟩
  have := card_le_card h4
  omega

/-! ### Four variables -/

theorem mem_four {T1 T2 T3 T : Fin 4 → ℕ} {d : ℕ} (hT : T ∈ [T1, T2, T3]) (hd : deg T = d)
    (h6 : 6 ≤ d) (h2 : #(level [T1, T2, T3] 2) = 9) : (clip 2 T, masks [2] T) ∈ classesFour := by
  have hm : masks [2] (clip 2 T) = masks [2] T := masks_clip (by simp) T
  have h1 : ∃ i, 2 ≤ T i := by
    by_contra hcon
    push Not at hcon
    rw [deg, Fin.sum_univ_four] at hd
    have h0 := hcon 0
    have h1 := hcon 1
    have h2 := hcon 2
    have h3 := hcon 3
    omega
  obtain ⟨i, hi⟩ := h1
  have h3 := lowTwo_masks (js := [2]) (N := fun _ => 9) hT hT (by simpa using h2)
  rw [← hm] at h3
  have h4 := mem_classesFour (fun i => ⟨min (T i) 2, by omega⟩) ⟨i, Fin.ext (min_eq_right hi)⟩ h3
  obtain ⟨x, hx, hxc⟩ := List.mem_map.1 h4
  have h5 := masks_classesFour x hx
  have h7 : x = (clip 2 T, masks [2] T) := by
    refine Prod.ext hxc ?_
    rw [h5, hxc]
    exact hm
  exact h7 ▸ hx

theorem lowCount_two_four : ∀ c : Fin 4 → Fin 3, (∀ v, 1 ≤ (c v).1) →
    lowCount 2 (fun v => (c v).1) = 6 + count (fun v => Nat.ble 2 (c v).1) := by
  decide +kernel

theorem lowCount_three_four : ∀ c : Fin 4 → Fin 4, (∀ v, 1 ≤ (c v).1) →
    count (fun v => Nat.ble 2 (c v).1) = 2 → 10 ≤ lowCount 3 (fun v => (c v).1) ∧
      ((∃ v, (c v).1 = 3) → 11 ≤ lowCount 3 (fun v => (c v).1)) ∧
      ((∀ v, (c v).1 ≠ 3) → ∑ v, (c v).1 = 6) := by
  decide +kernel

theorem exists_other_two : ∀ c : Fin 4 → Fin 3, 2 ≤ count (fun v => Nat.ble 2 (c v).1) →
    ∀ v, ∃ y, y ≠ v ∧ 2 ≤ (c y).1 := by
  decide +kernel

/-- A monomial whose cut off exponents are those of `x^2` is a power of `x`. -/
theorem eq_single_of_clip {T : Fin m → ℕ} {x : Fin m} (h : clip 2 T = Pi.single x 2) :
    T = Pi.single x (deg T) := by
  have h1 : ∀ v, v ≠ x → T v = 0 := fun v hv => by
    have := congrFun h v
    simp only [clip, Pi.single_eq_of_ne hv] at this
    omega
  have h2 : deg T = T x := by
    rw [deg, sum_eq_single x (fun v _ hv => h1 v hv) (by simp)]
  funext v
  rcases eq_or_ne v x with rfl | hv
  · rw [Pi.single_eq_same, h2]
  · rw [Pi.single_eq_of_ne hv, h1 v hv]

/-- A monomial whose cut off exponents are those of `x^2 y` is a power of `x` times `y`. -/
theorem eq_of_clip {T : Fin m → ℕ} {x y : Fin m} (hxy : x ≠ y)
    (h : clip 2 T = Pi.single x 2 + Pi.single y 1) :
    T = Pi.single x (deg T - 1) + Pi.single y 1 := by
  have h1 : ∀ v, v ≠ x → v ≠ y → T v = 0 := fun v hv hv' => by
    have := congrFun h v
    simp only [clip, Pi.add_apply, Pi.single_eq_of_ne hv, Pi.single_eq_of_ne hv'] at this
    omega
  have hy : T y = 1 := by
    have := congrFun h y
    simp only [clip, Pi.add_apply, Pi.single_eq_of_ne hxy.symm, Pi.single_eq_same] at this
    omega
  have h2 : deg T = T x + T y := by
    rw [deg, ← add_sum_erase univ T (mem_univ x),
      sum_eq_single_of_mem y (mem_erase.2 ⟨hxy.symm, mem_univ y⟩)]
    intro v hv hv'
    exact h1 v (ne_of_mem_erase hv) hv'
  funext v
  rcases eq_or_ne v x with rfl | hv
  · rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hxy]
    omega
  · rcases eq_or_ne v y with rfl | hv'
    · rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hv, hy]
    · rw [Pi.add_apply, Pi.single_eq_of_ne hv, Pi.single_eq_of_ne hv', h1 v hv hv']
      rfl

theorem deg_add {ι : Type*} [Fintype ι] (v w : ι → ℕ) : deg (v + w) = deg v + deg w :=
  sum_add_distrib

theorem single_mono {x : Fin m} {a b : ℕ} (h : a ≤ b) :
    (Pi.single x a : Fin m → ℕ) ≤ Pi.single x b := by
  intro v
  rcases eq_or_ne v x with rfl | hv
  · simpa using h
  · simp [hv]

/-- The lower bound for the number of divisors three degrees below the top. -/
theorem four_core {d : ℕ} (hd : 6 ≤ d) {T1 T2 T3 : Fin 4 → ℕ} (d1 : deg T1 = d) (d2 : deg T2 = d)
    (d3 : deg T3 = d) (h12 : T1 ≠ T2) (h13 : T1 ≠ T3) (h23 : T2 ≠ T3)
    (o12 : count (rest (clip 2 T2) nov nov) ≤ count (rest (clip 2 T1) nov nov))
    (o23 : count (rest (clip 2 T3) nov nov) ≤ count (rest (clip 2 T2) nov nov))
    (hq : #(level [T1, T2, T3] 2) = 9) (hN1 : #(level [T1, T2, T3] (d - 1)) = 6)
    (hN2 : #(level [T1, T2, T3] (d - 2)) = 10) :
    12 ≤ #(level [T1, T2, T3] (d - 3)) ∧ (7 ≤ d → 13 ≤ #(level [T1, T2, T3] (d - 3))) := by
  have hc := concl_of_checkRow (d := d - 2) (js := [2]) (N := fun _ => 9) countOK_four le_rfl
    check_four (by omega) (by omega) (by omega) h12 h13 h23 (mem_four (by simp) d1 hd hq)
    (mem_four (by simp) d2 hd hq) (mem_four (by simp) d3 hd hq) o12 o23 (by simpa using hq)
    (by rw [← hN1]; congr 2; omega) hN2
  simp only [conclFour, Bool.and_eq_true, decide_eq_true_iff, Nat.ble_eq, List.any_eq_true,
    List.mem_finRange, true_and, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    beq_eq_false_iff_ne, beq_iff_eq] at hc
  obtain ⟨⟨hfull, hz⟩, x, hx3, y, hy⟩ := hc
  -- all exponents of `T1` are small
  have hpos : ∀ v, 1 ≤ T1 v := fun v => by
    have := hfull v
    simp only [clip] at this
    omega
  have hsmall : ∀ v, T1 v + 4 ≤ d := by
    intro v
    obtain ⟨w, hwv, hw⟩ := exists_other_two (fun i => ⟨min (T1 i) 2, by omega⟩) hz v
    have hw : 2 ≤ T1 w := by
      dsimp only at hw
      omega
    have h0 := hpos 0
    have h1 := hpos 1
    have h2 := hpos 2
    have h3 := hpos 3
    rw [deg, Fin.sum_univ_four] at d1
    fin_cases v <;> fin_cases w <;> simp at hwv hw ⊢ <;> omega
  have e3 := eq_single_of_clip hx3
  rw [d3] at e3
  have hnle : ∀ (u : Fin 4) (a : ℕ) (w : Fin 4 → ℕ), T1 u < a → a ≤ w u → ¬ w ≤ T1 :=
    fun u a w h1 h2 h3 => absurd (h2.trans (h3 u)) (not_le.2 h1)
  have hD2 : #(level [T1] (d - 2)) = 6 + count (fun v => Nat.ble 2 (clip 2 T1 v)) := by
    rw [card_level_compl (k := 2) (by omega), card_level_single le_rfl]
    exact lowCount_two_four (fun i => ⟨min (T1 i) 2, by omega⟩) hfull
  -- two new divisors two degrees below the top, hence exactly two exponents are at least two
  have hz2 : count (fun v => Nat.ble 2 (clip 2 T1 v)) = 2 := by
    have hx1 := hsmall x
    have hmx : (Pi.single x (d - 2) : Fin 4 → ℕ) ∈ level [T1, T2, T3] (d - 2) :=
      mem_level.2 ⟨deg_single _ _, T3, by simp, by rw [e3]; exact single_mono (by omega)⟩
    have hnx : ¬ (Pi.single x (d - 2) : Fin 4 → ℕ) ≤ T1 :=
      hnle x (d - 2) _ (by omega) (by simp)
    have key : #(level [T1] (d - 2)) + 2 ≤ #(level [T1, T2, T3] (d - 2)) := by
      rcases hy with hy | ⟨⟨hxy, hy⟩, -⟩
      · have e2 := eq_single_of_clip hy
        rw [d2] at e2
        have hxy : x ≠ y := by
          rintro rfl
          exact h23 (e2.trans e3.symm)
        have hy1 := hsmall y
        refine card_level_add_two hmx (b := Pi.single y (d - 2)) ?_ (fun h => ?_) hnx
          (hnle y (d - 2) _ (by omega) (by simp))
        · exact mem_level.2 ⟨deg_single _ _, T2, by simp, by rw [e2]; exact single_mono (by omega)⟩
        · have := congrFun h x
          rw [Pi.single_eq_same, Pi.single_eq_of_ne hxy] at this
          omega
      · have hxy : x ≠ y := hxy
        have e2 := eq_of_clip hxy hy
        rw [d2] at e2
        refine card_level_add_two hmx (b := Pi.single x (d - 3) + Pi.single y 1) ?_ (fun h => ?_)
          hnx (hnle x (d - 3) _ (by omega) (by simp))
        · refine mem_level.2 ⟨by rw [deg_add, deg_single, deg_single]; omega, T2, by simp, ?_⟩
          rw [e2]
          exact fun v => Nat.add_le_add_right (single_mono (by omega) v) _
        · have := congrFun h y
          rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hxy.symm,
            Pi.single_eq_of_ne hxy.symm] at this
          omega
    omega
  -- three degrees below the top
  have hD3 : #(level [T1] (d - 3)) = lowCount 3 (clip 3 T1) := by
    rw [card_level_compl (k := 3) (by omega), card_level_single le_rfl]
  have hcount : count (fun v => Nat.ble 2 (clip 3 T1 v)) = 2 := by
    refine (congrArg count (funext fun v => ?_)).trans hz2
    rw [Bool.eq_iff_iff, Nat.ble_eq, Nat.ble_eq]
    exact (by omega : 2 ≤ min (T1 v) 3 ↔ 2 ≤ min (T1 v) 2)
  obtain ⟨f1, f2, f3⟩ := lowCount_three_four (fun i => ⟨min (T1 i) 3, by omega⟩)
    (fun v => by have := hpos v; dsimp only; omega) hcount
  have key : #(level [T1] (d - 3)) + 2 ≤ #(level [T1, T2, T3] (d - 3)) := by
    have hx1 := hsmall x
    have hmx : (Pi.single x (d - 3) : Fin 4 → ℕ) ∈ level [T1, T2, T3] (d - 3) :=
      mem_level.2 ⟨deg_single _ _, T3, by simp, by rw [e3]; exact single_mono (by omega)⟩
    have hnx : ¬ (Pi.single x (d - 3) : Fin 4 → ℕ) ≤ T1 :=
      hnle x (d - 3) _ (by omega) (by simp)
    rcases hy with hy | ⟨⟨hxy, hy⟩, hx⟩
    · have e2 := eq_single_of_clip hy
      rw [d2] at e2
      have hxy : x ≠ y := by
        rintro rfl
        exact h23 (e2.trans e3.symm)
      have hy1 := hsmall y
      refine card_level_add_two hmx (b := Pi.single y (d - 3)) ?_ (fun h => ?_) hnx
        (hnle y (d - 3) _ (by omega) (by simp))
      · exact mem_level.2 ⟨deg_single _ _, T2, by simp, by rw [e2]; exact single_mono (by omega)⟩
      · have := congrFun h x
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hxy] at this
        omega
    · have hxy : x ≠ y := hxy
      have e2 := eq_of_clip hxy hy
      rw [d2] at e2
      have hTx : T1 x = 1 := by
        have := hx.resolve_left fun h => h hz2
        simp only [clip] at this
        omega
      refine card_level_add_two hmx (b := Pi.single x (d - 4) + Pi.single y 1) ?_ (fun h => ?_)
        hnx (hnle x (d - 4) _ (by omega) (by simp))
      · refine mem_level.2 ⟨by rw [deg_add, deg_single, deg_single]; omega, T2, by simp, ?_⟩
        rw [e2]
        exact fun v => Nat.add_le_add_right (single_mono (by omega) v) _
      · have := congrFun h y
        rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hxy.symm,
          Pi.single_eq_of_ne hxy.symm] at this
        omega
  have hD3' : 10 ≤ lowCount 3 (clip 3 T1) := f1
  refine ⟨by omega, fun h7 => ?_⟩
  have h11 : 11 ≤ lowCount 3 (clip 3 T1) := by
    refine f2 ?_
    by_contra hcon
    push Not at hcon
    have h8 := f3 hcon
    have h9 : ∑ v, min (T1 v) 3 = deg T1 := sum_congr rfl fun v _ => by
      have := hcon v
      dsimp only at this
      omega
    dsimp only at h8
    omega
  omega

/-- The four-variable obstruction. No pure O-sequence `(h_0, …, h_d)` with `d ≥ 6` begins with
`h_1 = 4`, `h_2 = 9` and ends with `h_{d-2} = 10`, `h_{d-1} = 6`, `h_d = 3` if `h_{d-3} ≤ 11`, or if
`d ≥ 7` and `h_{d-3} ≤ 12`. -/
theorem not_isPureOSequence_four {d : ℕ} (hd : 6 ≤ d) {h : ℕ → ℤ} (h1 : h 1 = 4) (h2 : h 2 = 9)
    (hc : h (d - 3) ≤ 11 ∨ 7 ≤ d ∧ h (d - 3) ≤ 12) (hb : h (d - 2) = 10) (ha : h (d - 1) = 6)
    (ht : h d = 3) : ¬ IsPureOSequence d h := by
  intro hh
  obtain ⟨T1, T2, T3, d1, d2, d3, h12, h13, h23, hl⟩ := hh.exists_tops (m := 4) (by omega) h1 ht
  obtain ⟨S1, S2, S3, e1, e2, e3, k12, k13, k23, o1, o2, hS⟩ := exists_sorted
    (fun T => count (rest (clip 2 T) nov nov)) d1 d2 d3 h12 h13 h23
  simp only [hS] at hl
  have l2 := hl 2 (by omega)
  have l3 := hl (d - 3) (by omega)
  have lb := hl (d - 2) (by omega)
  have la := hl (d - 1) (by omega)
  rw [h2] at l2
  rw [hb] at lb
  rw [ha] at la
  obtain ⟨g1, g2⟩ := four_core hd e1 e2 e3 k12 k13 k23 o1 o2 (by omega) (by omega) (by omega)
  rcases hc with hc | ⟨h7, hc⟩
  · omega
  · have := g2 h7
    omega

/-! ### Three variables -/

theorem mem_three {T1 T2 T3 T : Fin 3 → ℕ} {d : ℕ} (hT : T ∈ [T1, T2, T3]) (hd : deg T = d)
    (h7 : 7 ≤ d) (hN : ∀ j ∈ [2, 3, 4], #(level [T1, T2, T3] j) = lowNumbers j) :
    (clip 4 T, masks [2, 3, 4] T) ∈ classesThree := by
  have hm : masks [2, 3, 4] (clip 4 T) = masks [2, 3, 4] T := masks_clip (by simp) T
  have h3 := lowTwo_masks hT hT hN
  rw [← hm] at h3
  have h4 := mem_classesThree (fun i => ⟨min (T i) 4, by omega⟩) ?_ h3
  · obtain ⟨x, hx, hxc⟩ := List.mem_map.1 h4
    have h5 := masks_classesThree x hx
    have h7 : x = (clip 4 T, masks [2, 3, 4] T) := by
      refine Prod.ext hxc ?_
      rw [h5, hxc]
      exact hm
    exact h7 ▸ hx
  · by_cases h1 : ∃ i, 4 ≤ T i
    · obtain ⟨i, hi⟩ := h1
      exact Or.inl ⟨i, Fin.ext (min_eq_right hi)⟩
    · right
      push Not at h1
      have h5 : ∑ v, min (T v) 4 = deg T := sum_congr rfl fun v _ => by
        have := h1 v
        omega
      dsimp only
      omega

/-- The three-variable obstruction. No pure O-sequence `(h_0, …, h_d)` with `d ≥ 7` begins with
`h_1, h_2, h_3, h_4 = 3, 6, 7, 8` and ends with `h_{d-2}, h_{d-1}, h_d = 7, 5, 3`. -/
theorem not_isPureOSequence_three {d : ℕ} (hd : 7 ≤ d) {h : ℕ → ℤ} (h1 : h 1 = 3) (h2 : h 2 = 6)
    (h3 : h 3 = 7) (h4 : h 4 = 8) (hb : h (d - 2) = 7) (ha : h (d - 1) = 5) (ht : h d = 3) :
    ¬ IsPureOSequence d h := by
  intro hh
  obtain ⟨T1, T2, T3, d1, d2, d3, h12, h13, h23, hl⟩ := hh.exists_tops (m := 3) (by omega) h1 ht
  obtain ⟨S1, S2, S3, e1, e2, e3, k12, k13, k23, o1, o2, hS⟩ := exists_sorted
    (fun T => count (rest (clip 4 T) nov nov)) d1 d2 d3 h12 h13 h23
  simp only [hS] at hl
  have l2 := hl 2 (by omega)
  have l3 := hl 3 (by omega)
  have l4 := hl 4 (by omega)
  have lb := hl (d - 2) (by omega)
  have la := hl (d - 1) (by omega)
  rw [h2] at l2
  rw [h3] at l3
  rw [h4] at l4
  rw [hb] at lb
  rw [ha] at la
  have hN : ∀ j ∈ [2, 3, 4], #(level [S1, S2, S3] j) = lowNumbers j := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, lowNumbers]
    omega
  have hc := concl_of_checkRow (d := d - 2) (k := 4) countOK_three (by omega) check_three
    (by omega) (by omega) (by omega) k12 k13 k23 (mem_three (by simp) e1 hd hN)
    (mem_three (by simp) e2 hd hN) (mem_three (by simp) e3 hd hN) o1 o2 hN
    (by rw [show d - 2 + 1 = d - 1 by omega]; omega) (by omega)
  exact Bool.false_ne_true hc

end PsEarPurity
