import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# Cubes, the Cauchy–Schwarz incidence bound (1) and the interval estimate

A cube in `S` with base `c` and direction set `V` consists of all `c + ∑_{i ∈ I} i` for
`I ⊆ V`; the directions are positive and avoid a forbidden finite set `P`.  We prove (1):
if `S` contains no `j`-cube avoiding `P` then
`I(S;X,Y) ≤ C_{j,|P|} √(|S||X|) |Y|^{1-2^{-j}}`, by induction on `j` with Cauchy–Schwarz,
and deduce the interval estimate `|S| ≤ C H^{1-2^{1-j}}` for `S` in an interval of length `H`.
-/

namespace Erdos866PairwiseSums

open Finset
open scoped Pointwise

/-- `V` is the direction set of a cube with base `c` contained in `S`, directions positive and
outside `P`. -/
def IsCube (S P : Finset ℤ) (c : ℤ) (V : Finset ℤ) : Prop :=
  (∀ v ∈ V, 0 < v ∧ v ∉ P) ∧ ∀ I ⊆ V, c + ∑ i ∈ I, i ∈ S

/-- `S` contains no cube of dimension `j` with directions avoiding `P`. -/
def CubeFree (S P : Finset ℤ) (j : ℕ) : Prop := ∀ c V, V.card = j → ¬ IsCube S P c V

/-- The incidence count `I(S;X,Y) = #{(x,y) ∈ X × Y : x + y ∈ S}`. -/
def inc (S X Y : Finset ℤ) : ℕ := ((X ×ˢ Y).filter (fun q => q.1 + q.2 ∈ S)).card

/-- `U_h = U ∩ (U - h)`. -/
def shiftInter (U : Finset ℤ) (h : ℤ) : Finset ℤ := U.filter (fun z => z + h ∈ U)

lemma inc_eq_sum (S X Y : Finset ℤ) :
    inc S X Y = ∑ x ∈ X, ∑ y ∈ Y, if x + y ∈ S then 1 else 0 := by
  unfold inc
  rw [card_filter, sum_product]

lemma inc_mono {S S' X X' : Finset ℤ} (Y : Finset ℤ) (hS : S' ⊆ S) (hX : X' ⊆ X) :
    inc S' X' Y ≤ inc S X Y := by
  unfold inc
  apply card_le_card
  intro q hq
  rw [mem_filter, mem_product] at hq ⊢
  exact ⟨⟨hX hq.1.1, hq.1.2⟩, hS hq.2⟩

lemma inc_le (S X Y : Finset ℤ) : inc S X Y ≤ S.card * X.card := by
  rw [inc_eq_sum, mul_comm, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro x _
  rw [← card_filter]
  apply card_le_card_of_injOn (fun y => x + y)
  · intro y hy
    exact (mem_filter.1 hy).2
  · intro a _ b _ h
    simpa using h

lemma reindex (X : Finset ℤ) {x : ℤ} (hx : x ∈ X) (g : ℤ → ℕ) :
    ∑ x' ∈ X, g x' = ∑ h ∈ X - X, if x + h ∈ X then g (x + h) else 0 := by
  rw [← sum_filter]
  apply sum_nbij' (fun x' => x' - x) (fun h => x + h)
  · intro a ha
    rw [mem_filter]
    refine ⟨mem_sub.2 ⟨a, ha, x, hx, rfl⟩, ?_⟩
    simpa using ha
  · intro a ha
    exact (mem_filter.1 ha).2
  · intro a _; simp
  · intro a _; simp
  · intro a _; simp

lemma key_identity (S X Y : Finset ℤ) :
    ∑ y ∈ Y, (∑ x ∈ X, if x + y ∈ S then 1 else 0) ^ 2 =
      ∑ h ∈ X - X, inc (shiftInter S h) (shiftInter X h) Y := by
  have step : ∀ y, (∑ x ∈ X, if x + y ∈ S then 1 else 0) ^ 2 =
      ∑ x ∈ X, ∑ h ∈ X - X, (if x + y ∈ S then 1 else 0) *
        (if x + h ∈ X then (if x + h + y ∈ S then 1 else 0) else 0) := by
    intro y
    rw [sq, sum_mul_sum]
    apply sum_congr rfl
    intro x hx
    rw [← mul_sum, ← mul_sum]
    congr 1
    rw [reindex X hx (fun x' => if x' + y ∈ S then 1 else 0)]
  rw [sum_congr rfl (fun y _ => step y)]
  rw [sum_comm]
  rw [sum_congr rfl (fun x _ => sum_comm)]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  rw [inc_eq_sum]
  unfold shiftInter
  rw [sum_filter]
  apply sum_congr rfl
  intro x _
  split_ifs with hxh
  · apply sum_congr rfl
    intro y _
    simp only [mem_filter]
    by_cases h1 : x + y ∈ S <;> by_cases h2 : x + h + y ∈ S <;>
      simp [h1, h2, show x + y + h = x + h + y by ring]
  · simp

lemma sum_card_shift_X (X : Finset ℤ) :
    ∑ h ∈ X - X, (shiftInter X h).card = X.card * X.card := by
  unfold shiftInter
  simp_rw [card_filter]
  rw [sum_comm]
  rw [← smul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro x hx
  rw [card_eq_sum_ones, reindex X hx (fun _ => 1)]

lemma sum_card_shift_S (S X : Finset ℤ) :
    ∑ h ∈ X - X, (shiftInter S h).card ≤ S.card * S.card := by
  unfold shiftInter
  simp_rw [card_filter]
  rw [sum_comm, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro z _
  rw [← card_filter]
  apply card_le_card_of_injOn (fun h => z + h)
  · intro h hh
    exact (mem_filter.1 hh).2
  · intro a _ b _ hab
    simpa using hab

/-- A cube in `S_h` avoiding `P ∪ {|h|}` together with its translate by `h` is a cube in `S`
of one more dimension avoiding `P`. -/
lemma cube_extend {S P : Finset ℤ} {h : ℤ} (h0 : h ≠ 0) (hP : |h| ∉ P) {j : ℕ}
    (hcf : CubeFree S P (j + 1)) : CubeFree (shiftInter S h) (insert |h| P) j := by
  rintro c V hV ⟨hdir, hsub⟩
  have hhV : |h| ∉ V := fun hm => (hdir _ hm).2 (mem_insert_self _ _)
  have hpos : 0 < |h| := abs_pos.2 h0
  apply hcf (if 0 < h then c else c + h) (insert |h| V) (by rw [card_insert_of_notMem hhV, hV])
  refine ⟨?_, ?_⟩
  · intro v hv
    rcases mem_insert.1 hv with rfl | hv
    · exact ⟨hpos, hP⟩
    · exact ⟨(hdir v hv).1, fun hm => (hdir v hv).2 (mem_insert_of_mem hm)⟩
  · intro I hI
    by_cases hm : |h| ∈ I
    · have hI' : I.erase |h| ⊆ V := by
        intro x hx
        rcases mem_insert.1 (hI (mem_of_mem_erase hx)) with h' | h'
        · exact absurd h' (ne_of_mem_erase hx)
        · exact h'
      have hs := hsub _ hI'
      unfold shiftInter at hs
      rw [mem_filter] at hs
      rw [← insert_erase hm, sum_insert (notMem_erase _ _)]
      split_ifs with hh
      · rw [abs_of_pos hh] at hs ⊢
        convert hs.2 using 1; ring
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 hh) h0)] at hs ⊢
        convert hs.1 using 1; ring
    · have hI' : I ⊆ V := by
        intro x hx
        rcases mem_insert.1 (hI hx) with h' | h'
        · exact absurd (h' ▸ hx) hm
        · exact h'
      have hs := hsub _ hI'
      unfold shiftInter at hs
      rw [mem_filter] at hs
      split_ifs with hh
      · exact hs.1
      · convert hs.2 using 1; ring

lemma cubeFree_zero_empty {S P : Finset ℤ} (h : CubeFree S P 0) : S = ∅ := by
  ext z
  simp only [notMem_empty, iff_false]
  intro hz
  apply h z ∅ rfl
  refine ⟨by simp, ?_⟩
  intro I hI
  rw [subset_empty.1 hI]
  simpa using hz

lemma card_good_le (X P : Finset ℤ) :
    ((X - X).filter (fun h => h = 0 ∨ |h| ∈ P)).card ≤ 1 + 2 * P.card := by
  have hsub : (X - X).filter (fun h => h = 0 ∨ |h| ∈ P) ⊆ insert 0 (P ∪ P.image (fun v => -v)) := by
    intro h hh
    rw [mem_filter] at hh
    rcases hh.2 with h0 | hP
    · simp [h0]
    · apply mem_insert_of_mem
      rcases abs_choice h with ha | ha
      · exact mem_union_left _ (ha ▸ hP)
      · exact mem_union_right _ (mem_image.2 ⟨|h|, hP, by rw [ha]; ring⟩)
  calc _ ≤ _ := card_le_card hsub
    _ ≤ 1 + (P ∪ P.image (fun v => -v)).card := by
        rw [add_comm]; exact card_insert_le _ _
    _ ≤ 1 + (P.card + (P.image (fun v => -v)).card) := by
        gcongr; exact card_union_le _ _
    _ ≤ 1 + 2 * P.card := by
        have := card_image_le (s := P) (f := fun v => -v)
        omega

/-- **The incidence bound (1)**: if `S` contains no `j`-cube with directions avoiding `P`, then
`I(S;X,Y) ≪_{j,|P|} √(|S||X|) |Y|^{1-2^{-j}}`. -/
theorem incidence_bound : ∀ j p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ S P X Y : Finset ℤ, P.card ≤ p →
    CubeFree S P j →
    (inc S X Y : ℝ) ≤ C * √((S.card : ℝ) * X.card) * (Y.card : ℝ) ^ (1 - (1 / 2 : ℝ) ^ j) := by
  intro j
  induction j with
  | zero =>
    intro p
    refine ⟨0, le_rfl, ?_⟩
    intro S P X Y _ hcf
    rw [cubeFree_zero_empty hcf]
    simp [inc]
  | succ j ih =>
    intro p
    obtain ⟨C', hC', hb⟩ := ih (p + 1)
    refine ⟨√(1 + 2 * p + C'), Real.sqrt_nonneg _, ?_⟩
    intro S P X Y hP hcf
    set e : ℝ := 1 - (1 / 2 : ℝ) ^ j with he
    have he0 : 0 ≤ e := by
      have : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have he1 : e ≤ 1 := by
      have : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
      linarith
    have hexp : 1 - (1 / 2 : ℝ) ^ (j + 1) = (1 + e) * (1 / 2) := by
      rw [he, pow_succ]; ring
    set I : ℝ := (inc S X Y : ℝ) with hI
    set s : ℝ := (S.card : ℝ)
    set x : ℝ := (X.card : ℝ)
    set y : ℝ := (Y.card : ℝ)
    have hs0 : 0 ≤ s := by positivity
    have hx0 : 0 ≤ x := by positivity
    rcases Nat.eq_zero_or_pos Y.card with hY | hY
    · have : Y = ∅ := card_eq_zero.1 hY
      subst this
      have h0 : inc S X ∅ = 0 := by simp [inc]
      rw [hI, h0, Nat.cast_zero]
      positivity
    have hy1 : (1 : ℝ) ≤ y := Nat.one_le_cast.2 hY
    have hy0 : 0 < y := by linarith
    have hIsx : I ≤ s * x := by
      have h := inc_le S X Y
      show (inc S X Y : ℝ) ≤ (S.card : ℝ) * (X.card : ℝ)
      exact_mod_cast h
    have hI0 : 0 ≤ I := by positivity
    -- Cauchy–Schwarz
    have hCS : I ^ 2 ≤ y * ∑ h ∈ X - X, (inc (shiftInter S h) (shiftInter X h) Y : ℝ) := by
      have h1 : I = ∑ yy ∈ Y, ((∑ xx ∈ X, if xx + yy ∈ S then 1 else 0 : ℕ) : ℝ) := by
        rw [hI, inc_eq_sum, sum_comm]; push_cast; rfl
      have h2 := sq_sum_le_card_mul_sum_sq (s := Y)
        (f := fun yy => ((∑ xx ∈ X, if xx + yy ∈ S then 1 else 0 : ℕ) : ℝ))
      rw [h1]
      refine h2.trans (le_of_eq ?_)
      congr 1
      have := key_identity S X Y
      exact_mod_cast this
    -- split the sum
    set G := (X - X).filter (fun h => h = 0 ∨ |h| ∈ P)
    set R := (X - X).filter (fun h => ¬ (h = 0 ∨ |h| ∈ P))
    have hsplit := sum_filter_add_sum_filter_not (X - X) (fun h => h = 0 ∨ |h| ∈ P)
      (fun h => (inc (shiftInter S h) (shiftInter X h) Y : ℝ))
    have hG : ∑ h ∈ G, (inc (shiftInter S h) (shiftInter X h) Y : ℝ) ≤ (1 + 2 * p) * I := by
      calc _ ≤ ∑ h ∈ G, I := by
            apply sum_le_sum
            intro h _
            rw [hI]
            exact_mod_cast inc_mono Y (filter_subset _ _) (filter_subset _ _)
        _ = G.card * I := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (1 + 2 * p) * I := by
            apply mul_le_mul_of_nonneg_right _ hI0
            have := card_good_le X P
            have h3 : (G.card : ℝ) ≤ 1 + 2 * P.card := by exact_mod_cast this
            have h4 : (P.card : ℝ) ≤ p := by exact_mod_cast hP
            linarith
    have hR : ∑ h ∈ R, (inc (shiftInter S h) (shiftInter X h) Y : ℝ) ≤ C' * y ^ e * (s * x) := by
      calc _ ≤ ∑ h ∈ R, C' * √(((shiftInter S h).card : ℝ) * (shiftInter X h).card) * y ^ e := by
            apply sum_le_sum
            intro h hh
            rw [mem_filter, not_or] at hh
            apply hb
            · calc (insert |h| P).card ≤ P.card + 1 := card_insert_le _ _
                _ ≤ p + 1 := by omega
            · exact cube_extend hh.2.1 hh.2.2 hcf
        _ = C' * y ^ e * ∑ h ∈ R, √(((shiftInter S h).card : ℝ)) * √((shiftInter X h).card : ℝ) := by
            rw [mul_sum]
            apply sum_congr rfl
            intro h _
            rw [Real.sqrt_mul (by positivity)]
            ring
        _ ≤ C' * y ^ e * ∑ h ∈ X - X, √(((shiftInter S h).card : ℝ)) * √((shiftInter X h).card : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC' (by positivity))
            exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun _ _ _ => by positivity)
        _ ≤ C' * y ^ e * (√(∑ h ∈ X - X, ((shiftInter S h).card : ℝ)) *
              √(∑ h ∈ X - X, ((shiftInter X h).card : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC' (by positivity))
            exact Real.sum_sqrt_mul_sqrt_le _ (fun _ => by positivity) (fun _ => by positivity)
        _ ≤ C' * y ^ e * (√(s * s) * √(x * x)) := by
            have hS1 : ∑ h ∈ X - X, ((shiftInter S h).card : ℝ) ≤ s * s := by
              have := sum_card_shift_S S X
              show ∑ h ∈ X - X, ((shiftInter S h).card : ℝ) ≤ (S.card : ℝ) * (S.card : ℝ)
              exact_mod_cast this
            have hX1 : ∑ h ∈ X - X, ((shiftInter X h).card : ℝ) ≤ x * x := by
              have := sum_card_shift_X X
              show ∑ h ∈ X - X, ((shiftInter X h).card : ℝ) ≤ (X.card : ℝ) * (X.card : ℝ)
              exact_mod_cast this.le
            have h1 := Real.sqrt_le_sqrt hS1
            have h2 := Real.sqrt_le_sqrt hX1
            have h3 : 0 ≤ C' * y ^ e := mul_nonneg hC' (Real.rpow_nonneg hy0.le _)
            have h4 : 0 ≤ √(∑ h ∈ X - X, ((shiftInter X h).card : ℝ)) := Real.sqrt_nonneg _
            have h5 : 0 ≤ √(s * s) := Real.sqrt_nonneg _
            exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 h4 h5) h3
        _ = C' * y ^ e * (s * x) := by
            rw [Real.sqrt_mul_self hs0, Real.sqrt_mul_self hx0]
    have hye : y * y ^ e = y ^ (1 + e) := by
      rw [Real.rpow_add hy0, Real.rpow_one]
    have hyle : y ≤ y ^ (1 + e) := by
      calc y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
        _ ≤ y ^ (1 + e) := Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
    have hmain : I ^ 2 ≤ (1 + 2 * p + C') * (s * x) * y ^ (1 + e) := by
      have hsum : ∑ h ∈ X - X, (inc (shiftInter S h) (shiftInter X h) Y : ℝ) ≤
          (1 + 2 * p) * I + C' * y ^ e * (s * x) := by
        rw [← hsplit]; exact add_le_add hG hR
      have hp0 : (0 : ℝ) ≤ 1 + 2 * p := by positivity
      calc I ^ 2 ≤ y * ((1 + 2 * p) * I + C' * y ^ e * (s * x)) := by
            refine hCS.trans ?_
            exact mul_le_mul_of_nonneg_left hsum hy0.le
        _ = (1 + 2 * p) * (y * I) + C' * (s * x) * (y * y ^ e) := by ring
        _ ≤ (1 + 2 * p) * (y ^ (1 + e) * (s * x)) + C' * (s * x) * y ^ (1 + e) := by
            rw [hye]
            gcongr
        _ = (1 + 2 * p + C') * (s * x) * y ^ (1 + e) := by ring
    -- take square roots
    have hK : 0 ≤ 1 + 2 * (p : ℝ) + C' := by positivity
    have hroot : I ≤ √((1 + 2 * p + C') * (s * x) * y ^ (1 + e)) := by
      apply Real.le_sqrt_of_sq_le hmain
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hK] at hroot
    rw [hexp]
    calc I ≤ _ := hroot
      _ = √(1 + 2 * ↑p + C') * √(s * x) * y ^ ((1 + e) * (1 / 2)) := by
          rw [Real.rpow_mul hy0.le, ← Real.sqrt_eq_rpow]

/-- **Interval estimate.** A set in an interval of `H` consecutive integers without a `j`-cube
avoiding `P` has size `O_{j,|P|}(H^{1-2^{1-j}})`. -/
theorem interval_bound (j p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S P : Finset ℤ) (a : ℤ) (H : ℕ),
    P.card ≤ p → CubeFree S P j → S ⊆ Ico a (a + H) →
    (S.card : ℝ) ≤ C * (H : ℝ) ^ (1 - 2 * (1 / 2 : ℝ) ^ j) := by
  obtain ⟨C, hC, hb⟩ := incidence_bound j p
  refine ⟨4 * C ^ 2, by positivity, ?_⟩
  intro S P a H hP hcf hS
  set e : ℝ := 1 - (1 / 2 : ℝ) ^ j with he
  have he0 : 0 ≤ e := by
    have : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have he1 : e ≤ 1 := by
    have : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
    linarith
  rcases Nat.eq_zero_or_pos S.card with hS0 | hS0
  · rw [hS0]; simp only [Nat.cast_zero]; positivity
  rcases Nat.eq_zero_or_pos H with hH | hH
  · subst hH
    exfalso
    obtain ⟨z, hz⟩ := card_pos.1 hS0
    have := mem_Ico.1 (hS hz)
    push_cast at this
    omega
  set X : Finset ℤ := Ico 0 (H : ℤ)
  set Y : Finset ℤ := Ico (a - H + 1) (a + H)
  have hXc : X.card = H := by simp [X]
  have hYc : (Y.card : ℝ) ≤ 2 * H := by
    have h1 : (Y.card : ℤ) ≤ 2 * H := by
      simp only [Y, Int.card_Ico]; omega
    exact_mod_cast h1
  -- each element of S has H representations
  have hlow : H * S.card ≤ inc S X Y := by
    unfold inc
    rw [show H * S.card = (S ×ˢ X).card by rw [card_product, hXc, mul_comm]]
    apply card_le_card_of_injOn (fun q : ℤ × ℤ => (q.2, q.1 - q.2))
    · intro q hq
      rw [mem_coe, mem_product] at hq
      have h1 := mem_Ico.1 (hS hq.1)
      have h2 := mem_Ico.1 hq.2
      simp only [coe_filter, Set.mem_ofPred_eq, mem_product, X, Y, mem_Ico]
      refine ⟨⟨h2, ?_, ?_⟩, ?_⟩
      · omega
      · omega
      · simpa using hq.1
    · intro q _ q' _ hqq
      simp only [Prod.mk.injEq] at hqq
      ext <;> omega
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hH0 : (0 : ℝ) < H := by linarith
  have hsr : (0 : ℝ) < S.card := by exact_mod_cast hS0
  have hbd := hb S P X Y hP hcf
  rw [hXc] at hbd
  have hY' : (Y.card : ℝ) ^ e ≤ (2 * H : ℝ) ^ e :=
    Real.rpow_le_rpow (by positivity) hYc he0
  have h2e : (2 * H : ℝ) ^ e = 2 ^ e * (H : ℝ) ^ e := Real.mul_rpow (by norm_num) hH0.le
  have h2le : (2 : ℝ) ^ e ≤ 2 := by
    calc (2 : ℝ) ^ e ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he1
      _ = 2 := Real.rpow_one 2
  have hineq : (H : ℝ) * S.card ≤ C * √((S.card : ℝ) * H) * (2 * (H : ℝ) ^ e) := by
    have : ((H * S.card : ℕ) : ℝ) ≤ inc S X Y := by exact_mod_cast hlow
    push_cast at this
    refine this.trans (hbd.trans ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc (Y.card : ℝ) ^ e ≤ (2 * H : ℝ) ^ e := hY'
      _ = 2 ^ e * (H : ℝ) ^ e := h2e
      _ ≤ 2 * (H : ℝ) ^ e := mul_le_mul_of_nonneg_right h2le (by positivity)
  -- square
  have hsq : ((H : ℝ) * S.card) ^ 2 ≤ C ^ 2 * (S.card * H) * (4 * ((H : ℝ) ^ e) ^ 2) := by
    have h0 : 0 ≤ (H : ℝ) * S.card := by positivity
    calc ((H : ℝ) * S.card) ^ 2 ≤ (C * √((S.card : ℝ) * H) * (2 * (H : ℝ) ^ e)) ^ 2 :=
          pow_le_pow_left₀ h0 hineq 2
      _ = C ^ 2 * (√((S.card : ℝ) * H)) ^ 2 * (4 * ((H : ℝ) ^ e) ^ 2) := by ring
      _ = _ := by rw [Real.sq_sqrt (by positivity)]
  have hHe : ((H : ℝ) ^ e) ^ 2 = H * (H : ℝ) ^ (1 - 2 * (1 / 2 : ℝ) ^ j) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH0.le]
    have : (H : ℝ) * (H : ℝ) ^ (1 - 2 * (1 / 2 : ℝ) ^ j) =
        (H : ℝ) ^ (1 + (1 - 2 * (1 / 2 : ℝ) ^ j)) := by
      rw [Real.rpow_add hH0, Real.rpow_one]
    rw [this]
    congr 1
    rw [he]; push_cast; ring
  rw [hHe] at hsq
  have key : ((H : ℝ) * H * S.card) * S.card ≤
      ((H : ℝ) * H * S.card) * (4 * C ^ 2 * (H : ℝ) ^ (1 - 2 * (1 / 2 : ℝ) ^ j)) := by
    nlinarith [hsq]
  have hpos : 0 < (H : ℝ) * H * S.card := by positivity
  exact le_of_mul_le_mul_left key hpos

end Erdos866PairwiseSums
