import Conjectures.SudakovDegenerateRamsey.Host
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Rounds and label probabilities for the core

The vertices of small degree are removed in rounds; at most half of the vertices survive a round.
The label of round `a` has probability `1 / (2 q (a + 1) (a + 2))` in each of the `q` colours.
-/

namespace SudakovDegenerateRamsey

open Finset SimpleGraph
open EvenPathPackings (DegenerateLE)

open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false

/-- **Rounds.** Every vertex has at most `4d` neighbours in its own and later rounds, and at most
`2^(-a)` of the vertices reach round `a`. -/
lemma exists_rounds {ι : Type*} [Fintype ι] {H : SimpleGraph ι} {d : ℕ} (hH : DegenerateLE H d)
    (hd : 1 ≤ d) : ∃ rd : ι → ℕ, (∀ x, #{w | H.Adj x w ∧ rd x ≤ rd w} ≤ 4 * d) ∧
      ∀ a, 2 ^ a * #{x | a ≤ rd x} ≤ Fintype.card ι := by
  have key : ∀ n, ∀ s : Finset ι, #s = n → ∃ rd : ι → ℕ,
      (∀ x ∈ s, #{w ∈ s | H.Adj x w ∧ rd x ≤ rd w} ≤ 4 * d) ∧
        ∀ a, 2 ^ a * #{x ∈ s | a ≤ rd x} ≤ #s := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro s hs
      rcases s.eq_empty_or_nonempty with rfl | hne
      · exact ⟨fun _ => 0, by simp, by simp⟩
      let s' := {x ∈ s | 4 * d < #(nb H x s)}
      have hs' : s' ⊆ s := filter_subset _ _
      have h1 : 2 * #s' ≤ #s := by
        have h2 : #s' * (4 * d) ≤ degsum H s := by
          rw [← smul_eq_mul, ← sum_const]
          exact (sum_le_sum fun x hx => (mem_filter.mp hx).2.le).trans
            (sum_le_sum_of_subset hs')
        have h3 := degsum_le hH s
        have h4 : 2 * d * (2 * #s') ≤ 2 * d * #s := by linarith
        exact Nat.le_of_mul_le_mul_left h4 (by omega)
      have hpos := card_pos.mpr hne
      obtain ⟨rd, r1, r2⟩ := ih #s' (by omega) s' rfl
      refine ⟨fun x => if x ∈ s' then rd x + 1 else 0, fun x hx => ?_, fun a => ?_⟩
      · by_cases h : x ∈ s'
        · refine (card_le_card fun w hw => ?_).trans (r1 x h)
          simp only [ite_eq_left h, mem_filter] at hw
          by_cases hw' : w ∈ s'
          · rw [ite_eq_left hw'] at hw
            exact mem_filter.mpr ⟨hw', hw.2.1, by omega⟩
          · rw [ite_eq_right hw'] at hw; omega
        · have h2 : #(nb H x s) ≤ 4 * d := by
            by_contra h3; exact h (mem_filter.mpr ⟨hx, by omega⟩)
          refine (card_le_card fun w hw => ?_).trans h2
          obtain ⟨h3, h4, _⟩ := mem_filter.mp hw
          exact mem_nb.mpr ⟨h3, h4⟩
      · cases a with
        | zero => simp
        | succ a =>
          have h2 : {x ∈ s | a + 1 ≤ if x ∈ s' then rd x + 1 else 0} ⊆ {x ∈ s' | a ≤ rd x} := by
            intro x hx
            obtain ⟨_, h3⟩ := mem_filter.mp hx
            by_cases h : x ∈ s'
            · rw [ite_eq_left h] at h3; exact mem_filter.mpr ⟨h, by omega⟩
            · rw [ite_eq_right h] at h3; omega
          calc _ ≤ 2 ^ (a + 1) * #{x ∈ s' | a ≤ rd x} := Nat.mul_le_mul_left _ (card_le_card h2)
            _ = 2 * (2 ^ a * #{x ∈ s' | a ≤ rd x}) := by rw [pow_succ]; ring
            _ ≤ 2 * #s' := Nat.mul_le_mul_left _ (r2 a)
            _ ≤ _ := h1
  obtain ⟨rd, h1, h2⟩ := key _ univ rfl
  exact ⟨rd, fun x => h1 x (mem_univ x), h2⟩

/-- The probability of the label of round `a`, for each colour. -/
def roundPr (q a : ℕ) : ℝ := 1 / (2 * q * ((a + 1) * (a + 2)))

lemma sum_roundPr {q : ℕ} (hq : 1 ≤ q) (J : ℕ) :
    ∑ a : Fin J, roundPr q a = 1 / (2 * q) * (1 - 1 / (J + 1)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [Fin.sum_univ_eq_sum_range (fun a => roundPr q a) J]
  induction J with
  | zero => simp
  | succ J ih => rw [sum_range_succ, ih, roundPr]; push_cast; field_simp; ring

/-- The label probabilities, with the rest for the reserve. -/
def labelPr (q J : ℕ) : Option (Fin J) → ℝ
  | none => 1 / q - ∑ a : Fin J, roundPr q a
  | some a => roundPr q a

lemma labelPr_none_ge {q : ℕ} (hq : 1 ≤ q) (J : ℕ) : 1 / (2 * (q : ℝ)) ≤ labelPr q J none := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [labelPr, sum_roundPr hq]
  have h1 : (1 : ℝ) / q = 1 / (2 * q) * 2 := by field_simp
  have h2 : (0 : ℝ) ≤ 1 / (2 * q) := by positivity
  have h3 : (0 : ℝ) ≤ 1 / (J + 1) := by positivity
  rw [h1]; nlinarith

lemma labelPr_ge {q : ℕ} (hq : 1 ≤ q) (J : ℕ) (o : Option (Fin J)) :
    1 / (2 * q * ((J + 1) * (J + 2))) ≤ labelPr q J o := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  cases o with
  | none =>
    refine le_trans ?_ (labelPr_none_ge hq J)
    have h1 : (1 : ℝ) ≤ (J + 1) * (J + 2) := by nlinarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
    exact one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_right (by positivity) h1)
  | some a =>
    have h1 : ((a : ℕ) : ℝ) ≤ J := by exact_mod_cast a.2.le
    simp only [labelPr, roundPr]
    gcongr

lemma labelPr_sum {q : ℕ} (hq : 1 ≤ q) (J : ℕ) :
    ∑ a : Fin q × Option (Fin J), labelPr q J a.2 = 1 := by
  have hq' : (q : ℝ) ≠ 0 := by have : 0 < q := hq
                               exact_mod_cast this.ne'
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_option, labelPr, sub_add_cancel]
  simp [hq']

/-- The rounds are sparse enough for the labels. -/
lemma sum_one_div_roundPr {ι : Type*} [Fintype ι] {q : ℕ} {rd : ι → ℕ}
    (hrd : ∀ a, 2 ^ a * #{x | a ≤ rd x} ≤ Fintype.card ι) :
    ∑ x, 1 / roundPr q (rd x) ≤ 64 * q * Fintype.card ι := by
  have hpoly : ∀ a : ℕ, ((a : ℝ) + 1) * (a + 2) ≤ 8 * (3 / 2) ^ a := by
    have h : ∀ a : ℕ, ((a + 3 : ℕ) + 1 : ℝ) * ((a + 3 : ℕ) + 2) ≤ 8 * (3 / 2) ^ (a + 3) := by
      intro a
      induction a with
      | zero => norm_num
      | succ a ih =>
        have h0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
        rw [show a + 1 + 3 = a + 3 + 1 by ring, pow_succ]
        push_cast at ih ⊢
        nlinarith
    intro a
    rcases Nat.lt_or_ge a 3 with h3 | h3
    · obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      all_goals norm_num
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' h3
      exact_mod_cast h b
  obtain ⟨J, hJ⟩ : ∃ J, ∀ x, rd x < J :=
    ⟨univ.sup rd + 1, fun x => Nat.lt_succ_of_le (le_sup (mem_univ x))⟩
  have h1 : ∀ x, 1 / roundPr q (rd x) ≤ 16 * q * (3 / 2) ^ rd x := by
    intro x
    rw [roundPr, one_div_one_div]
    have := hpoly (rd x)
    have hq' : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    calc 2 * (q : ℝ) * (((rd x : ℝ) + 1) * (rd x + 2)) ≤ 2 * q * (8 * (3 / 2) ^ rd x) := by gcongr
      _ = _ := by ring
  calc ∑ x, 1 / roundPr q (rd x) ≤ ∑ x, 16 * (q : ℝ) * (3 / 2) ^ rd x := sum_le_sum fun x _ => h1 x
    _ = ∑ a ∈ range J, ∑ x with rd x = a, 16 * (q : ℝ) * (3 / 2) ^ rd x :=
        (sum_fiberwise_of_maps_to (fun x _ => mem_range.mpr (hJ x)) _).symm
    _ ≤ ∑ a ∈ range J, 16 * (q : ℝ) * Fintype.card ι * (3 / 4) ^ a := by
        refine sum_le_sum fun a _ => ?_
        rw [sum_congr rfl (g := fun _ => 16 * (q : ℝ) * (3 / 2) ^ a) fun x hx => by
          rw [(mem_filter.mp hx).2], sum_const, nsmul_eq_mul]
        have h2 : (#{x | rd x = a} : ℝ) ≤ (1 / 2) ^ a * Fintype.card ι := by
          refine le_half_mul ?_
          have h3 : #{x | rd x = a} ≤ #{x | a ≤ rd x} := card_le_card fun x hx =>
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.ge⟩
          have h4 := (Nat.mul_le_mul_left (2 ^ a) h3).trans (hrd a)
          rw [mul_comm]; exact_mod_cast h4
        calc _ ≤ (1 / 2 : ℝ) ^ a * Fintype.card ι * (16 * q * (3 / 2) ^ a) := by gcongr
          _ = 16 * q * Fintype.card ι * ((1 / 2) ^ a * (3 / 2) ^ a) := by ring
          _ = _ := by rw [← mul_pow]; norm_num
    _ = 16 * (q : ℝ) * Fintype.card ι * ∑ a ∈ range J, (3 / 4 : ℝ) ^ a := by rw [mul_sum]
    _ ≤ 16 * (q : ℝ) * Fintype.card ι * 4 := by
        gcongr
        rw [geom_sum_eq (by norm_num)]
        have : (0 : ℝ) ≤ (3 / 4) ^ J := by positivity
        rw [div_le_iff_of_neg (by norm_num)]; linarith
    _ = _ := by ring

end

end SudakovDegenerateRamsey
