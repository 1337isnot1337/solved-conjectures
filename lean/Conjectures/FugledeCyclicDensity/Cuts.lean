import Conjectures.FugledeCyclicDensity.Tree
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Complementary cuts and deletion of a splitting position

The Gram identity on complementary prefix classes, the inequality between the splitting
positions of the two sides, and the passage from an orthogonal pair to a smaller one that
retains a single child at each prefix of one position.
-/

set_option linter.unusedSectionVars false

namespace FugledeCyclicDensity

open Finset

variable {p n h : ℕ} [hp : Fact p.Prime] [NeZero h]

/-- A vanishing sum at a row difference persists on a set of earlier column prefixes. -/
lemma hat_sub_filter (hph : p.Coprime h) {B : Finset (G p n h)} {i : ℕ} (hi : i < n)
    {z z' : ZMod (p ^ n)} {x : ZMod h}
    (h1 : pre p i z.val = pre p i z'.val ∧ dig p i z.val ≠ dig p i z'.val)
    (H : hat B (z - z', x) = 0) (Q : ℕ → Prop) [DecidablePred Q] :
    hat (B.filter fun b => Q (pre p (n - 1 - i) b.1.val)) (z - z', x) = 0 := by
  by_contra h2
  rw [← ne_eq, hat_sub_iff hph hi h1] at h2
  refine h2 ?_
  have h3 : ¬ F B (n - 1 - i) x := by rwa [← hat_sub_iff hph hi h1, not_not]
  have h4 := hat_of_spl (by omega) ((spl_of_not_F hph (by omega) h3).filter Q) 1
  simpa using h4

/-- The elements of `X` whose first coordinate has the prefix `α` of length `d`. -/
def cls (X : Finset (G p n h)) (d α : ℕ) : Finset (G p n h) :=
  X.filter fun a => pre p d a.1.val = α

lemma mem_cls {X : Finset (G p n h)} {d α : ℕ} {a : G p n h} :
    a ∈ cls X d α ↔ a ∈ X ∧ pre p d a.1.val = α := mem_filter

lemma hat_cls_eq_zero (hph : p.Coprime h) {A B : Finset (G p n h)} (H : Pair A B) {b : ℕ}
    (hb : b ≤ n) {a a' : G p n h} (ha : a ∈ A) (ha' : a' ∈ A)
    (hne : pre p b a.1.val ≠ pre p b a'.1.val) (β : ℕ) :
    hat (cls B (n - b) β) (a - a') = 0 := by
  obtain ⟨i, hi, h1⟩ := exists_first hne
  have h2 := H.2 a ha a' ha' (fun h => h1.2 (by rw [h]))
  have h3 := hat_sub_filter hph (hi.trans_le hb) (x := a.2 - a'.2) h1 h2
    (fun w => pre p (n - b) w = β)
  have h4 : cls B (n - b) β =
      B.filter fun c => pre p (n - b) (pre p (n - 1 - i) c.1.val) = β := by
    refine filter_congr fun c _ => ?_
    rw [pre_pre (by omega)]
  rw [h4]; exact h3

/-- The Gram identity on complementary prefix classes, with a subset of the columns in the
second factor. -/
lemma cut_gram_subset (hph : p.Coprime h) {A B : Finset (G p n h)} (H : Pair A B) {b : ℕ}
    (hb : b ≤ n) (α β : ℕ) {C' : Finset (G p n h)} (hC' : C' ⊆ cls B (n - b) β)
    {a : G p n h} (ha : a ∈ cls A b α) (a'' : G p n h) :
    ∑ a' ∈ cls A b α, hat (cls B (n - b) β) (a - a') * hat C' (a' - a'') =
      B.card * hat C' (a - a'') := by
  classical
  set C := cls B (n - b) β with hC
  have h1 : ∑ a' ∈ cls A b α, hat C (a - a') * hat C' (a' - a'') =
      ∑ a' ∈ A, hat C (a - a') * hat C' (a' - a'') := by
    refine sum_subset (filter_subset _ _) fun a' ha' hn => ?_
    rw [hC, hat_cls_eq_zero hph H hb (mem_cls.1 ha).1 ha' ?_ β, zero_mul]
    rw [(mem_cls.1 ha).2]
    exact fun h => hn (mem_cls.2 ⟨ha', h.symm⟩)
  rw [h1]
  have h2 : ∀ a', hat C (a - a') * hat C' (a' - a'') =
      ∑ c' ∈ C', ∑ c ∈ C, E a c * star (E a'' c') * E (c' - c) a' := by
    intro a'
    rw [hat, hat, sum_mul_sum, sum_comm]
    refine sum_congr rfl fun c' _ => sum_congr rfl fun c _ => ?_
    rw [E_sub_left, E_sub_left, E_sub_left, E_comm c' a', E_comm c a']; ring
  simp only [h2]
  rw [sum_comm]
  have h3 : ∀ c' ∈ C', ∑ a' ∈ A, ∑ c ∈ C, E a c * star (E a'' c') * E (c' - c) a' =
      B.card * (E a c' * star (E a'' c')) := by
    intro c' hc'
    rw [sum_comm, sum_eq_single c']
    · rw [← mul_sum]
      change _ * hat A (c' - c') = _
      rw [sub_self, hat_zero, H.1]; ring
    · intro c hc hne
      rw [← mul_sum]
      change _ * hat A (c' - c) = _
      rw [H.symm.2 c' (mem_cls.1 (hC' hc')).1 c (mem_cls.1 hc).1 hne.symm, mul_zero]
    · exact fun h => absurd (hC' hc') h
  rw [sum_congr rfl h3, ← mul_sum, hat]
  congr 1
  exact sum_congr rfl fun c _ => (E_sub_left _ _ _).symm

/-- The size of a pair divides the product of the sizes of complementary prefix classes. -/
lemma cut_dvd (hph : p.Coprime h) {A B : Finset (G p n h)} (H : Pair A B) (h0 : 0 < B.card)
    {b : ℕ} (hb : b ≤ n) (α β : ℕ) :
    B.card ∣ (cls A b α).card * (cls B (n - b) β).card := by
  classical
  have hm : (B.card : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  set C := cls B (n - b) β with hC
  let M : Matrix (cls A b α) (cls A b α) ℂ := fun a a' => (B.card : ℂ)⁻¹ * hat C (a.1 - a'.1)
  have hM : M * M = M := by
    ext a a''
    rw [Matrix.mul_apply]
    change ∑ a' : cls A b α, (B.card : ℂ)⁻¹ * hat C (a.1 - a'.1) *
      ((B.card : ℂ)⁻¹ * hat C (a'.1 - a''.1)) = (B.card : ℂ)⁻¹ * hat C (a.1 - a''.1)
    have := cut_gram_subset hph H hb α β Subset.rfl a.2 a''.1
    rw [← sum_coe_sort] at this
    calc _ = (B.card : ℂ)⁻¹ * ((B.card : ℂ)⁻¹ *
          ∑ a' : cls A b α, hat C (a.1 - a'.1) * hat C (a'.1 - a''.1)) := by
          rw [mul_sum, mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [this, inv_mul_cancel_left₀ hm]
  have hI : IsIdempotentElem (Matrix.toLin' M) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hM]
  have htr := (LinearMap.IsIdempotentElem.isProj_range _ hI).trace
  rw [Matrix.trace_toLin'_eq] at htr
  have htr2 : M.trace = (B.card : ℂ)⁻¹ * ((cls A b α).card * C.card) := by
    simp only [Matrix.trace, Matrix.diag, M, sub_self, hat_zero]
    simp; ring
  rw [htr2, inv_mul_eq_iff_eq_mul₀ hm] at htr
  exact ⟨_, by exact_mod_cast htr⟩

/-- A set with many splitting positions has a prefix class whose size has small valuation. -/
lemma exists_class (hph : p.Coprime h) {B : Finset (G p n h)} {v s : ℕ} (hB : B.card = p ^ v * s)
    (hs : ¬ p ∣ s) (P : Finset ℕ) (hP : P ⊆ lev B) {d : ℕ} (hd : ∀ l ∈ P, l < d) :
    P.card ≤ v ∧ ∃ β, ¬ p ^ (v - P.card + 1) ∣ (cls B d β).card := by
  classical
  have h1 := sel_all (B := B) (φ := fun _ => 1) (c := fun _ _ => 0) (fun _ _ => hp.out.pos) P
    (fun l hl => spl_of_lev hph (hP hl))
  simp only [sum_const, nsmul_eq_mul, mul_one] at h1
  have h2 : p ^ P.card * (sel B P fun _ _ => 0).card = p ^ v * s := by
    rw [← hB]; exact_mod_cast h1
  have h3 : P.card ≤ v := by
    by_contra hlt
    have h4 : p ^ (v + 1) ∣ p ^ v * s := by
      rw [← h2]; exact (pow_dvd_pow _ (by omega)).mul_right _
    rw [pow_succ] at h4
    exact hs (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.out.pos _) h4)
  refine ⟨h3, ?_⟩
  by_contra hall
  push Not at hall
  have h5 : (sel B P fun _ _ => 0).card = p ^ (v - P.card) * s := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos P.card)
    rw [h2, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' h3]
  have h6 : p ^ (v - P.card + 1) ∣ (sel B P fun _ _ => 0).card := by
    rw [card_eq_sum_card_fiberwise (f := fun b : G p n h => pre p d b.1.val) (t := range (p ^ d))
      (fun b _ => by simp [pre_lt])]
    refine dvd_sum fun β _ => ?_
    by_cases hβ : ∀ l ∈ P, dig p l β = 0
    · convert hall β using 2
      ext b
      simp only [mem_filter, mem_sel, mem_cls]
      constructor
      · rintro ⟨⟨a, -⟩, c⟩; exact ⟨a, c⟩
      · rintro ⟨a, c⟩
        exact ⟨⟨a, fun l hl => by rw [← dig_pre (hd l hl), c]; exact hβ l hl⟩, c⟩
    · convert dvd_zero _
      rw [card_eq_zero, filter_eq_empty_iff]
      intro b hb hc
      refine hβ fun l hl => ?_
      rw [← hc, dig_pre (hd l hl)]; exact (mem_sel.1 hb).2 l hl
  rw [h5, pow_succ] at h6
  exact hs (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.out.pos _) h6)

lemma card_dual_filter (A : Finset (G p n h)) (d : ℕ) :
    ((dual A).filter (d ≤ ·)).card = ((lev A).filter (· < n - d)).card := by
  refine card_bij' (fun l _ => n - 1 - l) (fun l _ => n - 1 - l) ?_ ?_ ?_ ?_
  · intro l hl
    obtain ⟨h1, h2⟩ := mem_filter.1 hl
    have := mem_dual.1 h1
    exact mem_filter.2 ⟨this.2, by omega⟩
  · intro l hl
    obtain ⟨h1, h2⟩ := mem_filter.1 hl
    have := (mem_lev.1 h1).1
    exact mem_filter.2 ⟨mem_dual.2 ⟨by omega, by rwa [show n - 1 - (n - 1 - l) = l by omega]⟩,
      by omega⟩
  · intro l hl; have := (mem_dual.1 (mem_filter.1 hl).1).1; omega
  · intro l hl; have := (mem_lev.1 (mem_filter.1 hl).1).1; omega

/-- The splitting positions before complementary cuts number at most the valuation of the size. -/
lemma cut_le (hph : p.Coprime h) {A B : Finset (G p n h)} (H : Pair A B) {v s : ℕ}
    (hB : B.card = p ^ v * s) (hs : ¬ p ∣ s) {d : ℕ} (hd : d ≤ n) :
    ((dual A).filter (d ≤ ·)).card + ((lev B).filter (· < d)).card ≤ v := by
  have hs0 : 0 < s := Nat.pos_of_ne_zero (fun h => hs (h ▸ dvd_zero _))
  have hpos : 0 < B.card := by rw [hB]; exact Nat.mul_pos (pow_pos hp.out.pos _) hs0
  obtain ⟨h1, α, hα⟩ := exists_class hph (H.1.trans hB) hs ((lev A).filter (· < n - d))
    (filter_subset _ _) (fun l hl => (mem_filter.1 hl).2)
  obtain ⟨h2, β, hβ⟩ := exists_class hph hB hs ((lev B).filter (· < d))
    (filter_subset _ _) (fun l hl => (mem_filter.1 hl).2)
  rw [card_dual_filter]
  have h3 := cut_dvd hph H hpos (b := n - d) (Nat.sub_le _ _) α β
  rw [Nat.sub_sub_self hd] at h3
  set u := (cls A (n - d) α).card
  set w := (cls B d β).card
  have hu : u ≠ 0 := fun h => hα (h ▸ dvd_zero _)
  have hw : w ≠ 0 := fun h => hβ (h ▸ dvd_zero _)
  have h4 : p ^ v ∣ u * w := ((Dvd.intro _ hB.symm).trans h3)
  rw [padicValNat_dvd_iff_le (mul_ne_zero hu hw), padicValNat.mul hu hw] at h4
  rw [padicValNat_dvd_iff_le hu] at hα
  rw [padicValNat_dvd_iff_le hw] at hβ
  omega

lemma card_lev_le (hph : p.Coprime h) {B : Finset (G p n h)} {v s : ℕ}
    (hB : B.card = p ^ v * s) (hs : ¬ p ∣ s) : (lev B).card ≤ v :=
  (exists_class hph hB hs (lev B) Subset.rfl (d := n) fun _ hl => (mem_lev.1 hl).1).1

/-! ### Deletion -/

/-- The set `B` with one child retained at each prefix of length `r`. -/
def del (B : Finset (G p n h)) (r : ℕ) (c : ℕ → ℕ) : Finset (G p n h) :=
  B.filter fun b => dig p r b.1.val = c (pre p r b.1.val)

lemma mem_del {B : Finset (G p n h)} {r : ℕ} {c : ℕ → ℕ} {b : G p n h} :
    b ∈ del B r c ↔ b ∈ B ∧ dig p r b.1.val = c (pre p r b.1.val) := mem_filter

lemma card_del (hph : p.Coprime h) {B : Finset (G p n h)} {r : ℕ} (hr : r ∈ lev B) {c : ℕ → ℕ}
    (hc : ∀ β, c β < p) : p * (del B r c).card = B.card := by
  have := (spl_of_lev hph hr).peel (fun _ => True) c hc
  simp only [true_and, filter_true, sum_const, nsmul_eq_mul, mul_one] at this
  exact_mod_cast this

/-- A vanishing test at a later column position survives the deletion. -/
lemma F_del (hph : p.Coprime h) {B : Finset (G p n h)} {r l : ℕ} (hrl : r < l) (hl : l < n)
    (c : ℕ → ℕ) {x : ZMod h} (H : F (del B r c) l x) : F B l x := by
  by_contra h1
  have h2 := hat_of_spl hl ((spl_of_not_F hph hl h1).filter
    (fun w => dig p r w = c (pre p r w))) 1
  refine H ?_
  simp only [dig_pre hrl, pre_pre hrl.le, Units.val_one, one_mul] at h2
  exact h2

/-- Deleting one position that splits on both sides gives a smaller orthogonal pair, provided
row products above that position are divided evenly among the children. -/
lemma Pair.del (hph : p.Coprime h) {A B : Finset (G p n h)} (H : Pair A B) {r : ℕ}
    (hB : r ∈ lev B) (hA : r ∈ dual A) {c f : ℕ → ℕ} (hc : ∀ β, c β < p) (hf : ∀ β, f β < p)
    (hr : ∀ a ∈ A, ∀ a' ∈ A, pre p (n - r) a.1.val = pre p (n - r) a'.1.val → a ≠ a' →
      hat (del B r c) (a - a') = 0) :
    Pair (FugledeCyclicDensity.del A (n - 1 - r) f) (FugledeCyclicDensity.del B r c) := by
  have hrn := (mem_lev.1 hB).1
  constructor
  · apply Nat.eq_of_mul_eq_mul_left hp.out.pos
    rw [card_del hph hB hc, card_del hph (mem_dual.1 hA).2 hf, H.1]
  · intro a ha a' ha' hne
    obtain ⟨ha, h1⟩ := mem_del.1 ha
    obtain ⟨ha', h1'⟩ := mem_del.1 ha'
    by_cases he : pre p (n - r) a.1.val = pre p (n - r) a'.1.val
    · exact hr a ha a' ha' he hne
    · obtain ⟨i, hi, h2⟩ := exists_first he
      have hi' : i ≠ n - 1 - r := by
        rintro rfl
        exact h2.2 (by rw [h1, h1', h2.1])
      have hin : i < n := by omega
      have h3 := H.2 a ha a' ha' hne
      change hat (FugledeCyclicDensity.del B r c) (a.1 - a'.1, a.2 - a'.2) = 0
      have h3 : hat B (a.1 - a'.1, a.2 - a'.2) = 0 := h3
      rw [← not_ne_iff, hat_sub_iff hph hin h2] at h3 ⊢
      exact fun h4 => h3 (F_del hph (by omega) (by omega) c h4)

end FugledeCyclicDensity
