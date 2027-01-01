import Conjectures.FugledeCyclicDensity.FourPoints

/-!
# Fourier support of selections and isolation of one prefix

The support statements (3) and (4) of the written proof, and the argument that turns the
absence of a packing into divisibility of all label counts when the last splitting position in
the column tree is left free.
-/

set_option linter.unusedSectionVars false

namespace FugledeCyclicDensity

open Finset

variable {p n h : ℕ} [hp : Fact p.Prime] [NeZero h]

lemma isIntegral_E (g b : G p n h) : IsIntegral ℤ (E g b) :=
  (isIntegral_char _).mul (isIntegral_char _)

lemma isIntegral_sum_E (X : Finset (G p n h)) (g : G p n h) : IsIntegral ℤ (∑ b ∈ X, E g b) :=
  IsIntegral.sum _ fun _ _ => isIntegral_E _ _

/-- A failed test at a free position makes the weight of a selection divisible by `p`. -/
lemma dv_sel_free (hph : p.Coprime h) {B : Finset (G p n h)} {c : ℕ → ℕ → ℕ}
    (hc : ∀ l β, c l β < p) {P : Finset ℕ} (hPn : ∀ l ∈ P, l < n) {j : ℕ} (hjn : j < n)
    (hj : j ∉ P) {x : ZMod h} (hF : ¬ F B j x) (H : ∀ l ∈ P, j < l → ¬ F B l x) :
    Dv p (ft (cnt (sel B P c)) x) := by
  rw [ft_cnt, sel_free hc j (spl_of_not_F hph hjn hF) P hj
    fun l hl h1 => spl_of_not_F hph (hPn l hl) (H l hl h1)]
  exact ⟨_, isIntegral_sum_E _ _, rfl⟩

lemma ft_sel_eq_zero (hph : p.Coprime h) {B : Finset (G p n h)} {c : ℕ → ℕ → ℕ}
    (hc : ∀ l β, c l β < p) {P : Finset ℕ} (hPn : ∀ l ∈ P, l < n) {x : ZMod h}
    (hF : hat B (0, x) = 0) (H : ∀ l ∈ P, ¬ F B l x) : ft (cnt (sel B P c)) x = 0 := by
  have h1 := sel_all (φ := E (0, x)) hc P fun l hl => spl_of_not_F hph (hPn l hl) (H l hl)
  change _ = hat B (0, x) at h1
  rw [hF] at h1
  rw [ft_cnt]
  exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))

/-- Either all free positions pass the test or there is a deepest failure. -/
lemma exists_fail (B : Finset (G p n h)) (x : ZMod h) :
    (∀ j < n, j ∉ lev B → F B j x) ∨
      ∃ j < n, j ∉ lev B ∧ ¬ F B j x ∧ ∀ i < n, i ∉ lev B → j < i → F B i x := by
  classical
  by_cases hE : ∀ j < n, j ∉ lev B → F B j x
  · exact Or.inl hE
  · right
    push Not at hE
    obtain ⟨j, h1, h2, h3⟩ := hE
    let Z := (range n).filter fun j => j ∉ lev B ∧ ¬ F B j x
    have hZ : Z.Nonempty := ⟨j, mem_filter.2 ⟨mem_range.2 h1, h2, h3⟩⟩
    obtain ⟨a, b, c⟩ := mem_filter.1 (Z.max'_mem hZ)
    refine ⟨Z.max' hZ, mem_range.1 a, b, c, fun i hi h4 h5 => ?_⟩
    by_contra h6
    exact absurd (Z.le_max' i (mem_filter.2 ⟨mem_range.2 hi, h4, h6⟩)) (not_le.2 h5)

/-- The support statement (3): a full selection has coefficients divisible by `p` away from
zero and the frequencies with a usable position. -/
lemma dv_full (hph : p.Coprime h) {B : Finset (G p n h)} {c : ℕ → ℕ → ℕ}
    (hc : ∀ l β, c l β < p) {x : ZMod h} (hx : ∀ u, ¬ Us B u x) :
    Dv p (ft (cnt (sel B (lev B) c)) x) := by
  have hn : ∀ l ∈ lev B, l < n := fun l hl => (mem_lev.1 hl).1
  rcases exists_fail B x with h1 | ⟨j, hj, h1, h2, h3⟩
  · rw [ft_sel_eq_zero hph hc hn]
    · exact Dv.zero
    · by_contra h4; exact hx none ⟨h4, h1⟩
    · intro l hl h4; exact hx (some l) ⟨hl, h4, fun j a b _ => h1 j a b⟩
  · exact dv_sel_free hph hc hn hj h1 h2 fun l hl h4 h5 =>
      hx (some l) ⟨hl, h5, fun i a b d => h3 i a b (h4.trans d)⟩

/-- Frequencies for which `r` and another position are usable. -/
def SS (B : Finset (G p n h)) (r : ℕ) (x : ZMod h) : Prop :=
  Us B (some r) x ∧ ∃ u, u ≠ some r ∧ Us B u x

/-- The support statement (4): leaving the position `r` free restricts the support to
frequencies with two usable positions. -/
lemma dv_partial (hph : p.Coprime h) {B : Finset (G p n h)} {c : ℕ → ℕ → ℕ}
    (hc : ∀ l β, c l β < p) {r : ℕ} (hr : r ∈ lev B) (hmax : ∀ l ∈ lev B, l ≤ r) {x : ZMod h}
    (hx : ¬ SS B r x) : Dv p (ft (cnt (sel B ((lev B).erase r) c)) x) := by
  have hn : ∀ l ∈ (lev B).erase r, l < n := fun l hl => (mem_lev.1 (mem_of_mem_erase hl)).1
  have hlt : ∀ l ∈ (lev B).erase r, l < r := fun l hl =>
    lt_of_le_of_ne (hmax l (mem_of_mem_erase hl)) (ne_of_mem_erase hl)
  by_cases hF : F B r x
  swap
  · exact dv_sel_free hph hc hn (mem_lev.1 hr).1 (notMem_erase _ _) hF
      fun l hl h1 => absurd h1 (hlt l hl).asymm
  have oth : Us B (some r) x → ∀ u, u ≠ some r → ¬ Us B u x := fun h1 u h2 h3 =>
    hx ⟨h1, u, h2, h3⟩
  rcases exists_fail B x with h1 | ⟨j, hj, h1, h2, h3⟩
  · have hu := oth ⟨hr, hF, fun j a b _ => h1 j a b⟩
    rw [ft_sel_eq_zero hph hc hn]
    · exact Dv.zero
    · by_contra h4; exact hu none (by simp) ⟨h4, h1⟩
    · intro l hl h4
      exact hu (some l) (fun h => ne_of_mem_erase hl (Option.some.inj h))
        ⟨mem_of_mem_erase hl, h4, fun j a b _ => h1 j a b⟩
  · refine dv_sel_free hph hc hn hj (fun h => h1 (mem_of_mem_erase h)) h2 fun l hl h4 h5 => ?_
    have hjr : j < r := h4.trans (hlt l hl)
    exact oth ⟨hr, hF, fun i a b d => h3 i a b (hjr.trans d)⟩ (some l)
      (fun h => ne_of_mem_erase hl (Option.some.inj h))
      ⟨mem_of_mem_erase hl, h5, fun i a b d => h3 i a b (h4.trans d)⟩

lemma card_sel_mul (hph : p.Coprime h) {B : Finset (G p n h)} {c : ℕ → ℕ → ℕ}
    (hc : ∀ l β, c l β < p) {P : Finset ℕ} (hP : P ⊆ lev B) :
    p ^ P.card * (sel B P c).card = B.card := by
  have h1 := sel_all (B := B) (φ := fun _ => 1) hc P (fun l hl => spl_of_lev hph (hP hl))
  simp only [sum_const, nsmul_eq_mul, mul_one] at h1
  exact_mod_cast h1

lemma ft_cnt_zero (X : Finset (G p n h)) : ft (cnt X) 0 = ((X.card : ℤ) : ℂ) := by
  rw [ft_cnt, E_zero_zero]; simp

lemma cnt_eq_one {X : Finset (G p n h)} {y : ZMod h}
    (H : ∀ b ∈ X, ∀ b' ∈ X, b.2 = y → b'.2 = y → b = b') {b : G p n h} (hb : b ∈ X)
    (hy : b.2 = y) : cnt X y = 1 := by
  have : X.filter (fun b => b.2 = y) = {b} := by
    refine eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨hb, hy⟩, fun b' hb' => ?_⟩
    obtain ⟨h1, h2⟩ := mem_filter.1 hb'
    exact H b' h1 b hb h2 hy
  rw [cnt, this]; simp

lemma cnt_eq_zero {X : Finset (G p n h)} {y : ZMod h} (H : ∀ b ∈ X, b.2 ≠ y) : cnt X y = 0 := by
  rw [cnt, filter_eq_empty_iff.2 fun b hb => H b hb]; simp

/-- The selected columns in the child `t` of the prefix `w`. -/
def child (B : Finset (G p n h)) (r w t : ℕ) : Finset (G p n h) :=
  B.filter fun b => pre p r b.1.val = w ∧ dig p r b.1.val = t

lemma mem_child {B : Finset (G p n h)} {r w t : ℕ} {b : G p n h} :
    b ∈ child B r w t ↔ b ∈ B ∧ pre p r b.1.val = w ∧ dig p r b.1.val = t := mem_filter

/-- An orthogonal pair of size `p ^ v * s`, with `p` prime to `h` and `s`. -/
structure Setup (A B : Finset (G p n h)) (v s : ℕ) : Prop where
  hph : p.Coprime h
  pair : Pair A B
  card : B.card = p ^ v * s
  hs : ¬ p ∣ s

/-- Two columns with the same label first differ at a position of `dual A`. -/
lemma Setup.first {A B : Finset (G p n h)} {v s : ℕ} (H : Setup A B v s) {b b' : G p n h}
    (hb : b ∈ B) (hb' : b' ∈ B) (h2 : b.2 = b'.2) (hne : b ≠ b') :
    ∃ l ∈ dual A, pre p l b.1.val = pre p l b'.1.val ∧ dig p l b.1.val ≠ dig p l b'.1.val := by
  obtain ⟨l, hl, h1⟩ := ne_first h2 hne
  exact ⟨l, H.pair.symm.first H.hph hb hb' h2 hl h1, h1⟩

/-- Inequality (1) for the positions from `d` on. -/
lemma Setup.cut {A B : Finset (G p n h)} {v s : ℕ} (H : Setup A B v s) (d : ℕ) :
    ((dual A).filter (d ≤ ·)).card + (lev B).card ≤ ((lev B).filter (d ≤ ·)).card + v := by
  have h1 := card_filter_add_card_filter_not (s := lev B) (p := (d ≤ ·))
  simp only [not_le] at h1
  rcases le_total d n with hd | hd
  · have := cut_le H.hph H.pair H.card H.hs hd
    omega
  · have h2 : (dual A).filter (d ≤ ·) = ∅ :=
      filter_eq_empty_iff.2 fun l hl => by have := (mem_dual.1 hl).1; omega
    have := card_lev_le H.hph H.card H.hs
    rw [h2, card_empty]; omega

section isolate

variable {A B : Finset (G p n h)} {v s r : ℕ}

/-- When the number of splitting positions of `B` is the valuation, the last one bounds all
positions of `dual A`. -/
lemma Setup.dual_le (H : Setup A B v s) (hv : (lev B).card = v) (hmax : ∀ l ∈ lev B, l ≤ r) :
    ∀ l ∈ dual A, l ≤ r := by
  intro l hl
  by_contra hlr
  have h1 := H.cut (r + 1)
  have h2 : (lev B).filter (r + 1 ≤ ·) = ∅ :=
    filter_eq_empty_iff.2 fun l hl => by have := hmax l hl; omega
  have h3 : 0 < ((dual A).filter (r + 1 ≤ ·)).card :=
    card_pos.2 ⟨l, mem_filter.2 ⟨hl, by omega⟩⟩
  rw [h2, card_empty] at h1
  omega

/-- A child of a prefix at the last splitting position contains each label at most once. -/
lemma Setup.child_inj (H : Setup A B v s) (hv : (lev B).card = v)
    (hmax : ∀ l ∈ lev B, l ≤ r) {b b' : G p n h} (hb : b ∈ B) (hb' : b' ∈ B)
    (h2 : b.2 = b'.2) (h1 : pre p r b.1.val = pre p r b'.1.val)
    (h3 : dig p r b.1.val = dig p r b'.1.val) : b = b' := by
  by_contra hne
  obtain ⟨l, hl, h4, h5⟩ := H.first hb hb' h2 hne
  exact h5 (dig_eq_of_pre (Nat.lt_succ_of_le (H.dual_le hv hmax l hl))
    ((pre_succ_iff _ _ _).2 ⟨h1, h3⟩))

/-- The difference of two children has coefficients divisible by `p` at frequencies for which
`r` is not usable. -/
lemma dv_child (hph : p.Coprime h) (hr : r ∈ lev B) (w : ℕ) {i j : ℕ} (hi : i < p) (hj : j < p)
    {x : ZMod h} (hx : ¬ Us B (some r) x) :
    Dv p (ft (cnt (child B r w i) - cnt (child B r w j)) x) := by
  rw [ft_sub, ft_cnt, ft_cnt]
  have hrn := (mem_lev.1 hr).1
  by_cases hF : F B r x
  swap
  · have : ∑ b ∈ child B r w i, E (0, x) b = ∑ b ∈ child B r w j, E (0, x) b :=
      spl_of_not_F hph hrn hF w i j hi hj
    rw [this, sub_self]; exact Dv.zero
  have h1 : ∃ q < n, q ∉ lev B ∧ r < q ∧ ¬ F B q x := by
    by_contra h2
    push Not at h2
    exact hx ⟨hr, hF, h2⟩
  obtain ⟨q, hq, -, hrq, h2⟩ := h1
  have h3 : ∀ t, Dv p (∑ b ∈ child B r w t, E (0, x) b) := by
    intro t
    have h4 := (spl_of_not_F hph hq h2).peel (fun u => pre p r u = w ∧ dig p r u = t)
      (fun _ => 0) (fun _ => hp.out.pos)
    simp only [pre_pre hrq.le, dig_pre hrq] at h4
    rw [child, ← h4]
    exact ⟨_, isIntegral_sum_E _ _, rfl⟩
  exact (h3 i).sub (h3 j)

/-- Columns agreeing with the prefix `w` up to `m`, following the prescription between `m` and
`r`, and sharing a label with a column above `w`, lie above `w`. -/
lemma Setup.reach (H : Setup A B v s) (hmax : ∀ l ∈ lev B, l ≤ r)
    {m : ℕ} (hm : ∀ l ∈ dual A, m ≤ l → l ∈ lev B) {c : ℕ → ℕ → ℕ} {b b0 : G p n h}
    (hb : b ∈ B) (hb0 : b0 ∈ B) (h2 : b.2 = b0.2)
    (hpre : pre p m b.1.val = pre p m b0.1.val)
    (h3 : ∀ l ∈ lev B, m ≤ l → l < r → dig p l b.1.val = c l (pre p l b.1.val))
    (h4 : ∀ l ∈ lev B, m ≤ l → l < r → dig p l b0.1.val = c l (pre p l b0.1.val)) :
    pre p r b.1.val = pre p r b0.1.val := by
  by_cases hne : b = b0
  · rw [hne]
  obtain ⟨l, hl, h5, h6⟩ := H.first hb hb0 h2 hne
  have hml : m ≤ l := by
    by_contra h7
    exact h6 (dig_eq_of_pre (not_le.1 h7) hpre)
  have hlB := hm l hl hml
  rcases (hmax l hlB).lt_or_eq with h7 | rfl
  · exact absurd (by rw [h3 l hlB hml h7, h4 l hlB hml h7, h5]) h6
  · exact h5

end isolate

end FugledeCyclicDensity
