import Mathlib.Tactic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Order.IntermediateValue

/-! # Alternating brackets for the unscaled Narayana kernel

The variable here is a root magnitude, so we evaluate the original
polynomial at its negative. The signs and the degree bound prove
exhaustiveness as well as the strict ordering.
-/

open Polynomial Filter Set
open scoped Topology
noncomputable section
namespace ZengUnscaled


def Sign (i : ℕ) (x : ℝ) : Prop := 0 < (-1 : ℝ)^i * x

def DegreeBound (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ x, p.eval x = f x

structure Roots (q : ℝ) (n : ℕ) (f : ℝ → ℝ) (r : ℕ → ℝ) : Prop where
  pos : ∀ i < n, 0 < r i
  sep : ∀ i, i + 1 < n → r i < q * r (i+1)
  root : ∀ i < n, f (r i) = 0
  only : ∀ x, f x = 0 → ∃ i < n, r i = x
  gap : ∀ i ≤ n, ∀ x, 0 ≤ x → (i = 0 ∨ r (i-1) < x) → (i = n ∨ x < r i) → Sign i (f x)

structure Brackets (q : ℝ) (n : ℕ) (f : ℝ → ℝ) (l u : ℕ → ℝ) : Prop where
  lo : ∀ i < n, 0 ≤ l i
  lt : ∀ i < n, l i < u i
  sep : ∀ i, i + 1 < n → u i ≤ q * l (i+1)
  left : ∀ i < n, Sign i (f (l i))
  right : ∀ i < n, Sign (i+1) (f (u i))

variable {q : ℝ} {n : ℕ} {f : ℝ → ℝ} {r l u : ℕ → ℝ}

theorem Sign.ne {i : ℕ} {x : ℝ} (h : Sign i x) : x ≠ 0 := by
  intro he
  simp [Sign, he] at h

theorem Sign.mul {i : ℕ} {x y : ℝ} (h : Sign i x) (hy : 0 < y) : Sign i (y * x) := by
  unfold Sign
  rw [mul_left_comm]
  exact mul_pos hy h

theorem Sign.of_mul {i : ℕ} {x y : ℝ} (h : Sign i (y * x)) (hy : 0 < y) : Sign i x := by
  unfold Sign at h
  rw [mul_left_comm] at h
  exact (mul_pos_iff_of_pos_left hy).mp h

theorem Sign.turn {i : ℕ} {x : ℝ} : Sign (i+1) (-x) ↔ Sign i x := by
  simp [Sign, pow_succ]

theorem Sign.back {i : ℕ} {x : ℝ} : Sign i (-x) ↔ Sign (i+1) x := by
  simp [Sign, pow_succ]

private theorem increasing (hq : q < 1) (hp : ∀ i < n, 0 < r i)
    (hs : ∀ i, i + 1 < n → r i < q * r (i+1)) {i j : ℕ} (hij : i < j) (hj : j < n) :
    r i < r j := by
  have hstep (k : ℕ) (hk : k+1 < n) : r k < r (k+1) :=
    (hs k hk).trans (mul_lt_of_lt_one_left (hp _ hk) hq)
  induction j, hij using Nat.le_induction with
  | base => exact hstep i hj
  | succ j _ ih => exact (ih (by omega)).trans (hstep j hj)

private theorem exhaustive (hq : q < 1) (hd : DegreeBound n f) (h0 : 0 < f 0)
    (hp : ∀ i < n, 0 < r i) (hs : ∀ i, i + 1 < n → r i < q * r (i+1))
    (hr : ∀ i < n, f (r i) = 0) :
    ∀ x, f x = 0 → ∃ i < n, r i = x := by
  classical
  obtain ⟨p, hd, he⟩ := hd
  have hn : p ≠ 0 := by
    intro h
    rw [← he, h] at h0
    simp at h0
  have hsub : (Finset.range n).image r ⊆ p.roots.toFinset := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hn]
    exact (he _).trans (hr i (Finset.mem_range.mp hi))
  have hinj : InjOn r ↑(Finset.range n) := by
    intro i hi j hj hij
    rcases lt_trichotomy i j with h | h | h
    · exact ((increasing hq hp hs h (Finset.mem_range.mp hj)).ne hij).elim
    · exact h
    · exact ((increasing hq hp hs h (Finset.mem_range.mp hi)).ne hij.symm).elim
  have heq : (Finset.range n).image r = p.roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans hd)
  intro x hx
  have hmem : x ∈ p.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr ((he x).trans hx))
  rw [← heq] at hmem
  simpa using hmem

theorem Brackets.realize (h : Brackets q n f l u) (h0 : 0 < q) (h1 : q < 1)
    (hd : DegreeBound n f) (hf : 0 < f 0) :
    ∃ r, Roots q n f r ∧ ∀ i < n, l i < r i ∧ r i < u i := by
  have hc : Continuous f := by
    obtain ⟨p, _, he⟩ := hd
    exact (funext he : (fun x => p.eval x) = f) ▸ p.continuous
  have hit (i : ℕ) : ∃ x : ℝ, i < n → x ∈ Ioo (l i) (u i) ∧ f x = 0 := by
    by_cases hi : i < n
    · let g (x : ℝ) := (-1 : ℝ)^i * f x
      have hg : Continuous g := continuous_const.mul hc
      have hl : 0 < g (l i) := h.left i hi
      have hu : g (u i) < 0 := by
        have hy : Sign i (-f (u i)) := Sign.back.mpr (h.right i hi)
        simpa [g, Sign] using hy
      obtain ⟨x, hx, he⟩ := intermediate_value_Ioo' (h.lt i hi).le hg.continuousOn
        (show (0 : ℝ) ∈ Ioo (g (u i)) (g (l i)) from ⟨hu, hl⟩)
      exact ⟨x, fun _ => ⟨hx, (mul_eq_zero.mp he).resolve_left (by simp)⟩⟩
    · exact ⟨0, fun h' => (hi h').elim⟩
  choose r hr using hit
  have hp (i : ℕ) (hi : i < n) := (h.lo i hi).trans_lt (hr i hi).1.1
  have hs (i : ℕ) (hi : i+1 < n) : r i < q * r (i+1) :=
    ((hr i (by omega)).1.2.trans_le (h.sep i hi)).trans
      (mul_lt_mul_of_pos_left (hr _ hi).1.1 h0)
  have he (i : ℕ) (hi : i < n) := (hr i hi).2
  have hfull := exhaustive h1 hd hf hp hs he
  refine ⟨r, ⟨hp, hs, he, hfull, ?_⟩, fun i hi => (hr i hi).1⟩
  intro i hi x _ hxl hxr
  obtain ⟨y, hyl, hyr, hy⟩ : ∃ y, (i = 0 ∨ r (i-1) < y) ∧ (i = n ∨ y < r i) ∧
      Sign i (f y) := by
    cases i with
    | zero =>
      refine ⟨0, .inl rfl, ?_, by simpa [Sign] using hf⟩
      by_cases h : 0 = n
      · exact .inl h
      · exact .inr (hp _ (by omega))
    | succ j =>
      refine ⟨u j, .inr (hr j (by omega)).1.2, ?_, h.right j (by omega)⟩
      rcases hi.eq_or_lt with e | e
      · exact .inl e
      · exact .inr ((h.sep j e).trans_lt ((mul_le_of_le_one_left (h.lo _ e) h1.le).trans_lt
          (hr _ e).1.1))
  by_contra hbad
  let g (z : ℝ) := (-1 : ℝ)^i * f z
  have hg : Continuous g := continuous_const.mul hc
  have hz : (0 : ℝ) ∈ uIcc (g x) (g y) :=
    ⟨min_le_of_left_le (le_of_not_gt hbad), le_max_of_le_right (le_of_lt hy)⟩
  obtain ⟨z, ⟨hzl, hzr⟩, hze⟩ := intermediate_value_uIcc hg.continuousOn hz
  obtain ⟨j, hj, rfl⟩ := hfull z ((mul_eq_zero.mp hze).resolve_left (by simp))
  rcases lt_or_ge j i with hj' | hj'
  · have hl : r (i-1) < min x y := lt_min
      (hxl.resolve_left (by omega)) (hyl.resolve_left (by omega))
    have hk : r j ≤ r (i-1) := by
      rcases (show j ≤ i-1 by omega).eq_or_lt with e | e
      · exact le_of_eq (congrArg r e)
      · exact (increasing h1 hp hs e (by omega)).le
    exact (hk.trans_lt hl).not_ge hzl
  · have hu : max x y < r i := max_lt
      (hxr.resolve_left (by omega)) (hyr.resolve_left (by omega))
    have hk : r i ≤ r j := by
      rcases hj'.eq_or_lt with e | e
      · exact le_of_eq (congrArg r e)
      · exact (increasing h1 hp hs e hj).le
    exact (hu.trans_le hk).not_ge hzr

theorem Roots.unique {s : ℕ → ℝ} (hr : Roots q n f r) (hs : Roots q n f s) (hq : q ≤ 1) :
    ∀ i < n, r i = s i := by
  intro i
  induction i with
  | zero =>
    intro hi
    rcases lt_trichotomy (r 0) (s 0) with h | h | h
    · exact ((hs.gap 0 hi.le _ (hr.pos 0 hi).le (.inl rfl) (.inr h)).ne (hr.root 0 hi)).elim
    · exact h
    · exact ((hr.gap 0 hi.le _ (hs.pos 0 hi).le (.inl rfl) (.inr h)).ne (hs.root 0 hi)).elim
  | succ i ih =>
    intro hi
    have he := ih (by omega)
    have rise {x : ℕ → ℝ} (hx : Roots q n f x) : x i < x (i+1) := by
      exact (hx.sep i hi).trans_le (mul_le_of_le_one_left (hx.pos _ hi).le hq)
    rcases lt_trichotomy (r (i+1)) (s (i+1)) with h | h | h
    · have hl : s i < r (i+1) := he ▸ rise hr
      exact ((hs.gap _ hi.le _ (hr.pos _ hi).le (.inr hl) (.inr h)).ne (hr.root _ hi)).elim
    · exact h
    · have hl : r i < s (i+1) := he.symm ▸ rise hs
      exact ((hr.gap _ hi.le _ (hs.pos _ hi).le (.inr hl) (.inr h)).ne (hs.root _ hi)).elim

theorem Roots.dilate (hr : Roots q n f r) {t : ℝ} (ht : 0 < t) :
    Roots q n (fun x => f (t*x)) (fun i => r i / t) where
  pos i hi := div_pos (hr.pos i hi) ht
  sep i hi := by
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right (hr.sep i hi) ht
  root i hi := by rw [mul_div_cancel₀ _ ht.ne', hr.root i hi]
  only x h := by
    obtain ⟨i, hi, e⟩ := hr.only _ h
    exact ⟨i, hi, by rw [e, mul_div_cancel_left₀ _ ht.ne']⟩
  gap i hi x hx hl hu := by
    apply hr.gap i hi _ (mul_nonneg ht.le hx)
    · exact hl.imp_right (fun h => by rw [mul_comm]; exact (div_lt_iff₀ ht).mp h)
    · exact hu.imp_right (fun h => by rw [mul_comm]; exact (lt_div_iff₀ ht).mp h)

theorem Roots.mul (hr : Roots q n f r) {t : ℝ} (ht : 0 < t) :
    Roots q n (fun x => t * f x) r where
  pos := hr.pos
  sep := hr.sep
  root i hi := by simp [hr.root i hi]
  only x h := hr.only x ((mul_eq_zero.mp h).resolve_left ht.ne')
  gap i hi x hx hl hu := (hr.gap i hi x hx hl hu).mul ht

theorem Brackets.persist {F : ℝ → ℝ → ℝ} (h : Brackets q n (F 0) l u)
    (hc : ∀ x, ContinuousAt (fun c => F c x) 0) :
    ∀ᶠ c in 𝓝 (0 : ℝ), Brackets q n (F c) l u := by
  have hw (i : ℕ) (x : ℝ) (hs : Sign i (F 0 x)) : ∀ᶠ c in 𝓝 (0 : ℝ), Sign i (F c x) :=
    (continuousAt_const.mul (hc x)).eventually_const_lt hs
  have hp : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ i ∈ Finset.range n,
      Sign i (F c (l i)) ∧ Sign (i+1) (F c (u i)) := by
    apply (Finset.eventually_all _).mpr
    intro i hi
    exact (hw _ _ (h.left i (Finset.mem_range.mp hi))).and
      (hw _ _ (h.right i (Finset.mem_range.mp hi)))
  filter_upwards [hp] with c hc'
  exact ⟨h.lo, h.lt, h.sep, fun i hi => (hc' i (Finset.mem_range.mpr hi)).1,
    fun i hi => (hc' i (Finset.mem_range.mpr hi)).2⟩
end ZengUnscaled
