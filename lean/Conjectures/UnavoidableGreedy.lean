import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Ordering the positions of an edge

The positions are numbered from 1. When a singleton has weight at least
1 − σ, choosing a largest remaining increment at each step gives all the
interval inequalities in the dense embedding lemma.
-/

namespace UnavoidableGreedy
open Finset
open scoped Classical
noncomputable section

variable {α : Type*} {V : Finset α} {W : Finset α → ℝ}

def inc (W : Finset α → ℝ) (s : Finset α) (x : α) := W (insert x s) - W s

structure Weights (V : Finset α) (W : Finset α → ℝ) : Prop where
  empty : W ∅ = 0
  total : W V = V.card - (1 : ℝ)
  mono : ∀ {s t : Finset α}, s ⊆ t → t ⊆ V → W s ≤ W t
  super : ∀ {s t : Finset α} {x}, s ⊆ t → t ⊆ V → x ∈ V \ t → inc W s x ≤ inc W t x

/-- The value of x at 0 and its values past the last step are unused. -/
structure Order (V : Finset α) where
  S : ℕ → Finset α
  x : ℕ → α
  zero : S 0 = ∅
  mono : Monotone S
  step : ∀ i < V.card, x (i+1) ∈ V \ S i ∧ S (i+1) = insert (x (i+1)) (S i)

theorem Order.sizes (P : Order V) {i : ℕ} (hi : i ≤ V.card) :
    P.S i ⊆ V ∧ (P.S i).card = i := by
  induction i with
  | zero => simp [P.zero]
  | succ i ih =>
    obtain ⟨h,hc⟩ := ih (by omega)
    obtain ⟨hx,he⟩ := P.step i hi
    rw [he, card_insert_of_notMem (mem_sdiff.mp hx).2,hc]
    exact ⟨insert_subset (mem_sdiff.mp hx).1 h,rfl⟩

theorem Order.full (P : Order V) : P.S V.card = V :=
  eq_of_subset_of_card_le (P.sizes le_rfl).1 (P.sizes le_rfl).2.ge

theorem Order.available (P : Order V) {i j : ℕ} (hij : i < j) (hj : j ≤ V.card) :
    P.x j ∈ V \ P.S i := by
  obtain _|j := j
  · omega
  obtain ⟨hx,h⟩ := mem_sdiff.mp (P.step j hj).1
  exact mem_sdiff.mpr ⟨hx,fun hy => h (P.mono (show i ≤ j by omega) hy)⟩

/-- Choose each step by maximizing a score on the remaining positions. -/
theorem greedy (V : Finset α) (hV : V.Nonempty) (score : Finset α → α → ℝ) :
    ∃ P : Order V, ∀ i < V.card, ∀ y ∈ V \ P.S i,
      score (P.S i) y ≤ score (P.S i) (P.x (i+1)) := by
  obtain ⟨z,_⟩ := hV
  let pick (s : Finset α) : α :=
    if h : (V \ s).Nonempty then (exists_max_image _ (score s) h).choose else z
  have best (s : Finset α) (hs : s.card < V.card) :
      pick s ∈ V \ s ∧ ∀ y ∈ V \ s, score s y ≤ score s (pick s) := by
    obtain ⟨y,hy,hn⟩ := exists_mem_notMem_of_card_lt_card hs
    have h : (V \ s).Nonempty := ⟨y,mem_sdiff.mpr ⟨hy,hn⟩⟩
    unfold pick
    rw [dite_eq_left h]
    exact (exists_max_image _ (score s) h).choose_spec
  let S : ℕ → Finset α := Nat.rec ∅ fun _ s => insert (pick s) s
  have step (i : ℕ) : S (i+1) = insert (pick (S i)) (S i) := rfl
  have size (i : ℕ) (hi : i ≤ V.card) : (S i).card = i := by
    induction i with
    | zero => exact card_empty
    | succ i ih =>
      have hc := ih (by omega)
      have hb := best (S i) (by omega)
      rw [step,card_insert_of_notMem (mem_sdiff.mp hb.1).2,hc]
  have opt (i : ℕ) (hi : i < V.card) := best (S i) (by rw [size i hi.le]; exact hi)
  have hm : Monotone S := monotone_nat_of_le_succ fun i => by
    rw [step]
    exact subset_insert _ _
  exact ⟨⟨S,fun i => pick (S (i-1)),rfl,hm,fun i hi => ⟨(opt i hi).1,step i⟩⟩,
    fun i hi => (opt i hi).2⟩

def weight (r : ℕ) (σ : ℝ) (p : ℕ) :=
  1 + (if p = 1 then min (1/(r:ℝ)) σ - 1 else 0) + (if p = r then σ - 1 else 0)

theorem sum_weight {r i j : ℕ} (σ : ℝ) (hij : i < j) (hj : j ≤ r) :
    ∑ p ∈ Ioc i j, weight r σ p = ((j:ℝ)-i) +
      (if i = 0 then min (1/(r:ℝ)) σ - 1 else 0) + (if j = r then σ - 1 else 0) := by
  simp only [weight,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc,
    Nat.cast_sub hij.le,sum_ite_eq',mem_Ioc,
    show (i < 1 ∧ 1 ≤ j) ↔ i = 0 by omega,show (i < r ∧ r ≤ j) ↔ j = r by omega]

/-- Until step j the position chosen at j stays available. Its increment
at i is a lower bound on all the intervening chosen increments. -/
theorem average_bound (hw : Weights V W) (P : Order V)
    (hmax : ∀ i < V.card, ∀ y ∈ V \ P.S i, inc W (P.S i) y ≤ inc W (P.S i) (P.x (i+1)))
    {i j : ℕ} (hij : i < j) (hj : j ≤ V.card) :
    ((j:ℝ)-i) * inc W (P.S i) (P.x j) ≤ W V - W (P.S i) := by
  have step (l : ℕ) (hi : i ≤ l) (hl : l < j) :
      inc W (P.S i) (P.x j) ≤ W (P.S (l+1)) - W (P.S l) := by
    have hv := hl.trans_le hj
    have hx := P.available hl hj
    rw [(P.step _ hv).2]
    exact (hw.super (P.mono hi) (P.sizes hv.le).1 hx).trans (hmax _ hv _ hx)
  have bound (l : ℕ) (hi : i ≤ l) (hl : l ≤ j) :
      ((l:ℝ)-i) * inc W (P.S i) (P.x j) ≤ W (P.S l) - W (P.S i) := by
    induction l,hi using Nat.le_induction with
    | base => simp
    | succ l hi ih =>
      rw [Nat.cast_succ]
      linarith [ih (by omega),step l hi hl]
  exact (bound j hij.le le_rfl).trans
    (sub_le_sub (hw.mono (P.sizes hj).1 Subset.rfl) le_rfl)

private theorem interval_bound {σ d w : ℝ} {i j r : ℕ} (hr : 2 ≤ r)
    (hσ : 0 ≤ σ) (hij : i < j) (hj : j ≤ r)
    (hd : ((j:ℝ)-i)*d ≤ (r:ℝ)-1-w) (hw : 0 ≤ w) (hfirst : 0 < i → 1-σ ≤ w) :
    d + ∑ p ∈ Ioc i j, weight r σ p ≤ (r:ℝ)-1+σ := by
  rw [sum_weight σ hij hj]
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hpos : (0:ℝ) < r := by linarith
  have hg : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
  have hm := min_le_right (1 / (r:ℝ)) σ
  apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ)-i by linarith)
  by_cases hi : i = 0
  · subst i
    simp only [ite_true,Nat.cast_zero,sub_zero] at hd hg ⊢
    by_cases h : j = r
    · subst j
      rw [ite_eq_left rfl]
      have ha := (le_div_iff₀ hpos).mp (min_le_left (1 / (r:ℝ)) σ)
      linarith
    · rw [ite_eq_right h]
      have hj' : (j:ℝ)+1 ≤ r := by exact_mod_cast (show j+1 ≤ r by omega)
      linarith [mul_nonneg (show 0 ≤ (j:ℝ)-1 by linarith)
        (show 0 ≤ (r:ℝ)-1-j by linarith),
        mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg j)]
  · rw [ite_eq_right hi]
    have hi' : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
    by_cases h : j = r
    · subst j
      rw [ite_eq_left rfl]
      linarith [mul_nonneg (show 0 ≤ (i:ℝ)-1 by linarith)
        (show 0 ≤ (r:ℝ)-i-1 by linarith)]
    · rw [ite_eq_right h]
      have hj' : (j:ℝ)+1 ≤ r := by exact_mod_cast (show j+1 ≤ r by omega)
      linarith [hfirst (by omega),mul_nonneg (show 0 ≤ (j:ℝ)-i-1 by linarith)
        (show 0 ≤ (r:ℝ)-2+σ-((j:ℝ)-i) by linarith)]

/-- The large-singleton case of the ordering lemma, including both endpoints
of the weight sequence even when there are no interior weights. -/
theorem large_singleton (hr : 2 ≤ V.card) (hw : Weights V W) {σ : ℝ} (hσ : 0 ≤ σ)
    (hbig : ∃ y ∈ V, 1-σ ≤ W {y}) :
    ∃ P : Order V, ∀ i j : ℕ, i < j → j ≤ V.card →
      inc W (P.S i) (P.x j) + ∑ p ∈ Ioc i j, weight V.card σ p ≤ (V.card:ℝ)-1+σ := by
  obtain ⟨y,hy,hyw⟩ := hbig
  obtain ⟨P,hmax⟩ := greedy V ⟨y,hy⟩ (inc W)
  refine ⟨P,fun i j hij hj => ?_⟩
  have hd := average_bound hw P hmax hij hj
  rw [hw.total] at hd
  have hs := (P.sizes (hij.le.trans hj)).1
  refine interval_bound hr hσ hij hj hd (by rw [← hw.empty]; exact hw.mono (empty_subset _) hs) ?_
  intro hi
  have h := hmax 0 (by omega) y (by simp [P.zero,hy])
  have he : W {y} ≤ W (P.S 1) := by
    rw [(P.step 0 (by omega)).2]
    simpa [inc,P.zero] using h
  exact (hyw.trans he).trans (hw.mono (P.mono hi) hs)

end
end UnavoidableGreedy
