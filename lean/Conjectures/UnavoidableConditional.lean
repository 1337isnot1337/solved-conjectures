import Conjectures.UnavoidableGreedy
import Conjectures.UnavoidablePrefixes
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

/-!
# Conditional probabilities in the dense hypergraph embedding

The sample space is a finite family of tuples, with uniform measure.
A single count on each conditioning fiber controls both lower bounds
in (2). Summing over all triples of two sets and a coordinate gives a
loss constant independent of the number of values per coordinate.
-/

namespace UnavoidableConditional
open Finset UnavoidableGreedy
open scoped Classical
noncomputable section

variable {α P I Ω : Type*}

def cell (S : Finset α) (p : α → P) (a : P) := S.filter fun x => p x = a

def prob (S : Finset α) (p : α → P) (a : P) : ℝ :=
  ((cell S p a).card : ℝ) / S.card

private theorem total [Fintype P] (S : Finset α) (p : α → P) :
    ∑ a, ((cell S p a).card : ℝ) = S.card := by
  exact_mod_cast (card_eq_sum_card_fiberwise (s := S) (t := univ) (f := p)
    (fun _ _ => mem_univ _)).symm

private theorem mass [Fintype P] (S : Finset α) (p : α → P) :
    ∑ a, prob S p a ≤ 1 := by
  unfold prob
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,total,← div_eq_mul_inv]
  by_cases h : S.card = 0
  · simp [h]
  exact le_of_eq (div_self (Nat.cast_ne_zero.mpr h))

private theorem inside {S : Finset α} (p : α → P) {x : α} (hx : x ∈ S) :
    x ∈ cell S p (p x) := mem_filter.mpr ⟨hx,rfl⟩

/-- Upper bound the number of outcomes whose conditional probability
falls below a reference function of total mass at most two, divided by K. -/
theorem bad_count [Fintype P] [Fintype Ω] (S : Finset α) (p : α → P) (q : α → Ω)
    (ref : P → Ω → ℝ) (hn : ∀ a b, 0 ≤ ref a b) (hm : ∀ a, ∑ b, ref a b ≤ 2)
    {K : ℝ} (hk : 0 ≤ K) :
    K * ((S.filter fun x => K * prob (cell S p (p x)) q (q x) < ref (p x) (q x)).card : ℝ)
      ≤ 2 * S.card := by
  let B := S.filter fun x => K * prob (cell S p (p x)) q (q x) < ref (p x) (q x)
  have single (a : P) (b : Ω) :
      K * ((cell (cell B p a) q b).card : ℝ) ≤ ref a b * (cell S p a).card := by
    have sub : cell (cell B p a) q b ⊆ cell (cell S p a) q b :=
      filter_subset_filter _ (filter_subset_filter _ (filter_subset _ _))
    by_cases h : (cell (cell B p a) q b).Nonempty
    · obtain ⟨x,hx⟩ := h
      obtain ⟨ha,hb⟩ := mem_filter.mp hx
      obtain ⟨hx,he⟩ := mem_filter.mp ha
      obtain ⟨hs,hlt⟩ := mem_filter.mp hx
      have hd : (0:ℝ) < (cell S p a).card :=
        Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hs,he⟩⟩)
      rw [he,hb,prob,← mul_div_assoc,div_lt_iff₀ hd] at hlt
      exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sub)) hk).trans hlt.le
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,mul_zero]
    exact mul_nonneg (hn a b) (Nat.cast_nonneg _)
  change K * (B.card:ℝ) ≤ _
  rw [← total B p,← total S p,mul_sum,mul_sum]
  apply sum_le_sum
  intro a _
  rw [← total (cell B p a) q,mul_sum]
  have ht := sum_le_sum (s := univ) fun b _ => single a b
  rw [← sum_mul] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (hm a) (Nat.cast_nonneg _))

def project (A : Finset I) (x : I → Ω) : I → Option Ω :=
  fun i => if i ∈ A then some (x i) else none

def point (S : Finset (I → Ω)) (x : I → Ω) (A : Finset I) (i : I) :=
  prob (cell S (project A) (project A x)) (fun y => y i) (x i)

theorem point_eq_conditional (S : Finset (I → Ω)) (x : I → Ω) (A : Finset I) (i : I) :
    point S x A i = UnavoidablePrefixes.conditional S (project A) x (fun y => y i = x i) := rfl

variable [Fintype I] [Fintype Ω] {S : Finset (I → Ω)} {x : I → Ω}

def loss (r : ℕ) : ℝ := 4 * (2^r : ℝ) * (2^r : ℝ) * r

private theorem loss_gt {r : ℕ} (hr : 2 ≤ r) : 1 < loss r := by
  have h : 1 ≤ (2:ℝ)^r := one_le_pow₀ (by norm_num)
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  unfold loss
  have h₁ : (4:ℝ) ≤ 4*2^r := by linarith
  have h₂ : (4:ℝ) ≤ 4*2^r*2^r := by nlinarith
  nlinarith

private def prior (S : Finset (I → Ω)) (A : Finset I) (i : I)
    (a : I → Option Ω) (v : Ω) :=
  1/(Fintype.card Ω:ℝ) + prob (cell S (project A) (fun j => if j ∈ A then a j else none))
    (fun y => y i) v

omit [Fintype I] in
private theorem reference {A T : Finset I} (h : A ⊆ T) (i : I) :
    prior S A i (project T x) (x i) = 1/(Fintype.card Ω:ℝ) + point S x A i := by
  have he : (fun j => if j ∈ A then project T x j else none) = project A x := by
    funext j
    by_cases hj : j ∈ A
    · simp [hj,project,h hj]
    simp [hj,project]
  rw [prior,he]
  rfl

/-- At least half the outcomes satisfy both multiplicative estimates,
simultaneously over all nested sets and all coordinates. -/
theorem simultaneous (hr : 2 ≤ Fintype.card I) (hn : 0 < Fintype.card Ω)
    (S : Finset (I → Ω)) :
    ∃ G ⊆ S, S.card ≤ 2*G.card ∧ ∀ x ∈ G, ∀ A T : Finset I, A ⊆ T → ∀ i : I,
      1/(Fintype.card Ω:ℝ) + point S x A i ≤ loss (Fintype.card I) * point S x T i := by
  let K := loss (Fintype.card I)
  have hk : 0 < K := zero_lt_one.trans (loss_gt hr)
  let J := Finset I × Finset I × I
  let bad (t : J) := S.filter fun x =>
    K * point S x t.2.1 t.2.2 < prior S t.1 t.2.2 (project t.2.1 x) (x t.2.2)
  have hb (t : J) : K * ((bad t).card:ℝ) ≤ 2 * S.card := by
    apply bad_count S (project t.2.1) (fun y => y t.2.2) (prior S t.1 t.2.2) _ _ hk.le
    · intro a b
      unfold prior prob
      positivity
    intro a
    unfold prior
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,
      mul_one_div,div_self (Nat.cast_ne_zero.mpr hn.ne')]
    exact (add_le_add le_rfl (mass _ _)).trans (by norm_num)
  let B := univ.biUnion bad
  have hsize : 2 * B.card ≤ S.card := by
    have hb' : K * (B.card:ℝ) ≤ (Fintype.card J:ℝ) * (2 * S.card) := by
      calc
        _ ≤ K * ((∑ t, (bad t).card : ℕ):ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_biUnion_le) hk.le
        _ = ∑ t, K * ((bad t).card:ℝ) := by rw [Nat.cast_sum,mul_sum]
        _ ≤ ∑ _t : J, (2:ℝ)*S.card := sum_le_sum fun t _ => hb t
        _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ]
    have he : K = 4 * (Fintype.card J:ℝ) := by
      simp only [K,loss,J,Fintype.card_prod,Fintype.card_finset,Nat.cast_mul,
        Nat.cast_pow,Nat.cast_ofNat]
      ring
    have hv : (2:ℝ) * B.card ≤ S.card := by
      apply le_of_mul_le_mul_left _ hk
      rw [he] at hb' ⊢
      linarith
    exact_mod_cast hv
  refine ⟨S \ B,sdiff_subset,?_,?_⟩
  · have ht := le_card_sdiff (s := B) (t := S)
    omega
  intro x hx A T h i
  obtain ⟨hs,hh⟩ := mem_sdiff.mp hx
  by_contra! hlt
  apply hh
  refine mem_biUnion.mpr ⟨(A,T,i),mem_univ _,mem_filter.mpr ⟨hs,?_⟩⟩
  exact hlt.trans_eq (reference h i).symm

/-- Logarithmic concentration of the coordinate values seen at x. -/
def D (S : Finset (I → Ω)) (x : I → Ω) (A : Finset I) :=
  (A.card:ℝ) * Real.log (Fintype.card Ω) + Real.log (prob S (project A) (project A x))

omit [Fintype I] [Fintype Ω] in
private theorem proj_eq {A : Finset I} {u v : I → Ω} :
    project A u = project A v ↔ ∀ j ∈ A, u j = v j := by
  constructor
  · intro h j hj
    simpa [project,hj] using congrFun h j
  intro h
  funext j
  by_cases hj : j ∈ A
  · simp [project,hj,h j hj]
  simp [project,hj]

omit [Fintype I] [Fintype Ω] in
private theorem add_cell (A : Finset I) (i : I) :
    cell S (project (insert i A)) (project (insert i A) x) =
      cell (cell S (project A) (project A x)) (fun y => y i) (x i) := by
  ext y
  simp only [cell,mem_filter,proj_eq,forall_mem_insert]
  exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩

omit [Fintype I] in
theorem D_empty : D S x ∅ = 0 := by
  have he : cell S (project ∅) (project ∅ x) = S := by
    ext y
    simp [cell,proj_eq]
  rw [D,prob,he,Real.log_div_self]
  simp

theorem D_full (hx : x ∈ S) :
    D S x univ = Real.log ((Fintype.card Ω:ℝ)^Fintype.card I / S.card) := by
  have he : cell S (project univ) (project univ x) = {x} := by
    ext y
    simp only [cell,mem_filter,proj_eq,mem_univ,true_implies,mem_singleton]
    exact ⟨fun h => funext h.2,by rintro rfl; exact ⟨hx,fun _ => rfl⟩⟩
  have hs : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr ⟨x,hx⟩)
  have hp : (0:ℝ) < (Fintype.card Ω:ℝ)^Fintype.card I := by
    have ht := card_le_univ S
    rw [Fintype.card_fun] at ht
    exact hs.trans_le (by exact_mod_cast ht)
  rw [D,prob,he,card_singleton,Nat.cast_one,Real.log_div one_ne_zero hs.ne',
    Real.log_one,Real.log_div hp.ne' hs.ne',Real.log_pow,card_univ]
  ring

omit [Fintype I] in
theorem D_increment (hx : x ∈ S) {A : Finset I} {i : I} (hi : i ∉ A) :
    inc (D S x) A i = Real.log (Fintype.card Ω) + Real.log (point S x A i) := by
  have hs : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr ⟨x,hx⟩)
  have hp (A : Finset I) : (0:ℝ) < (cell S (project A) (project A x)).card :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨x,inside _ hx⟩)
  rw [inc,D,D,point,prob,prob,prob,← add_cell,
    Real.log_div (hp _).ne' hs.ne',Real.log_div (hp _).ne' hs.ne',
    Real.log_div (hp _).ne' (hp _).ne',card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
  ring

def C (r : ℕ) := Real.log (loss r)

/-- The two approximate increment bounds in (2). -/
def Good (S : Finset (I → Ω)) (x : I → Ω) : Prop :=
  ∀ A T : Finset I, A ⊆ T → ∀ i ∉ T,
    -C (Fintype.card I) ≤ inc (D S x) A i ∧
    inc (D S x) A i - C (Fintype.card I) ≤ inc (D S x) T i

private theorem log_bounds {n K a b : ℝ} (hn : 0 < n) (hk : 0 < K)
    (ha : 0 < a) (hb : 0 < b) (h₁ : 1/n + a ≤ K*a) (h₂ : 1/n + a ≤ K*b) :
    -Real.log K ≤ Real.log n + Real.log a ∧
    Real.log n + Real.log a - Real.log K ≤ Real.log n + Real.log b := by
  have hl := one_div_pos.mpr hn
  have h := Real.log_le_log hl ((le_add_of_nonneg_right ha.le).trans h₁)
  have h' := Real.log_le_log ha ((le_add_of_nonneg_left hl.le).trans h₂)
  rw [Real.log_div one_ne_zero hn.ne',Real.log_one,Real.log_mul hk.ne' ha.ne'] at h
  rw [Real.log_mul hk.ne' hb.ne'] at h'
  constructor <;> linarith only [h,h']

omit [Fintype I] [Fintype Ω] in
theorem point_pos (hx : x ∈ S) (B : Finset I) (i : I) : 0 < point S x B i := by
    rw [point,prob,← add_cell]
    have hp (A : Finset I) : (0:ℝ) < (cell S (project A) (project A x)).card :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨x,inside _ hx⟩)
    exact div_pos (hp _) (hp _)

theorem half_good (hr : 2 ≤ Fintype.card I) (hn : 0 < Fintype.card Ω)
    (S : Finset (I → Ω)) :
    ∃ G ⊆ S, S.card ≤ 2*G.card ∧ ∀ x ∈ G, Good S x := by
  obtain ⟨G,hs,hg,h⟩ := simultaneous hr hn S
  refine ⟨G,hs,hg,fun x hx A T hsub i hi => ?_⟩
  have ha : i ∉ A := fun ha => hi (hsub ha)
  rw [D_increment (hs hx) ha,D_increment (hs hx) hi,C]
  exact log_bounds (Nat.cast_pos.mpr hn) (zero_lt_one.trans (loss_gt hr))
    (point_pos (hs hx) A i) (point_pos (hs hx) T i)
    (h x hx A A Subset.rfl i) (h x hx A T hsub i)

def F (S : Finset (I → Ω)) (x : I → Ω) (A : Finset I) :=
  D S x A + C (Fintype.card I) * (A.card:ℝ)^2

def W (S : Finset (I → Ω)) (x : I → Ω) (A : Finset I) :=
  ((Fintype.card I:ℝ)-1) / F S x univ * F S x A

theorem F_inc {A : Finset I} {i : I} (hi : i ∉ A) :
    inc (F S x) A i = inc (D S x) A i + C (Fintype.card I) * (2*A.card+1) := by
  rw [inc,F,F,inc,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
  ring

theorem C_pos {r : ℕ} (hr : 2 ≤ r) : 0 < C r := Real.log_pos (loss_gt hr)

theorem F_pos (hr : 2 ≤ Fintype.card I) (hx : x ∈ S) : 0 < F S x univ := by
  have hs : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr ⟨x,hx⟩)
  have ht := card_le_univ S
  rw [Fintype.card_fun] at ht
  have hb : (S.card:ℝ) ≤ (Fintype.card Ω:ℝ)^Fintype.card I := by exact_mod_cast ht
  have hp : (0:ℝ) < Fintype.card I := Nat.cast_pos.mpr (by omega)
  rw [F,D_full hx,card_univ]
  exact add_pos_of_nonneg_of_pos (Real.log_nonneg ((one_le_div hs).mpr hb))
    (mul_pos (C_pos hr) (pow_pos hp _))

private theorem F_mono (hr : 2 ≤ Fintype.card I) (hg : Good S x)
    {A B : Finset I} (hs : A ⊆ B) : F S x A ≤ F S x B := by
  have h (T : Finset I) : F S x A ≤ F S x (T ∪ A) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T _ ih =>
      rw [insert_union]
      by_cases hi : i ∈ T ∪ A
      · rwa [insert_eq_of_mem hi]
      apply ih.trans
      apply sub_nonneg.mp
      change 0 ≤ inc (F S x) (T ∪ A) i
      rw [F_inc hi]
      have ht := (hg _ _ Subset.rfl i hi).1
      linarith [mul_nonneg (C_pos hr).le (Nat.cast_nonneg (α := ℝ) (T ∪ A).card)]
  simpa only [union_eq_left.mpr hs] using h B

private theorem F_super (hr : 2 ≤ Fintype.card I) (hg : Good S x)
    {A B : Finset I} (hs : A ⊆ B) {i : I} (hi : i ∉ B) :
    inc (F S x) A i ≤ inc (F S x) B i := by
  by_cases he : A = B
  · rw [he]
  have hc : (A.card:ℝ)+1 ≤ B.card := by
    exact_mod_cast (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,he⟩))
  rw [F_inc (fun ha => hi (hs ha)),F_inc hi]
  have ht := (hg A B hs i hi).2
  linarith [mul_le_mul_of_nonneg_left hc (C_pos hr).le,C_pos hr]

/-- Correcting by C times the square of the subset size and scaling to
total r−1 gives the hypotheses of the exact ordering lemma. -/
theorem weights (hr : 2 ≤ Fintype.card I) (hx : x ∈ S) (hg : Good S x) :
    Weights univ (W S x) := by
  have hc : (2:ℝ) ≤ Fintype.card I := by exact_mod_cast hr
  have hp := F_pos hr hx
  have hn : 0 ≤ ((Fintype.card I:ℝ)-1) / F S x univ :=
    div_nonneg (by linarith) hp.le
  constructor
  · simp [W,F,D_empty]
  · rw [W,div_mul_cancel₀ _ hp.ne',card_univ]
  · intro A B h _
    exact mul_le_mul_of_nonneg_left (F_mono hr hg h) hn
  intro A B i h _ hi
  rw [inc,inc,W,W,W,W,← mul_sub,← mul_sub]
  exact mul_le_mul_of_nonneg_left (F_super hr hg h (mem_sdiff.mp hi).2) hn

end
end UnavoidableConditional
