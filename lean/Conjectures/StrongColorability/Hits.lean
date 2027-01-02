import Conjectures.StrongColorability.Prob

/-!
# Hits of independent random sets

Independent random sets, one for each color, and the number of points of a fixed set that they cover.
The file has a lower bound that fails with exponentially small probability, and a symmetric form of the
local lemma.
-/

namespace StrongColorability

open Finset PropertyB
open scoped Classical
noncomputable section

/-- The symmetric local lemma for events in a finite product space. The event `Z x` depends on the
coordinates in `I x`, and `Γ x` contains the events that share a coordinate with it. -/
theorem symmetric_lll {V α X : Type} [Fintype V] [DecidableEq V] [Fintype α] [Fintype X] {w : V → α → ℝ}
    (hw : IsProb w) (Z : X → Set (V → α)) (I : X → Finset V)
    (dep : ∀ x, DependsOnSet (· ∈ Z x) (I x)) (Γ : X → Finset X)
    (hΓ : ∀ x y, y ∉ Γ x → Disjoint (I x) (I y)) (D : ℕ) (hD : ∀ x, (Γ x).card ≤ D)
    (rare : ∀ x, 4 * ((D : ℝ) + 1) * Pr w (Z x) ≤ 1) : ∃ ω, ∀ x, ω ∉ Z x := by
  set p : ℝ := 1 / (2 * (D + 1)) with hp
  have p0 : 0 < p := by positivity
  have p1 : p * (2 * (D + 1)) = 1 := by rw [hp]; field_simp
  have pD : (D : ℝ) * p ≤ 1 / 2 := by nlinarith
  have p2 : p ≤ 1 / 2 := by nlinarith [mul_nonneg p0.le (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  have pos := lll (Pr w) (Pr_nonneg hw) (Pr_univ hw) Pr_add univ Z Γ (fun _ => p)
    (fun _ _ => p0.le) (fun _ _ => by linarith) (fun x _ S _ _ hS => by
      have d : DependsOnSet (· ∈ avoid Z S) (S.biUnion I) := fun ω ω' h => by
        refine propext (forall₂_congr fun y hy => not_congr (iff_of_eq (dep y ω ω' fun v hv => ?_)))
        exact h v (mem_biUnion.2 ⟨y, hy, hv⟩)
      rw [Pr_inter_of_disjoint hw (dep x) d ((disjoint_biUnion_right _ _ _).2 fun y hy =>
        hΓ x y (disjoint_left.1 hS hy))]
      refine mul_le_mul_of_nonneg_right ?_ (Pr_nonneg hw _)
      have h1 := one_sub_sum_le_prod (univ ∩ Γ x) (fun _ => p) (fun _ _ => p0.le)
        fun _ _ => by linarith
      rw [sum_const, nsmul_eq_mul, univ_inter] at h1
      have h2 : ((Γ x).card : ℝ) * p ≤ D * p :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hD x)) p0.le
      have h3 : (1 : ℝ) / 2 ≤ ∏ _j ∈ univ ∩ Γ x, (1 - p) := by rw [univ_inter]; linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 p0.le)
      have h4 := mul_le_mul_of_nonneg_left (rare x) p0.le
      nlinarith)
  by_contra hc
  push Not at hc
  have : avoid Z univ = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro ω hω
    obtain ⟨x, hx⟩ := hc ω
    exact hω x (mem_univ x) hx
  rw [this] at pos
  have h0 : Pr w ∅ = 0 := by
    simp only [Pr, Set.mem_empty_iff_false, ite_false]
    exact Ex_const hw 0
  exact pos.ne' h0

lemma prod_one_sub_le {K : Type} [Fintype K] {p : K → ℝ} (h0 : ∀ c, 0 ≤ p c) (h1 : ∀ c, p c ≤ 1)
    {lo hi : ℝ} (hlo : lo ≤ ∑ c, p c) (hhi : ∑ c, p c ≤ hi) :
    lo - hi ^ 2 / 2 ≤ 1 - ∏ c, (1 - p c) := by
  have s0 : 0 ≤ ∑ c, p c := sum_nonneg fun c _ => h0 c
  have key : ∀ S : Finset K, 0 ≤ ∏ c ∈ S, (1 - p c) ∧
      ∏ c ∈ S, (1 - p c) ≤ 1 - ∑ c ∈ S, p c + (∑ c ∈ S, p c) ^ 2 / 2 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert c S hc ih =>
      have hc1 := sub_nonneg.2 (h1 c)
      rw [prod_insert hc, sum_insert hc]
      refine ⟨mul_nonneg hc1 ih.1, (mul_le_mul_of_nonneg_left ih.2 hc1).trans ?_⟩
      have := mul_nonneg (h0 c) (sq_nonneg (∑ c ∈ S, p c))
      nlinarith [sq_nonneg (p c)]
  have h := (key univ).2
  nlinarith

variable {K A V : Type} [Fintype K] [DecidableEq K] [Fintype A]

/-- The points of `S` covered by the sets of the colors. -/
def hit (T : K → A → Finset V) (S : Finset V) (ω : K → A) : Finset V :=
  S.filter fun v => ∃ c, v ∈ T c (ω c)

lemma hit_mean {w : K → A → ℝ} (hw : IsProb w) (T : K → A → Finset V) (S : Finset V) {lo hi : ℝ}
    (h1 : ∀ v ∈ S, lo ≤ ∑ c, ∑ a, w c a * if v ∈ T c a then (1 : ℝ) else 0)
    (h2 : ∀ v ∈ S, ∑ c, ∑ a, w c a * (if v ∈ T c a then (1 : ℝ) else 0) ≤ hi) :
    S.card * (lo - hi ^ 2 / 2) ≤ Ex w fun ω => ((hit T S ω).card : ℝ) := by
  have e : ∀ ω, ((hit T S ω).card : ℝ) =
      ∑ v ∈ S, (1 - ∏ c, (1 - if v ∈ T c (ω c) then (1 : ℝ) else 0)) := by
    intro ω
    rw [hit, card_filter]
    push_cast
    refine sum_congr rfl fun v _ => ?_
    split_ifs with h
    · obtain ⟨c, hc⟩ := h
      rw [prod_eq_zero (mem_univ c) (by rw [ite_eq_left hc, sub_self]), sub_zero]
    · push Not at h
      rw [prod_eq_one fun c _ => by rw [ite_eq_right (h c), sub_zero], sub_self]
  simp only [e, Ex_sum, Ex_sub, Ex_const hw]
  rw [← nsmul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun v hv => ?_
  rw [Ex_prod (w := w) fun c a => 1 - if v ∈ T c a then (1 : ℝ) else 0]
  have e2 : ∀ c, ∑ a, w c a * (1 - if v ∈ T c a then (1 : ℝ) else 0) =
      1 - ∑ a, w c a * if v ∈ T c a then (1 : ℝ) else 0 := fun c => by
    simp only [mul_sub, mul_one, sum_sub_distrib, hw.total]
  simp only [e2]
  refine prod_one_sub_le (fun c => sum_nonneg fun a _ => ?_) (fun c => ?_) (h1 v hv) (h2 v hv)
  · exact mul_nonneg (hw.nonneg _ _) (by split_ifs <;> norm_num)
  · refine (sum_le_sum fun a _ => ?_).trans (hw.total c).le
    exact mul_le_of_le_one_right (hw.nonneg _ _) (by split_ifs <;> norm_num)

/-- **Few hits are unlikely.** Let `q` colors take independent random sets. If every point of `S` has a
total hitting probability between `lo` and `hi`, and the number `F` of hits of one color has a mean of
`F (F - 1)` at most `δ B`, then the colors hit at least `|S| (lo - hi² / 2) - 2 δ q` points of `S` with a
probability at least `1 - exp (- δ² q / (4 B²))`. -/
theorem few_hits {w : K → A → ℝ} (hw : IsProb w) (T : K → A → Finset V) (S : Finset V)
    {lo hi δ : ℝ} {B : ℕ} (hB : 0 < B) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h1 : ∀ v ∈ S, lo ≤ ∑ c, ∑ a, w c a * if v ∈ T c a then (1 : ℝ) else 0)
    (h2 : ∀ v ∈ S, ∑ c, ∑ a, w c a * (if v ∈ T c a then (1 : ℝ) else 0) ≤ hi)
    (h3 : ∀ c, ∑ a, w c a * (((S ∩ T c a).card : ℝ) * ((S ∩ T c a).card - 1)) ≤ δ * B) :
    Pr w {ω | ((hit T S ω).card : ℝ) <
      S.card * (lo - hi ^ 2 / 2) - 2 * δ * Fintype.card K} ≤
      Real.exp (-(δ ^ 2 * Fintype.card K / (4 * B ^ 2))) := by
  have hB' : (0 : ℝ) < B := Nat.cast_pos.2 hB
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  let T' : K → A → Finset V := fun c a => if (S ∩ T c a).card ≤ B then S ∩ T c a else ∅
  have T'B : ∀ c a, (T' c a).card ≤ B := fun c a => by
    simp only [T']; split_ifs with h; exacts [h, by simp]
  have T'T : ∀ c a, T' c a ⊆ S ∩ T c a := fun c a => by
    simp only [T']; split_ifs; exacts [subset_rfl, empty_subset _]
  have sub : ∀ ω, hit T' S ω ⊆ hit T S ω := fun ω v hv => by
    obtain ⟨h, c, hc⟩ := mem_filter.1 hv
    exact mem_filter.2 ⟨h, c, (mem_inter.1 (T'T _ _ hc)).2⟩
  have loss : ∀ ω, ((hit T S ω).card : ℝ) - ∑ c,
      1 / (B : ℝ) * (((S ∩ T c (ω c)).card : ℝ) * ((S ∩ T c (ω c)).card - 1)) ≤
      (hit T' S ω).card := by
    intro ω
    have s1 : hit T S ω ⊆ hit T' S ω ∪ univ.biUnion fun c => (S ∩ T c (ω c)) \ T' c (ω c) := by
      intro v hv
      obtain ⟨h, c, hc⟩ := mem_filter.1 hv
      by_cases h' : v ∈ T' c (ω c)
      · exact mem_union_left _ (mem_filter.2 ⟨h, c, h'⟩)
      · exact mem_union_right _ (mem_biUnion.2
          ⟨c, mem_univ _, mem_sdiff.2 ⟨mem_inter.2 ⟨h, hc⟩, h'⟩⟩)
    have s2 := ((card_le_card s1).trans (card_union_le _ _)).trans
      (Nat.add_le_add_left card_biUnion_le _)
    have s3 : ((hit T S ω).card : ℝ) ≤ (hit T' S ω).card +
        ∑ c, (((S ∩ T c (ω c)) \ T' c (ω c)).card : ℝ) := by exact_mod_cast s2
    have s4 : ∑ c, (((S ∩ T c (ω c)) \ T' c (ω c)).card : ℝ) ≤ ∑ c,
        1 / (B : ℝ) * (((S ∩ T c (ω c)).card : ℝ) * ((S ∩ T c (ω c)).card - 1)) := by
      refine sum_le_sum fun c _ => ?_
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hB']
      simp only [T']
      split_ifs with h
      · rw [sdiff_self]
        rcases Nat.eq_zero_or_pos (S ∩ T c (ω c)).card with h0 | h0
        · rw [h0]; simp
        · have : (1 : ℝ) ≤ (S ∩ T c (ω c)).card := by exact_mod_cast h0
          rw [bot_eq_empty, card_empty, Nat.cast_zero, zero_mul]
          exact mul_nonneg (by linarith) (by linarith)
      · rw [sdiff_empty]
        have : (B : ℝ) + 1 ≤ (S ∩ T c (ω c)).card := by exact_mod_cast not_le.1 h
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  have mean : S.card * (lo - hi ^ 2 / 2) - δ * Fintype.card K ≤
      Ex w fun ω => ((hit T' S ω).card : ℝ) := by
    refine le_trans ?_ (Ex_mono hw loss)
    rw [Ex_sub, Ex_sum]
    refine sub_le_sub (hit_mean hw T S h1 h2) ?_
    have : ∀ c ∈ univ, Ex w (fun ω => 1 / (B : ℝ) * (((S ∩ T c (ω c)).card : ℝ) *
        ((S ∩ T c (ω c)).card - 1))) ≤ δ := by
      intro c _
      rw [Ex_const_mul, Ex_coord hw c fun a => ((S ∩ T c a).card : ℝ) * ((S ∩ T c a).card - 1),
        one_div, inv_mul_eq_div, div_le_iff₀ hB']
      exact h3 c
    refine (sum_le_card_nsmul _ _ _ this).trans_eq ?_
    rw [card_univ, nsmul_eq_mul, mul_comm]
  have one : ∀ (ω : K → A) (c : K) (a b : A), ((hit T' S (Function.update ω c a)).card : ℝ) ≤
      (hit T' S (Function.update ω c b)).card + B := by
    intro ω c a b
    have : hit T' S (Function.update ω c a) ⊆ hit T' S (Function.update ω c b) ∪ T' c a := by
      intro v hv
      obtain ⟨h, c', hc⟩ := mem_filter.1 hv
      by_cases e : c' = c
      · subst e
        rw [Function.update_self] at hc
        exact mem_union_right _ hc
      · rw [Function.update_of_ne e] at hc
        exact mem_union_left _ (mem_filter.2 ⟨h, c', by rwa [Function.update_of_ne e]⟩)
    have := ((card_le_card this).trans (card_union_le _ _)).trans
      (Nat.add_le_add_left (T'B c a) _)
    exact_mod_cast this
  have l0 : 0 ≤ δ / (2 * (B : ℝ) ^ 2) := by positivity
  have tail := lower_tail hw (B := (B : ℝ)) (t := δ * Fintype.card K) l0 (by
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      nlinarith) (f := fun ω => ((hit T' S ω).card : ℝ)) fun ω c a b =>
        abs_sub_le_iff.2 ⟨by linarith [one ω c a b], by linarith [one ω c b a]⟩
  refine (Pr_mono hw fun ω hω => ?_).trans (tail.trans_eq ?_)
  · have h4 : ((hit T' S ω).card : ℝ) ≤ (hit T S ω).card := by exact_mod_cast card_le_card (sub ω)
    have h5 : ((hit T S ω).card : ℝ) <
      S.card * (lo - hi ^ 2 / 2) - 2 * δ * Fintype.card K := hω
    show ((hit T' S ω).card : ℝ) < _
    linarith
  · congr 1
    field_simp
    ring

end
end StrongColorability
