import Conjectures.YanPengDisjointUnions.Rounding

/-!
# Simultaneous deterministic rounding of two scores
-/

open Finset

set_option linter.unusedSectionVars false

namespace YanPengDisjointUnions

variable {V : Type*} [Fintype V] [DecidableEq V] {ι : Type*}

/-- Linear gain minus a polynomial with nonnegative coefficients. -/
def score (E : Finset ι) (S : ι → Finset V) (g : V → ℝ) (c : ι → ℝ) (x : V → ℝ) : ℝ :=
  ∑ l, g l * x l - pol E S c x

/-- Partial derivative of the score. -/
def grad (E : Finset ι) (S : ι → Finset V) (g : V → ℝ) (c : ι → ℝ) (x : V → ℝ) (l : V) : ℝ :=
  g l - slope E S c x l

variable {E : Finset ι} {S : ι → Finset V} {g : V → ℝ} {c c' : ι → ℝ}

theorem score_dir (hc : ∀ e ∈ E, 0 ≤ c e) {d : V → ℝ} (hd : Dir d) {x : V → ℝ}
    (hx : ∀ i, 0 ≤ x i) (t : ℝ) : score E S g c x + t * ∑ l, d l * grad E S g c x l ≤
      score E S g c (fun l => x l + t * d l) := by
  have h := pol_dir (S := S) hc hd hx t
  unfold score grad
  have e1 : ∑ l, g l * (x l + t * d l) = ∑ l, g l * x l + t * ∑ l, d l * g l := by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun l _ => by ring
  have e2 : ∑ l, d l * (g l - slope E S c x l) = ∑ l, d l * g l - ∑ l, d l * slope E S c x l := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun l _ => by ring
  rw [e1, e2]; linarith

theorem score_update (hc : ∀ e ∈ E, 0 ≤ c e) {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (i : V) (v : ℝ) :
    score E S g c x + (v - x i) * grad E S g c x i ≤ score E S g c (Function.update x i v) := by
  have hd : Dir (fun l => if l = i then (1 : ℝ) else 0) :=
    ⟨i, i, fun l hl _ => by simp [hl], fun h => absurd rfl h⟩
  have h := score_dir (S := S) (g := g) hc hd hx (v - x i)
  have e : (fun l => x l + (v - x i) * (if l = i then (1 : ℝ) else 0)) = Function.update x i v := by
    funext l
    by_cases hl : l = i
    · subst hl; simp
    · simp [hl]
  rw [e] at h
  simpa using h

/-- Rounding a single score on its own support. -/
theorem round_score (hc : ∀ e ∈ E, 0 ≤ c e) : ∀ (n : ℕ) (x : V → ℝ), (frac x).card = n → Cube x →
    ∃ A : Finset V, (∀ i ∈ A, 0 < x i) ∧ score E S g c x ≤ score E S g c (ind A) := by
  intro n
  induction n with
  | zero =>
    intro x hn hx
    refine ⟨univ.filter (fun i => x i = 1), fun i hi => ?_, ?_⟩
    · rw [(mem_filter.1 hi).2]; exact zero_lt_one
    · rw [← ind_of_frac_empty hx (card_eq_zero.1 hn)]
  | succ n ih =>
    intro x hn hx
    obtain ⟨i, hi⟩ : (frac x).Nonempty := by rw [← card_pos]; omega
    have hi' := (mem_filter.1 hi).2
    obtain ⟨v, hv, hs⟩ : ∃ v, (v = 0 ∨ v = 1) ∧ 0 ≤ (v - x i) * grad E S g c x i := by
      rcases le_total 0 (grad E S g c x i) with h | h
      · exact ⟨1, Or.inr rfl, mul_nonneg (by linarith) h⟩
      · exact ⟨0, Or.inl rfl, mul_nonneg_of_nonpos_of_nonpos (by linarith) h⟩
    have hf : frac (Function.update x i v) = (frac x).erase i := by
      ext l
      simp only [frac, mem_filter, mem_univ, true_and, mem_erase]
      by_cases hl : l = i
      · subst hl; rcases hv with h | h <;> simp [h]
      · simp [hl]
    have hcube : Cube (Function.update x i v) := by
      intro l
      by_cases hl : l = i
      · subst hl; rcases hv with h | h <;> simp [h]
      · simpa [hl] using hx l
    obtain ⟨A, hA, hA2⟩ := ih _ (by rw [hf, card_erase_of_mem hi, hn]; rfl) hcube
    refine ⟨A, fun l hl => ?_, ?_⟩
    · by_cases h : l = i
      · rw [h]; exact hi'.1
      · simpa [h] using hA l hl
    · have := score_update (S := S) (g := g) hc (fun i => (hx i).1) i v
      linarith

/-- Fractional disjoint pairs. -/
def Pack (x y : V → ℝ) : Prop := ∀ i, 0 ≤ x i ∧ 0 ≤ y i ∧ x i + y i ≤ 1

noncomputable def shared (x y : V → ℝ) : Finset V := univ.filter (fun i => 0 < x i ∧ 0 < y i)

theorem mem_shared {x y : V → ℝ} {i : V} : i ∈ shared x y ↔ 0 < x i ∧ 0 < y i := by
  simp [shared]

theorem Pack.symm {x y : V → ℝ} (h : Pack x y) : Pack y x :=
  fun i => ⟨(h i).2.1, (h i).1, by linarith [(h i).2.2]⟩

theorem Pack.zero_left {x y : V → ℝ} (h : Pack x y) (i : V) : Pack (Function.update x i 0) y := by
  intro l
  by_cases hl : l = i
  · subst hl; simp only [Function.update_self]; exact ⟨le_rfl, (h l).2.1, by linarith [(h l).1, (h l).2.2]⟩
  · simpa [hl] using h l

theorem shared_zero_left (x y : V → ℝ) (i : V) :
    shared (Function.update x i 0) y = (shared x y).erase i := by
  ext l
  rw [mem_erase, mem_shared, mem_shared]
  by_cases hl : l = i
  · subst hl; simp
  · simp [hl]

theorem shared_comm (x y : V → ℝ) : shared x y = shared y x := by
  ext l; rw [mem_shared, mem_shared, and_comm]

/-- The exchange step: both scores do not decrease and a shared vertex is settled. -/
theorem exch_step (hc : ∀ e ∈ E, 0 ≤ c e) (hc' : ∀ e ∈ E, 0 ≤ c' e) {x y : V → ℝ}
    (hp : Pack x y) {i j : V} (hij : i ≠ j) (hi : i ∈ shared x y) (hj : j ∈ shared x y)
    (fi : x i + y i = 1) (fj : x j + y j = 1) (gi : 0 < grad E S g c x i)
    (gj : 0 < grad E S g c x j)
    (hk : 1 / grad E S g c x i * grad E S g c' y i - 1 / grad E S g c x j * grad E S g c' y j ≤ 0) :
    ∃ x' y', Pack x' y' ∧ shared x' y' ⊂ shared x y ∧ score E S g c x ≤ score E S g c x' ∧
      score E S g c' y ≤ score E S g c' y' := by
  set p := 1 / grad E S g c x i with hpdef
  set q := 1 / grad E S g c x j with hqdef
  have hp0 : 0 < p := by positivity
  have hq0 : 0 < q := by positivity
  rw [mem_shared] at hi hj
  set d : V → ℝ := fun l => if l = i then p else if l = j then -q else 0 with hd
  have hdi : d i = p := by simp [hd]
  have hdj : d j = -q := by simp [hd, hij.symm]
  have hdl : ∀ l, l ≠ i → l ≠ j → d l = 0 := fun l h1 h2 => by simp [hd, h1, h2]
  have hdir : Dir d := ⟨i, j, hdl, fun _ => by rw [hdi, hdj]; nlinarith [mul_pos hp0 hq0]⟩
  have hsum : ∀ f : V → ℝ, ∑ l, d l * f l = p * f i - q * f j := by
    intro f
    rw [← sum_subset (subset_univ {i, j}) (fun l _ hl => by
      simp only [mem_insert, mem_singleton, not_or] at hl
      rw [hdl l hl.1 hl.2, zero_mul]), sum_pair hij, hdi, hdj]
    ring
  set t := min (y i / p) (x j / q) with ht
  have ht0 : 0 < t := lt_min (div_pos hi.2 hp0) (div_pos hj.1 hq0)
  have h1 : t * p ≤ y i := by rw [← le_div_iff₀ hp0]; exact min_le_left _ _
  have h2 : t * q ≤ x j := by rw [← le_div_iff₀ hq0]; exact min_le_right _ _
  have hpp : 0 < t * p := by positivity
  have hqq : 0 < t * q := by positivity
  refine ⟨fun l => x l + t * d l, fun l => y l + t * -d l, ?_, ?_, ?_, ?_⟩
  · intro l
    dsimp only
    by_cases hl : l = i
    · subst hl; rw [hdi]; refine ⟨?_, ?_, ?_⟩ <;> linarith
    by_cases hl2 : l = j
    · subst hl2; rw [hdj]; refine ⟨?_, ?_, ?_⟩ <;> linarith
    rw [hdl l hl hl2]; simpa using hp l
  · rw [Finset.ssubset_iff_subset_ne]
    constructor
    · intro l hl
      rw [mem_shared] at hl ⊢
      by_cases h1 : l = i
      · rw [h1]; exact hi
      by_cases h2 : l = j
      · rw [h2]; exact hj
      rw [hdl l h1 h2] at hl; simpa using hl
    · intro heq
      rcases min_choice (y i / p) (x j / q) with h | h
      · have : i ∈ shared (fun l => x l + t * d l) (fun l => y l + t * -d l) := by
          rw [heq, mem_shared]; exact hi
        rw [mem_shared] at this
        have h3 := this.2
        rw [hdi, ht, h] at h3
        have e : y i / p * -p = -y i := by field_simp
        rw [e] at h3; linarith
      · have : j ∈ shared (fun l => x l + t * d l) (fun l => y l + t * -d l) := by
          rw [heq, mem_shared]; exact hj
        rw [mem_shared] at this
        have h3 := this.1
        rw [hdj, ht, h] at h3
        have e : x j / q * -q = -x j := by field_simp
        rw [e] at h3; linarith
  · have := score_dir (S := S) (g := g) hc hdir (fun l => (hp l).1) t
    rw [hsum] at this
    have e : p * grad E S g c x i - q * grad E S g c x j = 0 := by
      rw [hpdef, hqdef]; field_simp; ring
    rw [e, mul_zero, add_zero] at this
    exact this
  · have := score_dir (S := S) (g := g) hc' hdir.neg (fun l => (hp l).2.1) t
    have e : ∑ l, -d l * grad E S g c' y l =
        -(p * grad E S g c' y i - q * grad E S g c' y j) := by
      rw [← hsum, ← sum_neg_distrib]; exact sum_congr rfl fun l _ => by ring
    rw [e] at this
    nlinarith

/-- Filling the slack at a shared vertex. -/
theorem fill_step (hc : ∀ e ∈ E, 0 ≤ c e) {x y : V → ℝ} (hp : Pack x y) {i : V}
    (hi : i ∈ shared x y) (gi : 0 < grad E S g c x i) :
    ∃ x', Pack x' y ∧ shared x' y = shared x y ∧ score E S g c x ≤ score E S g c x' ∧
      x' i + y i = 1 ∧ ∀ l, l ≠ i → x' l = x l := by
  refine ⟨Function.update x i (1 - y i), ?_, ?_, ?_, by simp, fun l hl => by simp [hl]⟩
  · intro l
    by_cases hl : l = i
    · subst hl; simp only [Function.update_self]
      exact ⟨by linarith [(hp l).1, (hp l).2.2], (hp l).2.1, by linarith⟩
    · simpa [hl] using hp l
  · rw [mem_shared] at hi
    ext l
    rw [mem_shared, mem_shared]
    by_cases hl : l = i
    · subst hl; simp only [Function.update_self]
      exact ⟨fun _ => hi, fun _ => ⟨by linarith [(hp l).2.2], hi.2⟩⟩
    · simp [hl]
  · have := score_update (S := S) (g := g) hc (fun l => (hp l).1) i (1 - y i)
    have := mul_nonneg (by linarith [(hp i).2.2] : 0 ≤ 1 - y i - x i) gi.le
    linarith

theorem drop_step (hc : ∀ e ∈ E, 0 ≤ c e) {x y : V → ℝ} (hp : Pack x y) {i : V}
    (hi : i ∈ shared x y) (gi : grad E S g c x i ≤ 0) :
    ∃ x', Pack x' y ∧ shared x' y ⊂ shared x y ∧ score E S g c x ≤ score E S g c x' := by
  refine ⟨_, hp.zero_left i, ?_, ?_⟩
  · rw [shared_zero_left]; exact erase_ssubset hi
  · have := score_update (S := S) (g := g) hc (fun l => (hp l).1) i 0
    have := mul_nonneg_of_nonpos_of_nonpos (by linarith [(hp i).1] : 0 - x i ≤ 0) gi
    linarith

theorem reduce_shared (hc : ∀ e ∈ E, 0 ≤ c e) (hc' : ∀ e ∈ E, 0 ≤ c' e) :
    ∀ (n : ℕ) (x y : V → ℝ), (shared x y).card = n → Pack x y →
      ∃ x' y', Pack x' y' ∧ (shared x' y').card ≤ 1 ∧ score E S g c x ≤ score E S g c x' ∧
        score E S g c' y ≤ score E S g c' y' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x y hn hp
  by_cases h1 : (shared x y).card ≤ 1
  · exact ⟨x, y, hp, h1, le_rfl, le_rfl⟩
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 (not_le.1 h1)
  -- it suffices to find a pair with fewer shared vertices
  suffices ∃ x' y', Pack x' y' ∧ shared x' y' ⊂ shared x y ∧ score E S g c x ≤ score E S g c x' ∧
      score E S g c' y ≤ score E S g c' y' by
    obtain ⟨x', y', p1, p2, p3, p4⟩ := this
    obtain ⟨x2, y2, q1, q2, q3, q4⟩ := ih _ (hn ▸ card_lt_card p2) x' y' rfl p1
    exact ⟨x2, y2, q1, q2, p3.trans q3, p4.trans q4⟩
  -- dropping on the first side
  have dropx : ∀ x1, Pack x1 y → shared x1 y = shared x y → score E S g c x ≤ score E S g c x1 →
      ∀ l ∈ shared x y, grad E S g c x1 l ≤ 0 →
      ∃ x' y', Pack x' y' ∧ shared x' y' ⊂ shared x y ∧ score E S g c x ≤ score E S g c x' ∧
        score E S g c' y ≤ score E S g c' y' := by
    intro x1 hp1 hs1 hsc l hl hg
    obtain ⟨x', p1, p2, p3⟩ := drop_step hc hp1 (hs1 ▸ hl) hg
    exact ⟨x', y, p1, hs1 ▸ p2, hsc.trans p3, le_rfl⟩
  by_cases g1 : grad E S g c x i ≤ 0
  · exact dropx x hp rfl le_rfl i hi g1
  obtain ⟨x1, p1, p2, p3, p4, p5⟩ := fill_step hc hp hi (not_le.1 g1)
  by_cases g2 : grad E S g c x1 j ≤ 0
  · exact dropx x1 p1 p2 p3 j hj g2
  obtain ⟨x2, q1, q2, q3, q4, q5⟩ := fill_step hc p1 (p2 ▸ hj) (not_le.1 g2)
  have hs2 := q2.trans p2
  have hx2i : x2 i + y i = 1 := by rw [q5 i hij]; exact p4
  by_cases g3 : grad E S g c x2 i ≤ 0
  · exact dropx x2 q1 hs2 (p3.trans q3) i hi g3
  by_cases g4 : grad E S g c x2 j ≤ 0
  · exact dropx x2 q1 hs2 (p3.trans q3) j hj g4
  push Not at g3 g4
  rcases le_total (1 / grad E S g c x2 i * grad E S g c' y i -
      1 / grad E S g c x2 j * grad E S g c' y j) 0 with h | h
  · obtain ⟨x', y', r1, r2, r3, r4⟩ :=
      exch_step hc hc' q1 hij (hs2 ▸ hi) (hs2 ▸ hj) hx2i q4 g3 g4 h
    exact ⟨x', y', r1, hs2 ▸ r2, p3.trans (q3.trans r3), r4⟩
  · obtain ⟨x', y', r1, r2, r3, r4⟩ :=
      exch_step hc hc' q1 hij.symm (hs2 ▸ hj) (hs2 ▸ hi) q4 hx2i g4 g3 (by linarith)
    exact ⟨x', y', r1, hs2 ▸ r2, p3.trans (q3.trans r3), r4⟩

/-- Two disjoint sets whose scores are at least the fractional ones, up to one unit on the
first side. -/
theorem det_round (hc : ∀ e ∈ E, 0 ≤ c e) (hc' : ∀ e ∈ E, 0 ≤ c' e) (hg : ∀ l, g l ≤ 1)
    {x y : V → ℝ} (hp : Pack x y) :
    ∃ A B : Finset V, Disjoint A B ∧ score E S g c x - 1 ≤ score E S g c (ind A) ∧
      score E S g c' y ≤ score E S g c' (ind B) := by
  obtain ⟨x1, y1, p1, p2, p3, p4⟩ := reduce_shared (S := S) (g := g) hc hc' _ x y rfl hp
  obtain ⟨x2, q1, q2, q3⟩ : ∃ x2, Pack x2 y1 ∧ shared x2 y1 = ∅ ∧
      score E S g c x1 - 1 ≤ score E S g c x2 := by
    rcases (shared x1 y1).eq_empty_or_nonempty with h | ⟨i, hi⟩
    · exact ⟨x1, p1, h, by linarith⟩
    · refine ⟨_, p1.zero_left i, ?_, ?_⟩
      · rw [shared_zero_left, ← card_eq_zero, card_erase_of_mem hi]; omega
      · have h1 := score_update (S := S) (g := g) hc (fun l => (p1 l).1) i 0
        have h2 : grad E S g c x1 i ≤ 1 := by
          have := slope_nonneg (S := S) hc (fun l => (p1 l).1) i
          unfold grad; linarith [hg i]
        have h3 := (p1 i).1
        have h4 : x1 i ≤ 1 := by linarith [(p1 i).2.1, (p1 i).2.2]
        nlinarith
  have cx : Cube x2 := fun i => ⟨(q1 i).1, by linarith [(q1 i).2.1, (q1 i).2.2]⟩
  have cy : Cube y1 := fun i => ⟨(q1 i).2.1, by linarith [(q1 i).1, (q1 i).2.2]⟩
  obtain ⟨A, hA1, hA2⟩ := round_score (S := S) (g := g) hc _ x2 rfl cx
  obtain ⟨B, hB1, hB2⟩ := round_score (S := S) (g := g) hc' _ y1 rfl cy
  refine ⟨A, B, ?_, by linarith, by linarith⟩
  rw [disjoint_left]
  intro l hlA hlB
  have : l ∈ shared x2 y1 := mem_shared.2 ⟨hA1 l hlA, hB1 l hlB⟩
  rw [q2] at this
  exact notMem_empty l this

end YanPengDisjointUnions
