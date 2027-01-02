import Conjectures.StrongColorability.Weights

/-!
# The average weight of the rule

One stage loses only an amount that is small on the average over its shared choices. Summed over the
stages, the losses at the terminal step telescope, because every leaf lowers the total weight by one.
-/

namespace StrongColorability

open Finset
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {s : ℕ} {C : Type}

/-- The requirements on a graph and a coloring. -/
structure Fit (D : ℕ) (G : SimpleGraph (ι × Fin s)) (col : ι → C) : Prop where
  parted : Parted G
  deg : ∀ a, (univ.filter (G.Adj a)).card ≤ D
  apart : ∀ u v, col u = col v → v ∈ ball (pg G) 6 u → u = v

/-- The bound for the change of one coordinate in one move. -/
def chg (s D : ℕ) : ℕ := 2 * s * (s * D + 1) ^ 3

variable {D K h n₁ n₂ : ℕ} {G : SimpleGraph (ι × Fin s)} {col : ι → C} {w : ι × Fin s → ℕ}

lemma pg_deg (hD : ∀ a, (univ.filter (G.Adj a)).card ≤ D) (i : ι) :
    (univ.filter ((pg G).Adj i)).card ≤ s * D := by
  have sub : univ.filter ((pg G).Adj i) ⊆
      (univ : Finset (Fin s)).biUnion fun a => (univ.filter (G.Adj (i, a))).image Prod.fst := by
    intro j hj
    obtain ⟨-, -, a, b, e⟩ := mem_filter.1 hj
    exact mem_biUnion.2 ⟨a, mem_univ _, mem_image.2 ⟨(j, b), by simpa using e, rfl⟩⟩
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ D fun a _ =>
    card_image_le.trans (hD _)).trans ?_)
  simp

lemma Fit.ball_le (f : Fit D G col) (i : ι) : 2 * s * (ballF (pg G) 3 i).card ≤ chg s D :=
  Nat.mul_le_mul_left _ (card_ballF_le _ (pg_deg f.deg) 3 i)

/-- `s` times the weight of a choice, minus the total weight. -/
def gap (s : ℕ) (w : ι × Fin s → ℕ) (R : ι → Option (Fin s)) : ℝ :=
  s * (∑ i, val w R i : ℕ) - (∑ a, w a : ℕ)

/-- The number of parts in which the search has a move. -/
def e₁ (D : ℕ) (G : SimpleGraph (ι × Fin s)) (w : ι × Fin s → ℕ) (col : ι → C)
    (c : Stage C h n₁ n₂) : ℕ :=
  ((starOpt G (top w) h (chg s D) col).enabled (sea (chg s D) G w col c)).card

/-- The number of leaves on the chosen level. -/
def yl (D : ℕ) (G : SimpleGraph (ι × Fin s)) (w : ι × Fin s → ℕ) (col : ι → C)
    (c : Stage C h n₁ n₂) : ℕ :=
  (univ.filter (Lf G (sea (chg s D) G w col c) (c.2.1 + 1))).card

/-- The number of parts in which the reversal has a move. -/
def e₂ (D : ℕ) (G : SimpleGraph (ι × Fin s)) (w : ι × Fin s → ℕ) (col : ι → C)
    (c : Stage C h n₁ n₂) (I : ι → Option (Fin s)) : ℕ :=
  ((revOpt G (Good G (top w) (sea (chg s D) G w col c) (c.2.1 + 1)) I col).enabled
    (undo (chg s D) G w col c I)).card

section Fixed
variable (f : Fit D G col) (c : Stage C h n₁ n₂)
include f

lemma sea_ok (i : ι) : okS G (top w) h (sea (chg s D) G w col c) i :=
  Opt.run_ok (D := starOpt G (top w) h (chg s D) col) f.apart (starOpt_reads f.parted col) _ _
    (fun i => st0_ok i) i

lemma leaves_bound (c : Stage C h n₁ n₂) :
    (univ.filter (ZY G (sea (chg s D) G w col c) (c.2.1 + 1))).card +
      ∑ a, nxt (chg s D) G w col c a ≤ ∑ a, w a :=
  leaves_le_loss (sea_ok f c)

/-- The loss of a reversal. -/
lemma undo_value (hs : 2 * D ≤ s) {I : ι → Option (Fin s)}
    (hI : Pit G (nxt (chg s D) G w col c) I) :
    Pit G w (undo (chg s D) G w col c I) ∧
      gap s (nxt (chg s D) G w col c) I - s * (yl D G w col c + (1 + D) * e₁ D G w col c
        + e₂ D G w col c I) ≤ gap s w (undo (chg s D) G w col c I) := by
  set S := sea (chg s D) G w col c with hS
  set j : ℕ := c.2.1 + 1 with hj
  have j1 : 0 < j := Nat.succ_pos _
  have j2 : j ≤ h := c.2.1.isLt
  have ok := sea_ok (w := w) f c
  set gd := Good G (top w) S j with hgd
  have start : ∀ i, (revOpt G gd I col).ok i I := fun i =>
    ⟨.inl rfl, fun a b e ha => (hI (i, a) ha).2 b e⟩
  have ok' : ∀ i, (revOpt G gd I col).ok i (undo (chg s D) G w col c I) :=
    Opt.run_ok (D := revOpt G gd I col) f.apart (revOpt_reads f.parted) _ _ start
  obtain ⟨p1, p2⟩ := reverse (F := (revOpt G gd I col).enabled (undo (chg s D) G w col c I)) ok hI
    (fun i => (ok' i).1) (fun a b e => (ok' a.1).2 a.2 b e) fun y hy hyF hne => by
      by_contra hc
      push Not at hc
      exact hyF (rev_enabled f.parted (fun i a b ha hb =>
        (Prod.ext_iff.1 (ch_part_unique (a := (i, a)) (b := (i, b)) ha.1.1 hb.1.1 rfl)).2) ok' hy hne hc)
  refine ⟨p1, ?_⟩
  have q1 := card_centers (M := chg s D) (col := col) f.parted f.ball_le ok rfl j
  have q2 := card_not_good (M := chg s D) (col := col) f.parted f.ball_le ok rfl j1 j2
  have q3 := loss_le (w := w) (S := S) (j := j) f.deg
  have t1 : ((∑ i, val (nxt (chg s D) G w col c) I i : ℕ) : ℝ) +
      ((univ.filter (Good G (top w) S j)).card : ℝ) ≤
      (∑ i, val w (undo (chg s D) G w col c I) i : ℕ) + e₂ D G w col c I := by exact_mod_cast p2
  have t2 : ((univ.filter (ZX S j)).card : ℝ) ≤ (univ.filter (ZY G S j)).card +
      s * e₁ D G w col c := by exact_mod_cast q1
  have t3 : ((univ.filter (ZY G S j)).card : ℝ) ≤ (univ.filter (Good G (top w) S j)).card +
      yl D G w col c + e₁ D G w col c := by exact_mod_cast q2
  have t4 : ((∑ a, w a : ℕ) : ℝ) ≤ (∑ a, nxt (chg s D) G w col c a : ℕ) +
      D * ((univ.filter (ZX S j)).card + (univ.filter (ZY G S j)).card) := by exact_mod_cast q3
  have t5 : (2 : ℝ) * D ≤ s := by exact_mod_cast hs
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  unfold gap
  have u1 := mul_le_mul_of_nonneg_left t1 hs0
  have u2 := mul_le_mul_of_nonneg_left t2 hD
  have u3 := mul_le_mul_of_nonneg_left t3 hs0
  have u4 := mul_le_mul_of_nonneg_right t5
    (Nat.cast_nonneg (α := ℝ) (univ.filter (ZY G S j)).card)
  nlinarith

/-- The loss at the terminal stage. -/
lemma terminal_value (hK : ∀ a, w a ≤ K) :
    Pit G w (fun i => (sea (chg s D) G w col c i).1) ∧
      - (2 * s * K * D) * ((∑ a, w a : ℕ) - (∑ a, nxt (chg s D) G w col c a : ℕ) : ℝ)
        - s * K * (D * s + 1) * e₁ D G w col c ≤
      gap s w (fun i => (sea (chg s D) G w col c i).1) := by
  set S := sea (chg s D) G w col c with hS
  set j : ℕ := c.2.1 + 1 with hj
  have j1 : 0 < j := Nat.succ_pos _
  have j2 : j ≤ h := c.2.1.isLt
  have ok := sea_ok (w := w) f c
  obtain ⟨p1, p2⟩ := terminal ok hK
  refine ⟨p1, ?_⟩
  have q1 := card_centers (M := chg s D) (col := col) f.parted f.ball_le ok rfl j
  have q2 := card_missing (M := chg s D) (col := col) f.parted f.ball_le ok rfl f.deg j1 j2
  have q3 := leaves_bound (w := w) f c
  have t1 : ((∑ a, w a : ℕ) : ℝ) ≤ s * ((∑ i, val w (fun i => (S i).1) i : ℕ) +
      K * (((actP (top w)).filter fun i => (S i).1 = none).card : ℝ)) := by exact_mod_cast p2
  have t2 : ((univ.filter (ZX S j)).card : ℝ) ≤ (univ.filter (ZY G S j)).card +
      s * e₁ D G w col c := by exact_mod_cast q1
  have t3 : (((actP (top w)).filter fun i => (S i).1 = none).card : ℝ) ≤
      D * ((univ.filter (ZX S j)).card + (univ.filter (ZY G S j)).card) + e₁ D G w col c := by
    exact_mod_cast q2
  have t4 : ((univ.filter (ZY G S j)).card : ℝ) + (∑ a, nxt (chg s D) G w col c a : ℕ) ≤
      (∑ a, w a : ℕ) := by exact_mod_cast q3
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have u2 := mul_le_mul_of_nonneg_left t2 hD
  have u4 := mul_le_mul_of_nonneg_left t4 hD
  have u5 : (((actP (top w)).filter fun i => (S i).1 = none).card : ℝ) ≤
      2 * D * ((∑ a, w a : ℕ) - (∑ a, nxt (chg s D) G w col c a : ℕ) : ℝ) +
        (D * s + 1) * e₁ D G w col c := by linarith
  have u6 := mul_le_mul_of_nonneg_left u5 (by positivity : (0 : ℝ) ≤ s * K)
  unfold gap
  linarith

/-- Every stage before the last one returns a transversal. -/
lemma rule_pit (hs : 2 * D ≤ s) {L : ℕ} (c : Sq (Stage C h n₁ n₂) L) {t : ℕ} (ht : t < L)
    (hK : ∀ a, w a ≤ K) : Pit G w (rule (chg s D) G col c t w) := by
  induction L generalizing w t with
  | zero => omega
  | succ L ih =>
    cases t with
    | zero => exact (terminal_value f c.1 hK).1
    | succ t => exact (undo_value f c.1 hs (ih c.2 (by omega)
        fun a => (Nat.sub_le _ _).trans (hK a))).1

end Fixed

lemma actP_nxt (M : ℕ) (c : Stage C h n₁ n₂) :
    actP (top (nxt M G w col c)) ⊆ actP (top w) := by
  intro i hi
  obtain ⟨-, a, ha⟩ := mem_filter.1 hi
  have pa : 0 < w (i, a) := ha.1.trans_le (Nat.sub_le _ _)
  obtain ⟨m, -, hm⟩ := exists_max_image univ (fun a => w (i, a)) ⟨a, mem_univ _⟩
  exact mem_filter.2 ⟨mem_univ _, m, pa.trans_le (hm a (mem_univ _)), fun b => hm b (mem_univ _)⟩

section Average
variable [Fintype C] [Nonempty C]

/-- The average number of moves of the search, per active part. -/
def x₁ (C : Type) [Fintype C] (s D h n₁ : ℕ) : ℝ := Fintype.card C * potMax s h (chg s D) / n₁

/-- The average number of moves of the reversal, per active part. -/
def x₂ (C : Type) [Fintype C] (n₂ : ℕ) : ℝ := Fintype.card C / n₂

variable [NeZero h] [NeZero n₁] [NeZero n₂] {N : ℝ}

omit [NeZero n₁] in
lemma av_e₁ (f : Fit D G col) (hs : 0 < s) (hN : ((actP (top w)).card : ℝ) ≤ N) :
    av (fun c : Stage C h n₁ n₂ => (e₁ D G w col c : ℝ)) ≤ x₁ C s D h n₁ * N := by
  rw [av_prod]
  have e : ∀ (c : Sq C n₁ × Fin n₁) (u : Fin h × (Sq C n₂ × Fin n₂)),
      (e₁ D G w col (c, u) : ℝ) = (((starOpt G (top w) h (chg s D) col).enabled
        ((starOpt G (top w) h (chg s D) col).run (st0 s) c.1 c.2)).card : ℝ) := fun _ _ => rfl
  simp only [e, av_const]
  refine (Opt.search (D := starOpt G (top w) h (chg s D) col) f.apart (starOpt_reads f.parted col)
    (hi := potMax s h (chg s D) * (actP (top w)).card) (fun S hS => ?_) n₁
    (fun i => st0_ok i)).trans ?_
  · have := pot_sum_le (M := chg s D) hs hS
    exact_mod_cast this
  · have z : ∑ i, (starOpt G (top w) h (chg s D) col).pot i (st0 s) = 0 :=
      sum_eq_zero fun i _ => pot_zero_of rfl fun _ => rfl
    rw [z, Int.cast_zero, sub_zero, ← mul_assoc, x₁, div_mul_eq_mul_div]
    gcongr

lemma av_yl (f : Fit D G col) (hN : ((actP (top w)).card : ℝ) ≤ N) :
    av (fun c : Stage C h n₁ n₂ => (yl D G w col c : ℝ)) ≤ 1 / h * N := by
  rw [av_prod]
  refine (av_mono fun c => ?_).trans_eq (av_const _)
  rw [av_prod]
  have e : ∀ (j : Fin h) (u : Sq C n₂ × Fin n₂), yl D G w col (c, j, u) =
    (univ.filter (Lf G (sea (chg s D) G w col (c, j, u)) (j + 1))).card := fun _ _ => rfl
  let c0 : Stage C h n₁ n₂ := (c, 0, Classical.arbitrary _)
  have e' : ∀ (j : Fin h) (u : Sq C n₂ × Fin n₂), yl D G w col (c, j, u) =
    (univ.filter (Lf G (sea (chg s D) G w col c0) (j + 1))).card := fun _ _ => rfl
  simp only [e', av_const]
  rw [av, Fintype.card_fin, one_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right (le_trans ?_ hN) (Nat.cast_nonneg _)
  exact_mod_cast sum_levels (sea_ok (w := w) f c0)

omit [NeZero h] [NeZero n₁] in
lemma av_e₂ (f : Fit D G col) (c : Sq C n₁ × Fin n₁) (j : Fin h) {I : ι → Option (Fin s)}
    (hN : ((actP (top w)).card : ℝ) ≤ N)
    (hI : ∀ u : Sq C n₂ × Fin n₂, Pit G (nxt (chg s D) G w col ((c, j, u) : Stage C h n₁ n₂)) I) :
    av (fun u : Sq C n₂ × Fin n₂ => (e₂ D G w col ((c, j, u) : Stage C h n₁ n₂) I : ℝ)) ≤
      x₂ C n₂ * N := by
  let c0 : Stage C h n₁ n₂ := (c, j, Classical.arbitrary _)
  set gd := Good G (top w) (sea (chg s D) G w col c0) (j + 1) with hgd
  have e : ∀ u : Sq C n₂ × Fin n₂, (e₂ D G w col ((c, j, u) : Stage C h n₁ n₂) I : ℝ) =
      (((revOpt G gd I col).enabled ((revOpt G gd I col).run I u.1 u.2)).card : ℝ) := fun _ => rfl
  simp only [e]
  refine (Opt.search (D := revOpt G gd I col) f.apart (revOpt_reads f.parted)
    (hi := N) (fun S _ => ?_) n₂ (fun i => ⟨.inl rfl, fun a b e ha => (hI c0.2.2 (i, a) ha).2 b e⟩)).trans ?_
  · have h1 := rev_pot_le (G := G) (gd := gd) (I := I) (col := col) S
    have h2 : (actP gd).card ≤ (actP (top w)).card := card_le_card fun i hi => by
      obtain ⟨-, a, ha⟩ := mem_filter.1 hi
      exact mem_filter.2 ⟨mem_univ _, a, ((sea_ok (w := w) f c0 i a).1 ha.1.1).1⟩
    refine le_trans ?_ hN
    exact_mod_cast h1.trans (by exact_mod_cast h2)
  · have h1 : (0 : ℝ) ≤ (∑ i, (revOpt G gd I col).pot i I : ℤ) := by
      exact_mod_cast rev_pot_nonneg I
    rw [x₂, div_mul_eq_mul_div]
    gcongr
    linarith

omit [Fintype C] [Nonempty C] [NeZero h] [NeZero n₁] [NeZero n₂] in
/-- One more stage, for fixed shared choices. -/
lemma rule_step (f : Fit D G col) (hD : 2 * D ≤ s) {L : ℕ} (hK : ∀ a, w a ≤ K)
    (c : Stage C h n₁ n₂) (u : Sq (Stage C h n₁ n₂) L) :
    - (2 * s * K * D) * ((∑ a, w a : ℕ) - (∑ a, nxt (chg s D) G w col c a : ℕ) : ℝ)
        - s * K * (D * s + 1) * e₁ D G w col c
        + ∑ t ∈ range L, gap s (nxt (chg s D) G w col c)
            (rule (chg s D) G col u t (nxt (chg s D) G w col c))
        - L * (s * (yl D G w col c + (1 + D) * e₁ D G w col c))
        - s * ∑ t ∈ range L, (e₂ D G w col c
            (rule (chg s D) G col u t (nxt (chg s D) G w col c)) : ℝ) ≤
      ∑ t ∈ range (L + 1), gap s w (rule (L := L + 1) (chg s D) G col (c, u) t w) := by
  rw [sum_range_succ']
  have h1 := (terminal_value (w := w) f c hK).2
  have h2 : ∑ t ∈ range L, (gap s (nxt (chg s D) G w col c)
          (rule (chg s D) G col u t (nxt (chg s D) G w col c)) -
        s * (yl D G w col c + (1 + D) * e₁ D G w col c + e₂ D G w col c
          (rule (chg s D) G col u t (nxt (chg s D) G w col c)))) ≤
      ∑ t ∈ range L, gap s w (rule (L := L + 1) (chg s D) G col (c, u) (t + 1) w) :=
    sum_le_sum fun t ht => (undo_value f c hD
      (rule_pit f hD u (mem_range.1 ht) fun a => (Nat.sub_le _ _).trans (hK a))).2
  have h3 : ∑ t ∈ range L, (gap s (nxt (chg s D) G w col c)
          (rule (chg s D) G col u t (nxt (chg s D) G w col c)) -
        s * (yl D G w col c + (1 + D) * e₁ D G w col c + e₂ D G w col c
          (rule (chg s D) G col u t (nxt (chg s D) G w col c)))) =
      ∑ t ∈ range L, gap s (nxt (chg s D) G w col c)
          (rule (chg s D) G col u t (nxt (chg s D) G w col c))
      - L * (s * (yl D G w col c + (1 + D) * e₁ D G w col c))
      - s * ∑ t ∈ range L, (e₂ D G w col c
          (rule (chg s D) G col u t (nxt (chg s D) G w col c)) : ℝ) := by
    have : ∀ x y y' z : ℝ, x - s * (y + y' + z) = x - s * (y + y') - s * z :=
      fun x y y' z => by ring
    simp only [this, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_sum]
  rw [h3] at h2
  have h4 : gap s w (rule (L := L + 1) (chg s D) G col (c, u) 0 w) =
    gap s w (fun i => (sea (chg s D) G w col c i).1) := rfl
  rw [h4]
  linarith

lemma av_swap {A B V U : Type} [Fintype A] [Fintype B] [Fintype V] [Fintype U] [Nonempty A]
    [Nonempty B] [Nonempty U] (F : A × B × V → U → ℕ → ℝ) (L : ℕ) (x : ℝ)
    (hF : ∀ a b u, ∀ t < L, av (fun v => F (a, b, v) u t) ≤ x) :
    av (fun c => av fun u => ∑ t ∈ range L, F c u t) ≤ L * x := by
  rw [av_prod]
  refine (av_mono fun a => ?_).trans_eq (av_const _)
  rw [av_prod]
  refine (av_mono fun b => ?_).trans_eq (av_const _)
  rw [← av_prod (fun p : V × U => ∑ t ∈ range L, F (a, b, p.1) p.2 t), av_prod']
  refine (av_mono fun u => ?_).trans_eq (av_const _)
  rw [av_sum]
  refine (sum_le_card_nsmul _ _ x fun t ht => hF a b u t (mem_range.1 ht)).trans_eq ?_
  rw [card_range, nsmul_eq_mul]

lemma av_undo (f : Fit D G col) (hD : 2 * D ≤ s) {L : ℕ} (hK : ∀ a, w a ≤ K)
    (hN : ((actP (top w)).card : ℝ) ≤ N) :
    av (fun c : Stage C h n₁ n₂ => av fun u : Sq (Stage C h n₁ n₂) L =>
      ∑ t ∈ range L, (e₂ D G w col c
        (rule (chg s D) G col u t (nxt (chg s D) G w col c)) : ℝ)) ≤ L * (x₂ C n₂ * N) := by
  refine av_swap (fun (c : Stage C h n₁ n₂) (u : Sq (Stage C h n₁ n₂) L) t => (e₂ D G w col c
        (rule (chg s D) G col u t (nxt (chg s D) G w col c)) : ℝ)) L _ fun c j u t ht => ?_
  let v₀ : Sq C n₂ × Fin n₂ := Classical.arbitrary _
  have e : ∀ v : Sq C n₂ × Fin n₂, nxt (chg s D) G w col ((c, j, v) : Stage C h n₁ n₂) =
      nxt (chg s D) G w col ((c, j, v₀) : Stage C h n₁ n₂) := fun _ => rfl
  have e' : (fun v => (e₂ D G w col ((c, j, v) : Stage C h n₁ n₂) (rule (chg s D) G col u t
        (nxt (chg s D) G w col ((c, j, v) : Stage C h n₁ n₂))) : ℝ)) =
      fun v => (e₂ D G w col ((c, j, v) : Stage C h n₁ n₂) (rule (chg s D) G col u t
        (nxt (chg s D) G w col ((c, j, v₀) : Stage C h n₁ n₂))) : ℝ) := by
    funext v
    rw [e v]
  rw [e']
  refine av_e₂ f c j hN fun v => ?_
  rw [e v]
  exact rule_pit f hD u ht fun a => (Nat.sub_le _ _).trans (hK a)

/-- The loss per stage at the terminal step. -/
def loss₁ (C : Type) [Fintype C] (s D K h n₁ : ℕ) : ℝ := s * K * (D * s + 1) * x₁ C s D h n₁

/-- The loss per reversal. -/
def loss₂ (C : Type) [Fintype C] (s D h n₁ n₂ : ℕ) : ℝ :=
  s * (1 / h + (1 + D) * x₁ C s D h n₁ + x₂ C n₂)

/-- The stages together. -/
theorem rule_value (f : Fit D G col) (hs : 0 < s) (hD : 2 * D ≤ s) (L : ℕ)
    (hK : ∀ a, w a ≤ K) (hN : ((actP (top w)).card : ℝ) ≤ N) :
    - (2 * s * K * D) * (∑ a, w a : ℕ) - (L * loss₁ C s D K h n₁ + L ^ 2 * loss₂ C s D h n₁ n₂) * N ≤
      av fun c : Sq (Stage C h n₁ n₂) L => ∑ t ∈ range L, gap s w (rule (chg s D) G col c t w) := by
  have hN0 : 0 ≤ N := (Nat.cast_nonneg _).trans hN
  have l2 : 0 ≤ loss₂ C s D h n₁ n₂ := by unfold loss₂ x₁ x₂; positivity
  induction L generalizing w with
  | zero =>
    simp only [range_zero, sum_empty, av_const, Nat.cast_zero]
    have : (0 : ℝ) ≤ 2 * s * K * D * (∑ a, w a : ℕ) := by positivity
    linarith
  | succ L ih =>
    rw [av_sq_succ]
    have nK : ∀ c : Stage C h n₁ n₂, ∀ a, nxt (chg s D) G w col c a ≤ K := fun c a =>
      (Nat.sub_le _ _).trans (hK a)
    have nN : ∀ c : Stage C h n₁ n₂, ((actP (top (nxt (chg s D) G w col c))).card : ℝ) ≤ N :=
      fun c => le_trans (by exact_mod_cast card_le_card (actP_nxt _ c)) hN
    have b₂ := av_undo (L := L) (h := h) (n₁ := n₁) (n₂ := n₂) f hD hK hN
    have b₁ := av_e₁ (h := h) (n₁ := n₁) (n₂ := n₂) f hs hN
    have b₀ := av_yl (h := h) (n₁ := n₁) (n₂ := n₂) f hN
    have main := av_mono fun c : Stage C h n₁ n₂ => av_mono fun u : Sq (Stage C h n₁ n₂) L =>
      rule_step f hD hK c u
    refine le_trans ?_ main
    have low : ∀ c : Stage C h n₁ n₂,
        - (2 * s * K * D) * ((∑ a, w a : ℕ) : ℝ)
          - (L * loss₁ C s D K h n₁ + L ^ 2 * loss₂ C s D h n₁ n₂) * N
          - s * K * (D * s + 1) * e₁ D G w col c
          - L * s * yl D G w col c - L * s * (1 + D) * e₁ D G w col c
          - s * (av fun u : Sq (Stage C h n₁ n₂) L => ∑ t ∈ range L, (e₂ D G w col c
              (rule (chg s D) G col u t (nxt (chg s D) G w col c)) : ℝ)) ≤
        av fun u : Sq (Stage C h n₁ n₂) L =>
          - (2 * s * K * D) * ((∑ a, w a : ℕ) - (∑ a, nxt (chg s D) G w col c a : ℕ) : ℝ)
          - s * K * (D * s + 1) * e₁ D G w col c
          + ∑ t ∈ range L, gap s (nxt (chg s D) G w col c)
              (rule (chg s D) G col u t (nxt (chg s D) G w col c))
          - L * (s * (yl D G w col c + (1 + D) * e₁ D G w col c))
          - s * ∑ t ∈ range L, (e₂ D G w col c
              (rule (chg s D) G col u t (nxt (chg s D) G w col c)) : ℝ) := by
      intro c
      rw [av_sub, av_sub, av_add, av_const, av_const, av_mul]
      have := ih (nK c) (nN c)
      linarith
    refine le_trans ?_ (av_mono low)
    simp only [av_sub, av_const, av_mul]
    have c₁ := mul_le_mul_of_nonneg_left b₁ (by positivity : (0 : ℝ) ≤ s * K * (D * s + 1))
    have c₁' := mul_le_mul_of_nonneg_left b₁ (by positivity : (0 : ℝ) ≤ L * s * (1 + D))
    have c₀ := mul_le_mul_of_nonneg_left b₀ (by positivity : (0 : ℝ) ≤ L * s)
    have c₂ := mul_le_mul_of_nonneg_left b₂ (by positivity : (0 : ℝ) ≤ (s : ℝ))
    have c₃ : 0 ≤ loss₂ C s D h n₁ n₂ * N * (L + 1) := by positivity
    have e : (s * K * (D * s + 1) * (x₁ C s D h n₁ * N) + L * s * (1 + D) * (x₁ C s D h n₁ * N) +
        L * s * (1 / h * N) + s * (L * (x₂ C n₂ * N)) : ℝ) =
        loss₁ C s D K h n₁ * N + L * loss₂ C s D h n₁ n₂ * N := by
      unfold loss₁ loss₂; ring
    push_cast
    nlinarith [c₁, c₁', c₀, c₂, c₃, e]

end Average
end
end StrongColorability
