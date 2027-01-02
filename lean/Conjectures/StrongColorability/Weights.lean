import Conjectures.StrongColorability.Stars

/-!
# A local rule for bounded integer weights

The weights are reduced several times. At a random one of these stages the transversal of the search is
taken, and the earlier reductions are undone in reverse order. On the average over finitely many shared
choices, the weight of the resulting partial independent transversal is at least a fraction `1 / s` of
the total, up to a small multiple of the number of parts. The choice in a part depends only on the
graph, the weights and the colors in a ball of bounded radius.
-/

namespace StrongColorability

open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {s : ℕ} {C : Type}

/-! ### The reversal as a local search -/

/-- Put good vertices into a partial transversal `I`. -/
def revOpt (G : SimpleGraph (ι × Fin s)) (gd : ι × Fin s → Prop) (I : ι → Option (Fin s))
    (col : ι → C) : Opt ι (Option (Fin s)) C where
  P := pg G
  anc i := ∃ a, gd (i, a)
  ok i R := (R i = I i ∨ ∃ a, gd (i, a) ∧ R i = some a) ∧
    ∀ a b, G.Adj (i, a) b → R i = some a → R b.1 ≠ some b.2
  pot i R := if ∃ a, gd (i, a) ∧ R i = some a then 1 else 0
  col := col

section Reverse
variable {G G' : SimpleGraph (ι × Fin s)} {gd gd' : ι × Fin s → Prop} {I I' : ι → Option (Fin s)}
  {col col' : ι → C}

lemma revOpt_reads (hG : Parted G) : (revOpt G gd I col).Reads := fun i R R' e => by
  have e0 : R i = R' i := e i self_mem_ball
  have e1 : ∀ a b, G.Adj (i, a) b → R b.1 = R' b.1 := fun a b hb =>
    e _ (adj_mem_ball (hG.pg_adj hb) le_rfl)
  refine ⟨?_, by simp only [revOpt, e0]⟩
  simp only [revOpt, e0]
  exact and_congr_right fun _ => forall₃_congr fun a b hb => by rw [e1 a b hb]

lemma revOpt_same {j : ι} [Fintype ι] (hA : ∀ a, G.Adj (j, a) = G'.Adj (j, a))
    (hg : ∀ a, gd (j, a) = gd' (j, a)) (hI : I j = I' j) (hc : col j = col' j) :
    (revOpt G gd I col).Same (revOpt G' gd' I' col') j := by
  refine ⟨pg_congr hA, ?_, ?_, ?_, hc⟩
  · simp only [revOpt, hg]
  · funext S
    simp only [revOpt, hA, hg, hI]
  · funext S
    simp only [revOpt, hg]

variable [Fintype ι]

lemma rev_enabled (hG : Parted G) (uniq : ∀ i a b, gd (i, a) → gd (i, b) → a = b)
    {R : ι → Option (Fin s)} (ok : ∀ i, (revOpt G gd I col).ok i R) {y : ι × Fin s} (hy : gd y)
    (h1 : R y.1 ≠ some y.2) (h2 : ∀ b, G.Adj y b → R b.1 ≠ some b.2) :
    y.1 ∈ (revOpt G gd I col).enabled R := by
  let R' : ι → Option (Fin s) := fun i => if i = y.1 then some y.2 else R i
  have e : (revOpt G gd I col).patch y.1 R' R = R' := by
    funext j
    unfold Opt.patch
    split_ifs with hj
    · rfl
    · exact (ite_eq_right fun e => hj (by rw [e]; exact self_mem_ball)).symm
  have ry : R' y.1 = some y.2 := ite_eq_left rfl
  have ro : ∀ i, i ≠ y.1 → R' i = R i := fun i hi => ite_eq_right hi
  have only : ∀ b : ι × Fin s, b.1 = y.1 → R' b.1 = some b.2 → b = y := fun b hb h => by
    rw [hb, ry] at h
    exact Prod.ext hb (Option.some.inj h).symm
  refine Opt.mem_enabled.2 ⟨R', ⟨y.2, hy⟩, fun i _ => ?_, ?_⟩
  · rw [e]
    constructor
    · by_cases hi : i = y.1
      · exact .inr ⟨y.2, by rw [hi]; exact hy, by rw [hi]; exact ry⟩
      · rw [ro i hi]; exact (ok i).1
    · intro a b hb hc hc'
      by_cases hi : i = y.1
      · have := only (i, a) hi hc
        rw [this] at hb
        rw [ro b.1 (hG _ _ hb).symm] at hc'
        exact h2 b hb hc'
      · rw [ro i hi] at hc
        by_cases hi' : b.1 = y.1
        · have := only b hi' hc'
          rw [this] at hb
          exact h2 _ hb.symm hc
        · rw [ro _ hi'] at hc'
          exact (ok i).2 a b hb hc hc'
  · rw [e]
    have p0 : ∀ i R, 0 ≤ (revOpt G gd I col).pot i R := fun i R => by
      simp only [revOpt]; split_ifs <;> norm_num
    refine sum_lt_sum (fun i _ => ?_) ⟨y.1, mem_ballF.2 self_mem_ball, ?_⟩
    · by_cases hi : i = y.1
      · rw [hi]
        have : (revOpt G gd I col).pot y.1 R' = 1 := ite_eq_left ⟨y.2, hy, ry⟩
        rw [this]
        simp only [revOpt]; split_ifs <;> norm_num
      · simp only [revOpt, ro i hi]; exact le_rfl
    · have a1 : (revOpt G gd I col).pot y.1 R' = 1 := ite_eq_left ⟨y.2, hy, ry⟩
      have a2 : (revOpt G gd I col).pot y.1 R = 0 := ite_eq_right fun ⟨a, ha, hc⟩ =>
        h1 (by rw [hc, uniq y.1 a y.2 ha hy])
      rw [a1, a2]; norm_num

lemma rev_pot_le (R : ι → Option (Fin s)) :
    ∑ i, (revOpt G gd I col).pot i R ≤ (actP gd).card := by
  rw [actP, card_filter]
  push_cast
  refine sum_le_sum fun i _ => ?_
  simp only [revOpt]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (h1.imp fun _ h => h.1) h2
  all_goals norm_num

lemma rev_pot_nonneg (R : ι → Option (Fin s)) : 0 ≤ ∑ i, (revOpt G gd I col).pot i R :=
  sum_nonneg fun i _ => by simp only [revOpt]; split_ifs <;> norm_num

end Reverse

/-! ### The rule -/

/-- The shared choices of one stage: a run of the search, a level, and a run of the reversal. -/
abbrev Stage (C : Type) (h n₁ n₂ : ℕ) : Type := (Sq C n₁ × Fin n₁) × Fin h × (Sq C n₂ × Fin n₂)

variable {h M n₁ n₂ : ℕ} [Fintype ι]

/-- The state of the search for the maxima of `w`. -/
def sea (M : ℕ) (G : SimpleGraph (ι × Fin s)) (w : ι × Fin s → ℕ) (col : ι → C)
    (c : Stage C h n₁ n₂) : ι → St s :=
  (starOpt G (top w) h M col).run (st0 s) c.1.1 c.1.2

/-- The reduced weight of a stage. -/
def nxt (M : ℕ) (G : SimpleGraph (ι × Fin s)) (w : ι × Fin s → ℕ) (col : ι → C)
    (c : Stage C h n₁ n₂) : ι × Fin s → ℕ := red G (sea M G w col c) (c.2.1 + 1) w

/-- Undo the reduction of a stage. -/
def undo (M : ℕ) (G : SimpleGraph (ι × Fin s)) (w : ι × Fin s → ℕ) (col : ι → C)
    (c : Stage C h n₁ n₂) (I : ι → Option (Fin s)) : ι → Option (Fin s) :=
  (revOpt G (Good G (top w) (sea M G w col c) (c.2.1 + 1)) I col).run I c.2.2.1 c.2.2.2

/-- Take the transversal of stage `t`, and undo the earlier reductions. -/
def rule (M : ℕ) (G : SimpleGraph (ι × Fin s)) (col : ι → C) : ∀ {L : ℕ}, Sq (Stage C h n₁ n₂) L →
    ℕ → (ι × Fin s → ℕ) → (ι → Option (Fin s))
  | 0, _, _, _ => fun _ => none
  | _ + 1, c, 0, w => fun i => (sea M G w col c.1 i).1
  | _ + 1, c, t + 1, w => undo M G w col c.1 (rule M G col c.2 t (nxt M G w col c.1))

/-! ### Locality -/

/-- The data of two instances agree at a part. -/
def Agree {W : Type} (G G' : SimpleGraph (ι × Fin s)) (w w' : ι × Fin s → W) (col col' : ι → C)
    (j : ι) : Prop :=
  (∀ a, G.Adj (j, a) = G'.Adj (j, a)) ∧ (∀ a, w (j, a) = w' (j, a)) ∧ col j = col' j

section Locality
variable {G G' : SimpleGraph (ι × Fin s)} {w w' : ι × Fin s → ℕ} {col col' : ι → C}
  {Q : SimpleGraph ι} (hG : Parted G) (hG' : Parted G') (hQ : pg G ≤ Q) (hQ' : pg G' ≤ Q)
include hG hG' hQ hQ'

omit hG in
lemma sea_congr (c : Stage C h n₁ n₂) {i : ι}
    (e : ∀ j ∈ ball Q (6 * n₁) i, Agree G G' w w' col col' j) :
    sea M G w col c i = sea M G' w' col' c i := by
  refine Opt.run_congr (starOpt_reads hG' col') hQ hQ' _ _ (fun j hj => ?_) fun _ _ => rfl
  obtain ⟨a, b, c⟩ := e j hj
  exact starOpt_same a (fun x => by simp only [top, b]) c

omit [Fintype ι] hG' hQ' in
lemma dom_congr {S S' : ι → St s} {i : ι} (hA : ∀ j ∈ ball Q 1 i, ∀ a, G.Adj (j, a) = G'.Adj (j, a))
    (hS : ∀ j ∈ ball Q 2 i, S j = S' j) (l : ℕ) (a : Fin s) :
    (∀ z, (G.Adj (i, a) z ∧ (ZX S l z ∨ ZY G S l z)) =
      (G'.Adj (i, a) z ∧ (ZX S' l z ∨ ZY G' S' l z))) ∧
    (ZY G S l (i, a) = ZY G' S' l (i, a)) := by
  have X : ∀ z : ι × Fin s, z.1 ∈ ball Q 2 i → ZX S l z = ZX S' l z := fun z hz => by
    unfold ZX
    rw [lev_congr (hS _ hz)]
  have st : ∀ y z, G.Adj y z → z.1 ∈ ball Q 1 y.1 := fun y z e =>
    adj_mem_ball (hQ (hG.pg_adj e)) le_rfl
  have Y : ∀ y : ι × Fin s, y.1 ∈ ball Q 1 i → ZY G S l y = ZY G' S' l y := fun y hy => by
    unfold ZY
    rw [show Ch S y = Ch S' y from propext (ch_congr (hS _ (ball_mono le_rfl (by norm_num) hy)))]
    refine congrArg _ (propext (exists_congr fun z => ?_))
    rw [← hA y.1 hy y.2]
    exact and_congr_right fun e => iff_of_eq (X z (ball_trans hy (st y z e)))
  refine ⟨fun z => ?_, Y _ self_mem_ball⟩
  rw [← hA i self_mem_ball a]
  refine propext (and_congr_right fun e => ?_)
  rw [X z (ball_mono le_rfl (by norm_num) (st _ z e)), Y z (st _ z e)]

lemma stage_congr (c : Stage C h n₁ n₂) {i : ι}
    (e : ∀ j ∈ ball Q (6 * n₁ + 2) i, Agree G G' w w' col col' j) (a : Fin s) :
    nxt M G w col c (i, a) = nxt M G' w' col' c (i, a) ∧
      Good G (top w) (sea M G w col c) (c.2.1 + 1) (i, a) =
        Good G' (top w') (sea M G' w' col' c) (c.2.1 + 1) (i, a) := by
  have hA : ∀ j ∈ ball Q 1 i, ∀ a, G.Adj (j, a) = G'.Adj (j, a) := fun j hj =>
    (e j (ball_mono le_rfl (by omega) hj)).1
  have hS : ∀ j ∈ ball Q 2 i, sea M G w col c j = sea M G' w' col' c j := fun j hj =>
    sea_congr hG' hQ hQ' c fun k hk => e k (ball_mono le_rfl (by omega) (ball_trans hj hk))
  have hw := (e i self_mem_ball).2.1
  constructor
  · unfold nxt red nb
    rw [hw a]
    congr 2
    exact filter_congr fun z _ => iff_of_eq ((dom_congr hG hQ hA hS _ a).1 z)
  · unfold Good
    rw [(dom_congr hG hQ hA hS _ a).2]
    refine congrArg _ (propext (forall_congr' fun b => ?_))
    have : top w (i, b) = top w' (i, b) := by simp only [top, hw]
    show (top w (i, b) → _) ↔ (top w' (i, b) → _)
    rw [this]
    exact imp_congr Iff.rfl (exists_congr fun z => iff_of_eq ((dom_congr hG hQ hA hS _ b).1 z))

/-- **Locality of the rule.** -/
theorem rule_congr {L : ℕ} (c : Sq (Stage C h n₁ n₂) L) (t : ℕ) {i : ι}
    (e : ∀ j ∈ ball Q (L * (6 * n₁ + 6 * n₂ + 2)) i, Agree G G' w w' col col' j) :
    rule M G col c t w i = rule M G' col' c t w' i := by
  induction L generalizing w w' t i with
  | zero => rfl
  | succ L ih =>
    have big : ∀ r ≤ L * (6 * n₁ + 6 * n₂ + 2) + (6 * n₁ + 2) + 6 * n₂,
        ∀ j ∈ ball Q r i, Agree G G' w w' col col' j := fun r hr j hj =>
      e j (ball_mono le_rfl (by rw [Nat.succ_mul]; omega) hj)
    cases t with
    | zero =>
      show (sea M G w col c.1 i).1 = (sea M G' w' col' c.1 i).1
      rw [sea_congr hG' hQ hQ' c.1 (big _ (by omega))]
    | succ t =>
      refine Opt.run_congr (revOpt_reads hG') hQ hQ' _ _ (fun j hj => ?_) fun j hj => ?_
      · have hj' : ∀ r ≤ L * (6 * n₁ + 6 * n₂ + 2) + (6 * n₁ + 2), ∀ k ∈ ball Q r j,
            Agree G G' w w' col col' k := fun r hr k hk =>
          big _ (by omega) k (ball_trans hj hk)
        refine revOpt_same (hj' 0 (by omega) j self_mem_ball).1
          (fun a => (stage_congr hG hG' hQ hQ' c.1 (hj' _ (by omega)) a).2) ?_
          (hj' 0 (by omega) j self_mem_ball).2.2
        exact ih c.2 t fun k hk => ⟨(hj' _ (by omega) k hk).1, fun a =>
          (stage_congr hG hG' hQ hQ' c.1 (fun l hl => hj' _ le_rfl l (ball_trans hk hl)) a).1,
          (hj' _ (by omega) k hk).2.2⟩
      · have hj' : ∀ r ≤ L * (6 * n₁ + 6 * n₂ + 2) + (6 * n₁ + 2), ∀ k ∈ ball Q r j,
            Agree G G' w w' col col' k := fun r hr k hk =>
          big _ (by omega) k (ball_trans hj hk)
        exact ih c.2 t fun k hk => ⟨(hj' _ (by omega) k hk).1, fun a =>
          (stage_congr hG hG' hQ hQ' c.1 (fun l hl => hj' _ le_rfl l (ball_trans hk hl)) a).1,
          (hj' _ (by omega) k hk).2.2⟩

end Locality
end
end StrongColorability
