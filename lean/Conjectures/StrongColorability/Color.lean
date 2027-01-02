import Conjectures.StrongColorability.RealRule
import Conjectures.StrongColorability.Prob

/-!
# Random colors

Vertices of large degree are deleted first. Every part then gets an independent uniform color, and the
parts whose color occurs again nearby are deleted. The rule for arbitrary weights applies to the rest,
and the expected loss is small.
-/

namespace StrongColorability

open Finset PropertyB
open scoped Classical
noncomputable section

/-- Delete vertices from a graph. -/
def delG {A : Type} (G : SimpleGraph A) (del : A → Prop) : SimpleGraph A where
  Adj a b := G.Adj a b ∧ ¬ del a ∧ ¬ del b
  symm.symm := fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless.irrefl := fun a h => G.loopless.irrefl a h.1

/-- Delete vertices from a weight. -/
def delW {A : Type} (w : A → ℝ) (del : A → Prop) (a : A) : ℝ := if del a then 0 else w a

lemma delG_le {A : Type} {G : SimpleGraph A} {del : A → Prop} : delG G del ≤ G := fun _ _ h => h.1

lemma delW_nonneg {A : Type} {w : A → ℝ} {del : A → Prop} (hw : ∀ a, 0 ≤ w a) (a : A) :
    0 ≤ delW w del a := by unfold delW; split_ifs; exacts [le_rfl, hw a]

/-- More than `D` neighbors. -/
def Heavy {A : Type} [Fintype A] (G : SimpleGraph A) (D : ℕ) (a : A) : Prop :=
  D < (univ.filter (G.Adj a)).card

/-- The color of a part occurs again within distance six. -/
def Clash {ι C : Type} (P : SimpleGraph ι) (col : ι → C) (i : ι) : Prop :=
  ∃ j, j ≠ i ∧ j ∈ ball P 6 i ∧ col i = col j

variable {ι : Type} [Fintype ι] {s : ℕ} {C Sh : Type}

/-- Delete vertices of large degree, then the parts with a clash, and apply `f`. -/
def prune (D : ℕ)
    (f : Sh → SimpleGraph (ι × Fin s) → (ι × Fin s → ℝ) → (ι → C) → ι → Option (Fin s))
    (c : Sh) (G : SimpleGraph (ι × Fin s)) (w : ι × Fin s → ℝ) (col : ι → C) : ι → Option (Fin s) :=
  f c (delG (delG G (Heavy G D)) fun a => Clash (pg (delG G (Heavy G D))) col a.1)
    (delW (delW w (Heavy G D)) fun a => Clash (pg (delG G (Heavy G D))) col a.1) col

variable {G G' : SimpleGraph (ι × Fin s)} {w w' : ι × Fin s → ℝ} {col col' : ι → C} {D : ℕ}

omit [Fintype ι] in
lemma del_agree {del del' : ι × Fin s → Prop} {Q : SimpleGraph ι} (hG : Parted G) (hQ : pg G ≤ Q)
    {i : ι} (e : ∀ j ∈ ball Q 1 i, Agree G G' w w' col col' j ∧ ∀ a, del (j, a) ↔ del' (j, a)) :
    Agree (delG G del) (delG G' del') (delW w del) (delW w' del') col col' i := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := e i self_mem_ball
  refine ⟨fun a => ?_, fun a => ?_, h3⟩
  · funext b
    show (G.Adj (i, a) b ∧ _ ∧ _) = (G'.Adj (i, a) b ∧ _ ∧ _)
    rw [← h1 a]
    refine propext (and_congr_right fun hb => ?_)
    rw [h4 a, (e b.1 (adj_mem_ball (hQ (hG.pg_adj hb)) le_rfl)).2 b.2]
  · simp only [delW, h4 a, h2 a]

lemma prune_local {R : ℕ}
    {f : Sh → SimpleGraph (ι × Fin s) → (ι × Fin s → ℝ) → (ι → C) → ι → Option (Fin s)}
    (loc : LocalRule R f) : LocalRule (R + 8) (prune D f) := by
  intro c G G' w w' col col' Q i hG hG' hQ hQ' e
  have l1 : pg (delG G (Heavy G D)) ≤ Q := (pg_mono delG_le).trans hQ
  have l1' : pg (delG G' (Heavy G' D)) ≤ Q := (pg_mono delG_le).trans hQ'
  have p1 : Parted (delG G (Heavy G D)) := fun a b h => hG a b h.1
  have p1' : Parted (delG G' (Heavy G' D)) := fun a b h => hG' a b h.1
  have s1 : ∀ j ∈ ball Q (R + 7) i, Agree (delG G (Heavy G D)) (delG G' (Heavy G' D))
      (delW w (Heavy G D)) (delW w' (Heavy G' D)) col col' j := by
    intro j hj
    refine del_agree hG hQ fun k hk => ?_
    have := e k (ball_mono le_rfl (by omega) (ball_trans hj hk))
    exact ⟨this, fun a => by unfold Heavy; rw [this.1 a]⟩
  have s2 : ∀ j ∈ ball Q (R + 1) i, (Clash (pg (delG G (Heavy G D))) col j ↔
      Clash (pg (delG G' (Heavy G' D))) col' j) := by
    intro j hj
    have near : ∀ k ∈ ball Q 6 j, k ∈ ball Q (R + 7) i := fun k hk =>
      ball_mono le_rfl (by omega) (ball_trans hj hk)
    unfold Clash
    rw [ball_congr l1' fun k hk => pg_congr (s1 k (near k hk)).1]
    refine exists_congr fun k => and_congr_right fun _ => and_congr_right fun hk => ?_
    rw [(s1 j (near j self_mem_ball)).2.2, (s1 k (near k (ball_mono l1' le_rfl hk))).2.2]
  refine loc c _ _ _ _ _ _ Q i (fun a b h => p1 a b h.1) (fun a b h => p1' a b h.1)
    ((pg_mono delG_le).trans l1) ((pg_mono delG_le).trans l1') fun j hj => ?_
  refine del_agree p1 l1 fun k hk => ?_
  exact ⟨s1 k (ball_mono le_rfl (by omega) (ball_trans hj hk)), fun a => s2 k (ball_trans hj hk)⟩

lemma prune_fit (hG : Parted G) :
    Fit D (delG (delG G (Heavy G D)) fun a => Clash (pg (delG G (Heavy G D))) col a.1) col where
  parted := fun a b h => hG a b h.1.1
  deg := fun a => by
    by_cases h : Heavy G D a
    · rw [filter_eq_empty_iff.2 fun b _ hb => hb.1.2.1 h, card_empty]; exact Nat.zero_le _
    · refine (card_le_card fun b hb => ?_).trans (not_lt.1 h)
      simp only [mem_filter, mem_univ, true_and] at hb ⊢
      exact hb.1.1
  apart := fun u v e hv => by
    by_contra hne
    have cl : Clash (pg (delG G (Heavy G D))) col u :=
      ⟨v, Ne.symm hne, ball_mono (pg_mono delG_le) le_rfl hv, e⟩
    exact hne (ball_eq_self (fun k hk => by
      obtain ⟨-, a, b, h⟩ := hk
      exact h.2.1 cl) hv).symm

/-- The uniform color. -/
def unifW (ι : Type) (C : ℕ) : ι → Fin C → ℝ := fun _ _ => 1 / C

omit [Fintype ι] in
lemma unifW_prob {C : ℕ} (hC : 0 < C) : IsProb (unifW ι C) where
  nonneg := fun _ _ => by unfold unifW; positivity
  total := fun _ => by
    have : (C : ℝ) ≠ 0 := by exact_mod_cast hC.ne'
    simp [unifW, this]

lemma same_color {C : ℕ} (hC : 0 < C) {i j : ι} (h : i ≠ j) :
    Ex (unifW ι C) (fun col => if col i = col j then (1 : ℝ) else 0) = 1 / C := by
  have hC' : (C : ℝ) ≠ 0 := by exact_mod_cast hC.ne'
  have e : ∀ col : ι → Fin C, (if col i = col j then (1 : ℝ) else 0) =
      ∑ c : Fin C, (if col i = c then (1 : ℝ) else 0) * (if col j = c then 1 else 0) := by
    intro col
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    exact if_congr eq_comm rfl rfl
  simp only [e, Ex_sum]
  have t : ∀ c : Fin C, Ex (unifW ι C) (fun col => (if col i = c then (1 : ℝ) else 0) *
      (if col j = c then 1 else 0)) = 1 / C * (1 / C) := by
    intro c
    rw [Ex_mul_of_disjoint (unifW_prob hC) (S := {i}) (T := {j})
      (f := fun col => if col i = c then (1 : ℝ) else 0)
      (g := fun col => if col j = c then (1 : ℝ) else 0),
      Ex_coord (unifW_prob hC) i fun a => if a = c then (1 : ℝ) else 0,
      Ex_coord (unifW_prob hC) j fun a => if a = c then (1 : ℝ) else 0]
    · simp [unifW]
    · exact fun ω ω' h => by simp only [h i (mem_singleton_self i)]
    · exact fun ω ω' h => by simp only [h j (mem_singleton_self j)]
    · simpa using h
  rw [sum_congr rfl fun c _ => t c, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- A clash at a fixed part is unlikely. -/
lemma clash_chance {C : ℕ} (hC : 0 < C) {P : SimpleGraph ι} {Δ : ℕ}
    (hP : ∀ i, (univ.filter (P.Adj i)).card ≤ Δ) (i : ι) :
    Ex (unifW ι C) (fun col => if Clash P col i then (1 : ℝ) else 0) ≤ (Δ + 1) ^ 6 / C := by
  have h1 : ∀ col : ι → Fin C, (if Clash P col i then (1 : ℝ) else 0) ≤
      ∑ j ∈ (ballF P 6 i).erase i, if col i = col j then (1 : ℝ) else 0 := by
    intro col
    have n : ∀ j ∈ (ballF P 6 i).erase i, (0 : ℝ) ≤ if col i = col j then (1 : ℝ) else 0 :=
      fun j _ => by split_ifs <;> norm_num
    split_ifs with h
    · obtain ⟨j, h1, h2, h3⟩ := h
      refine le_trans (le_of_eq ?_) (single_le_sum n (mem_erase.2 ⟨h1, mem_ballF.2 h2⟩))
      rw [ite_eq_left h3]
    · exact sum_nonneg n
  refine (Ex_mono (unifW_prob hC) h1).trans ?_
  rw [Ex_sum, sum_congr rfl fun j hj => same_color hC (ne_of_mem_erase hj).symm, sum_const,
    nsmul_eq_mul, mul_one_div]
  gcongr
  have : ((ballF P 6 i).erase i).card ≤ (Δ + 1) ^ 6 :=
    (card_le_card (erase_subset _ _)).trans (card_ballF_le Δ hP 6 i)
  exact_mod_cast this

/-- **The rule with random colors.** For a graph of maximum degree at most `D` nothing is heavy, and this
is the multiplicative bound for arbitrary weights. -/
theorem color_rule (s D : ℕ) (hs : 0 < s) (hD : 2 * D ≤ s) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ (C R : ℕ) (Sh : Type) (_ : Fintype Sh) (_ : Nonempty Sh), 0 < C ∧
      ∀ (ι : Type) [Fintype ι],
      ∃ f : Sh → SimpleGraph (ι × Fin s) → (ι × Fin s → ℝ) → (ι → Fin C) → ι → Option (Fin s),
        LocalRule R f ∧ ∀ G w, Parted G → (∀ a, 0 ≤ w a) →
          (∀ c col, Pit G w (f c G w col)) ∧
          (1 - α) * ((∑ a, delW w (Heavy G D) a) / s) ≤
            Ex (unifW ι C) fun col => av fun c => ∑ i, val w (f c G w col) i := by
  have hα2 : 0 < α / 2 := by positivity
  obtain ⟨C, hC, bC⟩ := exists_div_le (((s * D : ℕ) + 1 : ℝ) ^ 6) hα2
  obtain ⟨R, Sh, i1, i2, H⟩ := real_rule s D C hs hD hC hα2
  refine ⟨C, R + 8, Sh, i1, i2, hC, fun ι _ => ?_⟩
  obtain ⟨f, loc, hf⟩ := H ι
  refine ⟨prune D f, prune_local loc, fun G w hG hw => ?_⟩
  have hsR : (0 : ℝ) < s := Nat.cast_pos.2 hs
  set G₁ := delG G (Heavy G D) with hG₁
  set w₁ := delW w (Heavy G D) with hw₁
  have w1 : ∀ a, 0 ≤ w₁ a := delW_nonneg hw
  let w₂ : (ι → Fin C) → ι × Fin s → ℝ := fun col => delW w₁ fun a => Clash (pg G₁) col a.1
  have w2 : ∀ col a, 0 ≤ w₂ col a := fun col => delW_nonneg w1
  have pos : ∀ col a, 0 < w₂ col a → ¬ Heavy G D a ∧ ¬ Clash (pg G₁) col a.1 ∧ w₂ col a = w a := by
    intro col a h
    have e : w₂ col a = if Clash (pg G₁) col a.1 then 0 else if Heavy G D a then 0 else w a := rfl
    rw [e] at h ⊢
    split_ifs at h ⊢ with h1 h2
    · exact absurd h (lt_irrefl _)
    · exact absurd h (lt_irrefl _)
    · exact ⟨h2, h1, rfl⟩
  have key := fun col : ι → Fin C => hf _ (w₂ col) col (prune_fit hG) (w2 col)
  have pit : ∀ c col, Pit G w (prune D f c G w col) := by
    intro c col a ha
    have h1 := (key col).1 c a ha
    obtain ⟨p1, p2, p3⟩ := pos col a h1.1
    refine ⟨p3 ▸ h1.1, fun b e hb => ?_⟩
    obtain ⟨q1, q2, -⟩ := pos col b ((key col).1 c b hb).1
    exact h1.2 b ⟨⟨e, p1, q1⟩, p2, q2⟩ hb
  refine ⟨pit, ?_⟩
  have step : ∀ col, (1 - α / 2) * ((∑ a, w₂ col a) / s) ≤
      av fun c => ∑ i, val w (prune D f c G w col) i := by
    intro col
    refine (key col).2.trans (av_mono fun c => sum_le_sum fun i _ => ?_)
    rcases e : prune D f c G w col i with _ | a
    · rw [val_none e]
      exact (val_none e).le
    · rw [val_some e]
      refine ((val_some e).trans ?_).le
      exact (pos col (i, a) ((key col).1 c (i, a) e).1).2.2
  refine le_trans ?_ (Ex_mono (unifW_prob hC) step)
  rw [Ex_const_mul]
  have e1 : Ex (unifW ι C) (fun col => (∑ a, w₂ col a) / s) =
      (∑ a, Ex (unifW ι C) fun col => w₂ col a) / s := by
    simp only [div_eq_mul_inv, Ex_mul_const, Ex_sum]
  have e2 : ∀ a, (1 - α / 2) * w₁ a ≤ Ex (unifW ι C) fun col => w₂ col a := by
    intro a
    have e : (fun col : ι → Fin C => w₂ col a) =
        fun col => w₁ a - w₁ a * if Clash (pg G₁) col a.1 then (1 : ℝ) else 0 := by
      funext col
      show (if Clash (pg G₁) col a.1 then 0 else w₁ a) = _
      split_ifs <;> ring
    rw [e, Ex_sub, Ex_const (unifW_prob hC), Ex_const_mul]
    have := clash_chance hC (P := pg G₁) (Δ := s * D) (pg_deg fun b => by
      by_cases h : Heavy G D b
      · rw [filter_eq_empty_iff.2 fun b _ hb => hb.2.1 h, card_empty]; exact Nat.zero_le _
      · refine (card_le_card fun b hb => ?_).trans (not_lt.1 h)
        simp only [mem_filter, mem_univ, true_and] at hb ⊢
        exact hb.1) a.1
    have := mul_le_mul_of_nonneg_left (this.trans bC) (w1 a)
    linarith
  rw [e1]
  have e3 : (1 - α / 2) * ((∑ a, w₁ a) / s) ≤
      (∑ a, Ex (unifW ι C) fun col => w₂ col a) / s := by
    rw [← mul_div_assoc, mul_sum]
    exact div_le_div_of_nonneg_right (sum_le_sum fun a _ => e2 a) hsR.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e3 (by linarith))
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right (by nlinarith) (div_nonneg (sum_nonneg fun a _ => w1 a) hsR.le)

end
end StrongColorability

