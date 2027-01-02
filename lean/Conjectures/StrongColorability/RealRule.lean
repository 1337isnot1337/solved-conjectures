import Conjectures.StrongColorability.Comparable

/-!
# The rule for arbitrary weights

For a fixed part size `s` and every nonnegative weight, the average weight of the partial transversal is
at least `(1 - α) / s` times the total.
-/

namespace StrongColorability

open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {s B p A : ℕ} {r : ℤ} {G G' : SimpleGraph (ι × Fin s)} {w w' : ι × Fin s → ℝ}

lemma liveG_le : liveG B p r G w ≤ G := fun _ _ h => h.1

/-! ### Locality of the cut -/

lemma live_congr {C : Type} {col col' : ι → C} {Q : SimpleGraph ι} (hG : Parted G) (hQ : pg G ≤ Q)
    {v : ι × Fin s} (e : ∀ j ∈ ball Q 1 v.1, Agree G G' w w' col col' j) :
    Live B p r G w v ↔ Live B p r G' w' v := by
  have h0 := e v.1 self_mem_ball
  have hv : w v = w' v := h0.2.1 v.2
  have hA : G.Adj v = G'.Adj v := h0.1 v.2
  have hS : Steep B G w v ↔ Steep B G' w' v := by
    unfold Steep
    rw [← hA, ← hv]
    refine exists_congr fun u => and_congr_right fun hu => ?_
    have : w u = w' u := by
      rcases hu with hu | hu
      · exact (e u.1 (adj_mem_ball (hQ (hG.pg_adj hu)) le_rfl)).2.1 u.2
      · exact (e u.1 (by rw [hu]; exact self_mem_ball)).2.1 u.2
    rw [this]
  unfold Live cls
  rw [hv, hS]

lemma cut_congr {C : Type} {col col' : ι → C} {Q : SimpleGraph ι} (hG : Parted G)
    (hQ : pg G ≤ Q) {i : ι} (e : ∀ j ∈ ball Q 2 i, Agree G G' w w' col col' j) :
    Agree (liveG B p r G w) (liveG B p r G' w') (scaled B p A r G w) (scaled B p A r G' w')
      col col' i := by
  have h0 := e i self_mem_ball
  have L : ∀ v : ι × Fin s, v.1 ∈ ball Q 1 i → (Live B p r G w v ↔ Live B p r G' w' v) :=
    fun v hv => live_congr hG hQ fun j hj => e j (ball_trans hv hj)
  refine ⟨fun a => ?_, fun a => ?_, h0.2.2⟩
  · funext b
    show (G.Adj (i, a) b ∧ _ ∧ _) = (G'.Adj (i, a) b ∧ _ ∧ _)
    rw [← h0.1 a]
    refine propext (and_congr_right fun hb => ?_)
    rw [L (i, a) self_mem_ball, L b (adj_mem_ball (hQ (hG.pg_adj hb)) le_rfl)]
  · unfold scaled
    have := L (i, a) self_mem_ball
    simp only [this, cls, h0.2.1 a]

variable [Fintype ι]

/-! ### The weight that is kept -/

lemma live_weight (hw : ∀ a, 0 ≤ w a) :
    ∑ v, w v ≤ ∑ v ∈ univ.filter (Live B p r G w), w v + ∑ v ∈ univ.filter (Steep B G w), w v +
      ∑ v ∈ univ.filter (fun v => cls B r w v % p = 0), w v := by
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  have h := hw v
  by_cases h1 : Live B p r G w v
  · rw [ite_eq_left h1]
    split_ifs <;> linarith
  rw [ite_eq_right h1]
  by_cases h2 : Steep B G w v
  · rw [ite_eq_left h2]
    split_ifs <;> linarith
  by_cases h3 : cls B r w v % p = 0
  · rw [ite_eq_left h3, ite_eq_right h2]; linarith
  · have : ¬ 0 < w v := fun h0 => h1 ⟨h0, h2, h3⟩
    rw [ite_eq_right h2, ite_eq_right h3]; linarith

/-- The run of a part. -/
def runOf (B p : ℕ) (r : ℤ) (G : SimpleGraph (ι × Fin s)) (w : ι × Fin s → ℝ) (i : ι) : ℤ :=
  if h : ∃ a, Live B p r G w (i, a) then cls B r w (i, h.choose) / p else 0

omit [Fintype ι] in
lemma runOf_eq (hB : 1 < B) (hp : 1 < p) {v : ι × Fin s} (hv : Live B p r G w v) :
    runOf B p r G w v.1 = cls B r w v / p := by
  have h : ∃ a, Live B p r G w (v.1, a) := ⟨v.2, hv⟩
  unfold runOf
  rw [dite_eq_left h]
  exact same_run hB hp h.choose_spec hv (.inr rfl)

/-- The bound for one residue class. -/
lemma cut_value {D : ℕ} {C Sh : Type} [Fintype Sh] [Nonempty Sh] {R : ℕ}
    {f : Sh → SimpleGraph (ι × Fin s) → (ι × Fin s → ℕ) → (ι → C) → ι → Option (Fin s)}
    (loc : LocalRule R f)
    (hf : ∀ G w col, Fit D G col → (∀ a, w a ≤ A * B ^ p) → (∀ c, Pit G w (f c G w col)) ∧
          ((∑ a, w a : ℕ) : ℝ) / s - 1 * (actP (top w)).card ≤
            av fun c => ((∑ i, val w (f c G w col) i : ℕ) : ℝ))
    (hB : 1 < B) (hp : 1 < p) (hA : 0 < A) {col : ι → C} (fit : Fit D G col) (hw : ∀ a, 0 ≤ w a) :
    (∀ c, Pit G w (f c (liveG B p r G w) (scaled B p A r G w) col)) ∧
      (∑ v ∈ univ.filter (Live B p r G w), w v - (∑ v, w v) / A) / s - (∑ v, w v) / A ≤
        av fun c => ∑ i, val w (f c (liveG B p r G w) (scaled B p A r G w) col) i := by
  have fit' : Fit D (liveG B p r G w) col := fit.mono liveG_le
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have hK : ∀ a, scaled B p A r G w a ≤ A * B ^ p := fun a => by
    by_cases h : Live B p r G w a
    · exact (scaled_bounds hB hp hA h).2.1
    · rw [scaled_dead h]; exact Nat.zero_le _
  have live : ∀ {a}, 0 < scaled B p A r G w a → Live B p r G w a := fun {a} h => by
    by_contra hc
    rw [scaled_dead hc] at h
    exact lt_irrefl _ h
  have pit := (hf _ _ _ fit' hK).1
  have run := runs (γ := runOf B p r G w) (l := unit B p A r) loc hf fit' hK
    (fun a b e => by rw [runOf_eq hB hp e.2.1, runOf_eq hB hp e.2.2, same_run hB hp e.2.1 e.2.2 (.inl e.1)])
    fun g => (unit_pos hB hA g).le
  refine ⟨fun c a ha => ?_, ?_⟩
  · have l1 := live (pit c a ha).1
    exact ⟨l1.1, fun b e hb => (pit c a ha).2 b ⟨e, l1, live (pit c b hb).1⟩ hb⟩
  have a1 : ∑ v ∈ univ.filter (Live B p r G w), w v - (∑ v, w v) / A ≤
      ∑ a, unit B p A r (runOf B p r G w a.1) * scaled B p A r G w a := by
    rw [sum_filter, sum_div, ← sum_sub_distrib]
    refine sum_le_sum fun v _ => ?_
    split_ifs with h
    · obtain ⟨-, -, -, h1, h2⟩ := scaled_bounds hB hp hA h
      rw [runOf_eq hB hp h]
      have : unit B p A r (cls B r w v / p) ≤ w v / A := by rw [le_div_iff₀ hA']; linarith
      linarith
    · rw [scaled_dead h, Nat.cast_zero, mul_zero]
      have := div_nonneg (hw v) hA'.le
      linarith
  have a2 : ∑ i ∈ actP (top (scaled B p A r G w)), unit B p A r (runOf B p r G w i) ≤
      (∑ v, w v) / A := by
    rw [Fintype.sum_prod_type, sum_div]
    have n : ∀ i : ι, 0 ≤ (∑ a : Fin s, w (i, a)) / A := fun i =>
      div_nonneg (sum_nonneg fun a _ => hw _) hA'.le
    refine le_trans (sum_le_sum fun i hi => ?_)
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => n i)
    obtain ⟨a, ha, -⟩ := mem_actP.1 hi
    have h := live ha
    obtain ⟨-, -, -, -, h2⟩ := scaled_bounds hB hp hA h
    rw [runOf_eq hB hp h, le_div_iff₀ hA', mul_comm]
    exact h2.trans (single_le_sum (f := fun a => w (i, a)) (fun a _ => hw _) (mem_univ a))
  have a3 : ∀ c, ∑ i, unit B p A r (runOf B p r G w i) *
      (val (scaled B p A r G w) (f c (liveG B p r G w) (scaled B p A r G w) col) i : ℕ) ≤
      ∑ i, val w (f c (liveG B p r G w) (scaled B p A r G w) col) i := by
    intro c
    refine sum_le_sum fun i _ => ?_
    rcases e : f c (liveG B p r G w) (scaled B p A r G w) col i with _ | a
    · rw [val_none e, val_none e]; simp
    · rw [val_some e, val_some e]
      have h := live (pit c (i, a) e).1
      have := runOf_eq hB hp h
      rw [show runOf B p r G w i = _ from this]
      exact (scaled_bounds hB hp hA h).2.2.1
  refine le_trans ?_ (run.trans (av_mono a3))
  have := div_le_div_of_nonneg_right a1 (Nat.cast_nonneg (α := ℝ) s)
  linarith

/-- **Arbitrary weights.** For fixed `s`, `D` with `2 D ≤ s`, every number `C` of colors and every
`α > 0` there are a radius and a finite set of shared choices that serve all finite numbers of parts. -/
theorem real_rule (s D C : ℕ) (hs : 0 < s) (hD : 2 * D ≤ s) (hC : 0 < C) {α : ℝ} (hα : 0 < α) :
    ∃ (R : ℕ) (Sh : Type) (_ : Fintype Sh) (_ : Nonempty Sh), ∀ (ι : Type) [Fintype ι],
      ∃ f : Sh → SimpleGraph (ι × Fin s) → (ι × Fin s → ℝ) → (ι → Fin C) → ι → Option (Fin s),
        LocalRule R f ∧ ∀ G w col, Fit D G col → (∀ a, 0 ≤ w a) →
          (∀ c, Pit G w (f c G w col)) ∧
          (1 - α) * ((∑ a, w a) / s) ≤ av fun c => ∑ i, val w (f c G w col) i := by
  have hsR : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have hα3 : 0 < α / 3 := by positivity
  obtain ⟨B₀, hB₀, bB⟩ := exists_div_le (D + s : ℝ) hα3
  obtain ⟨p₀, hp₀, bp⟩ := exists_div_le 1 hα3
  obtain ⟨A, hA, bA⟩ := exists_div_le (1 + s : ℝ) hα3
  set B := B₀ + 1 with hBdef
  set p := p₀ + 1 with hpdef
  have hB : 1 < B := by omega
  have hp : 1 < p := by omega
  have bB' : (D + s : ℝ) / B ≤ α / 3 := le_trans (by
    have : (0 : ℝ) < B₀ := Nat.cast_pos.2 hB₀
    rw [hBdef]; push_cast
    gcongr; linarith) bB
  have bp' : (1 : ℝ) / p ≤ α / 3 := le_trans (by
    have : (0 : ℝ) < p₀ := Nat.cast_pos.2 hp₀
    rw [hpdef]; push_cast
    gcongr; linarith) bp
  have : NeZero p := ⟨by omega⟩
  obtain ⟨R, Sh, i1, i2, H⟩ := int_rule s D (A * B ^ p) C hs hD hC one_pos
  refine ⟨R + 2, Fin p × Sh, inferInstance, inferInstance, fun ι _ => ?_⟩
  obtain ⟨f, loc, hf⟩ := H ι
  refine ⟨fun c G w col => f c.2 (liveG B p (c.1 : ℕ) G w) (scaled B p A (c.1 : ℕ) G w) col, ?_, ?_⟩
  · intro c G G' w w' col col' Q i hG hG' hQ hQ' e
    refine loc c.2 _ _ _ _ _ _ Q i (fun a b h => hG a b h.1) (fun a b h => hG' a b h.1)
      ((pg_mono liveG_le).trans hQ) ((pg_mono liveG_le).trans hQ') fun j hj => ?_
    exact cut_congr hG hQ fun k hk => e k (ball_trans hj hk)
  intro G w col fit hw
  have cv := fun r : Fin p => cut_value (r := ((r : ℕ) : ℤ)) loc hf hB hp hA fit hw
  refine ⟨fun c => (cv c.1).1 c.2, ?_⟩
  rw [av_prod]
  refine le_trans ?_ (av_mono fun r => (cv r).2)
  set T := ∑ v, w v with hT
  have hT0 : 0 ≤ T := sum_nonneg fun v _ => hw v
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have hp' : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have low : ∀ r : Fin p, ((T - (D + s) / B * T - T / A) / s - T / A) - 1 / s *
      (∑ v ∈ univ.filter (fun v => cls B ((r : ℕ) : ℤ) w v % p = 0), w v) ≤
      (∑ v ∈ univ.filter (Live B p ((r : ℕ) : ℤ) G w), w v - T / A) / s - T / A := by
    intro r
    have h1 := live_weight (B := B) (p := p) (r := ((r : ℕ) : ℤ)) (G := G) hw
    have h2 := steep_weight hB fit.deg hw
    rw [← hT] at h1 h2
    have : ((T - (D + s) / B * T - T / A) / s - T / A) - 1 / s *
      (∑ v ∈ univ.filter (fun v => cls B ((r : ℕ) : ℤ) w v % p = 0), w v) =
      (T - (D + s) / B * T - (∑ v ∈ univ.filter (fun v => cls B ((r : ℕ) : ℤ) w v % p = 0), w v)
        - T / A) / s - T / A := by ring
    rw [this]
    gcongr
    linarith
  refine le_trans ?_ (av_mono low)
  rw [av_sub, av_const, av_mul, residue_weight, ← hT]
  have e : (T - (D + s) / B * T - T / A) / s - T / A - 1 / s * (T / p) =
      (1 - (D + s) / B - 1 / p - (1 + s) / A) * (T / s) := by field_simp; ring
  rw [e]
  refine mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hT0 hsR.le)

end
end StrongColorability
