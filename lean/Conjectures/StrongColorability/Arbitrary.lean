import Conjectures.StrongColorability.Value
import Mathlib.Data.Int.Log
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# A local rule for arbitrary weights

First the constants for bounded integer weights are chosen. Arbitrary nonnegative weights are then cut
into runs of comparable weights. A few vertices are discarded, and no edge joins two different runs.
Every run is scaled to bounded integers. By locality the rule can be applied to all runs at once.
-/

namespace StrongColorability

open Finset
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {s : ℕ}

lemma exists_div_le (a : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ n : ℕ, 0 < n ∧ a / n ≤ δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (a / δ)
  refine ⟨n + 1, Nat.succ_pos _, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hδ] at hn
  push_cast
  nlinarith

lemma sum_le_actP {w : ι × Fin s → ℕ} {K : ℕ} (hK : ∀ a, w a ≤ K) :
    ∑ a, w a ≤ s * K * (actP (top w)).card := by
  rw [Fintype.sum_prod_type, ← sum_subset (subset_univ (actP (top w)))]
  · refine (sum_le_card_nsmul _ _ (s * K) fun i _ => ?_).trans_eq (by rw [smul_eq_mul, mul_comm])
    exact (sum_le_card_nsmul _ _ K fun a _ => hK _).trans_eq (by simp)
  · intro i _ hi
    refine sum_eq_zero fun a _ => ?_
    by_contra hc
    obtain ⟨m, -, hm⟩ := exists_max_image univ (fun a => w (i, a)) ⟨a, mem_univ _⟩
    exact hi (mem_filter.2 ⟨mem_univ _, m, (Nat.pos_of_ne_zero hc).trans_le (hm a (mem_univ _)),
      fun b => hm b (mem_univ _)⟩)

/-- A family of rules that read a ball of radius `R`. -/
def LocalRule {W C Sh : Type} (R : ℕ)
    (f : Sh → SimpleGraph (ι × Fin s) → (ι × Fin s → W) → (ι → C) → ι → Option (Fin s)) : Prop :=
  ∀ (c : Sh) (G G' : SimpleGraph (ι × Fin s)) (w w' : ι × Fin s → W) (col col' : ι → C)
    (Q : SimpleGraph ι) (i : ι), Parted G → Parted G' → pg G ≤ Q → pg G' ≤ Q →
    (∀ j ∈ ball Q R i, Agree G G' w w' col col' j) → f c G w col i = f c G' w' col' i

/-- **Bounded integer weights.** The radius and the finite set of shared choices do not depend on the
number of parts. -/
theorem int_rule (s D K C : ℕ) (hs : 0 < s) (hD : 2 * D ≤ s) (hC : 0 < C) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ (R : ℕ) (Sh : Type) (_ : Fintype Sh) (_ : Nonempty Sh), ∀ (ι : Type) [Fintype ι],
      ∃ f : Sh → SimpleGraph (ι × Fin s) → (ι × Fin s → ℕ) → (ι → Fin C) → ι → Option (Fin s),
        LocalRule R f ∧ ∀ G w col, Fit D G col → (∀ a, w a ≤ K) →
          (∀ c, Pit G w (f c G w col)) ∧
          ((∑ a, w a : ℕ) : ℝ) / s - ζ * (actP (top w)).card ≤
            av fun c => ((∑ i, val w (f c G w col) i : ℕ) : ℝ) := by
  have : NeZero C := ⟨hC.ne'⟩
  have hsR : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have hδ : 0 < s * ζ / 5 := by positivity
  obtain ⟨L, hL, bL⟩ := exists_div_le (2 * s * K * D * (s * K)) hδ
  obtain ⟨h, hh, bh⟩ := exists_div_le (L * s) hδ
  obtain ⟨n₁, hn₁, b₁⟩ := exists_div_le ((s * K * (D * s + 1) + L * s * (1 + D)) *
    (Fintype.card (Fin C) * potMax s h (chg s D))) hδ
  obtain ⟨n₂, hn₂, b₂⟩ := exists_div_le (L * s * Fintype.card (Fin C)) hδ
  have : NeZero L := ⟨hL.ne'⟩
  have : NeZero h := ⟨hh.ne'⟩
  have : NeZero n₁ := ⟨hn₁.ne'⟩
  have : NeZero n₂ := ⟨hn₂.ne'⟩
  refine ⟨L * (6 * n₁ + 6 * n₂ + 2), Fin L × Sq (Stage (Fin C) h n₁ n₂) L, inferInstance,
    inferInstance, fun ι _ => ⟨fun c G w col => rule (chg s D) G col c.2 c.1 w, ?_, ?_⟩⟩
  · intro c G G' w w' col col' Q i hG hG' hQ hQ' e
    exact rule_congr hG hG' hQ hQ' c.2 c.1 e
  intro G w col f hK
  refine ⟨fun c => rule_pit f hD c.2 c.1.isLt hK, ?_⟩
  set N : ℝ := ((actP (top w)).card : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have key := rule_value (h := h) (n₁ := n₁) (n₂ := n₂) (N := N) f hs hD L hK le_rfl
  have hw : ((∑ a, w a : ℕ) : ℝ) ≤ s * K * N := by
    rw [hN]; exact_mod_cast sum_le_actP hK
  have hLR : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have e1 : av (fun c : Fin L × Sq (Stage (Fin C) h n₁ n₂) L =>
      gap s w (rule (chg s D) G col c.2 c.1 w)) =
      (av fun c : Sq (Stage (Fin C) h n₁ n₂) L =>
        ∑ t ∈ range L, gap s w (rule (chg s D) G col c t w)) / L := by
    rw [av_prod', div_eq_inv_mul, ← av_mul]
    congr 1
    funext c
    rw [av, Fintype.card_fin, div_eq_inv_mul,
      Fin.sum_univ_eq_sum_range fun t => gap s w (rule (chg s D) G col c t w)]
  have e2 : av (fun c : Fin L × Sq (Stage (Fin C) h n₁ n₂) L =>
      gap s w (rule (chg s D) G col c.2 c.1 w)) =
      s * (av fun c : Fin L × Sq (Stage (Fin C) h n₁ n₂) L =>
        ((∑ i, val w (rule (chg s D) G col c.2 c.1 w) i : ℕ) : ℝ)) - (∑ a, w a : ℕ) := by
    simp only [gap, av_sub, av_mul, av_const]
  have loss : (L * loss₁ (Fin C) s D K h n₁ + L ^ 2 * loss₂ (Fin C) s D h n₁ n₂ : ℝ) ≤
      L * (3 * (s * ζ / 5)) := by
    have e : (L * loss₁ (Fin C) s D K h n₁ + L ^ 2 * loss₂ (Fin C) s D h n₁ n₂ : ℝ) =
        L * ((L * s) / h + (s * K * (D * s + 1) + L * s * (1 + D)) *
          (Fintype.card (Fin C) * potMax s h (chg s D)) / n₁ +
          L * s * Fintype.card (Fin C) / n₂) := by
      unfold loss₁ loss₂ x₁ x₂; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) hLR.le
  have low : - (4 * (s * ζ / 5)) * N ≤ av (fun c : Fin L × Sq (Stage (Fin C) h n₁ n₂) L =>
      gap s w (rule (chg s D) G col c.2 c.1 w)) := by
    rw [e1, le_div_iff₀ hLR]
    refine le_trans ?_ key
    have c1 := mul_le_mul_of_nonneg_right loss hN0
    rw [div_le_iff₀ hLR] at bL
    have c2 := mul_le_mul_of_nonneg_right bL hN0
    have c3 := mul_le_mul_of_nonneg_left hw (by positivity : (0 : ℝ) ≤ 2 * s * K * D)
    linarith
  rw [e2] at low
  rw [sub_le_iff_le_add, div_le_iff₀ hsR]
  have : 0 ≤ s * ζ * N := by positivity
  linarith

/-! ### Independent runs -/

omit [Fintype ι] in
lemma const_ball {P : SimpleGraph ι} {γ : ι → ℤ} (h : ∀ i j, P.Adj i j → γ i = γ j) {r : ℕ}
    {i j : ι} (hj : j ∈ ball P r i) : γ j = γ i := by
  obtain ⟨p, -⟩ := hj
  induction p with
  | nil => rfl
  | cons e p ih => rw [ih, h _ _ e]

/-- The edges between parts with the value `g`. -/
def runG (G : SimpleGraph (ι × Fin s)) (γ : ι → ℤ) (g : ℤ) : SimpleGraph (ι × Fin s) where
  Adj a b := G.Adj a b ∧ γ a.1 = g ∧ γ b.1 = g
  symm.symm := fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless.irrefl := fun a h => G.loopless.irrefl a h.1

omit [Fintype ι] in
lemma pg_mono {G H : SimpleGraph (ι × Fin s)} (h : H ≤ G) : pg H ≤ pg G := fun _ _ h' =>
    ⟨h'.1, h'.2.imp fun _ h'' => h''.imp fun _ e => h e⟩

lemma Fit.mono {D : ℕ} {C : Type} {G H : SimpleGraph (ι × Fin s)} {col : ι → C} (f : Fit D G col)
    (h : H ≤ G) : Fit D H col where
  parted := fun a b e => f.parted a b (h e)
  deg := fun a => (card_le_card fun b hb => by
    simp only [mem_filter, mem_univ, true_and] at hb ⊢; exact h hb).trans (f.deg a)
  apart := fun u v e hv => f.apart u v e (ball_mono (pg_mono h) le_rfl hv)

/-- A local rule can be used on all runs at once, with a separate factor for each run. -/
lemma runs {D K : ℕ} {C Sh : Type} [Fintype Sh] [Nonempty Sh] {R : ℕ} {ζ : ℝ}
    {f : Sh → SimpleGraph (ι × Fin s) → (ι × Fin s → ℕ) → (ι → C) → ι → Option (Fin s)}
    (loc : LocalRule R f)
    (hf : ∀ G w col, Fit D G col → (∀ a, w a ≤ K) → (∀ c, Pit G w (f c G w col)) ∧
          ((∑ a, w a : ℕ) : ℝ) / s - ζ * (actP (top w)).card ≤
            av fun c => ((∑ i, val w (f c G w col) i : ℕ) : ℝ))
    {G : SimpleGraph (ι × Fin s)} {w : ι × Fin s → ℕ} {col : ι → C} (fit : Fit D G col)
    (hK : ∀ a, w a ≤ K) {γ : ι → ℤ} (hγ : ∀ a b, G.Adj a b → γ a.1 = γ b.1) {l : ℤ → ℝ}
    (hl : ∀ g, 0 ≤ l g) :
    (∑ a, l (γ a.1) * w a) / s - ζ * ∑ i ∈ actP (top w), l (γ i) ≤
      av fun c => ∑ i, l (γ i) * (val w (f c G w col) i : ℕ) := by
  have hγ' : ∀ i j, (pg G).Adj i j → γ i = γ j := fun i j ⟨_, a, b, e⟩ => hγ _ _ e
  let wg : ℤ → ι × Fin s → ℕ := fun g a => if γ a.1 = g then w a else 0
  have sub : ∀ g, runG G γ g ≤ G := fun g a b e => e.1
  have main : ∀ g, ((∑ a, if γ a.1 = g then w a else 0 : ℕ) : ℝ) / s -
      ζ * ((actP (top w)).filter (γ · = g)).card ≤
      av fun c => ((∑ i, if γ i = g then val w (f c G w col) i else 0 : ℕ) : ℝ) := by
    intro g
    obtain ⟨h1, h2⟩ := hf (runG G γ g) (wg g) col (fit.mono (sub g)) fun a => by
      show (if _ then _ else _) ≤ _
      split_ifs
      · exact hK a
      · exact Nat.zero_le _
    have e1 : actP (top (wg g)) = (actP (top w)).filter (γ · = g) := by
      ext i
      simp only [mem_actP, mem_filter, top, wg]
      constructor
      · rintro ⟨a, p, q⟩
        by_cases hi : γ i = g
        · simp only [hi, ite_true] at p q
          exact ⟨⟨a, p, q⟩, hi⟩
        · simp [hi] at p
      · rintro ⟨⟨a, p, q⟩, hi⟩
        exact ⟨a, by simpa [hi] using p, by simpa [hi] using q⟩
    have e2 : ∀ c, ∑ i, val (wg g) (f c (runG G γ g) (wg g) col) i =
        ∑ i, if γ i = g then val w (f c G w col) i else 0 := by
      intro c
      refine sum_congr rfl fun i _ => ?_
      split_ifs with hi
      · have : f c (runG G γ g) (wg g) col i = f c G w col i := by
          refine loc c _ _ _ _ _ _ (pg G) i (fit.mono (sub g)).parted fit.parted (pg_mono (sub g))
            le_rfl fun j hj => ?_
          have hj : γ j = g := (const_ball hγ' hj).trans hi
          refine ⟨fun a => ?_, fun a => ite_eq_left hj, rfl⟩
          funext b
          exact propext ⟨fun e => e.1, fun e => ⟨e, hj, (hγ _ _ e).symm.trans hj⟩⟩
        unfold val
        rw [this]
        split
        · rfl
        · exact ite_eq_left hi
      · rcases e : f c (runG G γ g) (wg g) col i with _ | a
        · exact val_none e
        · have := (h1 c (i, a) e).1
          simp [wg, hi] at this
    rw [e1] at h2
    simp only [e2] at h2
    exact h2
  have swap : ∀ (T : Finset ι) (F : ι → ℝ), ∑ i ∈ T, l (γ i) * F i =
      ∑ g ∈ univ.image γ, l g * ∑ i ∈ T, if γ i = g then F i else 0 := by
    intro T F
    simp only [mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_ite_eq, ite_eq_left (mem_image_of_mem _ (mem_univ _))]
  have total := sum_le_sum fun g (_ : g ∈ univ.image γ) => mul_le_mul_of_nonneg_left (main g) (hl g)
  simp only [mul_sub, sum_sub_distrib, ← av_mul, ← av_sum] at total
  have e1 : ∑ a, l (γ a.1) * w a =
      ∑ g ∈ univ.image γ, l g * ((∑ a, if γ a.1 = g then w a else 0 : ℕ) : ℝ) := by
    have := swap univ fun i => ∑ a, (w (i, a) : ℝ)
    simp only [mul_sum] at this
    rw [Fintype.sum_prod_type, this]
    refine sum_congr rfl fun g _ => ?_
    rw [Fintype.sum_prod_type]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [mul_sum]
    · simp
  have e2 : ∑ i ∈ actP (top w), l (γ i) =
      ∑ g ∈ univ.image γ, l g * (((actP (top w)).filter (γ · = g)).card : ℝ) := by
    have := swap (actP (top w)) fun _ => 1
    simp only [mul_one] at this
    rw [this]
    refine sum_congr rfl fun g _ => ?_
    rw [card_filter]
    push_cast
    rfl
  have e3 : ∀ c, ∑ i, l (γ i) * (val w (f c G w col) i : ℕ) = ∑ g ∈ univ.image γ,
      l g * ((∑ i, if γ i = g then val w (f c G w col) i else 0 : ℕ) : ℝ) := by
    intro c
    rw [swap univ fun i => ((val w (f c G w col) i : ℕ) : ℝ)]
    refine sum_congr rfl fun g _ => ?_
    push_cast
    rfl
  simp only [e1, e2, e3]
  refine le_trans (le_of_eq ?_) total
  rw [sum_div, mul_sum]
  congr 1
  · exact sum_congr rfl fun g _ => by ring
  · exact sum_congr rfl fun g _ => by ring

end
end StrongColorability
