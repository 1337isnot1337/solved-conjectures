import Conjectures.CliqueFreePackingSparse
import Conjectures.CliqueFreePackingIteration

/-! The last step of the packing argument. Each board scales its own
residual weights. The same bound on the exposure holds for all boards,
even when their remaining orders differ. -/

namespace CliqueFreePacking.Sampling
open Finset Real Filter Asymptotics Iteration
open scoped Classical
noncomputable section

theorem terminal_loss :
    (fun d : ℝ => 4 / (log d)^3) =o[atTop] fun d => 1 / log d := by
  refine isLittleO_iff.mpr fun c hc => ?_
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop (4/c)),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with d h h'
  have hl : 0 < log d := by linarith
  have hm := (div_le_iff₀ hc).mp h
  have hs : 4 ≤ c * (log d)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show log d ≤ (log d)^2 by nlinarith) hc.le]
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    ← mul_div_assoc, div_le_div_iff₀ (by positivity) hl]
  nlinarith [mul_le_mul_of_nonneg_right hs hl.le]

variable {B V : Type} {k : ℕ}

/-- Between parts of a correspondence cover, each vertex has at most one
neighbor in the opposite part. -/
def CoverMatching (G : SimpleGraph V) (D : B → Board k V) : Prop :=
  ∀ b t, b ≠ t → ∀ u ∈ (D t).part, ∀ v ∈ (D b).part, ∀ v' ∈ (D b).part,
    G.Adj v u → G.Adj v' u → v = v'

theorem CoverMatching.unique [Fintype B] [Fintype V] {G : SimpleGraph V} {D : B → Board k V}
    (h : CoverMatching G D) (near : B → Finset B) (b : B)
    (a : Cell B k V) (ha : a ∈ support D b) (a' : Cell B k V) (ha' : a' ∈ support D b)
    (i : Cell B k V) (hi : i ∈ conflicts G D near a) (hi' : i ∈ conflicts G D near a') :
    a = a' := by
  obtain ⟨hb,_,hv,_⟩ := (mem_filter.mp ha).2
  obtain ⟨hb',_,hv',_⟩ := (mem_filter.mp ha').2
  obtain ⟨_,hne,hr,hu,_,_,he⟩ := (mem_filter.mp hi).2
  obtain ⟨_,_,hr',_,_,_,he'⟩ := (mem_filter.mp hi').2
  refine Prod.ext (hb.trans hb'.symm) (Prod.ext (hr.symm.trans hr') ?_)
  exact h b i.1 (hb ▸ hne) _ ((D i.1).inside hu) _ ((D b).inside hv)
    _ ((D b).inside hv') he he'

def scaled (D : B → Board k V) (p : ℝ) (x : Cell B k V → ℝ) (a : Cell B k V) : ℝ :=
  k / ((D a.1).rows.card:ℝ) * (p^2 * x a)

variable {D : B → Board k V} {p d : ℝ} {x : Cell B k V → ℝ}

theorem scaled_bound (hs : ∀ b, Scale k (D b).rows.card p) (hx : ∀ a, 0 ≤ x a)
    (a : Cell B k V) : 0 ≤ scaled D p x a ∧ scaled D p x a ≤ 2 * p * x a := by
  have s := hs a.1
  have hp := s.p_pos
  have hk := s.initial
  have hu := hx a
  unfold scaled
  refine ⟨by positivity, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ s.pos]
  nlinarith [mul_le_mul_of_nonneg_right (show (k:ℝ)*p ≤ 2 * (D a.1).rows.card by
    linarith [s.lower, mul_pos hk hp]) (mul_nonneg hp.le hu)]

theorem scaled_exposure (hs : ∀ b, Scale k (D b).rows.card p) (hx : ∀ a, 0 ≤ x a)
    (hp : p ≤ 1 / (log d)^4) (hl : 0 < log d) (N : Cell B k V → Finset (Cell B k V))
    (s : Finset (Cell B k V)) (hm : ∑ a ∈ s, scaled D p x a ≤ 2)
    (hn : ∀ a ∈ s, 0 < x a → ∑ t ∈ N a, x t ≤ log d) :
    exposure (scaled D p x) N s ≤ 4 / (log d)^3 := by
  calc
    _ ≤ ∑ a ∈ s, scaled D p x a * (2 / (log d)^3) := by
      refine sum_le_sum fun a ha => ?_
      rcases (hx a).eq_or_lt with he|he
      · simp [scaled, ← he]
      refine mul_le_mul_of_nonneg_left ?_ (scaled_bound hs hx a).1
      calc
        _ ≤ ∑ t ∈ N a, 2*p*x t := sum_le_sum fun t _ => (scaled_bound hs hx t).2
        _ = 2*p*∑ t ∈ N a, x t := (mul_sum _ _ _).symm
        _ ≤ 2 * (1 / (log d)^4) * log d := mul_le_mul
          (mul_le_mul_of_nonneg_left hp (by norm_num)) (hn a ha he)
          (sum_nonneg fun t _ => hx t) (by positivity)
        _ = _ := by field_simp
    _ = (∑ a ∈ s, scaled D p x a) * (2 / (log d)^3) := (sum_mul _ _ _).symm
    _ ≤ 2 * (2 / (log d)^3) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = _ := by ring

private theorem resource_subset {K I : Type} {S : Finset K} {r : K → I} {i : I} :
    resource S r i ⊆ S := filter_subset _ _

/-- Apply simultaneous completion at the first stopping scale. The
bounds on the normalized cells and neighbor sums are those of (1).
The mass hypotheses are in the separately scaled board weights. -/
theorem terminal :
    ∀ᶠ d : ℝ in atTop, ∀ {B V : Type} [Fintype B] [Fintype V] [DecidableEq B] [DecidableEq V]
      {k : ℕ} (G : SimpleGraph V) (D : B → Board k V) (near : B → Finset B)
      (x : Cell B k V → ℝ) (p : ℝ),
      (∀ v, ∃! b, v ∈ (D b).part) →
      (∀ b, b ∈ near b) → (∀ b t, b ∈ near t → t ∈ near b) →
      LocalConflicts G D near → CoverMatching G D →
      (∀ b, ((near b).card:ℝ) ≤ 1 + d^3) → (k:ℝ) ≤ d^3 →
      (∀ b, Scale k (D b).rows.card p) → p ≤ 1 / (log d)^4 →
      (∀ a, 0 ≤ x a) → (∀ a, d^(3/4:ℝ) * x a ≤ 1) →
      (∀ b, ∀ a ∈ support D b, 0 < x a → ∑ t ∈ conflicts G D near a, x t ≤ log d) →
      (∀ b, ∀ i ∈ (D b).rows, ∑ a ∈ resource (support D b) row i, scaled D p x a ≤ 2) →
      (∀ b, ∀ v ∈ (D b).cols, ∑ a ∈ resource (support D b) col v, scaled D p x a ≤ 2) →
      (∀ b, ∀ X ⊆ (D b).rows, ∀ Y ⊆ (D b).cols, X.card + Y.card = (D b).rows.card + 1 →
        1/4 * min X.card Y.card ≤ ∑ a ∈ box (support D b) row col X Y, scaled D p x a) →
      ∃ T : Fin k → Set V, (∀ v, ∃! i, v ∈ T i) ∧
        (∀ i b, ∃! v, v ∈ T i ∧ v ∈ (D b).part) ∧
        (∀ i, (T i).Pairwise fun v u => ¬ G.Adj v u) ∧
        ∀ b i, (D b).old i ∈ T i.val := by
  filter_upwards [sparse_completion (A:=3) (c:=1/4) (ε:=1/2)
    (by norm_num) (by norm_num) (by norm_num) terminal_loss,
    eventually_ge_atTop 1, tendsto_log_atTop.eventually (eventually_ge_atTop 2)] with d h hd hl
  intro B V _ _ _ _ k G D near x p parts self sym loc matching degree size hs hp hx cell hn rows cols mass
  have hl' : 0 < log d := by linarith
  have ht : 2*p ≤ 1 := by
    have ht' : (2:ℝ)^4 ≤ (log d)^4 := pow_le_pow_left₀ (by norm_num) hl _
    have hp' : p ≤ 1/2 := hp.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
    linarith
  have hthree : d ^ (3:ℝ) = d ^ (3:ℕ) := by norm_cast
  rw [hthree] at h
  refine h G D near (scaled D p x) parts self sym loc degree ?_ (fun a => (scaled_bound hs hx a).1)
    ?_ (matching.unique near) ?_ ?_ mass
  · intro b
    have hle := Finset.card_le_univ (D b).rows
    rw [Fintype.card_fin] at hle
    exact (Nat.cast_le.mpr hle).trans size
  · intro a
    have hle := (scaled_bound hs hx a).2.trans (mul_le_of_le_one_left (hx a) ht)
    exact (mul_le_mul (rpow_le_rpow_of_exponent_le hd (show (1/2:ℝ) ≤ 3/4 by norm_num))
      hle (scaled_bound hs hx a).1 (by positivity)).trans (cell a)
  · exact fun b i hi => scaled_exposure hs hx hp hl' _ _ (rows b i hi)
      (fun a ha => hn b a (resource_subset ha))
  · exact fun b v hv => scaled_exposure hs hx hp hl' _ _ (cols b v hv)
      (fun a ha => hn b a (resource_subset ha))

end
end CliqueFreePacking.Sampling
