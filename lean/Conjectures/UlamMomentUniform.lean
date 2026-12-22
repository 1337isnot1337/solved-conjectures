import Conjectures.UlamMomentTotal
import Conjectures.UlamMomentConclusion
import Conjectures.UlamMomentBounds

namespace Ulam.Moment
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n r K : ℕ} {U V W β D : ℝ}

open Many UnavoidablePartite UnavoidableBranching
variable {k m : ℕ} {η : ℝ}

theorem payments (S : Finset (Fin 3 → Fin n)) (hw : 1 ≤ Many.W k n m)
    (hl : 1 ≤ log n) (he : 0 < η) (hm : 0 < m) (size : c*m ≤ S.card) :
    η*c*(s m)*log n/Many.W k n m ≤
      ∑ y ∈ rows (row S), (demand k n m η (((row S y).card:ℝ)/(s m)^2):ℝ) := by
  have p := s_pos hm
  have l : 0 < log n := by linarith
  have w : 0 < Many.W k n m := by linarith
  let z := η*log n/(Many.W k n m*(s m)^2)
  have tot : ∑ y ∈ rows (row S), ((row S y).card:ℝ) = S.card := by
    have e : ∑ y ∈ rows (row S), (row S y).card = ∑ y, (row S y).card := by
      refine sum_subset (filter_subset _ _) ?_
      intro y hy h
      exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp fun a => h (mem_filter.mpr ⟨hy,a⟩))
    exact_mod_cast e.trans (row_card S)
  calc
    _ = z*(c*m) := by
      unfold z
      rw [← cube m]
      field_simp
    _ ≤ z*S.card := mul_le_mul_of_nonneg_left size (by unfold z; positivity)
    _ = ∑ y ∈ rows (row S), z*((row S y).card:ℝ) := by rw [← tot,mul_sum]
    _ ≤ _ := by
      refine sum_le_sum fun y _ => ?_
      unfold demand
      refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
      unfold z
      ring

/-- Align the rows of all systems simultaneously and retain witnesses
whose total number of triples has the required logarithmic gain. -/
theorem simultaneous_rows (hk : 4 ≤ k) (hK : K+1=k) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} {H : Fin k → System (Fin n)},
      0 < m → Window k n m → ∀ (i : Fin k) (j : Fin K → Fin k),
      (∀ l, l = i ∨ ∃ a, j a = l) → ∀ S : Fin k → Finset (Fin 3 → Fin n),
      (∀ l, Partite (S l)) → (∀ l, ∀ e ∈ S l, edge e ∈ H l) → c*m ≤ (S i).card →
      ((rows (row (S i))).card:ℝ) ≤ 3*s m*log n →
      (∀ y ∈ rows (row (S i)), ((row (S i) y).card:ℝ) ≤ 12*(s m)^2 ∧
        Regime k m (row (S i) y) (fun a => row (S (j a)))) →
      ∃ F, Piece H F ∧ d*s m*log n/Many.W k n m ≤ F.card := by
  obtain ⟨η,pe,h⟩ := feasible hk hK
  have pc := c_pos
  refine ⟨(1/2:ℝ)^2*η*c/(4*(4^K*4)),by positivity,?_⟩
  have lim : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h,lim.eventually (eventually_ge_atTop 1),eventually_gt_atTop 1]
    with n data hl hn
  intro m H hm win i j cover S part sub size supp more
  let r y := demand k n m η (((row (S i) y).card:ℝ)/(s m)^2)
  obtain ⟨F,piece,b⟩ := conclusion moments (by omega : 0 < n) i j cover S part sub
    (rows (row (S i))) r (fun y hy => data hm win supp (more _ hy).1 (more _ hy).2)
  refine ⟨F,piece,?_⟩
  have w := win.weight hk (by exact_mod_cast hn) hl hm
  have a := payments (S i) w hl pe hm size
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_right_comm,div_le_iff₀ (by positivity)]
  unfold r at b
  rw [show (1/2:ℝ)^2*η*c*s m*log n/Many.W k n m = (1/2:ℝ)^2*(η*c*s m*log n/Many.W k n m) by ring, mul_comm (F.card:ℝ)]
  exact (mul_le_mul_of_nonneg_left a (sq_nonneg _)).trans b

end
end Ulam.Moment
