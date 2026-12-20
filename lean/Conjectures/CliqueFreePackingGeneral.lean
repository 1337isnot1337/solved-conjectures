import Conjectures.CliqueFreePackingEntropyUpper

/-!
# Full correspondence packings for a fixed forbidden clique

The exceptional incidences pay for the larger entropy allowance
on their rows. This gives the last walk bound, hence the local
adjustments and the packing theorem. The degree bound applies
to the cover graph, with no bound on the degree of the base.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling Filter
open scoped Classical
noncomputable section

namespace Dual

variable {V I B : Type} [Fintype V] {G : SimpleGraph V} {q : V → ℝ} {l : ℝ}
    {H : SimpleGraph I} {w x y : I → ℝ} {part : I → B} {r : ℕ} {t : ℤ} {Λ : ℝ}

theorem column_mass (G : SimpleGraph V) (q : V → ℝ) (v : V) {S : Finset V}
    (sub : S ⊆ neighbors G v) :
    ∑ u ∈ S, arcMass G q u v = q v*Sparse.cross G q S (neighbors G v) := by
  rw [cross_into,mul_sum]
  refine sum_congr rfl fun u hu => ?_
  have e := (adjacent.mp (sub hu)).symm
  have eq : Sparse.block G (neighbors G v) u = neighbors G u ∩ neighbors G v := by
    ext i
    simp only [Sparse.block_mem,mem_inter,adjacent,and_comm]
  rw [arcMass,term_sum,ite_eq_left e,intoSet,eq,common]
  ring

theorem Regular.column_lower (reg : Regular G q l) (v : V) :
    q v*(1/l)*load (neighbors G) q v ≤ ∑ u, arcMass G q u v := by
  rw [load,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (neighbors G v))
    (fun i _ _ => arcMass_nonneg reg.weight G i v))
  refine sum_le_sum fun u hu => ?_
  have e := (adjacent.mp hu).symm
  rw [arcMass,term_sum,ite_eq_left e]
  have h := mul_le_mul_of_nonneg_left (reg.thick u v e)
    (mul_pos (reg.weight u) (reg.weight v)).le
  linarith only [h]

def entropyFactor (r : ℕ) := 12+2*rareFee r

theorem entropyFactor_nonneg (r : ℕ) : 0 ≤ entropyFactor r := by
  unfold entropyFactor
  linarith [rareFee_ge r]

variable [Fintype I]

theorem Split.exceptional_mass (s : Split H w x y t) (data : LevelData H part w x y r Λ)
    (hl : 32 ≤ l) (hl' : l ≤ log (8*Λ)) (cap : s.size l)
    (reg : Regular s.G s.q l) (v : s.V) :
    l*(∑ u ∈ exceptional s.G s.q l v, arcMass s.G s.q u v) ≤
      rareFee r*(∑ u, arcMass s.G s.q u v) := by
  rw [column_mass _ _ _ (exceptional_sub _ _ _ _)]
  have h := mul_le_mul_of_nonneg_left (s.exceptional_bound data hl hl' cap v) (reg.weight v).le
  have low := mul_le_mul_of_nonneg_left (reg.column_lower v) (zero_le_one.trans (rareFee_ge r))
  unfold degree at h
  linarith only [h,low]

theorem Split.entropy_column (s : Split H w x y t) (data : LevelData H part w x y r Λ)
    (hl : 32 ≤ l) (hl' : l ≤ log (8*Λ)) (cap : s.size l)
    (reg : Regular s.G s.q l) (v : s.V) :
    (∑ u, arcMass s.G s.q u v * rowEntropy s.q (walk s.G s.q ⌈l⌉₊ u v)) ≤
      entropyFactor r * log l * ∑ u, arcMass s.G s.q u v := by
  let E := exceptional s.G s.q l v
  let m u := arcMass s.G s.q u v
  have nn (u : s.V) := arcMass_nonneg reg.weight s.G u v
  have each (u : s.V) :
      m u*rowEntropy s.q (walk s.G s.q ⌈l⌉₊ u v) ≤
      12*log l*m u + (if u ∈ E then 2*l*m u else 0) := by
    by_cases adj : s.G.Adj u v
    · split
      next _ =>
        have h := mul_le_mul_of_nonneg_left (reg.entropy_all adj (cap u) ⌈l⌉₊) (nn u)
        unfold m
        linarith only [h,mul_le_mul_of_nonneg_right (log_one_le hl) (nn u),
          mul_le_mul_of_nonneg_right hl (nn u),nn u]
      next ne =>
        have h := mul_le_mul_of_nonneg_left (reg.entropy_small adj (cap u) hl ne) (nn u)
        unfold m
        linarith only [h]
    simp [m,arcMass_zero adj]
  refine le_trans (sum_le_sum (s:=univ) fun u _ => each u) ?_
  rw [sum_add_distrib,← sum_filter,← mul_sum,← mul_sum]
  have charge := s.exceptional_mass data hl hl' cap reg v
  have more := mul_le_mul_of_nonneg_right (log_one_le hl)
    (mul_nonneg (zero_le_one.trans (rareFee_ge r)) (sum_nonneg (s:=univ) fun u _ => nn u))
  rw [show (univ.filter fun u => u ∈ E) = E by ext; simp]
  unfold entropyFactor m E
  linarith only [charge,more]

theorem walk_bound (r : ℕ) (Λ : ℝ) : WalkBound r (entropyFactor r) 32 Λ := by
  intro I B _ _ _ _ H part w x y data t s l hl hl' cap thick
  have reg : Regular s.G s.q l := ⟨s.q_pos (fun i => (data.weight i).1),by linarith,thick⟩
  have h := sum_le_sum (s:=univ) fun v _ => s.entropy_column data hl hl' cap reg v
  rw [← mul_sum,sum_comm,sum_comm (f:=fun v u => arcMass s.G s.q u v)] at h
  exact h

end Dual

/-- A fixed forbidden clique permits full packing at order d/log d. -/
theorem clique_free_packing (r : ℕ) (hr : 3 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in atTop, Packing r C d := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show 2 ≤ r by omega)
  rw [hn,add_comm]
  exact Dual.packing_of_walk_entropy (Dual.entropyFactor_nonneg n)
    (Eventually.of_forall (Dual.walk_bound n))

/-- The conclusion with the cover hypotheses and transversal partition spelled out. -/
theorem independent_transversals (r : ℕ) (hr : 3 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in atTop,
      let k := ⌈C*d/log d⌉₊
      ∀ {B V : Type} [Fintype B] [Fintype V] (G : SimpleGraph V) (parts : B → Finset V),
        NoClique G r → (∀ v, ∃! b, v ∈ parts b) → (∀ b, (parts b).card = k) →
        Degree G d →
        (∀ b t, b ≠ t → ∀ u ∈ parts t, ∀ v ∈ parts b, ∀ w ∈ parts b,
          G.Adj v u → G.Adj w u → v = w) →
        ∃ P : Fin k → Set V, (∀ v, ∃! i, v ∈ P i) ∧
          (∀ i b, ∃! v, v ∈ P i ∧ v ∈ parts b) ∧
          (∀ i, (P i).Pairwise fun v u => ¬ G.Adj v u) :=
  clique_free_packing r hr

end
end CliqueFreePacking.Drift
