import Conjectures.CliqueFreePackingHistory

/-!
# The uniform initial state

All rows and all vertices are available initially. On a conflict
neighborhood the projection to vertices is injective, so every
initial load is at most the degree bound divided by k.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

variable {B V : Type} {k : ℕ} {parts : B → Finset V}

def full (parts : B → Finset V) (size : ∀ t, (parts t).card = k) (t : B) : Board k V where
  part := parts t
  size := size t
  rows := univ
  cols := parts t
  inside := Subset.refl _
  square := by rw [size,card_univ,Fintype.card_fin]
  old := ⟨fun i => (i.property (mem_univ i.val)).elim,
    fun i => (i.property (mem_univ i.val)).elim⟩
  prior i := (i.property (mem_univ i.val)).elim
  retained _ _ := True

theorem full_safe (G : SimpleGraph V) (size : ∀ t, (parts t).card = k) :
    SafeOld G (full parts size) :=
  fun _ _ _ i => (i.property (mem_univ i.val)).elim

variable [Fintype B] [Fintype V] {G : SimpleGraph V} {D : B → Board k V}
    {x : Cell B k V → ℝ} {δ Λ g : ℝ}

def uniform (D : B → Board k V) (i : Cell B k V) :=
  if i ∈ support D i.1 then 1/(k:ℝ) else 0

theorem uniform_bounds (D : B → Board k V) (i : Cell B k V) :
    0 ≤ uniform D i ∧ uniform D i ≤ 1/(k:ℝ) := by
  unfold uniform
  split <;> exact ⟨by positivity,by first | exact le_rfl | positivity⟩

theorem uniform_active (hk : 0 < k) (D : B → Board k V) (i : Cell B k V) :
    i ∈ support D i.1 ↔ 0 < uniform D i := by
  unfold uniform
  split
  next h => exact iff_of_true h (by positivity)
  next h => exact iff_of_false h (lt_irrefl _)

theorem cell_degree (parts : ∀ v, ∃! t, v ∈ (D t).part) (deg : Degree G δ)
    (i : Cell B k V) : ((boardNeighbors G D i).card:ℝ) ≤ δ := by
  have le : (boardNeighbors G D i).card ≤ (univ.filter (G.Adj (col i))).card := by
    refine card_le_card_of_injOn col (fun j hj => mem_filter.mpr
      ⟨mem_univ _,(board_neighbor_iff.mp hj).2.2.2.2.2.2⟩) ?_
    intro j hj j' hj' e
    obtain ⟨_,_,hr,hc,_⟩ := board_neighbor_iff.mp hj
    obtain ⟨_,_,hr',hc',_⟩ := board_neighbor_iff.mp hj'
    have v := (D j.1).inside hc
    have v' := (D j'.1).inside hc'
    rw [← e] at v'
    exact Prod.ext ((parts _).unique v v') (Prod.ext (hr.trans hr'.symm) e)
  exact (Nat.cast_le.mpr le).trans (deg _)

theorem uniform_load (parts : ∀ v, ∃! t, v ∈ (D t).part) (deg : Degree G δ)
    (i : Cell B k V) : load (boardNeighbors G D) (uniform D) i ≤ δ/(k:ℝ) := by
  refine le_trans (sum_le_sum fun j _ => (uniform_bounds D j).2) ?_
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (cell_degree parts deg i) (by positivity)

private theorem initial_line (parts : ∀ v, ∃! t, v ∈ (D t).part) (deg : Degree G δ)
    (hk : 0 < k) (size : 1000*exp (2*(g+1))*δ ≤ (k:ℝ)*Λ)
    {R : Finset (Cell B k V)} (mass_eq : mass 1 R (uniform D) = 1) :
    InitialLine G D (uniform D) k Λ g R := by
  have load_cap : δ/(k:ℝ) ≤ Λ / (1000*exp (2*(g+1))) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [size]
  have cap (i) : entropy k (uniform D i) + uniform D i * load (boardNeighbors G D) (uniform D) i ≤
      uniform D i * (Λ/(1000*exp (2*(g+1)))) := by
    rw [entropy,ite_eq_left (uniform_bounds D i).2,zero_add]
    exact mul_le_mul_of_nonneg_left ((uniform_load parts deg i).trans load_cap)
      (uniform_bounds D i).1
  refine ⟨mass_eq,?_⟩
  rw [score,one_mul]
  refine (sum_le_sum fun i _ => cap i).trans ?_
  rw [mass,one_mul] at mass_eq
  rw [← sum_mul,mass_eq,one_mul]

theorem uniform_start (parts_ok : ∀ v, ∃! t, v ∈ parts t) (deg : Degree G δ)
    (hk : 0 < k) (size : ∀ t, (parts t).card = k)
    (scale : 1000*exp (2*(g+1))*δ ≤ (k:ℝ)*Λ) :
    Start G (full parts size) (uniform (full parts size)) k Λ g := by
  let D := full parts size
  have unique : ∀ v, ∃! t, v ∈ (D t).part := parts_ok
  have ord (t) : (D t).rows.card = k := by simp [D,full]
  have eq (t) (i) (hi : i ∈ (D t).rows) (j) (hj : j ∈ (D t).cols) :
      raw D 1 (uniform D) t i j = 1/(k:ℝ) := by
    have ha : (t,i,j) ∈ support D t := active_iff.mpr ⟨hi,hj,trivial⟩
    rw [raw,ite_eq_left (show (D t).retained i j from trivial),one_pow,one_mul,
      uniform,ite_eq_left ha]
  have one : (k:ℝ)*(1/(k:ℝ)) = 1 := by field_simp
  refine ⟨fun i => (uniform_bounds _ i).1,ord,eq,?_,?_⟩
  · intro t i hi
    refine initial_line unique deg hk scale ?_
    have h := raw_row 1 (uniform D) hi
    rw [sum_congr rfl (eq t i hi),sum_const,nsmul_eq_mul,(D t).square,ord,one,one_mul] at h
    exact h.symm
  intro t j hj
  refine initial_line unique deg hk scale ?_
  have h := raw_col 1 (uniform D) hj
  rw [sum_congr rfl (fun i hi => eq t i hi j hj),sum_const,nsmul_eq_mul,ord,one,one_mul] at h
  exact h.symm

end
end CliqueFreePacking.Drift
