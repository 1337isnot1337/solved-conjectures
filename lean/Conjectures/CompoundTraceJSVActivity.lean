import Conjectures.CompoundTraceJSVPath

/-!
# Bounding the total flow through one matching

The parameter H weights the combinations of missing row and column.
Only constant-factor estimates of the ideal weights are needed.
-/

namespace CompoundTrace.RandomTape.JSV
open Equiv Finset
noncomputable section

abbrev Holes (n : ℕ) := Fin n → Fin n → ℝ
abbrev State (n : ℕ) := Option (Fin n) × Matching n

variable {n : ℕ}

def openMass (M : Input n) (H : Holes n) (x : Fin n) (σ : Matching n) :=
  H x (σ x) * cut M x σ

def activity (M : Input n) (H : Holes n) (s : State n) :=
  match s.1 with
  | none => full M s.2
  | some x => openMass M H x s.2

def load (M : Input n) (H : Holes n) (a : Fin n) (s : Track n) :=
  H a (s.2.1 s.1) * flow M a s

structure Balanced (M : Input n) (H : Holes n) : Prop where
  pos : ∀ x v, 1 ≤ M v x
  weights : ∀ x v, 0 < H x v
  low : ∀ x v, total M ≤ 4 * (H x v * minor M x v)
  high : ∀ x v, H x v * minor M x v ≤ 4 * total M

variable {M : Input n} {H : Holes n}

theorem load_eq (M : Input n) (H : Holes n) (a : Fin n) (p : Duo n) {d t : ℕ}
    (c : Circuit (next p) a d) (ht : t ≤ d) :
    load M H a (walk a p t) = openMass M H a p.1 * full M p.2 := by
  rw [load,walk_hole,c.flow_eq M ht,openMass,mul_assoc]

theorem open_le_total (M : Input n) (x v : Fin n) :
    edge M x v * minor M x v ≤ total M := by
  rw [minor,mul_sum]
  apply sum_le_sum
  intro σ _
  by_cases e : σ x = v
  · rw [openWeight,ite_eq_left e,← e,full_eq M x,mul_comm]
  rw [openWeight,ite_eq_right e,mul_zero]
  exact full_nn _ _

namespace Balanced

variable (b : Balanced M H)
include b

theorem edge_pos (x v : Fin n) : 0 < edge M x v := by
  unfold edge
  exact_mod_cast (show 0 < M v x from b.pos x v)

theorem full_pos (σ : Matching n) : 0 < full M σ :=
  prod_pos fun _ _ => b.edge_pos _ _

theorem cut_pos (x : Fin n) (σ : Matching n) : 0 < cut M x σ :=
  prod_pos fun _ _ => by split; exact one_pos; exact b.edge_pos _ _

theorem total_pos : 0 < total M :=
  sum_pos (fun _ _ => b.full_pos _) univ_nonempty

theorem minor_pos (x v : Fin n) : 0 < minor M x v :=
  pos_of_mul_pos_right (pos_of_mul_pos_right (b.total_pos.trans_le (b.low x v))
    (by norm_num)) (b.weights x v).le

theorem open_pos (x : Fin n) (σ : Matching n) : 0 < openMass M H x σ :=
  mul_pos (b.weights _ _) (b.cut_pos _ _)

theorem activity_pos (s : State n) : 0 < activity M H s := by
  rcases s with ⟨_|x,σ⟩
  · exact b.full_pos σ
  exact b.open_pos _ _

theorem load_pos (a : Fin n) (s : Track n) : 0 < load M H a s :=
  mul_pos (b.weights _ _) (mul_pos (mul_pos (b.cut_pos _ _) (b.cut_pos _ _)) (b.edge_pos _ _))

theorem edge_le (x v : Fin n) : edge M x v ≤ 4 * H x v := by
  apply le_of_mul_le_mul_right _ (b.minor_pos x v)
  rw [mul_assoc]
  exact (open_le_total M x v).trans (b.low _ _)

theorem term_bound (a i v u : Fin n) :
    H a v * minor M a u * edge M i u ≤ 32 * H i v * total M := by
  apply le_of_mul_le_mul_right _ (b.minor_pos i v)
  have t := b.total_pos
  calc
    _ = H a v * (minor M a u * minor M i v * edge M i u) := by ring
    _ ≤ H a v * (2 * (minor M a v * total M)) :=
      mul_le_mul_of_nonneg_left (minor_bound M a i u v) (b.weights _ _).le
    _ = 2 * total M * (H a v * minor M a v) := by ring
    _ ≤ 2 * total M * (4 * total M) := mul_le_mul_of_nonneg_left (b.high _ _) (by positivity)
    _ = 8 * total M * total M := by ring
    _ ≤ 8 * total M * (4 * (H i v * minor M i v)) :=
      mul_le_mul_of_nonneg_left (b.low _ _) (by positivity)
    _ = _ := by ring

theorem load_bound (a i : Fin n) (σ : Matching n) :
    ∑ τ, load M H a (i,σ,τ) ≤ 32 * n * total M * openMass M H i σ := by
  let f (u : Fin n) := H a (σ i) * minor M a u * edge M i u * cut M i σ
  have id : ∑ τ, load M H a (i,σ,τ) = ∑ u, f u := by
    simp only [f,minor,mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro τ _
    rw [sum_eq_single (τ a)]
    · rw [openWeight,ite_eq_left rfl,load,flow]
      ring
    · intro u _ ne
      rw [openWeight,ite_eq_right (Ne.symm ne)]
      ring
    simp
  rw [id]
  have bound : ∀ u, f u ≤ 32 * H i (σ i) * total M * cut M i σ :=
    fun u => mul_le_mul_of_nonneg_right (b.term_bound a i _ u) (b.cut_pos _ _).le
  refine (sum_le_sum (fun u _ => bound u)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,openMass]
  ring

theorem finish_bound (a i : Fin n) (σ : Matching n) :
    ∑ τ, (if τ a = σ i then load M H a (i,σ,τ) else 0) ≤ 4 * total M * full M σ := by
  have id : ∑ τ, (if τ a = σ i then load M H a (i,σ,τ) else 0) =
      H a (σ i) * minor M a (σ i) * full M σ := by
    rw [minor,mul_sum,sum_mul]
    apply sum_congr rfl
    intro τ _
    by_cases e : τ a = σ i
    · simp only [load,flow,openWeight,e,ite_true,full_eq M i σ]
      ring
    simp [openWeight,e]
  rw [id]
  exact mul_le_mul_of_nonneg_right (b.high _ _) (b.full_pos _).le

end Balanced
end
end CompoundTrace.RandomTape.JSV
