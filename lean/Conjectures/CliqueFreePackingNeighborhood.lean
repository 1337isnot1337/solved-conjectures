import Conjectures.CliqueFreePackingTerminal

/-! The degree restriction is on the cover graph. There is no
separate bound on the number of adjacent parts at a vertex of the
underlying graph. A board of order k sees at most kd other boards. -/

namespace CliqueFreePacking.Sampling
open Finset Real Filter
open scoped Classical
noncomputable section

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V} {b t : B} {d : ℝ}

def closed (G : SimpleGraph V) (D : B → Board k V) (b : B) : Finset B :=
  univ.filter fun t => b = t ∨ ∃ v ∈ (D b).part, ∃ u ∈ (D t).part, G.Adj v u

omit [Fintype V] in
theorem closed_self (G : SimpleGraph V) (D : B → Board k V) (b : B) : b ∈ closed G D b :=
  mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩

omit [Fintype V] in
theorem closed_sym (hb : b ∈ closed G D t) : t ∈ closed G D b := by
  rcases (mem_filter.mp hb).2 with h|⟨v,hv,u,hu,he⟩
  · rw [h]
    exact closed_self _ _ _
  exact mem_filter.mpr ⟨mem_univ _,Or.inr ⟨u,hu,v,hv,he.symm⟩⟩

def Degree (G : SimpleGraph V) (d : ℝ) : Prop :=
  ∀ v, ((univ.filter (G.Adj v)).card : ℝ) ≤ d

theorem closed_card (parts : ∀ v, ∃! t, v ∈ (D t).part) (deg : Degree G d) (b : B) :
    ((closed G D b).card:ℝ) ≤ 1 + k*d := by
  classical
  choose owner _hmem huniq using fun v =>
    show ∃ b, v ∈ (D b).part ∧ ∀ t, v ∈ (D t).part → t = b from parts v
  let nbr (v : V) := (univ.filter (G.Adj v)).image owner
  have sub : closed G D b ⊆ insert b ((D b).part.biUnion nbr) := by
    intro t ht
    rcases (mem_filter.mp ht).2 with he|⟨v,hv,u,hu,adj⟩
    · exact mem_insert.mpr (Or.inl he.symm)
    exact mem_insert.mpr (Or.inr (mem_biUnion.mpr
      ⟨v,hv,mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,adj⟩,(huniq u t hu).symm⟩⟩))
  have le : (closed G D b).card ≤ (∑ v ∈ (D b).part, (nbr v).card) + 1 :=
    (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_biUnion_le _))
  have hb : (∑ v ∈ (D b).part, ((nbr v).card:ℝ)) ≤ (k:ℝ)*d := by
    calc
      _ ≤ ∑ _v ∈ (D b).part, d :=
        sum_le_sum fun v _ => (Nat.cast_le.mpr card_image_le).trans (deg v)
      _ = _ := by rw [sum_const,(D b).size,nsmul_eq_mul]
  rw [add_comm]
  exact (Nat.cast_le (α:=ℝ) |>.mpr le).trans (by push_cast; linarith)

omit [Fintype B] [Fintype V] in
theorem allowed_mem {A : Board k V} {v : V} {i : Fin k} (h : A.Allowed i v) : v ∈ A.part := by
  unfold Board.Allowed at h
  by_cases hi : i ∈ A.rows
  · rw [dite_eq_left hi] at h
    exact A.inside h.1
  · rw [dite_eq_right hi] at h
    rw [h]
    exact (A.prior _).1

/-- The only compatibility hypothesis says that every previously
assigned entry avoids every allowed entry on other boards. -/
def SafeOld (G : SimpleGraph V) (D : B → Board k V) : Prop :=
  ∀ b t, b ≠ t → ∀ i : {i : Fin k // i ∉ (D b).rows}, ∀ v,
    (D t).Allowed i.val v → ¬ G.Adj ((D b).old i) v

omit [Fintype V] in
theorem local_of_safe (safe : SafeOld G D) : LocalConflicts G D (closed G D) := by
  intro b t hne i v u hv hu adj
  have ok {b t : B} (hne : b ≠ t) {v u : V} (hv : (D b).Allowed i v)
      (hu : (D t).Allowed i u) (adj : G.Adj v u) : i ∈ (D b).rows := by
    by_contra hn
    rw [Board.Allowed,dite_eq_right hn] at hv
    exact safe b t hne ⟨i,hn⟩ u hu (hv ▸ adj)
  exact ⟨ok hne hv hu adj,ok hne.symm hu hv adj.symm,
    mem_filter.mpr ⟨mem_univ _,Or.inr ⟨v,allowed_mem hv,u,allowed_mem hu,adj⟩⟩⟩

theorem order_size {C : ℝ} (hc : 0 < C) :
    ∀ᶠ d : ℝ in atTop, 0 < ⌈C*d/log d⌉₊ ∧
      (⌈C*d/log d⌉₊ : ℝ) ≤ d^2 ∧ C*d ≤ (⌈C*d/log d⌉₊ : ℝ)*log d := by
  filter_upwards [eventually_ge_atTop (2:ℝ),tendsto_log_atTop.eventually_ge_atTop C]
    with d hd hl
  have hp : 0 < d := by linarith
  have hlog := hc.trans_le hl
  have hx : 0 < C*d/log d := by positivity
  have hle := Nat.le_ceil (C*d/log d)
  have hh : C*d/log d ≤ d := (div_le_iff₀ hlog).mpr (by
    rw [mul_comm d]
    exact mul_le_mul_of_nonneg_right hl hp.le)
  refine ⟨Nat.ceil_pos.mpr hx,?_,(div_le_iff₀ hlog).mp hle⟩
  nlinarith [Nat.ceil_lt_add_one hx.le]

end
end CliqueFreePacking.Sampling
