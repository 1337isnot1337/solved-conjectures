import Conjectures.StrongColorability.Sample
import Conjectures.StrongColorability.Brouwer

/-!
# The vertices picked from a sample

The rule for weighted graphs chooses slots of a sample, and the vertices in these slots form a partial
independent transversal. Its expected weight is at least a fixed fraction of the sum over the cells of
the average weight in the cell.
-/

namespace StrongColorability

open Finset PropertyB
open scoped Classical
noncomputable section

variable {V ι : Type}

/-- Combine functions on disjoint cells. -/
def glue (cell : ι → Finset V) (h : ι → V → ℝ) (v : V) : ℝ :=
  if H : ∃ i, v ∈ cell i then h H.choose v else 0

section Glue
variable {cell : ι → Finset V} (hdis : ∀ i j v, v ∈ cell i → v ∈ cell j → i = j)
include hdis

lemma glue_eq (h : ι → V → ℝ) {i : ι} {v : V} (hv : v ∈ cell i) : glue cell h v = h i v := by
  have H : ∃ i, v ∈ cell i := ⟨i, hv⟩
  unfold glue
  rw [dite_eq_left H, hdis _ _ _ H.choose_spec hv]

omit hdis in
lemma glue_off (h : ι → V → ℝ) {v : V} (hv : ¬ ∃ i, v ∈ cell i) : glue cell h v = 0 :=
  dite_eq_right hv

lemma sum_cells [Fintype V] [Fintype ι] (f : V → ℝ) (hf : ∀ v, (¬ ∃ i, v ∈ cell i) → f v = 0) :
    ∑ v, f v = ∑ i, ∑ v ∈ cell i, f v := by
  rw [← sum_biUnion fun i _ j _ hne => disjoint_left.2 fun v h h' => hne (hdis i j v h h')]
  refine (sum_subset (subset_univ _) fun v _ hv => hf v fun ⟨i, hi⟩ => hv ?_).symm
  exact mem_biUnion.2 ⟨i, mem_univ _, hi⟩

end Glue

/-- The vertices in the slots that the rule chooses. -/
def picked [Fintype V] {s : ℕ} (X : ι × Fin s → V) (R : ι → Option (Fin s)) : Finset V :=
  univ.filter fun v => ∃ a : ι × Fin s, R a.1 = some a.2 ∧ X a = v

lemma mem_picked [Fintype V] {s : ℕ} {X : ι × Fin s → V} {R : ι → Option (Fin s)} {v : V} :
    v ∈ picked X R ↔ ∃ a : ι × Fin s, R a.1 = some a.2 ∧ X a = v := by simp [picked]

/-- No vertex twice in a cell, no vertex outside the cells, and no edge. -/
def CellPit (G : SimpleGraph V) (cell : ι → Finset V) (T : Finset V) : Prop :=
  (∀ v ∈ T, ∃ i, v ∈ cell i) ∧ (∀ i, ∀ u ∈ T, ∀ v ∈ T, u ∈ cell i → v ∈ cell i → u = v) ∧
    ∀ u ∈ T, ∀ v ∈ T, ¬ G.Adj u v

lemma CellPit.mono {G : SimpleGraph V} {cell : ι → Finset V} {T U : Finset V}
    (h : CellPit G cell T) (hU : U ⊆ T) : CellPit G cell U :=
  ⟨fun v hv => h.1 v (hU hv), fun i u hu v hv => h.2.1 i u (hU hu) v (hU hv),
    fun u hu v hv => h.2.2 u (hU hu) v (hU hv)⟩

section Picked
variable [Fintype V] {s : ℕ} {G : SimpleGraph V} {cell : ι → Finset V} {w : V → ℝ}
  {X : ι × Fin s → V} {R : ι → Option (Fin s)}
  (hdis : ∀ i j v, v ∈ cell i → v ∈ cell j → i = j)
  (pit : Pit (slotG G cell X) (slotW cell w X) R)
include pit

omit [Fintype V] in
lemma picked_slot {a : ι × Fin s} (ha : R a.1 = some a.2) :
    X a ∈ cell a.1 ∧ slotW cell w X a = w (X a) := by
  have h := (pit a ha).1
  unfold slotW at h ⊢
  split_ifs at h ⊢ with h'
  · exact ⟨h', rfl⟩
  · exact absurd h (lt_irrefl _)

include hdis

lemma picked_mem {i : ι} {v : V} (hv : v ∈ cell i) :
    v ∈ picked X R ↔ ∃ k, R i = some k ∧ X (i, k) = v := by
  rw [mem_picked]
  constructor
  · rintro ⟨a, ha, e⟩
    have h1 := (picked_slot pit ha).1
    rw [e] at h1
    obtain rfl := hdis _ _ _ h1 hv
    exact ⟨a.2, ha, e⟩
  · rintro ⟨k, h, e⟩
    exact ⟨(i, k), h, e⟩

lemma picked_pit : CellPit G cell (picked X R) := by
  have un : ∀ i, ∀ u ∈ picked X R, ∀ v ∈ picked X R, u ∈ cell i → v ∈ cell i → u = v := by
    intro i u hu v hv hi hj
    obtain ⟨k, h, e⟩ := (picked_mem hdis pit hi).1 hu
    obtain ⟨k', h', e'⟩ := (picked_mem hdis pit hj).1 hv
    rw [h] at h'
    rw [← e, ← e', Option.some.inj h']
  refine ⟨fun v hv => ?_, un, fun u hu v hv huv => ?_⟩
  · obtain ⟨a, ha, e⟩ := mem_picked.1 hv
    exact ⟨a.1, e ▸ (picked_slot pit ha).1⟩
  · have hu' := hu
    have hv' := hv
    obtain ⟨a, ha, e⟩ := mem_picked.1 hu
    obtain ⟨b, hb, e'⟩ := mem_picked.1 hv
    have h1 := (picked_slot pit ha).1
    have h2 := (picked_slot pit hb).1
    by_cases hab : a.1 = b.1
    · refine huv.ne (un a.1 u hu' v hv' (e ▸ h1) ?_)
      rw [hab, ← e']; exact h2
    · refine (pit a ha).2 b ⟨hab, h1, h2, ?_⟩ hb
      rw [e, e']; exact huv

lemma picked_value [Fintype ι] (hw : ∀ v, 0 ≤ w v) :
    ∑ i, val (slotW cell w X) R i ≤ ∑ v, w v * if v ∈ picked X R then (1 : ℝ) else 0 := by
  have e : ∀ v, (w v * if v ∈ picked X R then (1 : ℝ) else 0) = if v ∈ picked X R then w v else 0 :=
    fun v => by split_ifs <;> simp
  rw [sum_congr rfl fun v _ => e v]
  have h1 : ∀ i, val (slotW cell w X) R i =
      ∑ v ∈ cell i, if v ∈ picked X R then w v else 0 := by
    intro i
    rcases h : R i with _ | k
    · rw [val_none h, sum_eq_zero]
      intro v hv
      refine ite_eq_right fun hp => ?_
      obtain ⟨k, h', -⟩ := (picked_mem hdis pit hv).1 hp
      rw [h] at h'
      exact absurd h' (by simp)
    · rw [val_some h]
      obtain ⟨p1, p2⟩ := picked_slot pit (a := (i, k)) h
      rw [p2, sum_eq_single_of_mem _ p1]
      · rw [ite_eq_left ((picked_mem hdis pit p1).2 ⟨k, h, rfl⟩)]
      · intro v hv hne
        refine ite_eq_right fun hp => hne ?_
        obtain ⟨k', h', e⟩ := (picked_mem hdis pit hv).1 hp
        rw [h] at h'
        rw [← e, Option.some.inj h']
  rw [sum_congr rfl fun i _ => h1 i,
    ← sum_biUnion fun i _ j _ hne => disjoint_left.2 fun v h h' => hne (hdis i j v h h')]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => by
    split_ifs; exacts [hw v, le_rfl]

end Picked

lemma av_Ex {W α T : Type} [Fintype W] [DecidableEq W] [Fintype α] [Fintype T] (w : W → α → ℝ)
    (F : T → (W → α) → ℝ) : av (fun t => Ex w (F t)) = Ex w fun ω => av fun t => F t ω := by
  simp only [av, div_eq_mul_inv, Ex_mul_const, Ex_sum]

/-- The expected weight of the vertices picked by the rule, for fixed weights. This is the inequality
for weighted independent transversals, up to the factor `(1 - α) (1 - β)`. -/
theorem picked_expectation [Fintype V] [Fintype ι] {G : SimpleGraph V} {cell : ι → Finset V}
    (hdis : ∀ i j v, v ∈ cell i → v ∈ cell j → i = j) {s D C : ℕ} {Sh : Type} [Fintype Sh]
    (hs : 0 < s) (hC : 0 < C) {α : ℝ} (hα1 : α < 1)
    {f : Sh → SimpleGraph (ι × Fin s) → (ι × Fin s → ℝ) → (ι → Fin C) → ι → Option (Fin s)}
    (hf : ∀ G w, Parted G → (∀ a, 0 ≤ w a) → (∀ c col, Pit G w (f c G w col)) ∧
          (1 - α) * ((∑ a, delW w (Heavy G D) a) / s) ≤
            Ex (unifW ι C) fun col => av fun c => ∑ i, val w (f c G w col) i)
    {b : ℕ} (hb : 0 < b) (hbc : ∀ i, b ≤ (cell i).card) {d : ℕ} {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    (hd : (2 + ε) * d ≤ b) (hsD : s = 2 * D) (hD : 2 * (2 + ε) / (β * ε ^ 2) ≤ D)
    (deg : ∀ i, ∀ u ∈ cell i, (univ.filter fun v => G.Adj u v ∧ ∃ j, v ∈ cell j).card ≤ d)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    (1 - α) * (1 - β) * ∑ i, (∑ v ∈ cell i, w v) / (cell i).card ≤
      av fun c => Ex (slotP (s := s) cell) fun X => Ex (unifW ι C) fun col =>
        ∑ v, w v * if v ∈ picked X (f c (slotG G cell X) (slotW cell w X) col)
          then (1 : ℝ) else 0 := by
  have hp := slotP_prob (s := s) fun i => hb.trans_le (hbc i)
  have hsR : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have h1 := sample_value (w := w) hdis hb hbc hε hβ hd hsD hD deg hw
  rw [av_Ex]
  simp only [av_Ex]
  have h2 : ∀ X : ι × Fin s → V,
      (1 - α) / s * ∑ a, delW (slotW cell w X) (Heavy (slotG G cell X) D) a ≤
      Ex (unifW ι C) fun col => av fun c =>
        ∑ v, w v * if v ∈ picked X (f c (slotG G cell X) (slotW cell w X) col)
          then (1 : ℝ) else 0 := by
    intro X
    obtain ⟨p1, p2⟩ := hf (slotG G cell X) (slotW cell w X) slotG_parted (slotW_nonneg hw)
    refine le_trans (le_of_eq (by ring)) (p2.trans ?_)
    exact Ex_mono (unifW_prob hC) fun col => av_mono fun c => picked_value hdis (p1 c col) hw
  refine le_trans ?_ (Ex_mono hp h2)
  rw [Ex_const_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1
    (div_nonneg (by linarith) hsR.le : 0 ≤ (1 - α) / s))
  field_simp

end
end StrongColorability
