import Conjectures.RelayInitialSlope.Entropy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Tauto

/-!
# Blocks of random variables

Prefixes and suffixes of a finite sequence of random variables, the two chain rules, the
telescoping identity which mixes a prefix of one sequence with a suffix of another one, and the
passage to a uniform random time.
-/

open Finset
open scoped Classical

namespace RelayInitialSlope

/-- Prove that two entropies agree because the variables determine each other. -/
macro "hc" : tactic => `(tactic| (refine H_congr _ fun _ _ => ?_; simp only [pr_apply, Prod.mk.injEq]; tauto))

variable {Ω : Type*} [Fintype Ω] {α β γ δ : Type*} {n : ℕ}

/-- The coordinates before time `k`, others blanked out. -/
def pre (k : ℕ) (F : Fin n → Ω → α) (ω : Ω) (j : Fin n) : Option α :=
  if j.val < k then some (F j ω) else none

/-- The coordinates from time `k` on, others blanked out. -/
def suf (k : ℕ) (F : Fin n → Ω → α) (ω : Ω) (j : Fin n) : Option α :=
  if k ≤ j.val then some (F j ω) else none

/-- The whole sequence. -/
def all (F : Fin n → Ω → α) (ω : Ω) (j : Fin n) : α := F j ω

omit [Fintype Ω] in
lemma pre_eq {k : ℕ} {F : Fin n → Ω → α} {ω ω' : Ω} :
    pre k F ω = pre k F ω' ↔ ∀ j : Fin n, j.val < k → F j ω = F j ω' := by
  unfold pre
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  split_ifs with h <;> simp [h]

omit [Fintype Ω] in
lemma suf_eq {k : ℕ} {F : Fin n → Ω → α} {ω ω' : Ω} :
    suf k F ω = suf k F ω' ↔ ∀ j : Fin n, k ≤ j.val → F j ω = F j ω' := by
  unfold suf
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  split_ifs with h <;> simp [h]

omit [Fintype Ω] in
lemma all_eq {F : Fin n → Ω → α} {ω ω' : Ω} :
    all F ω = all F ω' ↔ ∀ j : Fin n, F j ω = F j ω' := funext_iff

omit [Fintype Ω] in
lemma pre_succ_eq {i : Fin n} {F : Fin n → Ω → α} {ω ω' : Ω} :
    pre (i.val + 1) F ω = pre (i.val + 1) F ω' ↔ F i ω = F i ω' ∧ pre i.val F ω = pre i.val F ω' := by
  rw [pre_eq, pre_eq]
  refine ⟨fun h => ⟨h i (by omega), fun j hj => h j (by omega)⟩, fun h j hj => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h1 | h1
  · exact h.2 j h1
  · rw [Fin.ext h1]; exact h.1

omit [Fintype Ω] in
lemma suf_eq_succ {i : Fin n} {F : Fin n → Ω → α} {ω ω' : Ω} :
    suf i.val F ω = suf i.val F ω' ↔
      F i ω = F i ω' ∧ suf (i.val + 1) F ω = suf (i.val + 1) F ω' := by
  rw [suf_eq, suf_eq]
  refine ⟨fun h => ⟨h i le_rfl, fun j hj => h j (by omega)⟩, fun h j hj => ?_⟩
  rcases Nat.eq_or_lt_of_le hj with h1 | h1
  · rw [← Fin.ext h1]; exact h.1
  · exact h.2 j h1

omit [Fintype Ω] in
lemma pre_zero_eq {F : Fin n → Ω → α} {ω ω' : Ω} : pre 0 F ω = pre 0 F ω' := by
  rw [pre_eq]; intro j hj; omega

omit [Fintype Ω] in
lemma suf_last_eq {F : Fin n → Ω → α} {ω ω' : Ω} : suf n F ω = suf n F ω' := by
  rw [suf_eq]; intro j hj; omega

omit [Fintype Ω] in
lemma pre_last_eq {F : Fin n → Ω → α} {ω ω' : Ω} :
    pre n F ω = pre n F ω' ↔ all F ω = all F ω' := by
  rw [pre_eq, all_eq]; exact ⟨fun h j => h j j.2, fun h j _ => h j⟩

omit [Fintype Ω] in
lemma suf_zero_eq {F : Fin n → Ω → α} {ω ω' : Ω} :
    suf 0 F ω = suf 0 F ω' ↔ all F ω = all F ω' := by
  rw [suf_eq, all_eq]; exact ⟨fun h j => h j (by omega), fun h j _ => h j⟩

lemma tele (G : ℕ → ℝ) : ∑ i : Fin n, (G (i.val + 1) - G i.val) = G n - G 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => G (i + 1) - G i), sum_range_sub]

/-- Forward chain rule. -/
lemma chain_pre (p : Ω → ℝ) (F : Fin n → Ω → α) (W : Ω → β) :
    Hc p (all F) W = ∑ i, Hc p (F i) (pre i.val F ⋈ W) := by
  have h := tele (n := n) (fun k => H p (pre k F ⋈ W))
  have e : ∀ i : Fin n, H p (pre (i.val + 1) F ⋈ W) = H p (F i ⋈ pre i.val F ⋈ W) := fun i => by
    refine H_congr _ fun _ _ => ?_
    simp only [pr_apply, Prod.mk.injEq, pre_succ_eq]; tauto
  have e0 : H p (pre 0 F ⋈ W) = H p W := by
    refine H_congr _ fun _ _ => ?_
    simp only [pr_apply, Prod.mk.injEq, iff_true_intro (pre_zero_eq (F := F))]; tauto
  have en : H p (pre n F ⋈ W) = H p (all F ⋈ W) := by
    refine H_congr _ fun _ _ => ?_
    simp only [pr_apply, Prod.mk.injEq, pre_last_eq]
  simp only [e, e0, en] at h
  exact h.symm

/-- Backward chain rule. -/
lemma chain_suf (p : Ω → ℝ) (F : Fin n → Ω → α) (W : Ω → β) :
    Hc p (all F) W = ∑ i, Hc p (F i) (suf (i.val + 1) F ⋈ W) := by
  have h := tele (n := n) (fun k => H p (suf k F ⋈ W))
  have e : ∀ i : Fin n, H p (suf i.val F ⋈ W) = H p (F i ⋈ suf (i.val + 1) F ⋈ W) := fun i => by
    refine H_congr _ fun _ _ => ?_
    simp only [pr_apply, Prod.mk.injEq, suf_eq_succ]; tauto
  have en : H p (suf n F ⋈ W) = H p W := by
    refine H_congr _ fun _ _ => ?_
    simp only [pr_apply, Prod.mk.injEq, iff_true_intro (suf_last_eq (F := F))]; tauto
  have e0 : H p (suf 0 F ⋈ W) = H p (all F ⋈ W) := by
    refine H_congr _ fun _ _ => ?_
    simp only [pr_apply, Prod.mk.injEq, suf_zero_eq]
  simp only [e, e0, en] at h
  unfold Hc
  rw [← neg_inj, neg_sub, ← h, ← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- The hybrid of a prefix of `F` and a suffix of `G` telescopes. -/
lemma telescope (p : Ω → ℝ) (F : Fin n → Ω → α) (G : Fin n → Ω → β) (W : Ω → γ) :
    ∑ i, (Hc p (F i) (pre i.val F ⋈ suf (i.val + 1) G ⋈ W) -
      Hc p (G i) (pre i.val F ⋈ suf (i.val + 1) G ⋈ W)) = H p (all F ⋈ W) - H p (all G ⋈ W) := by
  have h := tele (n := n) (fun k => H p (pre k F ⋈ suf k G ⋈ W))
  have en : H p (pre n F ⋈ suf n G ⋈ W) = H p (all F ⋈ W) := by
    refine H_congr _ fun _ _ => ?_
    simp only [pr_apply, Prod.mk.injEq, pre_last_eq, iff_true_intro (suf_last_eq (F := G))]; tauto
  have e0 : H p (pre 0 F ⋈ suf 0 G ⋈ W) = H p (all G ⋈ W) := by
    refine H_congr _ fun _ _ => ?_
    simp only [pr_apply, Prod.mk.injEq, suf_zero_eq, iff_true_intro (pre_zero_eq (F := F))]; tauto
  rw [en, e0] at h
  rw [← h]
  refine sum_congr rfl fun i _ => ?_
  have e1 : H p (pre (i.val + 1) F ⋈ suf (i.val + 1) G ⋈ W) =
      H p (F i ⋈ pre i.val F ⋈ suf (i.val + 1) G ⋈ W) := by
    refine H_congr _ fun _ _ => ?_
    simp only [pr_apply, Prod.mk.injEq, pre_succ_eq]; tauto
  have e2 : H p (pre i.val F ⋈ suf i.val G ⋈ W) =
      H p (G i ⋈ pre i.val F ⋈ suf (i.val + 1) G ⋈ W) := by
    refine H_congr _ fun _ _ => ?_
    simp only [pr_apply, Prod.mk.injEq, suf_eq_succ]; tauto
  rw [e1, e2]; unfold Hc; ring

/-! ### Uniform random time -/

/-- The law of a uniform time together with an independent sample. -/
noncomputable def timed (n : ℕ) (p : Ω → ℝ) (ω : Fin n × Ω) : ℝ := p ω.2 / n

/-- The variable which is `F i` at time `i`. -/
def at_ (F : Fin n → Ω → α) (ω : Fin n × Ω) : α := F ω.1 ω.2

lemma sum_timed (p : Ω → ℝ) (φ : Fin n × Ω → ℝ) :
    ∑ ω, timed n p ω * φ ω = (∑ i, ∑ ω, p ω * φ (i, ω)) / n := by
  rw [Fintype.sum_prod_type, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_div]
  exact sum_congr rfl fun ω _ => by simp only [timed]; ring

lemma timed_isLaw {p : Ω → ℝ} (hp : IsLaw p) (hn : 0 < n) : IsLaw (timed n p) where
  nonneg ω := div_nonneg (hp.nonneg _) (by positivity)
  sum_one := by
    have := sum_timed (n := n) p (fun _ => 1)
    have hn' : (n : ℝ) ≠ 0 := by positivity
    simpa [hp.sum_one, hn'] using this

lemma mass_timed (p : Ω → ℝ) (g : Fin n × Ω → β) (hg : ∀ ω ω', g ω = g ω' → ω.1 = ω'.1)
    (i : Fin n) (ω : Ω) : mass (timed n p) g (i, ω) = mass p (fun ω => g (i, ω)) ω / n := by
  have := sum_timed (n := n) p (fun ω' => if g ω' = g (i, ω) then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at this
  unfold mass
  rw [this]; congr 1
  rw [sum_eq_single i]
  · intro j _ hj
    refine sum_eq_zero fun ω' _ => ?_
    have : g (j, ω') ≠ g (i, ω) := fun h => hj (hg _ _ h)
    simp [this]
  · simp

/-- Conditioning on a variable which reveals the time averages over time. -/
lemma Hc_timed {p : Ω → ℝ} (hp : IsLaw p) (hn : 0 < n) (f : Fin n × Ω → α) (g : Fin n × Ω → β)
    (hg : ∀ ω ω', g ω = g ω' → ω.1 = ω'.1) :
    Hc (timed n p) f g = (∑ i, Hc p (fun ω => f (i, ω)) (fun ω => g (i, ω))) / n := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [Hc_eq (timed_isLaw hp hn), sum_timed, ← neg_div, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Hc_eq hp]; congr 1
  refine sum_congr rfl fun ω _ => ?_
  rw [mass_timed p g hg, mass_timed p (f ⋈ g) fun _ _ h => hg _ _ (Prod.ext_iff.1 h).2]
  rw [div_div_div_cancel_right₀ hn']
  rfl

/-- Forgetting the time can only increase a conditional entropy. -/
lemma avg_Hc_le {p : Ω → ℝ} (hp : IsLaw p) (hn : 0 < n) (f : Fin n × Ω → α) (g : Fin n × Ω → β) :
    (∑ i, Hc p (fun ω => f (i, ω)) (fun ω => g (i, ω))) / n ≤ Hc (timed n p) f g := by
  have h := Hc_timed hp hn f ((fun ω : Fin n × Ω => ω.1) ⋈ g) fun _ _ h => (Prod.ext_iff.1 h).1
  have e : ∀ i : Fin n, Hc p (fun ω => f (i, ω)) (fun ω => ((fun ω : Fin n × Ω => ω.1) ⋈ g) (i, ω))
      = Hc p (fun ω => f (i, ω)) (fun ω => g (i, ω)) := fun i => by
    unfold Hc; congr 1 <;> refine H_congr _ fun _ _ => ?_ <;> simp
  simp only [e] at h
  rw [← h]
  exact Hc_anti (timed_isLaw hp hn) _ fun _ _ h => (Prod.ext_iff.1 h).2

end RelayInitialSlope
