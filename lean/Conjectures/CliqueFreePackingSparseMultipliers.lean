import Conjectures.CliqueFreePackingGraphInput

/-!
# Testing linear prices with sparse multipliers

This is the consequence of Lemma 2.2 used in the local cross
estimate. A linear price inequality valid for all allowed
multipliers holds at their mean, with the quadratic term replaced
by the sparse bound. We prove that inequality directly. The cost
uses directed edges, so each internal edge is counted twice.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

namespace Sparse

variable {I : Type} {H : SimpleGraph I} {q a : I → ℝ} {S T : Finset I}
    {B c M ε δ s : ℝ} {r : ℕ}

def FreeOn (H : SimpleGraph I) (S : Finset I) (r : ℕ) :=
  ∀ D ⊆ S, D.card = r → ¬(↑D : Set I).Pairwise (fun i j => H.Adj i j)

def block (H : SimpleGraph I) (S : Finset I) (i : I) := S.filter (H.Adj i)

theorem block_mem {i j : I} : j ∈ block H S i ↔ j ∈ S ∧ H.Adj i j := mem_filter

theorem block_free (free : FreeOn H S (r+1)) {i : I} (hi : i ∈ S) :
    FreeOn H (block H S i) r := by
  intro D sub card clique
  have hn : i ∉ D := fun h => (block_mem.mp (sub h)).2.ne rfl
  refine free (insert i D) (insert_subset hi (fun _ h => (block_mem.mp (sub h)).1))
    (by rw [card_insert_of_notMem hn,card]) ?_
  intro j hj k hk ne
  rcases mem_insert.mp hj with rfl|hj'
  · exact (block_mem.mp (sub ((mem_insert.mp hk).resolve_left (Ne.symm ne)))).2
  rcases mem_insert.mp hk with rfl|hk'
  · exact (block_mem.mp (sub hj')).2.symm
  exact clique hj' hk' ne

def edges (H : SimpleGraph I) (q : I → ℝ) (S T : Finset I) (n : I → ℝ) :=
  ∑ i ∈ S, ∑ j ∈ T, if H.Adj i j then q i*n i*(q j*n j) else 0

def Tests (H : SimpleGraph I) (q a : I → ℝ) (S : Finset I) (M B c : ℝ) :=
  ∀ n : I → ℝ, (∀ i ∈ S, 0 ≤ n i ∧ n i ≤ M) →
    ∑ i ∈ S, a i*n i ≤ B + c*edges H q S S n

theorem Tests.subset (test : Tests H q a S M B c) (hM : 0 ≤ M) (sub : T ⊆ S) :
    Tests H q a T M B c := by
  intro n hn
  let n' i := if i ∈ T then n i else 0
  have ht := test n' (by
    intro i _
    unfold n'
    split
    next h => exact hn i h
    exact ⟨le_rfl,hM⟩)
  have eq : ∑ i ∈ S, a i*n' i = ∑ i ∈ T, a i*n i := by
    rw [← sum_subset sub (show ∀ i ∈ S, i ∉ T → a i*n' i = 0 from fun i _ hi => by simp [n',hi])]
    exact sum_congr rfl fun i hi => by simp [n',hi]
  have e : edges H q S S n' = edges H q T T n := by
    unfold edges
    refine Eq.trans (sum_subset sub ?_).symm ?_
    · intro i _ hi
      simp [n',hi]
    refine sum_congr rfl fun i hi => Eq.trans (sum_subset sub ?_).symm ?_
    · intro j _ hj
      simp [n',hj]
    exact sum_congr rfl fun j hj => by simp [n',hi,hj]
  rw [eq,e] at ht
  exact ht

private theorem scaled (q n : I → ℝ) (H : SimpleGraph I) (T : Finset I) (δ : ℝ) :
    edges H q T T (fun i => n i / δ) = edges H q T T n / δ^2 := by
  unfold edges
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun j _ => ?_
  split
  · simp only [div_eq_mul_inv,← inv_pow]
    ring
  rw [zero_div]

theorem Tests.scale (test : Tests H q a S M B c) (hd : 0 < δ)
    {m : ℝ} (cap : m/δ ≤ M) :
    Tests H q a S m (δ*B) (c/δ) := by
  intro n hn
  have h := test (fun i => n i/δ) (fun i hi =>
    ⟨div_nonneg (hn i hi).1 hd.le,(div_le_div_of_nonneg_right (hn i hi).2 hd.le).trans cap⟩)
  simp only [← mul_div_assoc,← sum_div,scaled] at h
  refine ((div_le_iff₀ hd).mp h).trans (le_of_eq ?_)
  field_simp

def ceiling : ℕ → ℝ → ℝ
  | 0, _ => 2
  | n+1, ε => (8/ε)*ceiling n (ε/4)

theorem ceiling_ge (r : ℕ) (he : 0 < ε) (he' : ε ≤ 1/2) : 2 ≤ ceiling r ε := by
  induction r generalizing ε with
  | zero => exact le_rfl
  | succ r ih =>
    rw [ceiling]
    have h := ih (ε:=ε/4) (by positivity) (by linarith)
    exact h.trans (le_mul_of_one_le_left (by linarith) (by rw [one_le_div he]; linarith))

theorem light (test : Tests H q a S M B c) (hM : 2 ≤ M)
    (hq : ∀ i ∈ S, 0 ≤ q i) (hc : 0 ≤ c)
    (low : ∀ i ∈ S, ∑ j ∈ block H S i, q j ≤ ε*s/4) :
    ∑ i ∈ S, a i ≤ B/2 + (∑ i ∈ S, q i)*(c*ε*s/2) := by
  have h := test (fun _ => 2) (fun _ _ => ⟨by norm_num,hM⟩)
  have up : edges H q S S (fun _ => 2) ≤ (∑ i ∈ S, q i)*(ε*s) := by
    rw [edges,sum_mul]
    refine sum_le_sum fun i hi => ?_
    have b := mul_le_mul_of_nonneg_left (low i hi) (hq i hi)
    have eq : (∑ j ∈ S, if H.Adj i j then q i * 2 * (q j * 2) else 0) =
        4*(q i * ∑ j ∈ block H S i, q j) := by
      rw [← sum_filter,mul_sum,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [eq]
    linarith only [b]
  rw [← sum_mul] at h
  linarith only [h,mul_le_mul_of_nonneg_left up hc]

private theorem component {m : ℝ} (hs : 0 < s) (he : 0 < ε)
    (large : ε*s/4 < m)
    (pay : ∑ i ∈ T, a i ≤ m/(2*s)*B + c/(m/(2*s))*(ε/4)*m^2) :
    ∑ i ∈ T, a i ≤ m*(B/(2*s)+c*ε*s/2) := by
  have hm := (show 0 < ε*s/4 by positivity).trans large
  refine pay.trans (le_of_eq ?_)
  field_simp
  ring

private theorem scale_cap (r : ℕ) (hs : 0 < s) (he : 0 < ε) (he' : ε ≤ 1/2)
    {m : ℝ} (large : ε*s/4 < m) :
    ceiling r (ε/4)/(m/(2*s)) ≤ ceiling (r+1) ε := by
  have hm := (show 0 < ε*s/4 by positivity).trans large
  have hc : 0 ≤ ceiling r (ε/4) := le_trans (by norm_num)
    (ceiling_ge _ (by positivity) (by linarith))
  rw [ceiling,div_div_eq_mul_div,mul_div_assoc,mul_comm (8/ε)]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [div_le_div_iff₀ hm he]
  linarith

private theorem peel (free : FreeOn H S (r+2+1)) (hq : ∀ i ∈ S, 0 ≤ q i)
    (hs : 0 < s) (he : 0 < ε) (he' : ε ≤ 1/2) (hc : 0 ≤ c) (hb : 0 ≤ B)
    (test : Tests H q a S (ceiling (r+1) ε) B c)
    (ih : ∀ T ⊆ S, FreeOn H T (r+2) → ∀ δ : ℝ, 0 < δ →
      Tests H q a T (ceiling r (ε/4)) (δ*B) (c/δ) →
      ∑ i ∈ T, a i ≤ δ*B + c/δ*(ε/4)*(∑ i ∈ T, q i)^2) :
    ∑ i ∈ S, a i ≤ B/2 + (∑ i ∈ S, q i)*(B/(2*s)+c*ε*s/2) := by
  have hM := ceiling_ge (r+1) he he'
  have hM' : 0 ≤ ceiling (r+1) ε := le_trans (by norm_num) hM
  suffices ∀ R ⊆ S, ∑ i ∈ R, a i ≤ B/2 + (∑ i ∈ R, q i)*(B/(2*s)+c*ε*s/2) from
    this S (Subset.refl _)
  intro R
  induction R using Finset.strongInductionOn with
  | _ R rec =>
    intro sub
    by_cases low : ∀ i ∈ R, ∑ j ∈ block H R i, q j ≤ ε*s/4
    · have hqr := fun i hi => hq i (sub hi)
      exact (light (test.subset hM' sub) hM hqr hc low).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (by positivity)) (sum_nonneg hqr)) _)
    push Not at low
    obtain ⟨i,hi,large⟩ := low
    let T := block H R i
    let m := ∑ j ∈ T, q j
    have tsub : T ⊆ R := filter_subset _ _
    have hm : 0 < m := lt_trans (by positivity) large
    have hfree : FreeOn H R (r+2+1) := fun D hD => free D (hD.trans sub)
    have tests := (test.subset hM' (tsub.trans sub)).scale
      (by positivity : 0 < m/(2*s)) (scale_cap r hs he he' large)
    have pay := ih T (tsub.trans sub) (block_free hfree hi) _ (by positivity) tests
    have gain := component hs he large pay
    have ne : T.Nonempty := by
      by_contra h
      have h₀ : m = 0 := by unfold m; rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
      exact hm.ne' h₀
    have shrink : R \ T ⊂ R := sdiff_ssubset tsub ne
    have rem := rec (R \ T) shrink (sdiff_subset.trans sub)
    have eq₁ := sum_sdiff tsub (f:=a)
    have eq₂ := sum_sdiff tsub (f:=q)
    rw [← eq₁,← eq₂,add_mul]
    linarith only [rem,gain]

/-- Dual form of the sparse multiplier estimate. The coefficient B
is charged only once across all peeled neighborhoods. -/
theorem linear (free : FreeOn H S (r+2)) (hq : ∀ i ∈ S, 0 < q i)
    (he : 0 < ε) (he' : ε ≤ 1/2) (hc : 0 ≤ c) (hb : 0 ≤ B)
    (test : Tests H q a S (ceiling r ε) B c) :
    ∑ i ∈ S, a i ≤ B + c*ε*(∑ i ∈ S, q i)^2 := by
  induction r generalizing S ε B c with
  | zero =>
    have h := test (fun _ => 1) (fun _ _ => ⟨zero_le_one,by rw [ceiling]; norm_num⟩)
    have zero : edges H q S S (fun _ => 1) = 0 := by
      refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
      refine ite_eq_right fun adj => free {i,j} (insert_subset hi (singleton_subset_iff.mpr hj))
        (by simp [adj.ne]) ?_
      intro u hu v hv ne
      simp only [mem_coe,mem_insert,mem_singleton] at hu hv
      rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
      · exact (ne rfl).elim
      · exact adj
      · exact adj.symm
      exact (ne rfl).elim
    simp only [zero,mul_one,mul_zero,add_zero] at h
    exact h.trans (le_add_of_nonneg_right (by positivity))
  | succ r ih =>
    by_cases hS : S.Nonempty
    · have hs := sum_pos hq hS
      have h := peel free (fun i hi => (hq i hi).le) hs he he' hc hb test
        (fun T sub hf δ hd ht => ih hf (fun i hi => hq i (sub hi))
          (by positivity) (by linarith) (by positivity) (by positivity) ht)
      refine h.trans ?_
      have eq : B/2 + (∑ i ∈ S, q i)*(B/(2*∑ i ∈ S, q i)+c*ε*(∑ i ∈ S, q i)/2) =
          B + c*ε*(∑ i ∈ S, q i)^2/2 := by
        field_simp
        ring
      rw [eq]
      exact add_le_add_right (half_le_self (by positivity)) _
    rw [not_nonempty_iff_eq_empty.mp hS,sum_empty,sum_empty]
    positivity

end Sparse

end
end CliqueFreePacking.Drift
