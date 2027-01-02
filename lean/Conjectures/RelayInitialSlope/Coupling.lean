import Conjectures.RelayInitialSlope.Process
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Repairing a conditioned sequence by maximal couplings

Given a law `p` with a context and a sequence, and prescribed kernels `q`, the coupled experiment
draws the original sequence together with a barred sequence that follows `q`.
-/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace RelayInitialSlope

lemma sq_mean_le {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : IsLaw p) (t : Ω → ℝ) :
    (∑ ω, p ω * t ω) ^ 2 ≤ ∑ ω, p ω * t ω ^ 2 := by
  set μ := ∑ ω, p ω * t ω with hμ
  have h : 0 ≤ ∑ ω, p ω * (t ω - μ) ^ 2 :=
    sum_nonneg fun ω _ => mul_nonneg (hp.nonneg ω) (sq_nonneg _)
  have e : ∑ ω, p ω * (t ω - μ) ^ 2 =
      ∑ ω, p ω * t ω ^ 2 - 2 * μ * ∑ ω, p ω * t ω + μ ^ 2 * ∑ ω, p ω := by
    rw [mul_sum (s := univ) (a := 2 * μ), mul_sum (s := univ) (a := μ ^ 2), ← sum_sub_distrib,
      ← sum_add_distrib]
    exact sum_congr rfl fun ω _ => by ring
  rw [e, hp.sum_one, ← hμ] at h
  linarith

section
variable {Ω C C₀ S : Type*} [Fintype Ω] [Fintype C] [Fintype C₀] [Fintype S] [Nonempty S] {n : ℕ}
  {p : Ω → ℝ} {c₀ : Ω → C₀} {F : Fin n → Ω → S}

/-- The uniform law, used after histories of probability zero. -/
noncomputable def unif (S : Type*) [Fintype S] (_ : S) : ℝ := (Fintype.card S : ℝ)⁻¹

lemma unif_isLaw : IsLaw (unif S) where
  nonneg _ := by unfold unif; positivity
  sum_one := by simp [unif]

/-- The conditional law of the next letter of `F` given the context and the past. -/
noncomputable def next (p : Ω → ℝ) (c₀ : Ω → C₀) (F : Fin n → Ω → S) (i : Fin n) (b : C₀)
    (s : Fin n → S) : S → ℝ := cond p (F i) (pre i.val F ⋈ c₀) (preV i.val s, b) (unif S)

lemma next_isLaw (hp : IsLaw p) (i : Fin n) (b : C₀) (s : Fin n → S) : IsLaw (next p c₀ F i b s) :=
  cond_isLaw hp _ _ _ unif_isLaw

lemma next_causal (i : Fin n) (b : C₀) : Causal i (next p c₀ F i b) := fun s s' h => by
  unfold next; rw [preV_congr h]

lemma next_chain (hp : IsLaw p) : push p (c₀ ⋈ all F) = seqLaw (push p c₀) (next p c₀ F) :=
  chain_law hp c₀ F fun _ _ _ => unif S

/-- The average divergence of the next letter from `q`, at time `i`. -/
noncomputable def gap (p : Ω → ℝ) (c₀ : Ω → C₀) (F : Fin n → Ω → S)
    (q : Fin n → C₀ → (Fin n → S) → S → ℝ) (i : Fin n) : ℝ :=
  -Hc p (F i) (pre i.val F ⋈ c₀) - ∑ ω, p ω * Real.logb 2 (q i (c₀ ω) (all F ω) (F i ω))

variable {q₀ : Fin n → C₀ → (Fin n → S) → S → ℝ}

lemma next_pos (hp : IsLaw p) (i : Fin n) {ω : Ω} (h : 0 < p ω) :
    0 < next p c₀ F i (c₀ ω) (all F ω) (F i ω) := by
  have := cond_apply hp (F i) (pre i.val F ⋈ c₀) (unif S) h
  have e : (pre i.val F ⋈ c₀) ω = (preV i.val (all F ω), c₀ ω) := rfl
  rw [e] at this
  unfold next
  rw [this]
  exact div_pos (mass_pos hp _ h) (mass_pos hp _ h)

lemma cond_support {γ : Type*} (hp : IsLaw p) (f : Ω → S) (g : Ω → γ) (d : S → ℝ) {ω : Ω}
    (h : 0 < p ω) {s : S} (hs : 0 < cond p f g (g ω) d s) :
    ∃ ω', 0 < p ω' ∧ f ω' = s ∧ g ω' = g ω := by
  have h3 := mul_pos (mass_pos hp g h) hs
  unfold mass at h3
  rw [cond_mul hp] at h3
  obtain ⟨ω', -, h4⟩ := exists_ne_zero_of_sum_ne_zero h3.ne'
  have h5 : f ω' = s ∧ g ω' = g ω := by
    by_contra h; exact h4 (ite_eq_right h)
  rw [ite_eq_left h5] at h4
  exact ⟨ω', (hp.nonneg _).lt_of_ne h4.symm, h5⟩

lemma next_support (hp : IsLaw p) (hq : ∀ i b, Causal i (q₀ i b))
    (hpos : ∀ i ω, 0 < p ω → 0 < q₀ i (c₀ ω) (all F ω) (F i ω)) (i : Fin n) {ω : Ω} (h : 0 < p ω)
    {s : S} (hs : 0 < next p c₀ F i (c₀ ω) (all F ω) s) : 0 < q₀ i (c₀ ω) (all F ω) s := by
  obtain ⟨ω', h4, rfl, h7⟩ := cond_support hp (F i) (pre i.val F ⋈ c₀) (unif S) h hs
  have h6 := hpos i ω' h4
  simp only [pr_apply, Prod.mk.injEq] at h7
  rw [h7.2] at h6
  rwa [hq i (c₀ ω) (all F ω') (all F ω) fun j hj => pre_eq.1 (show pre i.val F ω' = pre i.val F ω
    from h7.1) j hj] at h6

lemma gap_eq (hp : IsLaw p) (hq : ∀ i b, Causal i (q₀ i b))
    (hpos : ∀ i ω, 0 < p ω → 0 < q₀ i (c₀ ω) (all F ω) (F i ω)) (i : Fin n) :
    gap p c₀ F q₀ i = ∑ ω, p ω * ∑ s, next p c₀ F i (c₀ ω) (all F ω) s *
      Real.logb 2 (next p c₀ F i (c₀ ω) (all F ω) s / q₀ i (c₀ ω) (all F ω) s) := by
  have h := seq_expect (W := push p c₀) (k := next p c₀ F) (fun i c => next_causal i c)
    (fun i c s => next_isLaw hp i c s) i
    (fun b s σ => Real.logb 2 (next p c₀ F i b s σ / q₀ i b s σ))
    (fun b s s' hs => by simp only [next_causal i b s s' hs, hq i b s s' hs])
  rw [← next_chain hp, sum_push p (c₀ ⋈ all F) fun v => Real.logb 2 (next p c₀ F i v.1 v.2 (v.2 i) /
    q₀ i v.1 v.2 (v.2 i)), sum_push p (c₀ ⋈ all F) fun v => ∑ σ, next p c₀ F i v.1 v.2 σ *
      Real.logb 2 (next p c₀ F i v.1 v.2 σ / q₀ i v.1 v.2 σ)] at h
  refine Eq.trans ?_ h
  unfold gap
  rw [Hc_eq hp, neg_neg, ← sum_sub_distrib]
  refine sum_congr rfl fun ω _ => ?_
  rcases (hp.nonneg ω).eq_or_lt with h0 | h0
  · simp [← h0]
  · have h1 := cond_apply hp (F i) (pre i.val F ⋈ c₀) (unif S) h0
    have h2 : next p c₀ F i (c₀ ω) (all F ω) (F i ω) =
      mass p (F i ⋈ pre i.val F ⋈ c₀) ω / mass p (pre i.val F ⋈ c₀) ω := h1
    have h3 := next_pos (c₀ := c₀) (F := F) hp i h0
    change _ = p ω * Real.logb 2 (next p c₀ F i (c₀ ω) (all F ω) (F i ω) /
      q₀ i (c₀ ω) (all F ω) (F i ω))
    rw [Real.logb_div h3.ne' (hpos i ω h0).ne', h2]; ring

lemma tv_sq_gap (hp : IsLaw p) (hq : ∀ i b, Causal i (q₀ i b)) (hl : ∀ i b s, IsLaw (q₀ i b s))
    (hpos : ∀ i ω, 0 < p ω → 0 < q₀ i (c₀ ω) (all F ω) (F i ω)) (i : Fin n) :
    ∑ ω, p ω * tv (next p c₀ F i (c₀ ω) (all F ω)) (q₀ i (c₀ ω) (all F ω)) ^ 2 ≤
      Real.log 2 / 2 * gap p c₀ F q₀ i := by
  rw [gap_eq hp hq hpos, mul_sum]
  refine sum_le_sum fun ω _ => ?_
  rcases (hp.nonneg ω).eq_or_lt with h0 | h0
  · simp [← h0]
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (tv_sq_le (next_isLaw hp _ _ _) (hl _ _ _)
      fun s hs => next_support hp hq hpos i h0 hs) h0.le

/-- Pinsker's inequality averaged over the coordinates. -/
lemma tv_avg (hp : IsLaw p) (hn : 0 < n) (hq : ∀ i b, Causal i (q₀ i b))
    (hl : ∀ i b s, IsLaw (q₀ i b s))
    (hpos : ∀ i ω, 0 < p ω → 0 < q₀ i (c₀ ω) (all F ω) (F i ω)) :
    0 ≤ ∑ i, gap p c₀ F q₀ i ∧
    (∑ i, ∑ ω, p ω * tv (next p c₀ F i (c₀ ω) (all F ω)) (q₀ i (c₀ ω) (all F ω))) / n ≤
      √((∑ i, gap p c₀ F q₀ i) / n * Real.log 2 / 2) := by
  have h1 := sum_le_sum fun i (_ : i ∈ univ) => tv_sq_gap hp hq hl hpos i
  rw [← mul_sum] at h1
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨?_, Real.le_sqrt_of_sq_le ?_⟩
  · have h2 : 0 ≤ ∑ i, ∑ ω, p ω *
      tv (next p c₀ F i (c₀ ω) (all F ω)) (q₀ i (c₀ ω) (all F ω)) ^ 2 :=
      sum_nonneg fun i _ => sum_nonneg fun ω _ => mul_nonneg (hp.nonneg ω) (sq_nonneg _)
    exact nonneg_of_mul_nonneg_right (h2.trans h1) (by positivity)
  · have h3 := sq_mean_le (timed_isLaw hp hn) fun ω : Fin n × Ω =>
      tv (next p c₀ F ω.1 (c₀ ω.2) (all F ω.2)) (q₀ ω.1 (c₀ ω.2) (all F ω.2))
    rw [sum_timed, sum_timed] at h3
    refine h3.trans ?_
    rw [div_le_iff₀ hn']
    refine h1.trans_eq ?_
    field_simp

/-! ### The coupled experiment -/

variable {W : C → ℝ} {G : C → C₀} {q : Fin n → C → (Fin n → S) → S → ℝ}

/-- The coupled experiment: the context `W`, then pairs of letters whose first parts follow the law of
`F` and whose second parts follow `q`. -/
noncomputable def coupled (p : Ω → ℝ) (c₀ : Ω → C₀) (F : Fin n → Ω → S) (W : C → ℝ) (G : C → C₀)
    (q : Fin n → C → (Fin n → S) → S → ℝ) : C × (Fin n → S × S) → ℝ :=
  seqLaw W fun i c v =>
    coup (next p c₀ F i (G c) fun j => (v j).1) (q i c fun j => (v j).1)

variable (hp : IsLaw p) (hW : IsLaw W) (hq : ∀ i c, Causal i (q i c))
  (hl : ∀ i c s, IsLaw (q i c s))
include hp hq hl

lemma coupled_causal (i : Fin n) (c : C) : Causal i fun v : Fin n → S × S =>
    coup (next p c₀ F i (G c) fun j => (v j).1) (q i c fun j => (v j).1) := fun v v' h => by
  have h' : ∀ j < i, (v j).1 = (v' j).1 := fun j hj => by rw [h j hj]
  simp only
  rw [next_causal i (G c) _ _ h', hq i c _ _ h']

lemma coupled_kernel (i : Fin n) (c : C) (v : Fin n → S × S) :
    IsLaw (coup (next p c₀ F i (G c) fun j => (v j).1) (q i c fun j => (v j).1)) :=
  coup_isLaw (next_isLaw hp _ _ _) (hl _ _ _)

include hW in
lemma coupled_isLaw : IsLaw (coupled p c₀ F W G q) :=
  seqLaw_isLaw (coupled_causal hp hq hl) (coupled_kernel hp hq hl) hW

lemma coupled_fst : push (coupled p c₀ F W G q) Prod.fst = W :=
  seqLaw_push_fst (coupled_causal hp hq hl) (coupled_kernel hp hq hl)

lemma coupled_marginal (hG : push W G = push p c₀) :
    push (coupled p c₀ F W G q) (fun v => (G v.1, fun j => (v.2 j).1)) = push p (c₀ ⋈ all F) := by
  have h1 : push (coupled p c₀ F W G q) (fun v => (v.1, fun j => (v.2 j).1)) =
      seqLaw W fun i c => next p c₀ F i (G c) :=
    seqLaw_push_letters W _ Prod.fst _
      (fun i c s => coup (next p c₀ F i (G c) s) (q i c s)) (fun i c s => rfl) fun i c t τ => by
        rw [Fintype.sum_prod_type, sum_eq_single τ]
        · simp only [ite_true]
          exact (coup_fst (next_isLaw hp _ _ _) (hl _ _ _) τ).symm
        · intro b _ hb; simp [hb]
        · simp
  have h2 := seqLaw_push_context W G (next p c₀ F)
  rw [next_chain hp, ← hG, ← h2, ← h1, push_comp]; rfl

lemma coupled_pos {v : C × (Fin n → S × S)} (h : 0 < coupled p c₀ F W G q v)
    (i : Fin n) : 0 < q i v.1 (fun j => (v.2 j).1) (v.2 i).2 := by
  refine ((hl _ _ _).nonneg _).lt_of_ne fun h0 => ?_
  have h1 : coup (next p c₀ F i (G v.1) fun j => (v.2 j).1) (q i v.1 fun j => (v.2 j).1) (v.2 i) =
      0 := by
    have h2 := coup_snd (next_isLaw (c₀ := c₀) (F := F) hp i (G v.1) fun j => (v.2 j).1)
      (hl i v.1 fun j => (v.2 j).1) (v.2 i).2
    rw [← h0] at h2
    exact (sum_eq_zero_iff_of_nonneg fun s _ =>
      (coup_isLaw (next_isLaw hp _ _ _) (hl _ _ _)).nonneg _).1 h2 (v.2 i).1 (mem_univ _)
  unfold coupled seqLaw at h
  rw [prod_eq_zero (mem_univ i) h1, mul_zero] at h
  exact lt_irrefl _ h

/-- The barred letter at time `i` follows `q` given any causal information fixing the kernel. -/
lemma coupled_Hc (hW : IsLaw W) (i : Fin n) {γ : Type*} (g : C × (Fin n → S × S) → γ)
    (hg : ∀ c, Causal i fun v => g (c, v))
    (hgq : ∀ v v', g v = g v' → q i v.1 (fun j => (v.2 j).1) = q i v'.1 (fun j => (v'.2 j).1)) :
    Hc (coupled p c₀ F W G q) (fun v => (v.2 i).2) g =
      -∑ v, coupled p c₀ F W G q v *
        Real.logb 2 (q i v.1 (fun j => (v.2 j).1) (v.2 i).2) := by
  refine Hc_eq_cross (coupled_isLaw hp hW hq hl) _ fun v _ => ?_
  refine seq_mass (coupled_causal hp hq hl) (coupled_kernel hp hq hl) i Prod.snd g hg
    (fun v => q i v.1 fun j => (v.2 j).1) (fun v a => ?_) hgq v
  rw [Fintype.sum_prod_type_right, sum_eq_single a]
  · simp only [ite_true]
    exact (coup_snd (next_isLaw hp _ _ _) (hl _ _ _) a).symm
  · intro b _ hb; simp [hb]
  · simp

lemma coupled_ne (hW : IsLaw W) (i : Fin n) :
    ∑ v, coupled p c₀ F W G q v * (if (v.2 i).1 ≠ (v.2 i).2 then 1 else 0) ≤
      ∑ v, coupled p c₀ F W G q v * tv (next p c₀ F i (G v.1) fun j => (v.2 j).1)
        (q i v.1 fun j => (v.2 j).1) := by
  have h := seq_expect (W := W) (coupled_causal (c₀ := c₀) (F := F) (G := G) hp hq hl)
    (coupled_kernel hp hq hl) i (fun _ _ σ => if σ.1 ≠ σ.2 then 1 else 0) fun c s s' _ => rfl
  refine h.trans_le (sum_le_sum fun v _ => ?_)
  refine mul_le_mul_of_nonneg_left ?_ ((coupled_isLaw hp hW hq hl).nonneg v)
  simp only [mul_ite, mul_one, mul_zero]
  exact coup_ne (next_isLaw hp _ _ _) (hl _ _ _)

end

/-! ### Entropy of a letter which is rarely nonzero -/

/-- The bound for the entropy in bits of a letter in an alphabet of size `k` which is nonzero with
probability at most `t`: zero for `k ≤ 1`, and otherwise `h₂(s) + s log₂(k - 1)` at
`s = min t (1 - 1/k)`. -/
noncomputable def fmax (k : ℕ) (t : ℝ) : ℝ :=
  if k ≤ 1 then 0 else Real.qaryEntropy k (min t (1 - 1 / k)) / Real.log 2

lemma fmax_eq {k : ℕ} (hk : 2 ≤ k) (t : ℝ) : fmax k t =
    Real.binEntropy (min t (1 - 1 / k)) / Real.log 2 +
      min t (1 - 1 / k) * Real.logb 2 (k - 1) := by
  unfold fmax Real.qaryEntropy Real.logb
  rw [ite_eq_right (by omega)]
  push_cast; ring

lemma fmax_mono (k : ℕ) {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) : fmax k s ≤ fmax k t := by
  unfold fmax
  split_ifs with hk
  · rfl
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  have h0 : 0 ≤ 1 - 1 / (k : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg (by norm_num))
  exact (Real.qaryEntropy_strictMonoOn (by omega)).monotoneOn ⟨le_min hs h0, min_le_right _ _⟩
    ⟨le_min (hs.trans h) h0, min_le_right _ _⟩ (min_le_min_right _ h)

lemma H_le_fmax {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : IsLaw p) {k : ℕ} [NeZero k]
    (f : Ω → Fin k) {t : ℝ} (ht : ∑ ω, p ω * (if f ω ≠ 0 then 1 else 0) ≤ t) : H p f ≤ fmax k t := by
  set s := ∑ ω, p ω * (if f ω ≠ 0 then (1 : ℝ) else 0) with hs
  have s0 : 0 ≤ s := sum_nonneg fun ω _ => mul_nonneg (hp.nonneg ω) (by split_ifs <;> norm_num)
  refine le_trans ?_ (fmax_mono k s0 ht)
  rcases Nat.lt_or_ge 1 k with hk | hk
  swap
  · have : Subsingleton (Fin k) := by
      have : k = 1 := le_antisymm hk (Nat.pos_of_ne_zero (NeZero.ne k))
      subst this; infer_instance
    rw [H_const hp fun _ _ => Subsingleton.elim _ _]; simp [fmax, hk]
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have hs' : ∑ ω, p ω * (if f ω = 0 then (1 : ℝ) else 0) = 1 - s := by
    rw [eq_sub_iff_add_eq, hs, ← sum_add_distrib]
    refine Eq.trans ?_ hp.sum_one
    exact sum_congr rfl fun ω _ => by by_cases h : f ω = 0 <;> simp [h]
  have s1 : s ≤ 1 := by
    have : 0 ≤ 1 - s := hs' ▸ sum_nonneg fun ω _ => mul_nonneg (hp.nonneg ω)
      (by split_ifs <;> norm_num)
    linarith
  let c : Fin k → ℝ := fun a => if a = 0 then 1 - s else s / (k - 1)
  have cl : IsLaw c := by
    refine ⟨fun a => ?_, ?_⟩
    · simp only [c]; split_ifs
      exacts [by linarith, div_nonneg s0 (by linarith)]
    · have : ∀ a, c a = (if a = 0 then 1 - s - s / (k - 1) else 0) + s / (k - 1) := fun a => by
        simp only [c]; split_ifs <;> ring
      simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have : (k : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
  have pos : ∀ ω, 0 < p ω → 0 < c (f ω) := fun ω hω => by
    simp only [c]
    split_ifs with h
    · rw [← hs']
      refine sum_pos' (fun ω _ => mul_nonneg (hp.nonneg ω) (by split_ifs <;> norm_num))
        ⟨ω, mem_univ _, by simp [h, hω]⟩
    · refine div_pos ?_ (by linarith)
      refine sum_pos' (fun ω _ => mul_nonneg (hp.nonneg ω) (by split_ifs <;> norm_num))
        ⟨ω, mem_univ _, by simp [h, hω]⟩
  have h1 := Hc_le_cross hp (f := f) (g := fun _ => ()) (fun a _ => c a) (fun a _ => cl.nonneg a)
    (fun _ t => (sum_le_sum_of_subset_of_nonneg (subset_univ t) fun i _ _ => cl.nonneg i).trans_eq
      cl.sum_one) pos
  have h2 : H p (fun _ : Ω => ()) = 0 := H_const hp fun _ _ => rfl
  have h3 : H p (f ⋈ fun _ : Ω => ()) = H p f := H_congr p fun _ _ => by simp
  unfold Hc at h1
  rw [h2, h3, sub_zero] at h1
  have h4 : -∑ ω, p ω * Real.logb 2 (c (f ω)) =
      Real.qaryEntropy k s / Real.log 2 := by
    have : ∀ ω, p ω * Real.logb 2 (c (f ω)) =
        p ω * (if f ω = 0 then (1 : ℝ) else 0) * Real.logb 2 (1 - s) +
        p ω * (if f ω ≠ 0 then (1 : ℝ) else 0) * Real.logb 2 (s / (k - 1)) := fun ω => by
      by_cases h : f ω = 0 <;> simp [c, h]
    simp only [this]
    rw [sum_add_distrib, ← sum_mul, ← sum_mul, hs', ← hs]
    unfold Real.qaryEntropy Real.binEntropy Real.logb
    push_cast
    rw [Real.log_inv, Real.log_inv]
    rcases s0.eq_or_lt with h | h
    · rw [← h]; simp
    · rw [Real.log_div h.ne' (by linarith)]; ring
  rw [h4] at h1
  refine h1.trans ?_
  unfold fmax
  rw [ite_eq_right (by omega)]
  refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg (by norm_num))
  have h0 : 0 ≤ 1 - 1 / (k : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  rcases le_total s (1 - 1 / (k : ℝ)) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    exact (Real.qaryEntropy_strictAntiOn (by omega)).antitoneOn
      ⟨le_rfl, sub_le_self _ (by positivity)⟩ ⟨h, s1⟩ h

end RelayInitialSlope
