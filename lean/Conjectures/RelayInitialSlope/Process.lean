import Conjectures.RelayInitialSlope.Reduction
import Conjectures.ErikssonHighDimensionalRulers

/-!
# Sequential experiments and maximal couplings

`seqLaw W k` draws a context with law `W` and then letters one at a time, the letter at time `i`
having law `k i c s`, where the kernel only looks at the letters before time `i`.
-/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace RelayInitialSlope

variable {C S S₁ α γ : Type*} [Fintype C] [Fintype S] [Fintype S₁] {n : ℕ}

/-- A kernel only looks at earlier letters. -/
def Causal {β : Type*} (i : Fin n) (φ : (Fin n → S) → β) : Prop :=
  ∀ s s', (∀ j < i, s j = s' j) → φ s = φ s'

/-- The law of a sequential experiment. -/
noncomputable def seqLaw (W : C → ℝ) (k : Fin n → C → (Fin n → S) → S → ℝ)
    (v : C × (Fin n → S)) : ℝ := W v.1 * ∏ i, k i v.1 v.2 (v.2 i)

lemma sum_snoc (F : (Fin (n + 1) → S) → ℝ) :
    ∑ s, F s = ∑ s : Fin n → S, ∑ σ, F (Fin.snoc s σ) := by
  rw [← (Fin.snocEquiv fun _ => S).sum_comp, Fintype.sum_prod_type_right]
  rfl

lemma seq_expect_aux [hS : Nonempty S] : ∀ {n : ℕ} (k : Fin n → (Fin n → S) → S → ℝ) (_ : ∀ i, Causal i (k i))
    (_ : ∀ i s, IsLaw (k i s)), (∑ s, ∏ i, k i s (s i)) = 1 ∧
    ∀ (i : Fin n) (ψ : (Fin n → S) → S → ℝ), Causal i ψ →
      ∑ s, (∏ j, k j s (s j)) * ψ s (s i) = ∑ s, (∏ j, k j s (s j)) * ∑ σ, k i s σ * ψ s σ
  | 0, k, _, _ => ⟨by simp, fun i => i.elim0⟩
  | n + 1, k, hc, hk => by
    obtain ⟨σ₀⟩ : Nonempty S := inferInstance
    have ind : ∀ {β : Type _} (i : Fin n) (φ : (Fin (n + 1) → S) → β), Causal i.castSucc φ →
        ∀ s σ, φ (Fin.snoc s σ) = φ (Fin.snoc s σ₀) := fun i φ h s σ => h _ _ fun j hj => by
      have : j.val < n := lt_trans hj i.2
      have e : j = Fin.castSucc ⟨j.val, this⟩ := Fin.ext rfl
      rw [e, Fin.snoc_castSucc, Fin.snoc_castSucc]
    have indl : ∀ {β : Type _} (φ : (Fin (n + 1) → S) → β), Causal (Fin.last n) φ →
        ∀ s σ, φ (Fin.snoc s σ) = φ (Fin.snoc s σ₀) := fun φ h s σ => h _ _ fun j hj => by
      have e : j = Fin.castSucc ⟨j.val, hj⟩ := Fin.ext rfl
      rw [e, Fin.snoc_castSucc, Fin.snoc_castSucc]
    let k' : Fin n → (Fin n → S) → S → ℝ := fun i s => k i.castSucc (Fin.snoc s σ₀)
    have down : ∀ {β : Type _} (i : Fin n) (φ : (Fin (n + 1) → S) → β), Causal i.castSucc φ →
        Causal i fun s : Fin n → S => φ (Fin.snoc s σ₀) := fun i φ h s s' hs => h _ _ fun j hj => by
      have : j.val < n := lt_trans hj i.2
      have e : j = Fin.castSucc ⟨j.val, this⟩ := Fin.ext rfl
      rw [e, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hs _ hj
    obtain ⟨h1, h2⟩ := seq_expect_aux k' (fun i => down i _ (hc _)) fun i s => hk _ _
    have prod : ∀ s σ, ∏ i, k i (Fin.snoc s σ) ((Fin.snoc s σ : Fin (n + 1) → S) i) =
        (∏ i, k' i s (s i)) * k (Fin.last n) (Fin.snoc s σ₀) σ := fun s σ => by
      rw [Fin.prod_univ_castSucc, Fin.snoc_last, indl _ (hc _)]
      congr 1
      refine prod_congr rfl fun i _ => ?_
      rw [Fin.snoc_castSucc, ind i _ (hc _)]
    have one : ∀ s, ∑ σ, k (Fin.last n) (Fin.snoc s σ₀) σ = 1 := fun s => (hk _ _).sum_one
    refine ⟨?_, fun i => ?_⟩
    · rw [sum_snoc]
      simp only [prod, ← mul_sum, one, mul_one]; exact h1
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · intro ψ hψ
        rw [sum_snoc, sum_snoc]
        refine sum_congr rfl fun s _ => ?_
        simp only [prod, Fin.snoc_last, indl _ hψ, indl _ (hc (Fin.last n))]
        rw [← sum_mul, ← mul_sum, one, mul_one, mul_sum]
        exact sum_congr rfl fun σ _ => by ring
      · intro ψ hψ
        rw [sum_snoc, sum_snoc]
        have e1 : ∀ s σ, (∏ j, k j (Fin.snoc s σ) ((Fin.snoc s σ : Fin (n + 1) → S) j)) *
            ψ (Fin.snoc s σ) ((Fin.snoc s σ : Fin (n + 1) → S) i.castSucc) =
            (∏ i, k' i s (s i)) * ψ (Fin.snoc s σ₀) (s i) * k (Fin.last n) (Fin.snoc s σ₀) σ :=
          fun s σ => by rw [prod, Fin.snoc_castSucc, ind i _ hψ]; ring
        have e2 : ∀ s σ, (∏ j, k j (Fin.snoc s σ) ((Fin.snoc s σ : Fin (n + 1) → S) j)) *
            ∑ τ, k i.castSucc (Fin.snoc s σ) τ * ψ (Fin.snoc s σ) τ =
            (∏ i, k' i s (s i)) * (∑ τ, k' i s τ * ψ (Fin.snoc s σ₀) τ) *
              k (Fin.last n) (Fin.snoc s σ₀) σ :=
          fun s σ => by rw [prod, ind i _ hψ, ind i _ (hc _)]; ring
        simp only [e1, e2, ← mul_sum, one, mul_one]
        exact h2 i (fun s => ψ (Fin.snoc s σ₀)) (down i _ hψ)

section
variable [Nonempty S] {W : C → ℝ} {k : Fin n → C → (Fin n → S) → S → ℝ}
  (hc : ∀ i c, Causal i (k i c)) (hk : ∀ i c s, IsLaw (k i c s))
include hc hk

lemma seqLaw_marginal (c : C) : ∑ s, seqLaw W k (c, s) = W c := by
  simp only [seqLaw, ← mul_sum]
  rw [(seq_expect_aux (fun i => k i c) (fun i => hc i c) fun i s => hk i c s).1, mul_one]

lemma seqLaw_isLaw (hW : IsLaw W) : IsLaw (seqLaw W k) where
  nonneg v := mul_nonneg (hW.nonneg _) (prod_nonneg fun i _ => (hk i _ _).nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp only [seqLaw_marginal hc hk]; exact hW.sum_one

lemma seqLaw_push_fst : push (seqLaw W k) Prod.fst = W := by
  funext c
  rw [← seqLaw_marginal hc hk (W := W) c]
  unfold push
  rw [Fintype.sum_prod_type, sum_eq_single c]
  · simp
  · intro d _ hd; simp [hd]
  · simp

/-- The letter at time `i` has the prescribed conditional law given the context and the past. -/
lemma seq_expect (i : Fin n) (ψ : C → (Fin n → S) → S → ℝ) (hψ : ∀ c, Causal i (ψ c)) :
    ∑ v, seqLaw W k v * ψ v.1 v.2 (v.2 i) =
      ∑ v, seqLaw W k v * ∑ σ, k i v.1 v.2 σ * ψ v.1 v.2 σ := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => ?_
  simp only [seqLaw, mul_assoc, ← mul_sum]
  rw [(seq_expect_aux (fun i => k i c) (fun i => hc i c) fun i s => hk i c s).2 i _ (hψ c)]

/-- The mass function form of `seq_expect`. -/
lemma seq_mass (i : Fin n) (f : S → α) (g : C × (Fin n → S) → γ)
    (hg : ∀ c, Causal i fun s => g (c, s)) (R : C × (Fin n → S) → α → ℝ)
    (hR : ∀ v a, R v a = ∑ σ, if f σ = a then k i v.1 v.2 σ else 0)
    (hRg : ∀ v v', g v = g v' → R v = R v') (v : C × (Fin n → S)) :
    mass (seqLaw W k) ((fun v => f (v.2 i)) ⋈ g) v = mass (seqLaw W k) g v * R v (f (v.2 i)) := by
  have h := seq_expect (W := W) hc hk i
    (fun c s σ => if f σ = f (v.2 i) ∧ g (c, s) = g v then 1 else 0)
    (fun c s s' h => by funext σ; have := hg c s s' h; simp only at this ⊢; rw [this])
  unfold mass
  simp only [pr_apply, Prod.mk.injEq]
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [h, sum_mul]
  refine sum_congr rfl fun w _ => ?_
  by_cases e : g w = g v
  · simp only [e, ite_true, and_true]
    rw [← hRg _ _ e, hR]
  · simp [e]

end

/-- Relabelling the letters when the kernels only look at the new labels. -/
lemma seqLaw_push_letters (W : C → ℝ) (k : Fin n → C → (Fin n → S) → S → ℝ) (f : S → S₁)
    (k₁ : Fin n → C → (Fin n → S₁) → S₁ → ℝ) (k₀ : Fin n → C → (Fin n → S₁) → S → ℝ)
    (h0 : ∀ i c s, k i c s = k₀ i c fun j => f (s j))
    (h1 : ∀ i c t τ, k₁ i c t τ = ∑ σ, if f σ = τ then k₀ i c t σ else 0) :
    push (seqLaw W k) (fun v => (v.1, fun j => f (v.2 j))) = seqLaw W k₁ := by
  funext ⟨c, t⟩
  unfold push
  rw [Fintype.sum_prod_type, sum_eq_single c]
  rotate_left
  · intro d _ hd; simp [hd]
  · simp
  simp only [seqLaw, h1, Prod.mk.injEq, true_and]
  rw [prod_univ_sum, mul_sum]
  simp only [Fintype.piFinset_univ]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : (fun j => f (s j)) = t
  · rw [ite_eq_left h]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [h0, h, ite_eq_left (congrFun h i)]
  · rw [ite_eq_right h]
    have : ∃ i, f (s i) ≠ t i := by
      by_contra h'; push Not at h'; exact h (funext h')
    obtain ⟨i, hi⟩ := this
    rw [prod_eq_zero (mem_univ i) (ite_eq_right hi), mul_zero]

/-- Relabelling the context when the kernels only look at the new context. -/
lemma seqLaw_push_context {C₁ : Type*} [Fintype C₁] (W : C → ℝ) (G : C → C₁)
    (k : Fin n → C₁ → (Fin n → S) → S → ℝ) :
    push (seqLaw W fun i c => k i (G c)) (fun v => (G v.1, v.2)) = seqLaw (push W G) k := by
  funext ⟨d, s⟩
  unfold push seqLaw
  rw [Fintype.sum_prod_type]
  simp only [Prod.mk.injEq]
  rw [sum_mul]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_eq_single s]
  · by_cases h : G c = d <;> simp [h]
  · intro t _ ht; simp [ht]
  · simp

/-! ### Conditional laws -/

section cond
variable {Ω : Type*} [Fintype Ω]

/-- The conditional law of `f` given `g = b`, and `d` when this event has probability zero. -/
noncomputable def cond (p : Ω → ℝ) (f : Ω → S) (g : Ω → γ) (b : γ) (d : S → ℝ) (a : S) : ℝ :=
  if 0 < ∑ ω, (if g ω = b then p ω else 0) then
    (∑ ω, if f ω = a ∧ g ω = b then p ω else 0) / ∑ ω, if g ω = b then p ω else 0
  else d a

lemma cond_isLaw {p : Ω → ℝ} (hp : IsLaw p) (f : Ω → S) (g : Ω → γ) (b : γ) {d : S → ℝ}
    (hd : IsLaw d) : IsLaw (cond p f g b d) := by
  by_cases h : 0 < ∑ ω, (if g ω = b then p ω else 0)
  · have e : cond p f g b d = fun a =>
      (∑ ω, if f ω = a ∧ g ω = b then p ω else 0) / ∑ ω, if g ω = b then p ω else 0 := by
      funext a; simp [cond, h]
    rw [e]
    refine ⟨fun a => div_nonneg (sum_nonneg fun ω _ => ?_) h.le, ?_⟩
    · split_ifs; exacts [hp.nonneg ω, le_rfl]
    · rw [← sum_div, sum_comm]
      refine (div_eq_one_iff_eq h.ne').2 (sum_congr rfl fun ω _ => ?_)
      by_cases h' : g ω = b <;> simp [h']
  · have e : cond p f g b d = d := by funext a; simp [cond, h]
    rw [e]; exact hd

lemma cond_mul {p : Ω → ℝ} (hp : IsLaw p) (f : Ω → S) (g : Ω → γ) (b : γ) (d : S → ℝ) (a : S) :
    (∑ ω, if g ω = b then p ω else 0) * cond p f g b d a =
      ∑ ω, if f ω = a ∧ g ω = b then p ω else 0 := by
  have h0 : 0 ≤ ∑ ω, (if g ω = b then p ω else 0) :=
    sum_nonneg fun ω _ => by split_ifs; exacts [hp.nonneg ω, le_rfl]
  by_cases h : 0 < ∑ ω, (if g ω = b then p ω else 0)
  · simp only [cond, h, ite_true]; field_simp
  · have h1 := le_antisymm (not_lt.1 h) h0
    rw [h1, zero_mul]
    refine (le_antisymm ?_ (sum_nonneg fun ω _ => ?_)).symm
    · refine le_trans (sum_le_sum fun ω _ => ?_) h1.le
      by_cases h' : g ω = b
      · by_cases h'' : f ω = a <;> simp [h', h'', hp.nonneg ω]
      · simp [h']
    · split_ifs; exacts [hp.nonneg ω, le_rfl]

lemma cond_apply {p : Ω → ℝ} (hp : IsLaw p) (f : Ω → S) (g : Ω → γ) (d : S → ℝ) {ω : Ω}
    (h : 0 < p ω) : cond p f g (g ω) d (f ω) = mass p (f ⋈ g) ω / mass p g ω := by
  have h1 := mass_pos hp g h
  unfold mass at h1 ⊢
  simp only [cond, h1, ite_true, pr_apply, Prod.mk.injEq]

/-- The prefix of a sequence of letters. -/
def preV (k : ℕ) (s : Fin n → S) (j : Fin n) : Option S := if j.val < k then some (s j) else none

lemma preV_congr {i : Fin n} {s s' : Fin n → S} (h : ∀ j < i, s j = s' j) :
    preV i.val s = preV i.val s' := by
  funext j; unfold preV; split_ifs with hj
  · rw [h j hj]
  · rfl

/-- Every law of a context and a sequence is sequential. -/
lemma chain_law {p : Ω → ℝ} (hp : IsLaw p) (c : Ω → C) (F : Fin n → Ω → S)
    (d : Fin n → C → (Fin n → S) → S → ℝ) :
    push p (c ⋈ all F) = seqLaw (push p c) fun i b s =>
      cond p (F i) (pre i.val F ⋈ c) (preV i.val s, b) (d i b s) := by
  funext ⟨b, s⟩
  let m : ℕ → ℝ := fun r => ∑ ω, if pre r F ω = preV r s ∧ c ω = b then p ω else 0
  have h0 : push p c b = m 0 := by
    refine sum_congr rfl fun ω _ => ?_
    have : pre 0 F ω = preV 0 s := by funext j; simp [pre, preV]
    simp [this]
  have hn : push p (c ⋈ all F) (b, s) = m n := by
    refine sum_congr rfl fun ω _ => ?_
    have : pre n F ω = preV n s ↔ all F ω = s := by
      rw [funext_iff, funext_iff]
      refine forall_congr' fun j => ?_
      simp [pre, preV, all]
    simp only [pr_apply, Prod.mk.injEq, this, and_comm]
  have hs : ∀ i : Fin n, m (i.val + 1) = m i.val *
      cond p (F i) (pre i.val F ⋈ c) (preV i.val s, b) (d i b s) (s i) := fun i => by
    have := cond_mul hp (F i) (pre i.val F ⋈ c) (preV i.val s, b) (d i b s) (s i)
    simp only [pr_apply, Prod.mk.injEq] at this
    rw [this]
    refine sum_congr rfl fun ω _ => ?_
    have : pre (i.val + 1) F ω = preV (i.val + 1) s ↔ F i ω = s i ∧ pre i.val F ω = preV i.val s := by
      rw [funext_iff, funext_iff]
      constructor
      · intro h
        refine ⟨by simpa [pre, preV] using h i, fun j => ?_⟩
        have := h j
        unfold pre preV at this ⊢
        split_ifs with hj
        · simpa [show j.val < i.val + 1 by omega] using this
        · rfl
      · rintro ⟨h1, h2⟩ j
        have := h2 j
        unfold pre preV at this ⊢
        rcases lt_trichotomy j.val i.val with hj | hj | hj
        · simpa [hj, show j.val < i.val + 1 by omega] using this
        · have : j = i := Fin.ext hj
          subst this; simp [h1]
        · simp [show ¬ j.val < i.val + 1 by omega]
    simp only [this, and_assoc]
  have key : ∀ r : ℕ, r ≤ n → m 0 * ∏ i ∈ univ.filter (fun i : Fin n => i.val < r),
      cond p (F i) (pre i.val F ⋈ c) (preV i.val s, b) (d i b s) (s i) = m r := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have e : univ.filter (fun i : Fin n => i.val < r + 1) =
          insert ⟨r, hr⟩ (univ.filter fun i : Fin n => i.val < r) := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
      rw [e, prod_insert (by simp), mul_left_comm, ih (by omega), mul_comm, hs ⟨r, hr⟩]
  have := key n le_rfl
  rw [hn, ← this, seqLaw, h0]
  simp

end cond

/-! ### Maximal couplings -/

/-- The total variation distance. -/
noncomputable def tv (p q : S → ℝ) : ℝ := 1 - ∑ s, min (p s) (q s)

/-- A maximal coupling. -/
noncomputable def coup (p q : S → ℝ) (v : S × S) : ℝ :=
  (if v.1 = v.2 then min (p v.1) (q v.1) else 0) +
    (p v.1 - min (p v.1) (q v.1)) * (q v.2 - min (p v.2) (q v.2)) / tv p q

section coupling
variable {p q : S → ℝ} (hp : IsLaw p) (hq : IsLaw q)
include hp hq

lemma tv_eq : tv p q = (∑ s, |p s - q s|) / 2 := by
  have : ∀ s, min (p s) (q s) = (p s + q s - |p s - q s|) / 2 := fun s => by
    rw [min_def, abs_sub_comm]
    split_ifs with h
    · rw [abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith)]; ring
  unfold tv
  simp only [this]
  rw [← sum_div, sum_sub_distrib, sum_add_distrib, hp.sum_one, hq.sum_one]; ring

lemma tv_nonneg : 0 ≤ tv p q := by
  rw [tv_eq hp hq]; exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

lemma coup_nonneg (v : S × S) : 0 ≤ coup p q v := by
  unfold coup
  refine add_nonneg ?_ (div_nonneg (mul_nonneg (sub_nonneg.2 (min_le_left _ _))
    (sub_nonneg.2 (min_le_right _ _))) (tv_nonneg hp hq))
  split_ifs; exacts [le_min (hp.nonneg _) (hq.nonneg _), le_rfl]

lemma coup_fst (s : S) : ∑ t, coup p q (s, t) = p s := by
  unfold coup
  have h1 : ∑ t, (q t - min (p t) (q t)) = tv p q := by
    rw [sum_sub_distrib, hq.sum_one]; rfl
  have h2 : ∑ t, (p t - min (p t) (q t)) = tv p q := by
    rw [sum_sub_distrib, hp.sum_one]; rfl
  rw [sum_add_distrib]
  simp only [sum_ite_eq, mem_univ, ite_true]
  rw [← sum_div, ← mul_sum, h1]
  by_cases h : tv p q = 0
  · rw [h] at h2
    have h3 := (sum_eq_zero_iff_of_nonneg fun t _ => sub_nonneg.2 (min_le_left (p t) (q t))).1 h2 s
      (mem_univ s)
    rw [h, div_zero, add_zero]; linarith
  · rw [mul_div_cancel_right₀ _ h]; ring

lemma coup_snd (t : S) : ∑ s, coup p q (s, t) = q t := by
  unfold coup
  have h1 : ∑ t, (q t - min (p t) (q t)) = tv p q := by
    rw [sum_sub_distrib, hq.sum_one]; rfl
  have h2 : ∑ t, (p t - min (p t) (q t)) = tv p q := by
    rw [sum_sub_distrib, hp.sum_one]; rfl
  rw [sum_add_distrib]
  simp only [sum_ite_eq', mem_univ, ite_true]
  rw [← sum_div, ← sum_mul, h2]
  by_cases h : tv p q = 0
  · rw [h] at h1
    have h3 := (sum_eq_zero_iff_of_nonneg fun t _ => sub_nonneg.2 (min_le_right (p t) (q t))).1 h1 t
      (mem_univ t)
    rw [h, div_zero, add_zero]; linarith
  · rw [mul_div_cancel_left₀ _ h]; ring

lemma coup_isLaw : IsLaw (coup p q) where
  nonneg := coup_nonneg hp hq
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp only [coup_fst hp hq]; exact hp.sum_one

/-- The two sides of the coupling differ with probability at most the total variation distance. -/
lemma coup_ne : ∑ v, (if v.1 ≠ v.2 then coup p q v else 0) ≤ tv p q := by
  have h1 : ∑ v, (if v.1 ≠ v.2 then coup p q v else 0) + ∑ v, (if v.1 = v.2 then coup p q v else 0)
      = 1 := by
    rw [← sum_add_distrib, ← (coup_isLaw hp hq).sum_one]
    exact sum_congr rfl fun v _ => by by_cases h : v.1 = v.2 <;> simp [h]
  have h2 : ∑ s, min (p s) (q s) ≤ ∑ v, (if v.1 = v.2 then coup p q v else 0) := by
    rw [Fintype.sum_prod_type]
    refine sum_le_sum fun s _ => ?_
    simp only [sum_ite_eq, mem_univ, ite_true]
    unfold coup
    simp only [ite_true, le_add_iff_nonneg_right]
    exact div_nonneg (mul_nonneg (sub_nonneg.2 (min_le_left _ _))
      (sub_nonneg.2 (min_le_right _ _))) (tv_nonneg hp hq)
  unfold tv; linarith

/-- **Pinsker's inequality** in bits. -/
lemma tv_sq_le (h : ∀ s, 0 < p s → 0 < q s) :
    tv p q ^ 2 ≤ Real.log 2 / 2 * ∑ s, p s * Real.logb 2 (p s / q s) := by
  let T := univ.filter fun s => 0 < q s
  have out : ∀ s, s ∉ T → q s = 0 ∧ p s = 0 := fun s hs => by
    have h1 : ¬ 0 < q s := fun h' => hs (by simp [T, h'])
    exact ⟨le_antisymm (not_lt.1 h1) (hq.nonneg s),
      le_antisymm (not_lt.1 fun h' => h1 (h s h')) (hp.nonneg s)⟩
  have red : ∀ φ : S → ℝ, (∀ s, s ∉ T → φ s = 0) → ∑ s ∈ T, φ s = ∑ s, φ s := fun φ hφ =>
    sum_subset (subset_univ _) fun s _ hs => hφ s hs
  have := ErikssonHighDimensionalRulers.pinsker T p q (fun s _ => hp.nonneg s)
    (fun s hs => (mem_filter.1 hs).2) (by rw [red _ fun s hs => (out s hs).2]; exact hp.sum_one)
    (by rw [red _ fun s hs => (out s hs).1]; exact hq.sum_one)
    (fun s => if 0 ≤ p s - q s then 1 else -1) (fun s _ => by split_ifs <;> simp)
  have e1 : ∑ s ∈ T, ((p s - q s : ℝ) : ℂ) * (if 0 ≤ p s - q s then 1 else -1) =
      ((∑ s, |p s - q s| : ℝ) : ℂ) := by
    rw [← red _ fun s hs => by simp [(out s hs).1, (out s hs).2]]
    push_cast
    refine sum_congr rfl fun s _ => ?_
    split_ifs with h0
    · rw [abs_of_nonneg h0]; push_cast; ring
    · rw [abs_of_neg (not_le.1 h0)]; push_cast; ring
  rw [e1, Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _),
    red _ fun s hs => by simp [(out s hs).2]] at this
  have l2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have e2 : Real.log 2 / 2 * ∑ s, p s * Real.logb 2 (p s / q s) =
      (∑ s, p s * Real.log (p s / q s)) / 2 := by
    unfold Real.logb
    rw [mul_sum, sum_div]
    refine sum_congr rfl fun s _ => ?_
    field_simp
  rw [tv_eq hp hq, e2, div_pow]; linarith

end coupling

lemma tv_le_one {p q : S → ℝ} (hp : IsLaw p) (hq : IsLaw q) : tv p q ≤ 1 := by
  unfold tv
  have := sum_nonneg fun s (_ : s ∈ univ) => le_min (hp.nonneg s) (hq.nonneg s)
  linarith

end RelayInitialSlope
