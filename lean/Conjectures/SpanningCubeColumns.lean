import Conjectures.SpanningCubeClocks

/-! # Distributions on the second side

A hidden column and a sequence of labels adjacent to it give decreasing sets
of columns. Their sizes are controlled, and a bounded number of independent
columns from neighboring levels have many common neighbors, except with a very
small probability.

This is the hidden sequence argument of Howe, Huffman, Kohlmeyer and Kruer,
*Spanning hypercubes in graphs of high minimum degree* (2026), Section 6.
-/

noncomputable section
open scoped Classical
open Finset Real

namespace SpanningCube

variable {n : ℕ} (R : W n → W n → Prop)

/-- Few labels see all the given columns. -/
def Thin (R : W n → W n → Prop) (t : ℝ) {K : Type*} (J : Set K) (v : K → W n) : Prop :=
  (#{a : W n | ∀ k ∈ J, R a (v k)} : ℝ) < exp (-t) * 2 ^ n

private def nbs (v : W n) : Finset (W n) := {a | R a v}

/-- Columns that see the labels with small index. -/
private def nest {N : ℕ} (P i : ℕ) (x : Fin N → W n) : Finset (W n) :=
  {v | ∀ j ∈ ({j : Fin N | (j : ℕ) < P * i} : Finset (Fin N)), R (x j) v}

private lemma card_W : (#(univ : Finset (W n)) : ℝ) = 2 ^ n := by simp

private lemma hidden_le {N : ℕ} {κ : ℝ} (hN : ∀ v, (2 : ℝ) ^ n ≤ κ * #(nbs R v))
    (v : W n) (J : Finset (Fin N)) {f : (Fin N → W n) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hd : DependsOn f (J : Set (Fin N))) :
    E (law fun _ => unif (nbs R v)) f ≤
      κ ^ #J * E (law fun _ => unif univ) fun x => f x * ind (∀ j ∈ J, R (x j) v) := by
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  have c0 : (0 : ℝ) < #(nbs R v) := by
    by_contra hn
    have : (#(nbs R v) : ℝ) = 0 := le_antisymm (not_lt.mp hn) (Nat.cast_nonneg _)
    have := hN v
    rw [‹(#(nbs R v) : ℝ) = 0›, mul_zero] at this
    linarith
  have w1 : Weight (unif (nbs R v)) := unif_weight (card_pos.mp (by exact_mod_cast c0))
  have w2 : Weight (unif (univ : Finset (W n))) := unif_weight univ_nonempty
  let q (j : Fin N) := if j ∈ J then unif (nbs R v) else unif univ
  have hq (j) : Weight (q j) := by simp only [q]; split_ifs; exacts [w1, w2]
  rw [E_congr_law (r := q) (fun _ => w1) hq J (fun j hj => by simp [q, hj]) hd]
  refine (E_law_le (r := fun _ => unif univ) (c := fun j => if j ∈ J then κ else 1)
    (g := fun j a => if j ∈ J then ind (R a v) else 1) hq (fun j a => ?_) hf).trans_eq ?_
  · by_cases hj : j ∈ J
    · simp only [q, hj, ite_true]
      by_cases ha : R a v
      · rw [ind_pos ha, unif, unif, ite_eq_left (by simpa [nbs] using ha), ite_eq_left (mem_univ _),
          card_W, mul_one, inv_le_iff_one_le_mul₀ c0, mul_assoc, inv_mul_eq_div, ← mul_div_assoc,
          one_le_div m0]
        exact hN v
      · rw [ind_neg ha, unif, ite_eq_right (by simpa [nbs] using ha)]; simp
    · simp [q, hj]
  · congr 1
    · rw [prod_ite_mem, univ_inter, prod_const]
    · congr 1; funext x
      rw [prod_ite_mem, univ_inter, ind_forall]

private lemma hidden_avg {N : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (hN : ∀ v, (2 : ℝ) ^ n ≤ κ * #(nbs R v)) (P i : ℕ) {b : ℝ}
    {f : (Fin N → W n) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hd : DependsOn f (({j : Fin N | (j : ℕ) < P * i} : Finset (Fin N)) : Set (Fin N)))
    (h1 : 1 ≤ κ) (hb : E (law fun _ : Fin N => unif univ)
      (fun x => f x * (#(nest R P i x) / 2 ^ n)) ≤ b) :
    E (unif univ) (fun v => E (law fun _ => unif (nbs R v)) f) ≤ κ ^ (P * i) * b := by
  have w2 : Weight (unif (univ : Finset (W n))) := unif_weight univ_nonempty
  set J : Finset (Fin N) := {j | (j : ℕ) < P * i}
  have hJ : #J ≤ P * i := by
    simp only [J]; rw [Fin.card_filter_val_lt]; exact min_le_right _ _
  have b0 : 0 ≤ b := (E_nonneg (law_weight fun _ => w2) fun x =>
    mul_nonneg (hf x) (by positivity)).trans hb
  calc
    _ ≤ E (unif univ) (fun v => κ ^ #J * E (law fun _ => unif univ)
        fun x => f x * ind (∀ j ∈ J, R (x j) v)) := E_mono w2 fun v => hidden_le R hN v J hf hd
    _ = κ ^ #J * E (law fun _ : Fin N => unif univ)
        (fun x => f x * (#(nest R P i x) / 2 ^ n)) := by
      rw [E_mul, E_comm]
      congr 2; funext x
      rw [E_mul]
      congr 1
      change Pr (unif univ) (fun v => ∀ j ∈ J, R (x j) v) = _
      rw [Pr_unif, card_W]; rfl
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ h1 hJ) hb (E_nonneg (law_weight fun _ => w2) fun x =>
        mul_nonneg (hf x) (by positivity)) (by positivity)

private lemma nest_depends {N : ℕ} (P i : ℕ) :
    DependsOn (nest R (N := N) P i)
      (({j : Fin N | (j : ℕ) < P * i} : Finset (Fin N)) : Set (Fin N)) := by
  intro x y h
  ext v
  simp only [nest, mem_filter, mem_univ, true_and]
  exact forall_congr' fun j => forall_congr' fun hj => by
    rw [h j (by simpa using hj)]

/-- Nested column sets with the two properties used for sampling. -/
theorem exists_columns {D L : ℕ} (hD : 10 ^ 24 ≤ D) {κ : ℝ} (h1 : 1 ≤ κ)
    (hN : ∀ v, (2 : ℝ) ^ n ≤ κ * #({a | R a v} : Finset (W n))) (hκ : κ ^ D ^ 12 ≤ exp 1) :
    ∃ S : ℕ → Finset (W n), S 0 = univ ∧ (∀ i j, i ≤ j → S j ⊆ S i) ∧
      (∀ i ≤ L, exp (-(10 * i)) * 2 ^ n ≤ #(S i)) ∧
      ∀ i, 2 ≤ i → i ≤ L → ∀ s : ℕ, s ≤ D ^ (7 + i) →
        E (law fun _ : Fin s => unif univ)
          (fun v => ind (∀ k, v k ∈ S (i - 1)) * ind (Thin R (D ^ i) Set.univ v)) ≤
          exp (-((D : ℝ) ^ 10 * i * D ^ i)) := by
  have D1 : (10 : ℝ) ^ 24 ≤ D := by exact_mod_cast hD
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  have κ0 : 0 < κ := by linarith
  have hN' : ∀ v, (2 : ℝ) ^ n ≤ κ * #(nbs R v) := hN
  set P := D ^ 12
  have κP (i : ℕ) : κ ^ (P * i) ≤ exp i := by
    rw [pow_mul]
    refine (pow_le_pow_left₀ (by positivity) hκ i).trans_eq ?_
    rw [← exp_nat_mul, mul_one]
  have w2 : Weight (unif (univ : Finset (W n))) := unif_weight univ_nonempty
  have w1 (v : W n) : Weight (unif (nbs R v)) := unif_weight (by
    rw [nonempty_iff_ne_empty]
    intro h
    have := hN' v
    rw [h] at this; simp at this; linarith)
  let N := P * L
  let ρ (i s : ℕ) (x : Fin N → W n) : ℝ := E (law fun _ : Fin s => unif univ)
    fun v => ind (∀ k, v k ∈ nest R P (i - 1) x) * ind (Thin R (D ^ i) Set.univ v)
  have ρ0 (i s x) : 0 ≤ ρ i s x := E_nonneg (law_weight fun _ => w2) fun v =>
    mul_nonneg (ind_nonneg _) (ind_nonneg _)
  let r (i : ℕ) : ℝ := exp (-((D : ℝ) ^ 10 * i * D ^ i))
  let ww : W n × (Fin N → W n) → ℝ :=
    fun p => unif univ p.1 * law (fun _ => unif (nbs R p.1)) p.2
  have wW : Weight ww := w2.bind fun v => law_weight fun _ => w1 v
  have small (i : ℕ) : Pr ww (fun p => (#(nest R P i p.2) : ℝ) < exp (-(10 * i)) * 2 ^ n) ≤
      exp (-(9 * i)) := by
    rw [Pr, E_bind (w := unif univ) (fun v => law fun _ => unif (nbs R v))]
    refine (hidden_avg R κ0 hN' P i (b := exp (-(10 * i)))
      (f := fun x => ind ((#(nest R P i x) : ℝ) < exp (-(10 * i)) * 2 ^ n))
      (fun _ => ind_nonneg _) (fun x y h => by simp only [nest_depends R P i h]) h1 ?_).trans ?_
    · refine (E_mono (law_weight fun _ => w2) fun x => ?_).trans_eq
        (E_const (law_weight fun _ => w2) _)
      by_cases h : (#(nest R P i x) : ℝ) < exp (-(10 * i)) * 2 ^ n
      · rw [ind_pos h, one_mul, div_le_iff₀ m0]; exact h.le
      · rw [ind_neg h, zero_mul]; exact (exp_pos _).le
    · calc
        _ ≤ exp i * exp (-(10 * i)) := mul_le_mul_of_nonneg_right (κP i) (exp_pos _).le
        _ = _ := by rw [← exp_add]; congr 1; ring
  have dense (i s : ℕ) (h2 : 2 ≤ i) (hi : i ≤ L) :
      Pr ww (fun p => r i ≤ ρ i s p.2) ≤ exp (-((D : ℝ) ^ 11 * D ^ i)) := by
    refine markov' wW (fun p => ρ0 i s p.2) (exp_pos _) ?_
    rw [E_bind (w := unif univ) (fun v => law fun _ => unif (nbs R v))]
    have i1 : ((i - 1 : ℕ) : ℝ) = i - 1 := by rw [Nat.cast_sub (by omega)]; simp
    refine (hidden_avg R κ0 hN' P (i - 1) (b := exp (-(D : ℝ) ^ i) ^ (P * (i - 1)))
      (f := ρ i s) (ρ0 i s) (fun x y h => by simp only [ρ, nest_depends R P (i - 1) h]) h1 ?_).trans ?_
    · set J : Finset (Fin N) := {j | (j : ℕ) < P * (i - 1)} with hJd
      have hJ : #J = P * (i - 1) := by
        simp only [J]; rw [Fin.card_filter_val_lt]
        exact min_eq_right (Nat.mul_le_mul_left _ (by omega))
      calc
        _ ≤ E (law fun _ : Fin N => unif univ) (ρ i s) := by
          refine E_mono (law_weight fun _ => w2) fun x => mul_le_of_le_one_right (ρ0 i s x) ?_
          rw [div_le_one m0, ← card_W]
          exact_mod_cast card_le_univ _
        _ = E (law fun _ : Fin s => unif univ) (fun v => ind (Thin R (D ^ i) Set.univ v) *
            E (law fun _ : Fin N => unif univ) fun x => ind (∀ k, v k ∈ nest R P (i - 1) x)) := by
          simp only [ρ]
          rw [E_comm]
          congr 1; funext v
          rw [← E_mul]; congr 1; funext x; ring
        _ ≤ E (law fun _ : Fin s => unif univ) (fun _ => exp (-(D : ℝ) ^ i) ^ (P * (i - 1))) := by
          refine E_mono (law_weight fun _ => w2) fun v => ?_
          by_cases h : Thin R (D ^ i) Set.univ v
          swap
          · rw [ind_neg h, zero_mul]; positivity
          rw [ind_pos h, one_mul, ← hJ, ← prod_const]
          have e (x : Fin N → W n) : ind (∀ k, v k ∈ nest R P (i - 1) x) =
              ∏ j ∈ J, ind (∀ k, R (x j) (v k)) := by
            rw [← ind_forall]
            congr 1
            simp only [nest, mem_filter, mem_univ, true_and, J, eq_iff_iff]
            exact ⟨fun h j hj k => h k j hj, fun h k j hj => h j hj k⟩
          simp only [e]
          rw [E_coords (fun _ => w2) J fun _ a => ind (∀ k, R a (v k))]
          refine prod_mono (fun j _ => E_nonneg w2 fun _ => ind_nonneg _) fun j _ => ?_
          change Pr (unif univ) (fun a => ∀ k, R a (v k)) ≤ _
          rw [Pr_unif, card_W, div_le_iff₀ m0]
          simpa [Thin] using h.le
        _ = _ := E_const (law_weight fun _ => w2) _
    · calc
        _ ≤ exp ((i - 1 : ℕ) : ℝ) * exp (-(D : ℝ) ^ i) ^ (P * (i - 1)) :=
          mul_le_mul_of_nonneg_right (κP _) (by positivity)
        _ ≤ _ := by
          rw [← exp_nat_mul, ← exp_add, ← exp_add]
          refine exp_le_exp.mpr ?_
          push_cast
          rw [i1]
          simp only [P]; push_cast
          have i2 : (2 : ℝ) ≤ i := by exact_mod_cast h2
          have T := succ_le_pow (D := D) (by omega) i
          set t := (D : ℝ) ^ i
          have a1 : (D : ℝ) ^ 12 * (i - 1) * t ≥ D ^ 12 * (i / 2) * t := by gcongr; linarith
          have a2 : (D : ℝ) ^ 12 * (i / 2) * t ≥ 4 * (D ^ 11 * i * t) := by
            have : 0 ≤ (D : ℝ) ^ 11 * i * t := by positivity
            nlinarith
          have a3 : (D : ℝ) ^ 11 * i * t ≥ D ^ 10 * i * t := by
            have : 0 ≤ (D : ℝ) ^ 10 * i * t := by positivity
            nlinarith
          have a4 : (D : ℝ) ^ 11 * i * t ≥ D ^ 11 * t := by
            have : 0 ≤ (D : ℝ) ^ 11 * t := by positivity
            nlinarith
          have a5 : (D : ℝ) ^ 11 * t ≥ t := le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by linarith))
          linarith
  let bad1 (i : ℕ) (p : W n × (Fin N → W n)) : Prop :=
    (#(nest R P (i + 1) p.2) : ℝ) < exp (-(10 * (i + 1 : ℕ))) * 2 ^ n
  let bad2 (i : ℕ) (p : W n × (Fin N → W n)) : Prop :=
    2 ≤ i ∧ ∃ s ∈ range (D ^ (7 + i) + 1), r i ≤ ρ i s p.2
  have b2 (i : ℕ) (hi : i ∈ range (L + 1)) : Pr ww (bad2 i) ≤ tau D i := by
    by_cases h2 : 2 ≤ i
    swap
    · refine (Pr_mono wW (B := fun _ => False) fun p _ h => h2 h.1).trans ?_
      rw [Pr]; simp only [ind_neg not_false]
      rw [E_const wW]; exact (exp_pos _).le
    refine (Pr_mono wW fun p _ h => h.2).trans ((Pr_exists wW _ _).trans ?_)
    have hi := Nat.lt_succ_iff.mp (mem_range.mp hi)
    refine (sum_le_sum fun s _ => dense i s h2 hi).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    have c : ((D ^ (7 + i) + 1 : ℕ) : ℝ) ≤ exp ((D : ℝ) ^ 7 * D ^ i) := by
      push_cast; rw [pow_add]; exact add_one_le_exp _
    calc
      _ ≤ exp ((D : ℝ) ^ 7 * D ^ i) * exp (-((D : ℝ) ^ 11 * D ^ i)) := by gcongr
      _ ≤ _ := by
        rw [← exp_add, tau]
        refine exp_le_exp.mpr ?_
        have : (0 : ℝ) < D ^ i := by positivity
        have h7 : (D : ℝ) ^ 7 + 100 ≤ D ^ 11 := by
          have h7 : (1 : ℝ) ≤ D ^ 7 := one_le_pow₀ (by linarith)
          have h4 : (101 : ℝ) ≤ D ^ 4 := by
            calc (101 : ℝ) ≤ D := by linarith
              _ ≤ _ := le_self_pow₀ (by linarith) (by norm_num)
          have : (D : ℝ) ^ 7 * 101 ≤ D ^ 7 * D ^ 4 := by gcongr
          rw [← pow_add] at this
          norm_num at this
          linarith
        nlinarith
  have b1 (i : ℕ) : Pr ww (bad1 i) ≤ 1 / 10 * (1 / 10) ^ i := by
    refine (small (i + 1)).trans ?_
    have e9 : exp (-9 : ℝ) ≤ 1 / 10 := by
      rw [exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp (9 : ℝ)])
    calc
      _ = exp (-9) ^ (i + 1) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ (1 / 10) ^ (i + 1) := by gcongr
      _ = _ := by ring
  obtain ⟨p, _, hp⟩ := exists_good wW
    (A := fun p => (∃ i ∈ range L, bad1 i p) ∨ ∃ i ∈ range (L + 1), bad2 i p) (by
      refine (Pr_or wW _ _).trans_lt ?_
      have h1 := (Pr_exists wW (range L) bad1).trans (sum_le_sum fun i _ => b1 i)
      have h2 := (Pr_exists wW _ bad2).trans ((sum_le_sum b2).trans (tau_sum (by omega) _))
      have h3 : ∑ i ∈ range L, (1 / 10 : ℝ) * (1 / 10) ^ i ≤ 1 / 9 := by
        rw [← mul_sum]
        have a := geom_sum_mul_neg (1 / 10 : ℝ) L
        have b : (0 : ℝ) ≤ (1 / 10) ^ L := by positivity
        linarith
      linarith)
  push Not at hp
  refine ⟨fun i => nest R P i p.2, ?_, ?_, ?_, ?_⟩
  · ext v; simp [nest]
  · intro i j hij v hv
    simp only [nest, mem_filter, mem_univ, true_and] at hv ⊢
    exact fun k hk => hv k (hk.trans_le (Nat.mul_le_mul_left _ hij))
  · intro i hi
    rcases i with _ | i
    · simp [nest]
    · exact not_lt.mp (hp.1 i (mem_range.mpr hi))
  · intro i h2 hi s hs
    have := hp.2 i (mem_range.mpr (by omega))
    simp only [bad2, not_and, not_exists, not_le] at this
    exact (this h2 s (mem_range.mpr (by omega))).le

/-- The same bound for the sampled columns with indices in a given window. -/
theorem window_thin {D L : ℕ} {S : ℕ → Finset (W n)} (hS : ∀ i j, i ≤ j → S j ⊆ S i)
    (hc : ∀ i ≤ L, exp (-(10 * i)) * 2 ^ n ≤ #(S i))
    (ht : ∀ i, 2 ≤ i → i ≤ L → ∀ s : ℕ, s ≤ D ^ (7 + i) →
        E (law fun _ : Fin s => unif univ)
          (fun v => ind (∀ k, v k ∈ S (i - 1)) * ind (Thin R (D ^ i) Set.univ v)) ≤
          exp (-((D : ℝ) ^ 10 * i * D ^ i)))
    {I : Type*} [Fintype I] [DecidableEq I] (lev : I → ℕ) (hl : ∀ a, lev a ≤ L) (J : Finset I)
    {i : ℕ} (h2 : 2 ≤ i) (hi : i ≤ L) (hJ : #J ≤ D ^ (7 + i))
    (hJl : ∀ a ∈ J, lev a ≤ i + 1 ∧ i ≤ lev a + 1) :
    Pr (law fun a => unif (S (lev a))) (fun V => Thin R (D ^ i) (J : Set I) V) ≤
      exp (10 * (i + 1) * ((D : ℝ) ^ 7 * D ^ i)) * exp (-((D : ℝ) ^ 10 * i * D ^ i)) := by
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  have ne (i) (hi : i ≤ L) : (S i).Nonempty := card_pos.mp (by
    have : (0 : ℝ) < #(S i) := (mul_pos (exp_pos _) m0).trans_le (hc i hi)
    exact_mod_cast this)
  have hw (a : I) : Weight (unif (S (lev a))) := unif_weight (ne _ (hl a))
  let e := J.equivFin
  let g : Fin #J → I := fun k => (e.symm k).val
  have gi : Function.Injective g := Subtype.val_injective.comp e.symm.injective
  have gJ (k) : g k ∈ J := (e.symm k).property
  have gs (a) (ha : a ∈ J) : ∃ k, g k = a := ⟨e ⟨a, ha⟩, by simp [g]⟩
  have th (V : I → W n) : Thin R (D ^ i) (J : Set I) V ↔
      Thin R (D ^ i) Set.univ fun k => V (g k) := by
    unfold Thin
    refine iff_of_eq (congrArg (fun s : ℕ => (s : ℝ) < exp (-(D : ℝ) ^ i) * 2 ^ n)
      (le_antisymm (card_le_card fun a ha => ?_) (card_le_card fun a ha => ?_))) <;>
      simp only [mem_filter, mem_univ, true_and, Set.mem_univ, forall_true_left, mem_coe] at ha ⊢
    · exact fun k => ha _ (gJ k)
    · intro b hb
      obtain ⟨k, rfl⟩ := gs b hb
      exact ha k
  rw [Pr]
  simp only [th]
  rw [E_emb hw g gi fun v => ind (Thin R (D ^ i) Set.univ v)]
  refine (E_law_le (r := fun _ => unif univ) (c := fun _ => exp (10 * (i + 1)))
    (g := fun _ a => ind (a ∈ S (i - 1))) (fun k => hw (g k)) (fun k a => ?_)
    fun _ => ind_nonneg _).trans ?_
  · obtain ⟨h3, h4⟩ := hJl _ (gJ k)
    by_cases ha : a ∈ S (lev (g k))
    · rw [unif, unif, ite_eq_left ha, ite_eq_left (mem_univ _),
        ind_pos (hS _ _ (by omega) ha), card_W, mul_one, ← div_eq_mul_inv]
      have c := hc _ (hl (g k))
      have c' : exp (-(10 * ((i : ℝ) + 1))) * 2 ^ n ≤ #(S (lev (g k))) := by
        refine le_trans ?_ c
        have : (lev (g k) : ℝ) ≤ i + 1 := by exact_mod_cast h3
        gcongr
      rw [inv_le_comm₀ ((mul_pos (exp_pos _) m0).trans_le c) (by positivity), inv_div,
        div_eq_mul_inv, ← exp_neg, mul_comm]
      exact c'
    · rw [unif, ite_eq_right ha]
      have := ind_nonneg (a ∈ S (i - 1))
      have := w2 (n := n)
      exact mul_nonneg (exp_pos _).le (mul_nonneg (this.nonneg a) (ind_nonneg _))
  · rw [prod_const, card_univ, Fintype.card_fin, ← exp_nat_mul]
    have a := ht i h2 hi _ hJ
    have b : exp ((#J : ℕ) * (10 * ((i : ℝ) + 1))) ≤ exp (10 * (i + 1) * ((D : ℝ) ^ 7 * D ^ i)) := by
      refine exp_le_exp.mpr ?_
      have : (#J : ℝ) ≤ D ^ 7 * D ^ i := by rw [← pow_add]; exact_mod_cast hJ
      calc _ ≤ ((D : ℝ) ^ 7 * D ^ i) * (10 * ((i : ℝ) + 1)) := by gcongr
        _ = _ := by ring
    refine mul_le_mul b (le_of_eq_of_le ?_ a) (E_nonneg (law_weight fun _ => w2) fun v =>
      mul_nonneg (ind_nonneg _) (prod_nonneg fun _ _ => ind_nonneg _)) (exp_pos _).le
    congr 1; funext v
    have := ind_forall univ fun k => v k ∈ S (i - 1)
    simp only [mem_univ, forall_true_left] at this
    rw [mul_comm, this]
where
  w2 {n : ℕ} : Weight (unif (univ : Finset (W n))) := unif_weight univ_nonempty

end SpanningCube
