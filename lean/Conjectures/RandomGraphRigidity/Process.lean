import Conjectures.RandomGraphRigidity.Rounds
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Lemmas 5, 9 and 10 for uniformly random pairs

The text adds independent uniformly random pairs `e₁, e₂, …` one by one.  `prU τ A` is the
probability of the event `A` for `τ` such pairs, that is the fraction of the sequences with the
property `A`.  `process` compares the time for which many pairs change an integer potential with a
binomial variable.  It gives Lemma 5 (`lemma_five`), Lemma 9 (`lemma_nine`) and Lemma 10
(`lemma_ten`) as stated in the text.  The proof of Theorem 1 does not use this file: it works with
independent binomial rounds, see `Pr_missing_le`, `Pr_not_contracted_le` and `Pr_stage_le`.
-/

open Finset Filter Topology

namespace RandomGraphRigidity

open CodegreeRigidity (Cfg IsGen row rk rs R clq)

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-! ## Binomial variables -/

/-- The probability that a binomial variable with parameters `τ` and `γ` is at most `β`. -/
noncomputable def binLe (γ : ℝ) (τ β : ℕ) : ℝ :=
  ∑ i ∈ range (β + 1), (τ.choose i : ℝ) * γ ^ i * (1 - γ) ^ (τ - i)

theorem binLe_nonneg {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (τ β : ℕ) : 0 ≤ binLe γ τ β :=
  Finset.sum_nonneg fun i _ => by
    have : 0 ≤ 1 - γ := by linarith
    positivity

theorem binLe_mono {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (τ β : ℕ) :
    binLe γ τ β ≤ binLe γ τ (β + 1) := by
  unfold binLe
  rw [Finset.sum_range_succ _ (β + 1)]
  have : 0 ≤ 1 - γ := by linarith
  exact le_add_of_nonneg_right (by positivity)

theorem binLe_zero (γ : ℝ) (β : ℕ) : binLe γ 0 β = 1 := by
  unfold binLe
  rw [Finset.sum_range_succ', Finset.sum_eq_zero fun i _ => by simp]
  simp

theorem binLe_succ (γ : ℝ) (τ β : ℕ) :
    binLe γ (τ + 1) (β + 1) = γ * binLe γ τ β + (1 - γ) * binLe γ τ (β + 1) := by
  unfold binLe
  rw [Finset.sum_range_succ' _ (β + 1), Finset.sum_range_succ' (n := β + 1) (f := fun i =>
    (τ.choose i : ℝ) * γ ^ i * (1 - γ) ^ (τ - i)), mul_add, Finset.mul_sum, Finset.mul_sum,
    ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.choose_succ_succ, Nat.succ_sub_succ]
    push_cast
    rcases lt_or_ge i τ with h | h
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt h
      have h1 : τ - i = j + 1 := by omega
      have h2 : τ - (i + 1) = j := by omega
      rw [h1, h2]; ring
    · rw [Nat.choose_eq_zero_of_lt (show τ < i + 1 by omega)]
      push_cast; ring
  · simp; ring

/-- A Chernoff bound for the lower tail. -/
theorem binLe_le_exp {γ t : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (ht : 0 ≤ t) (τ β : ℕ) :
    binLe γ τ β ≤ Real.exp (t * β - (t - t ^ 2 / 2) * (γ * τ)) := by
  have h2 : 0 ≤ γ * Real.exp (-t) := mul_nonneg h0 (Real.exp_pos _).le
  have h3 : 0 ≤ 1 - γ := by linarith
  have key : ∀ τ β : ℕ, binLe γ τ β ≤ Real.exp (t * β) * (γ * Real.exp (-t) + (1 - γ)) ^ τ := by
    intro τ
    induction τ with
    | zero =>
      intro β
      rw [binLe_zero, pow_zero, mul_one]
      exact Real.one_le_exp (by positivity)
    | succ τ ih =>
      intro β
      cases β with
      | zero =>
        simp only [binLe, zero_add, range_one, sum_singleton, Nat.choose_zero_right, Nat.cast_one,
          pow_zero, mul_one, one_mul, Nat.sub_zero, Nat.cast_zero, mul_zero, Real.exp_zero]
        exact pow_le_pow_left₀ h3 (by linarith) _
      | succ β =>
        rw [binLe_succ]
        have h4 : Real.exp (t * β) = Real.exp (t * (β + 1 : ℕ)) * Real.exp (-t) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        have h5 := ih β
        rw [h4] at h5
        calc _ ≤ γ * (Real.exp (t * (β + 1 : ℕ)) * Real.exp (-t) *
              (γ * Real.exp (-t) + (1 - γ)) ^ τ) + (1 - γ) * (Real.exp (t * (β + 1 : ℕ)) *
              (γ * Real.exp (-t) + (1 - γ)) ^ τ) := by gcongr; exact ih _
          _ = _ := by ring
  have h4 : Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
    have h5 := Real.quadratic_le_exp_of_nonneg ht
    have h6 : 0 < 1 + t + t ^ 2 / 2 := by positivity
    rw [Real.exp_neg]
    refine (inv_anti₀ h6 h5).trans ?_
    rw [inv_le_iff_one_le_mul₀ h6]
    nlinarith [sq_nonneg (t ^ 2)]
  have h5 : γ * Real.exp (-t) + (1 - γ) ≤ Real.exp (-(γ * (t - t ^ 2 / 2))) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    have := mul_le_mul_of_nonneg_left h4 h0
    linarith
  refine (key τ β).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith) h5 τ) (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

/-! ## Sequences of random pairs -/

/-- The pairs of different vertices. -/
abbrev Prs (V : Type*) : Type _ := {e : Sym2 V // ¬ e.IsDiag}

/-- The set of the first `t` pairs of a sequence. -/
def ed {τ : ℕ} (e : Fin τ → Prs V) (t : ℕ) : Set (Sym2 V) := {x | ∃ i : Fin τ, i.1 < t ∧ (e i).1 = x}

/-- The probability of an event for `τ` independent uniformly random pairs. -/
noncomputable def prU (τ : ℕ) (A : (Fin τ → Prs V) → Prop) : ℝ :=
  (∑ e, ind (A e)) / Fintype.card (Fin τ → Prs V)

theorem prU_nonneg (τ : ℕ) (A : (Fin τ → Prs V) → Prop) : 0 ≤ prU τ A :=
  div_nonneg (Finset.sum_nonneg fun _ _ => ind_nonneg _) (Nat.cast_nonneg _)

theorem card_seq (V : Type*) [Fintype V] [DecidableEq V] (τ : ℕ) :
    (Fintype.card (Fin τ → Prs V) : ℝ) = (Fintype.card (Prs V) : ℝ) ^ τ := by
  rw [Fintype.card_fun, Fintype.card_fin]
  push_cast
  rfl

theorem prU_le_of_sum_le {τ : ℕ} {A : (Fin τ → Prs V) → Prop} {b : ℝ} (hb : 0 ≤ b)
    (h : ∑ e, ind (A e) ≤ (Fintype.card (Prs V) : ℝ) ^ τ * b) : prU τ A ≤ b :=
  div_le_of_le_mul₀ (Nat.cast_nonneg _) hb (by rwa [card_seq, mul_comm])

theorem ed_mono {τ : ℕ} (e : Fin τ → Prs V) {t t' : ℕ} (h : t ≤ t') : ed e t ⊆ ed e t' :=
  fun _ ⟨i, hi, he⟩ => ⟨i, hi.trans_le h, he⟩

theorem ed_zero {τ : ℕ} (e : Fin τ → Prs V) : ed e 0 = ∅ := by
  ext x; simp [ed]

theorem ed_cons {τ : ℕ} (x : Prs V) (e : Fin τ → Prs V) (t : ℕ) :
    ed (Fin.cons x e : Fin (τ + 1) → Prs V) (t + 1) = {x.1} ∪ ed e t := by
  ext y
  simp only [ed, Set.mem_ofPred_eq, Fin.exists_fin_succ, Set.mem_union, Set.mem_singleton_iff,
    Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, Nat.succ_lt_succ_iff,
    Nat.succ_pos, true_and, eq_comm]

/-- As long as the state has the property `W`, at least the fraction `γ` of the pairs decreases the
potential `Φ`.  So the property lasts for `τ` steps at most as often as a binomial variable with
parameters `τ`, `γ` is at most the initial potential. -/
theorem process {Φ : Set (Sym2 V) → ℕ} {W : Set (Sym2 V) → Prop} {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1)
    (hΦ : ∀ G x, Φ (G ∪ {x}) ≤ Φ G)
    (hW : ∀ G, W G → ∃ D : Finset (Prs V), γ * Fintype.card (Prs V) ≤ #D ∧
      ∀ x ∈ D, Φ (G ∪ {x.1}) + 1 ≤ Φ G) (τ : ℕ) :
    ∀ (G : Set (Sym2 V)) (β : ℕ), Φ G ≤ β →
      ∑ e : Fin τ → Prs V, ind (∀ t < τ, W (G ∪ ed e t)) ≤
        (Fintype.card (Prs V) : ℝ) ^ τ * binLe γ τ β := by
  classical
  set N := (Fintype.card (Prs V) : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  induction τ with
  | zero =>
    intro G β _
    rw [binLe_zero, pow_zero, mul_one]
    refine (Finset.sum_le_sum fun e _ => ind_le_one _).trans ?_
    simp
  | succ τ ih =>
    intro G β hβ
    have hB := binLe_nonneg h0.le h1.le (τ + 1) β
    by_cases hG : W G
    swap
    · refine (Finset.sum_nonpos fun e _ => (ind_false fun h => hG ?_).le).trans
        (mul_nonneg (pow_nonneg hN0 _) hB)
      simpa [ed_zero] using h 0 (Nat.succ_pos τ)
    have hsplit : ∑ e : Fin (τ + 1) → Prs V, ind (∀ t < τ + 1, W (G ∪ ed e t)) ≤
        ∑ x : Prs V, ∑ e : Fin τ → Prs V, ind (∀ t < τ, W (G ∪ {x.1} ∪ ed e t)) := by
      rw [← Fintype.sum_prod_type (f := fun z : Prs V × (Fin τ → Prs V) =>
          ind (∀ t < τ, W (G ∪ {z.1.1} ∪ ed z.2 t))),
        ← (Fin.consEquiv fun _ => Prs V).sum_comp]
      refine Finset.sum_le_sum fun z _ => ind_mono fun h t ht => ?_
      have h2 := h (t + 1) (Nat.succ_lt_succ ht)
      change W (G ∪ ed (Fin.cons z.1 z.2 : Fin (τ + 1) → Prs V) (t + 1)) at h2
      rwa [ed_cons, ← Set.union_assoc] at h2
    refine hsplit.trans ?_
    obtain ⟨M, hM, hdrop⟩ := hW G hG
    have hstay : ∀ x ∈ Mᶜ, ∑ e : Fin τ → Prs V, ind (∀ t < τ, W (G ∪ {x.1} ∪ ed e t)) ≤
        N ^ τ * binLe γ τ β := fun x _ => ih _ β ((hΦ G x.1).trans hβ)
    have hcompl : (#Mᶜ : ℝ) = N - #M := by
      rw [card_compl, Nat.cast_sub (card_le_univ _)]
    rw [← Finset.sum_add_sum_compl M]
    rcases M.eq_empty_or_nonempty with hM0 | ⟨x₀, hx₀⟩
    · have hNz : N = 0 := by
        rw [hM0, card_empty, Nat.cast_zero] at hM
        exact le_antisymm (nonpos_of_mul_nonpos_right hM h0) hN0
      have : IsEmpty (Prs V) := by
        rw [← Fintype.card_eq_zero_iff]; exact (Nat.cast_eq_zero (R := ℝ)).1 hNz
      have h2 : ∀ S : Finset (Prs V), S = ∅ := fun S => S.eq_empty_of_isEmpty
      rw [h2 M, h2 (∅ᶜ), sum_empty, add_zero]
      exact mul_nonneg (pow_nonneg hN0 _) hB
    · obtain ⟨β', rfl⟩ : ∃ β', β = β' + 1 := ⟨β - 1, by have := hdrop x₀ hx₀; omega⟩
      have hgo : ∀ x ∈ M, ∑ e : Fin τ → Prs V, ind (∀ t < τ, W (G ∪ {x.1} ∪ ed e t)) ≤
          N ^ τ * binLe γ τ β' := fun x hx => ih _ _ (by have := hdrop x hx; omega)
      refine (add_le_add (Finset.sum_le_sum hgo) (Finset.sum_le_sum hstay)).trans ?_
      rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hcompl, binLe_succ, pow_succ]
      have h4 := binLe_mono h0.le h1.le τ β'
      have h5 : (#M - γ * N) * binLe γ τ β' ≤ (#M - γ * N) * binLe γ τ (β' + 1) :=
        mul_le_mul_of_nonneg_left h4 (by linarith)
      have h6 := mul_le_mul_of_nonneg_left h5 (pow_nonneg hN0 τ)
      linarith

open scoped Classical in
/-- A finite set of pairs without loops, as a set of elements of `Prs V`. -/
theorem card_prs (S : Finset (Sym2 V)) (hS : ∀ e ∈ S, ¬ e.IsDiag) :
    #(univ.filter fun e : Prs V => e.1 ∈ S) = #S :=
  card_bij (fun e _ => e.1) (fun _ he => (mem_filter.1 he).2) (fun _ _ _ _ h => Subtype.ext h)
    fun e he => ⟨⟨e, hS e he⟩, mem_filter.2 ⟨mem_univ _, he⟩, rfl⟩

/-! ## Lemma 5 -/

/-- **Lemma 5.** Let the rank of `G₀` be at least the full rank minus `β`.  The probability that the
closure of `G₀ ∪ {e₁, …, e_τ}` misses at least `γ N` pairs, where `N` is the number of pairs, is at
most the probability that a binomial variable with parameters `τ`, `γ` is at most `β`. -/
theorem lemma_five {p : Cfg d V} (hp : IsGen p) {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1)
    (G₀ : Set (Sym2 V)) {β : ℕ} (hβ : R d (Fintype.card V) ≤ rk p G₀ + β) (τ : ℕ) :
    prU τ (fun e : Fin τ → Prs V =>
      γ * Fintype.card (Prs V) ≤ #(missing p (G₀ ∪ ed e τ))) ≤ binLe γ τ β := by
  classical
  refine prU_le_of_sum_le (binLe_nonneg h0.le h1.le _ _) (le_trans
    (Finset.sum_le_sum fun e _ => ind_mono fun h t ht => ?_)
    (process (Φ := fun G => R d (Fintype.card V) - rk p G)
      (W := fun G => γ * Fintype.card (Prs V) ≤ #(missing p G)) h0 h1 (fun G x => ?_)
      (fun G hG => ⟨univ.filter fun e => e.1 ∈ missing p G, ?_, fun x hx => ?_⟩) τ G₀ β
      (by omega)))
  · exact h.trans (Nat.cast_le.2 (card_le_card (missing_anti p
      (Set.union_subset_union_right _ (ed_mono e ht.le)))))
  · have := CodegreeRigidity.rk_mono p (Set.subset_union_left (s := G) (t := {x}))
    omega
  · rwa [card_prs _ fun e he h => mem_missing.1 he (by
      rw [row_diag p h]; exact Submodule.zero_mem _)]
  · have h2 := CodegreeRigidity.rk_insert_of_notMem (mem_missing.1 (mem_filter.1 hx).2)
    have h3 : rk p (G ∪ {x.1}) ≤ R d (Fintype.card V) := by
      rw [← rk_univ hp]; exact CodegreeRigidity.rk_mono p (Set.subset_univ _)
    omega

/-! ## Lemma 9 -/

open scoped Classical in
/-- The pairs of different vertices in `E` that meet the complement of `T`. -/
noncomputable def outs (E : Set (Sym2 V)) (T : Finset V) : Finset (Sym2 V) :=
  (outside E T).filter fun e => ¬ e.IsDiag

theorem mem_outs {E : Set (Sym2 V)} {T : Finset V} {e : Sym2 V} :
    e ∈ outs E T ↔ (e ∈ E ∧ e ∉ clq T) ∧ ¬ e.IsDiag := by simp [outs, mem_outside]

theorem outs_mono {E F : Set (Sym2 V)} (h : E ⊆ F) (T : Finset V) : outs E T ⊆ outs F T :=
  fun _ he => mem_outs.2 ⟨⟨h (mem_outs.1 he).1.1, (mem_outs.1 he).1.2⟩, (mem_outs.1 he).2⟩

/-- The set `S_A` has at least `|A| (n - 1) / 2` elements. -/
theorem le_card_outs (T : Finset V) :
    (#Tᶜ : ℝ) * (Fintype.card V - 1) / 2 ≤ #(outs Set.univ T) := by
  classical
  have h1 := sum_incident (outs Set.univ T)
  have h2 : ∑ e ∈ outs Set.univ T, #e.toFinset ≤ 2 * #(outs Set.univ T) := by
    refine (Finset.sum_le_sum fun e _ => card_toFinset_le e).trans_eq ?_
    rw [sum_const, smul_eq_mul, mul_comm]
  have h3 : #Tᶜ * (Fintype.card V - 1) ≤ 2 * #(outs Set.univ T) := by
    refine le_trans ?_ (h1.trans_le h2)
    calc #Tᶜ * (Fintype.card V - 1) = ∑ v ∈ Tᶜ, #((univ.erase v).image fun u => s(v, u)) := by
          rw [Finset.sum_congr rfl fun v _ => by
            rw [card_image_of_injective _ fun a b h => Sym2.congr_right.1 h,
              card_erase_of_mem (mem_univ v), card_univ], sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ Tᶜ, #((outs Set.univ T).filter fun e => v ∈ e) := by
          refine Finset.sum_le_sum fun v hv => card_le_card fun e he => ?_
          obtain ⟨u, hu, rfl⟩ := mem_image.1 he
          refine mem_filter.2 ⟨mem_outs.2 ⟨⟨trivial, fun h =>
            mem_compl.1 hv (CodegreeRigidity.mem_clq.1 h).1⟩, ?_⟩, by simp⟩
          simpa [eq_comm] using hu
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have h4 : (Fintype.card V : ℝ) - 1 ≤ (Fintype.card V - 1 : ℕ) := by
    rw [sub_le_iff_le_add]; exact_mod_cast (show Fintype.card V ≤ Fintype.card V - 1 + 1 by omega)
  have h5 : (#Tᶜ : ℝ) * (Fintype.card V - 1 : ℕ) ≤ 2 * #(outs Set.univ T) := by exact_mod_cast h3
  have h6 : (#Tᶜ : ℝ) * (Fintype.card V - 1) ≤ #Tᶜ * (Fintype.card V - 1 : ℕ) := by gcongr
  linarith

theorem card_prs_eq (V : Type*) [Fintype V] [DecidableEq V] :
    (Fintype.card (Prs V) : ℝ) = Fintype.card V * (Fintype.card V - 1) / 2 := by
  rw [Sym2.card_subtype_not_diag, Nat.cast_choose_two]

/-- The property of Lemma 9: for every `A` with `|A| ≥ α n` and `T = V \ A` the closure of `E ∪ K_T`
contains at least the fraction `ε / 4` of the pairs that meet `A`. -/
def Contr (p : Cfg d V) (α ε : ℝ) (E : Set (Sym2 V)) : Prop :=
  ∀ T : Finset V, α * Fintype.card V ≤ #Tᶜ →
    ε / 4 * #(outs Set.univ T) ≤ #(outs (cls p (clq T ∪ E)) T)

/-- Lemma 9 for one set. -/
theorem contr_one {p : Cfg d V} (hp : IsGen p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {τ : ℕ}
    (hτ : (1 + ε) * (d * Fintype.card V) ≤ τ) (T : Finset V) (hT : 0 < #Tᶜ) :
    ∑ e : Fin τ → Prs V, ind (#(outs (cls p (clq T ∪ ed e τ)) T) < ε / 4 * #(outs Set.univ T)) ≤
      (Fintype.card (Prs V) : ℝ) ^ τ * Real.exp (-(ε ^ 2 / 18 * (d * #Tᶜ))) := by
  classical
  have hn : 0 < Fintype.card V := hT.trans_le (card_le_univ _)
  have hn' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have ha : (0 : ℝ) < #Tᶜ := by exact_mod_cast hT
  have han : (#Tᶜ : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ _
  set γ : ℝ := (1 - ε / 4) * (#Tᶜ / Fintype.card V) with hγ
  have hq : (#Tᶜ : ℝ) / Fintype.card V ≤ 1 := (div_le_one hn').2 han
  have hq0 : 0 < (#Tᶜ : ℝ) / Fintype.card V := div_pos ha hn'
  have h0 : 0 < γ := mul_pos (by linarith) hq0
  have h1 : γ < 1 := by
    calc γ ≤ (1 - ε / 4) * 1 := mul_le_mul_of_nonneg_left hq (by linarith)
      _ < 1 := by linarith
  have hR : R d (Fintype.card V) ≤ rk p (clq T) + d * #Tᶜ := by
    rw [CodegreeRigidity.rk_clq hp]
    refine le_trans (le_of_eq ?_) (R_add_le d #T #Tᶜ)
    rw [card_compl, Nat.add_sub_cancel' (card_le_univ _)]
  have hproc := process (V := V) (Φ := fun G => R d (Fintype.card V) - rk p (clq T ∪ G))
    (W := fun G => (#(outs (cls p (clq T ∪ G)) T) : ℝ) < ε / 4 * #(outs Set.univ T)) h0 h1
    (fun G x => by
      have := CodegreeRigidity.rk_mono p (Set.union_subset_union_right (clq T)
        (Set.subset_union_left (s := G) (t := {x})))
      omega)
    (fun G hG => by
      refine ⟨univ.filter fun e => e.1 ∈ outs Set.univ T \ outs (cls p (clq T ∪ G)) T, ?_,
        fun x hx => ?_⟩
      · rw [card_prs _ fun e he => (mem_outs.1 (mem_sdiff.1 he).1).2,
          card_sdiff_of_subset (outs_mono (Set.subset_univ _) T),
          Nat.cast_sub (card_le_card (outs_mono (Set.subset_univ _) T)), card_prs_eq]
        have h2 := le_card_outs T
        have h3 : γ * ((Fintype.card V : ℝ) * (Fintype.card V - 1) / 2) =
            (1 - ε / 4) * (#Tᶜ * (Fintype.card V - 1) / 2) := by
          rw [hγ]; field_simp
        have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - ε / 4 by linarith)
        rw [h3]
        linarith
      · have hx' := mem_sdiff.1 (mem_filter.1 hx).2
        have h2 : row p x.1 ∉ rs p (clq T ∪ G) := fun h =>
          hx'.2 (mem_outs.2 ⟨⟨h, (mem_outs.1 hx'.1).1.2⟩, x.2⟩)
        have h3 := CodegreeRigidity.rk_insert_of_notMem h2
        rw [Set.union_assoc] at h3
        have h4 : rk p (clq T ∪ (G ∪ {x.1})) ≤ R d (Fintype.card V) := by
          rw [← rk_univ hp]; exact CodegreeRigidity.rk_mono p (Set.subset_univ _)
        omega) τ ∅ (d * #Tᶜ) (by rw [Set.union_empty]; omega)
  refine le_trans (Finset.sum_le_sum fun e _ => ind_mono fun h t ht => ?_) (hproc.trans ?_)
  · rw [Set.empty_union]
    exact lt_of_le_of_lt (Nat.cast_le.2 (card_le_card (outs_mono (cls_mono p
      (Set.union_subset_union_right _ (ed_mono e ht.le))) T))) h
  · refine mul_le_mul_of_nonneg_left ((binLe_le_exp h0.le h1.le (t := ε / 3) (by positivity)
      τ _).trans (Real.exp_le_exp.2 ?_)) (by positivity)
    have h2 : (1 + ε / 2) * (d * #Tᶜ) ≤ γ * τ := by
      calc (1 + ε / 2) * (d * #Tᶜ : ℝ) ≤ (1 - ε / 4) * (1 + ε) * (d * #Tᶜ) := by
            have : 1 + ε / 2 ≤ (1 - ε / 4) * (1 + ε) := by nlinarith
            gcongr
        _ = γ * ((1 + ε) * (d * Fintype.card V)) := by rw [hγ]; field_simp
        _ ≤ γ * τ := by gcongr
    have h3 : 0 ≤ ε / 3 - (ε / 3) ^ 2 / 2 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    have h5 : 0 ≤ ε ^ 2 * (1 - ε / 2) * (d * #Tᶜ : ℝ) := by
      have : 0 ≤ 1 - ε / 2 := by linarith
      positivity
    push_cast
    nlinarith

/-- Lemma 9 with an explicit bound. -/
theorem prU_not_contr_le {p : Cfg d V} (hp : IsGen p) {ε α : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hα : 0 < α) (hn : 0 < Fintype.card V) {τ : ℕ} (hτ : (1 + ε) * (d * Fintype.card V) ≤ τ) :
    prU τ (fun e : Fin τ → Prs V => ¬ Contr p α ε (ed e τ)) ≤
      2 ^ Fintype.card V * Real.exp (-(ε ^ 2 / 18 * (d * (α * Fintype.card V)))) := by
  classical
  have hn' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  refine prU_le_of_sum_le (by positivity) ?_
  set S := univ.filter fun T : Finset V => α * Fintype.card V ≤ #Tᶜ
  have h1 : ∀ e : Fin τ → Prs V, ind (¬ Contr p α ε (ed e τ)) ≤ ∑ T ∈ S,
      ind (#(outs (cls p (clq T ∪ ed e τ)) T) < ε / 4 * #(outs Set.univ T)) := by
    intro e
    by_cases h : Contr p α ε (ed e τ)
    · rw [ind_false (not_not.2 h)]
      exact Finset.sum_nonneg fun _ _ => ind_nonneg _
    · unfold Contr at h
      push Not at h
      obtain ⟨T, hT, hT'⟩ := h
      refine (ind_le_one _).trans ((ind_true hT').symm.le.trans ?_)
      exact Finset.single_le_sum (f := fun T => ind (#(outs (cls p (clq T ∪ ed e τ)) T) <
        ε / 4 * #(outs Set.univ T))) (fun _ _ => ind_nonneg _) (mem_filter.2 ⟨mem_univ _, hT⟩)
  refine (Finset.sum_le_sum fun e _ => h1 e).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun _ => (Fintype.card (Prs V) : ℝ) ^ τ *
    Real.exp (-(ε ^ 2 / 18 * (d * (α * Fintype.card V))))) fun T hT => ?_).trans ?_
  · have hT' := (mem_filter.1 hT).2
    have h2 : 0 < #Tᶜ := by
      have : (0 : ℝ) < #Tᶜ := lt_of_lt_of_le (by positivity) hT'
      exact_mod_cast this
    refine (contr_one hp hε0 hε1 hτ T h2).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity))
    gcongr
  · rw [sum_const, nsmul_eq_mul]
    have h2 : (#S : ℝ) ≤ 2 ^ Fintype.card V := by
      exact_mod_cast (card_le_univ S).trans_eq Fintype.card_finset
    calc _ ≤ (2 : ℝ) ^ Fintype.card V * ((Fintype.card (Prs V) : ℝ) ^ τ *
          Real.exp (-(ε ^ 2 / 18 * (d * (α * Fintype.card V))))) := by gcongr
      _ = _ := by ring

/-- **Lemma 9.** Let `d → ∞`.  With probability tending to 1, after `τ ≥ (1 + ε) d n` random pairs
the closure of the pairs and `K_T` contains, for all `A` with `|A| ≥ α n` and `T = V \ A`, at least
the fraction `ε / 4` of the pairs that meet `A`. -/
theorem lemma_nine {ε α : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hα : 0 < α) {d τ : ℕ → ℕ}
    (hd : Tendsto d atTop atTop) (hτ : ∀ n, (1 + ε) * (d n * n) ≤ τ n)
    {p : (n : ℕ) → Cfg (d n) (Fin n)} (hp : ∀ n, IsGen (p n)) :
    Tendsto (fun n => prU (τ n) fun e : Fin (τ n) → Prs (Fin n) =>
      ¬ Contr (p n) α ε (ed e (τ n))) atTop (𝓝 0) := by
  have hexp : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (Eventually.of_forall fun n => prU_nonneg _ _) ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).comp hd |>.eventually_ge_atTop
    (2 / (ε ^ 2 / 18 * α)), eventually_ge_atTop 1] with n h1 hn
  have h2 := prU_not_contr_le (V := Fin n) (hp n) hε0 hε1 hα (by rwa [Fintype.card_fin])
    (by simpa using hτ n)
  rw [Fintype.card_fin] at h2
  refine h2.trans ?_
  have h3 : (2 : ℝ) ^ n ≤ Real.exp n := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) n
  calc _ ≤ Real.exp n * Real.exp (-(ε ^ 2 / 18 * (d n * (α * n)))) := by gcongr
    _ = Real.exp (n - ε ^ 2 / 18 * (d n * (α * n))) := by rw [← Real.exp_add]; rfl
    _ ≤ _ := by
      refine Real.exp_le_exp.2 ?_
      change _ ≤ ((d n : ℕ) : ℝ) at h1
      rw [div_le_iff₀ (by positivity)] at h1
      have := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) n)
      linarith

/-! ## Lemma 10 -/

/-- If the core of `G` is not almost everything, few sequences of pairs fail to increase it. -/
theorem sum_stage_le {p : Cfg d V} (hp : IsGen p) {ε α : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hn : 128 / ε ≤ Fintype.card V) (G : Set (Sym2 V))
    (hG : Contr p α ε G)
    (hA : α * Fintype.card V ≤ #(vcore (cls p G) ⌈ε / 64 * Fintype.card V⌉₊)ᶜ) (τ : ℕ) :
    ∑ e : Fin τ → Prs V, ind ((1 - ε / 16) * #(vcore (cls p G) ⌈ε / 64 * Fintype.card V⌉₊)ᶜ <
        #(vcore (cls p (G ∪ ed e τ)) ⌈ε / 64 * Fintype.card V⌉₊)ᶜ) ≤
      (Fintype.card (Prs V) : ℝ) ^ τ * binLe (ε * α / 16) τ ⌊64 / ε * (d : ℝ) ^ 2⌋₊ := by
  classical
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hεn : 2 ≤ ε / 64 * n := by
    rw [div_le_iff₀ hε0] at hn; linarith
  set s := ⌈ε / 64 * n⌉₊ with hs
  have hs1 : ε / 64 * n ≤ s := Nat.le_ceil _
  have hs2 : (s : ℝ) < ε / 64 * n + 1 := Nat.ceil_lt_add_one (by linarith)
  have hs0 : 1 ≤ s := by
    have : (0 : ℝ) < s := by linarith
    exact_mod_cast this
  set T := vcore (cls p G) s with hT
  have hsub := rk_union_core_le hp G hs0
  rw [← hT] at hsub
  have hβ : ⌊(d : ℝ) ^ 2 * Fintype.card V / s⌋₊ ≤ ⌊64 / ε * (d : ℝ) ^ 2⌋₊ := by
    refine Nat.floor_le_floor ?_
    rw [div_le_iff₀ (by linarith)]
    calc (d : ℝ) ^ 2 * Fintype.card V = 64 / ε * (d : ℝ) ^ 2 * (ε / 64 * n) := by
          rw [hndef]; field_simp
      _ ≤ _ := by gcongr
  have hγ0 : 0 < ε * α / 16 := by positivity
  have hγ1 : ε * α / 16 < 1 := by nlinarith
  refine le_trans (Finset.sum_le_sum fun e _ => ind_mono fun h t ht => ?_)
    (process (Φ := fun H => rk p (H ∪ clq T) - rk p H)
      (W := fun H => ε * α / 16 * Fintype.card (Prs V) ≤
        #((outs (cls p (H ∪ clq T)) T) \ (outs (cls p H) T))) hγ0 hγ1 (fun H x => ?_)
      (fun H hH => ⟨univ.filter fun e => e.1 ∈ (outs (cls p (H ∪ clq T)) T) \ (outs (cls p H) T),
        ?_, fun x hx => ?_⟩) τ G _ (by omega))
  · -- a failure means that the closures stay far apart
    by_contra hc
    rw [not_le] at hc
    refine absurd h (not_lt.2 ?_)
    set H := G ∪ ed e t
    have hGH : cls p G ⊆ cls p H := cls_mono p Set.subset_union_left
    have h1 : #(outs (cls p (clq T ∪ G)) T) ≤ #(outs (cls p H) T) +
        #((outs (cls p (H ∪ clq T)) T) \ (outs (cls p H) T)) := by
      have h2 : outs (cls p (clq T ∪ G)) T ⊆ outs (cls p (H ∪ clq T)) T :=
        outs_mono (cls_mono p (Set.union_subset Set.subset_union_right
          (Set.subset_union_left.trans Set.subset_union_left))) T
      have h3 := card_le_card h2
      have h4 := card_le_card_sdiff_add_card (t := outs (cls p H) T)
        (s := outs (cls p (H ∪ clq T)) T)
      omega
    have h1' : (#(outs (cls p (clq T ∪ G)) T) : ℝ) ≤ #(outs (cls p H) T) +
        #((outs (cls p (H ∪ clq T)) T) \ (outs (cls p H) T)) := by exact_mod_cast h1
    have h2 := hG T hA
    have h3 := le_card_outs T
    have h4 : (#(outs (cls p H) T) : ℝ) ≤ #(outside (cls p H) T) :=
      Nat.cast_le.2 (card_le_card (filter_subset _ _))
    have h5 := card_outside_core_le hGH s
    rw [← hT, ← hndef] at h5
    rw [← hndef] at h3
    rw [card_prs_eq, ← hndef] at hc
    have hn1 : 0 ≤ n - 1 := by nlinarith
    have h6 : ε * α / 16 * (n * (n - 1) / 2) ≤ ε / 32 * (#Tᶜ * (n - 1)) := by
      calc _ = ε / 32 * (α * n * (n - 1)) := by ring
        _ ≤ _ := by gcongr
    have h7 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ ε / 4 by positivity)
    set a : ℝ := (#Tᶜ : ℝ) with ha
    set a' : ℝ := (#(vcore (cls p H) s)ᶜ : ℝ) with ha'
    have ha0 : 0 ≤ a := Nat.cast_nonneg _
    have haa : a' ≤ a :=
      Nat.cast_le.2 (card_le_card (compl_subset_compl.2 (core_mono hGH s)))
    have h8 : (s : ℝ) * a' ≤ (ε / 64 * n + 1) * a := by gcongr
    have h9 : 2 * a ≤ ε / 64 * n * a := by gcongr
    have h10 : ε * a ≤ a := mul_le_of_le_one_left ha0 hε1
    have h11 : a' ≤ (1 - ε / 16) * a := by
      refine le_of_mul_le_mul_right ?_ hn0
      linarith
    refine le_trans (Nat.cast_le.2 (card_le_card (compl_subset_compl.2 (core_mono (cls_mono p
      (Set.union_subset_union_right _ (ed_mono e ht.le))) s)))) h11
  · have h1 := CodegreeRigidity.rk_submod p (H ∪ clq T) (H ∪ {x})
    have h2 := CodegreeRigidity.rk_mono p (Set.subset_inter
      (Set.subset_union_left (s := H) (t := clq T)) (Set.subset_union_left (s := H) (t := {x})))
    have h3 : H ∪ clq T ∪ (H ∪ {x}) = H ∪ {x} ∪ clq T := by
      ext y; simp only [Set.mem_union]; tauto
    rw [h3] at h1
    omega
  · rwa [card_prs _ fun e he => (mem_outs.1 (mem_sdiff.1 he).1).2]
  · have hx' := mem_sdiff.1 (mem_filter.1 hx).2
    have hx1 := (mem_outs.1 hx'.1).1
    have h1 := CodegreeRigidity.rk_insert_of_notMem (p := p) (E := H) (e := x.1) fun h =>
      hx'.2 (mem_outs.2 ⟨⟨h, hx1.2⟩, x.2⟩)
    have h2 := CodegreeRigidity.rk_insert_of_mem (p := p) (E := H ∪ clq T) (e := x.1) hx1.1
    have h3 : H ∪ clq T ∪ {x.1} = H ∪ {x.1} ∪ clq T := by
      ext y; simp only [Set.mem_union]; tauto
    rw [h3] at h2
    have h4 := CodegreeRigidity.rk_mono p (Set.subset_union_left (s := H ∪ {x.1}) (t := clq T))
    omega

theorem ed_append {t₀ τ : ℕ} (u : Fin t₀ → Prs V) (v : Fin τ → Prs V) :
    ed (Fin.append u v) t₀ = ed u t₀ ∧ ed (Fin.append u v) (t₀ + τ) = ed u t₀ ∪ ed v τ := by
  constructor
  · ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i, hi⟩, hi, ?_⟩
      rw [← Fin.append_left u v ⟨i, hi⟩]; rfl
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Fin.castAdd τ i, hi, by rw [Fin.append_left]⟩
  · ext x
    constructor
    · rintro ⟨i, -, rfl⟩
      induction i using Fin.addCases with
      | left i => exact Or.inl ⟨i, i.2, by rw [Fin.append_left]⟩
      | right i => exact Or.inr ⟨i, i.2, by rw [Fin.append_right]⟩
    · rintro (⟨i, -, rfl⟩ | ⟨i, -, rfl⟩)
      · exact ⟨Fin.castAdd τ i, (Fin.castAdd τ i).2, by rw [Fin.append_left]⟩
      · exact ⟨Fin.natAdd t₀ i, (Fin.natAdd t₀ i).2, by rw [Fin.append_right]⟩

/-- Lemma 10 with an explicit bound. -/
theorem prU_stage_le {p : Cfg d V} (hp : IsGen p) {ε α : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hn : 128 / ε ≤ Fintype.card V) (t₀ τ : ℕ) :
    prU (t₀ + τ) (fun e : Fin (t₀ + τ) → Prs V =>
      ¬ (#(vcore (cls p (ed e t₀)) ⌈ε / 64 * Fintype.card V⌉₊)ᶜ < α * Fintype.card V ∨
        #(vcore (cls p (ed e (t₀ + τ))) ⌈ε / 64 * Fintype.card V⌉₊)ᶜ ≤
          (1 - ε / 16) * #(vcore (cls p (ed e t₀)) ⌈ε / 64 * Fintype.card V⌉₊)ᶜ)) ≤
      prU t₀ (fun e : Fin t₀ → Prs V => ¬ Contr p α ε (ed e t₀)) +
        binLe (ε * α / 16) τ ⌊64 / ε * (d : ℝ) ^ 2⌋₊ := by
  classical
  set N := (Fintype.card (Prs V) : ℝ) with hN
  have hB : 0 ≤ binLe (ε * α / 16) τ ⌊64 / ε * (d : ℝ) ^ 2⌋₊ :=
    binLe_nonneg (by positivity) (by nlinarith) _ _
  refine prU_le_of_sum_le (add_nonneg (prU_nonneg _ _) hB) ?_
  rw [← (Fin.appendEquiv t₀ τ).sum_comp, Fintype.sum_prod_type]
  have h1 : ∀ u : Fin t₀ → Prs V, ∑ v : Fin τ → Prs V,
      ind (¬ (#(vcore (cls p (ed (Fin.append u v) t₀)) ⌈ε / 64 * Fintype.card V⌉₊)ᶜ <
        α * Fintype.card V ∨
        #(vcore (cls p (ed (Fin.append u v) (t₀ + τ))) ⌈ε / 64 * Fintype.card V⌉₊)ᶜ ≤
          (1 - ε / 16) *
            #(vcore (cls p (ed (Fin.append u v) t₀)) ⌈ε / 64 * Fintype.card V⌉₊)ᶜ)) ≤
      N ^ τ * ind (¬ Contr p α ε (ed u t₀)) +
        N ^ τ * binLe (ε * α / 16) τ ⌊64 / ε * (d : ℝ) ^ 2⌋₊ := by
    intro u
    have h2 : 0 ≤ N ^ τ * binLe (ε * α / 16) τ ⌊64 / ε * (d : ℝ) ^ 2⌋₊ :=
      mul_nonneg (by positivity) hB
    simp only [(ed_append u _).1, (ed_append u _).2]
    by_cases hG : Contr p α ε (ed u t₀)
    · rw [ind_false (not_not.2 hG), mul_zero, zero_add]
      by_cases hA : α * Fintype.card V ≤
          #(vcore (cls p (ed u t₀)) ⌈ε / 64 * Fintype.card V⌉₊)ᶜ
      · refine (Finset.sum_le_sum fun v _ => ind_mono fun h => ?_).trans
          (sum_stage_le hp hε0 hε1 hα0 hα1 hn _ hG hA τ)
        exact not_le.1 fun h' => h (Or.inr h')
      · exact (Finset.sum_nonpos fun v _ =>
          (ind_false fun h => h (Or.inl (not_le.1 hA))).le).trans h2
    · rw [ind_true hG, mul_one]
      refine le_trans ?_ (le_add_of_nonneg_right h2)
      refine (Finset.sum_le_sum fun v _ => ind_le_one _).trans_eq ?_
      rw [sum_const, card_univ, nsmul_eq_mul, mul_one, card_seq]
  refine (Finset.sum_le_sum fun u _ => h1 u).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_const, card_univ, nsmul_eq_mul, card_seq,
    mul_add, pow_add]
  refine add_le_add (le_of_eq ?_) (le_of_eq (by ring))
  unfold prU
  rw [card_seq]
  rcases (pow_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (Prs V))) t₀).eq_or_lt with h | h
  · have h2 : ∑ u : Fin t₀ → Prs V, ind (¬ Contr p α ε (ed u t₀)) = 0 := by
      rw [← card_seq, eq_comm, Nat.cast_eq_zero, Fintype.card_eq_zero_iff] at h
      exact Finset.sum_of_isEmpty _
    rw [h2]; simp
  · rw [← hN] at h ⊢
    field_simp

/-- **Lemma 10.** Let `d → ∞` and `d / n → 0`, let `A_t` be the complement of the core of the closure
of the first `t` random pairs, where every vertex of the core has at least `ε n / 64` neighbours in
the core.  If `t₀ ≥ (1 + ε) d n` and `τ ≥ η d n`, then with probability tending to 1
`|A_{t₀}| < α n` or `|A_{t₀ + τ}| ≤ (1 - ε / 16) |A_{t₀}|`. -/
theorem lemma_ten {ε α η : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hα0 : 0 < α) (hα1 : α ≤ 1) (hη : 0 < η)
    {d t₀ τ : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (hdn : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 0))
    (ht₀ : ∀ n, (1 + ε) * (d n * n) ≤ t₀ n) (hτ : ∀ n, η * (d n * n) ≤ τ n)
    {p : (n : ℕ) → Cfg (d n) (Fin n)} (hp : ∀ n, IsGen (p n)) :
    Tendsto (fun n => prU (t₀ n + τ n) fun e : Fin (t₀ n + τ n) → Prs (Fin n) =>
      ¬ (#(vcore (cls (p n) (ed e (t₀ n))) ⌈ε / 64 * n⌉₊)ᶜ < α * n ∨
        #(vcore (cls (p n) (ed e (t₀ n + τ n))) ⌈ε / 64 * n⌉₊)ᶜ ≤
          (1 - ε / 16) * #(vcore (cls (p n) (ed e (t₀ n))) ⌈ε / 64 * n⌉₊)ᶜ)) atTop (𝓝 0) := by
  obtain ⟨c, hc⟩ : ∃ c, c = ε * α / 16 * η / 4 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have h1 := lemma_nine hε0 hε1 hα0 hd ht₀ hp
  have h2 : Tendsto (fun n : ℕ => Real.exp (-(c * n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc0)
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (Eventually.of_forall fun n => prU_nonneg _ _) ?_
  filter_upwards [hdn.eventually (gt_mem_nhds (show 0 < c * (ε / 64) by positivity)),
    hd.eventually_ge_atTop 1, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      (128 / ε)] with n h4 h5 h6
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) h6
  have h7 := prU_stage_le (V := Fin n) (hp n) hε0 hε1 hα0 hα1 (by rwa [Fintype.card_fin])
    (t₀ n) (τ n)
  rw [Fintype.card_fin] at h7
  refine h7.trans (add_le_add_right ?_ _)
  refine (binLe_le_exp (t := 1) (by positivity) (by nlinarith) zero_le_one _ _).trans
    (Real.exp_le_exp.2 ?_)
  have h8 : (⌊64 / ε * (d n : ℝ) ^ 2⌋₊ : ℝ) ≤ c * (d n * n) := by
    refine (Nat.floor_le (by positivity)).trans ?_
    rw [div_lt_iff₀ hn0] at h4
    calc 64 / ε * (d n : ℝ) ^ 2 = 64 / ε * (d n * d n) := by ring
      _ ≤ 64 / ε * (d n * (c * (ε / 64) * n)) := by gcongr
      _ = _ := by field_simp
  have h9 : 4 * (c * (d n * n)) ≤ ε * α / 16 * τ n := by
    calc 4 * (c * (d n * n)) = ε * α / 16 * (η * (d n * n)) := by rw [hc]; ring
      _ ≤ _ := by gcongr; exact hτ n
  have h10 : c * n ≤ c * (d n * n) := by
    have : (1 : ℝ) ≤ d n := by exact_mod_cast h5
    have := le_mul_of_one_le_left hn0.le this
    gcongr
  linarith

end RandomGraphRigidity
