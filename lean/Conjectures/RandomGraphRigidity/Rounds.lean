import Conjectures.RandomGraphRigidity.Core
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Random rounds in the sparse case (Lemmas 9 and 10 and Step 3)

The text adds independent uniformly random pairs one by one.  Here the random graph is the union of
independent binomial random sets: a first one with density `q`, then `J` rounds with density `η`,
and a last one with density `η'`.  For Lemmas 9 and 10 with uniformly random pairs see `Process`.
-/

open Finset

namespace RandomGraphRigidity

open CodegreeRigidity (Cfg IsGen row rk rs R clq)

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The closure of a set of pairs. -/
def cls (p : Cfg d V) (E : Set (Sym2 V)) : Set (Sym2 V) := {e | row p e ∈ rs p E}

theorem cls_mono (p : Cfg d V) {E F : Set (Sym2 V)} (h : E ⊆ F) : cls p E ⊆ cls p F :=
  fun _ he => CodegreeRigidity.rs_mono p h he

theorem outside_mono {E F : Set (Sym2 V)} (h : E ⊆ F) (T : Finset V) : outside E T ⊆ outside F T :=
  fun _ he => mem_outside.2 ⟨h (mem_outside.1 he).1, (mem_outside.1 he).2⟩

theorem mul_log_le {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    x * Real.log (1 / x) ≤ (1 - x ^ 2) / 2 := by
  have h0 : 0 ≤ Real.log (1 / x) := Real.log_nonneg (by rw [le_div_iff₀ hx]; linarith)
  have h1 := Real.self_le_sinh_iff.2 h0
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv] at h1
  calc x * Real.log (1 / x) ≤ x * ((x⁻¹ - x) / 2) := by
        rw [one_div]; gcongr
    _ = _ := by field_simp

/-- The binomial form of Lemma 9, for one set `T`. -/
theorem Pr_contracted_le {q ε : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    {p : Cfg d V} (hp : IsGen p) (T : Finset V)
    (hd : (d : ℝ) * #Tᶜ ≤ (1 - ε) * (q * #(outside Set.univ T))) :
    Pr q (fun Q : Finset (Sym2 V) =>
      (#(outside (cls p (clq T ∪ Q)) T) : ℝ) < ε ^ 2 / 4 * #(outside Set.univ T)) ≤
      Real.exp (-(ε ^ 2 / 4 * (q * #(outside Set.univ T)))) := by
  classical
  have hb : rk p (clq T ∪ Set.univ) ≤ rk p (clq T) + d * #Tᶜ := by
    rw [Set.union_univ, rk_univ hp, CodegreeRigidity.rk_clq hp]
    refine le_trans (le_of_eq ?_) (R_add_le d #T #Tᶜ)
    rw [card_compl, Nat.add_sub_cancel' (card_le_univ _)]
  refine le_trans (Pr_mono h0 h1 fun Q hQ X hX => ?_) ((Pr_gap_le h0 h1 p (clq T) Set.univ
    (outside Set.univ T) (fun e he => ?_) hb ((1 - ε ^ 2 / 4) * #(outside Set.univ T))
    (x := 1 - ε) (by linarith) (by linarith)).trans ?_)
  · have h2 : outside Set.univ T ⊆ outside (cls p (clq T ∪ Q)) T ∪ gap p (clq T ∪ X) Set.univ := by
      intro e he
      by_cases h : e ∈ cls p (clq T ∪ Q)
      · exact mem_union_left _ (mem_outside.2 ⟨h, (mem_outside.1 he).2⟩)
      · refine mem_union_right _ (mem_gap.2 ⟨CodegreeRigidity.row_mem (Or.inr trivial), fun h' =>
          h (cls_mono p (Set.union_subset_union_right _ (coe_subset.2 hX)) h')⟩)
    have h3 : (#(outside Set.univ T) : ℝ) ≤ #(outside (cls p (clq T ∪ Q)) T) +
        #(gap p (clq T ∪ X) Set.univ) := by
      exact_mod_cast (card_le_card h2).trans (card_union_le _ _)
    linarith
  · refine CodegreeRigidity.row_mem ?_
    by_contra h
    exact he (mem_outside.2 ⟨trivial, h⟩)
  · rw [Real.exp_le_exp]
    push_cast
    set μ := q * (#(outside Set.univ T) : ℝ) with hμ
    have hμ0 : 0 ≤ μ := by positivity
    have h2 := mul_log_le (x := 1 - ε) (by linarith) (by linarith)
    have h3 : 0 ≤ Real.log (1 / (1 - ε)) :=
      Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
    have h4 : (d : ℝ) * #Tᶜ * Real.log (1 / (1 - ε)) ≤ μ * ((1 - (1 - ε) ^ 2) / 2) := by
      calc _ ≤ (1 - ε) * μ * Real.log (1 / (1 - ε)) := by gcongr
        _ = μ * ((1 - ε) * Real.log (1 / (1 - ε))) := by ring
        _ ≤ _ := by gcongr
    have h5 : (1 - ε) * q * (#(outside Set.univ T) : ℝ) = (1 - ε) * μ := by rw [hμ]; ring
    have h6 : q * ((1 - ε ^ 2 / 4) * (#(outside Set.univ T) : ℝ)) = (1 - ε ^ 2 / 4) * μ := by
      rw [hμ]; ring
    rw [h5, h6]
    linarith

/-- The property in the binomial form of Lemma 9: for every `T` with `|V \ T| ≥ α n` the closure of
`E ∪ K_T` contains at least the fraction `ε ^ 2 / 4` of the pairs that are not contained in `T`. -/
def Contracted (p : Cfg d V) (α ε : ℝ) (E : Set (Sym2 V)) : Prop :=
  ∀ T : Finset V, α * Fintype.card V ≤ #Tᶜ →
    ε ^ 2 / 4 * #(outside Set.univ T) ≤ #(outside (cls p (clq T ∪ E)) T)

theorem Contracted.mono {p : Cfg d V} {α ε : ℝ} {E F : Set (Sym2 V)} (h : Contracted p α ε E)
    (hEF : E ⊆ F) : Contracted p α ε F := fun T hT =>
  (h T hT).trans (Nat.cast_le.2 (card_le_card
    (outside_mono (cls_mono p (Set.union_subset_union_right _ hEF)) T)))

theorem le_card_outside' (T : Finset V) :
    (#Tᶜ : ℝ) * Fintype.card V / 2 ≤ #(outside Set.univ T) := by
  have : (#Tᶜ : ℝ) * Fintype.card V ≤ 2 * #(outside Set.univ T) := by
    exact_mod_cast le_card_outside T
  linarith

/-- The binomial form of Lemma 9. -/
theorem Pr_not_contracted_le {q ε α : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    {p : Cfg d V} (hp : IsGen p) (hd : (d : ℝ) ≤ (1 - ε) * (q * Fintype.card V / 2)) :
    Pr q (fun Q : Finset (Sym2 V) => ¬ Contracted p α ε Q) ≤
      2 ^ Fintype.card V * Real.exp (-(ε ^ 2 / 8 * (q * α * (Fintype.card V : ℝ) ^ 2))) := by
  classical
  have h2 : ∀ T ∈ univ.filter (fun T : Finset V => α * Fintype.card V ≤ #Tᶜ),
      Pr q (fun Q : Finset (Sym2 V) =>
        (#(outside (cls p (clq T ∪ Q)) T) : ℝ) < ε ^ 2 / 4 * #(outside Set.univ T)) ≤
      Real.exp (-(ε ^ 2 / 8 * (q * α * (Fintype.card V : ℝ) ^ 2))) := by
    intro T hT
    have hT' := (mem_filter.1 hT).2
    have h3 := le_card_outside' T
    refine (Pr_contracted_le h0 h1 hε0 hε1 hp T ?_).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
    · calc (d : ℝ) * #Tᶜ ≤ (1 - ε) * (q * Fintype.card V / 2) * #Tᶜ := by gcongr
        _ = (1 - ε) * (q * (#Tᶜ * Fintype.card V / 2)) := by ring
        _ ≤ _ := by
          have : 0 ≤ 1 - ε := by linarith
          gcongr
    · calc ε ^ 2 / 8 * (q * α * (Fintype.card V : ℝ) ^ 2) =
            ε ^ 2 / 4 * (q * (α * Fintype.card V * Fintype.card V / 2)) := by ring
        _ ≤ ε ^ 2 / 4 * (q * (#Tᶜ * Fintype.card V / 2)) := by gcongr
        _ ≤ _ := by gcongr
  refine le_trans (Pr_mono h0 h1 fun Q hQ => ?_) ((Pr_exists_le h0 h1 _ _).trans
    ((Finset.sum_le_sum h2).trans ?_))
  · unfold Contracted at hQ
    push Not at hQ
    obtain ⟨T, hT, hT'⟩ := hQ
    exact ⟨T, mem_filter.2 ⟨mem_univ _, hT⟩, hT'⟩
  · rw [sum_const, nsmul_eq_mul]
    gcongr
    have : #(univ.filter fun T : Finset V => α * Fintype.card V ≤ #Tᶜ) ≤ 2 ^ Fintype.card V :=
      (card_le_univ _).trans_eq (Fintype.card_finset)
    exact_mod_cast this

/-- Completing the core of a closure increases the rank by a small number only. -/
theorem rk_union_core_le {p : Cfg d V} (hp : IsGen p) (G : Set (Sym2 V)) {s : ℕ} (hs : 1 ≤ s) :
    rk p (G ∪ clq (vcore (cls p G) s)) ≤ rk p G + ⌊(d : ℝ) ^ 2 * Fintype.card V / s⌋₊ := by
  set T := vcore (cls p G) s
  have h2 := rk_core hp G hs
  have h3 := CodegreeRigidity.rk_submod p (cls p G) (clq T)
  have h4 := rk_closure p G
  have h5 : rk p (G ∪ clq T) ≤ rk p (cls p G ∪ clq T) := CodegreeRigidity.rk_mono p
    (Set.union_subset_union_left _ fun e he => CodegreeRigidity.row_mem he)
  rw [CodegreeRigidity.rk_clq hp] at h3
  change rk p (cls p G) = _ at h4
  change ((R d #T : ℕ) : ℝ) ≤ rk p (cls p G ∩ clq T) + _ at h2
  have h6 : R d #T ≤ rk p (cls p G ∩ clq T) + ⌊(d : ℝ) ^ 2 * Fintype.card V / s⌋₊ := by
    by_contra hc
    have h7 : (rk p (cls p G ∩ clq T) : ℝ) + ⌊(d : ℝ) ^ 2 * Fintype.card V / s⌋₊ + 1 ≤ R d #T := by
      exact_mod_cast not_le.1 hc
    linarith [Nat.lt_floor_add_one ((d : ℝ) ^ 2 * Fintype.card V / s)]
  omega

/-- The binomial form of Lemma 10. If the core of the closure of `G` is not almost everything, then
a random round increases it. -/
theorem Pr_stage_le {η ε α : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (hε0 : 0 < ε) {p : Cfg d V}
    (hp : IsGen p) (hn : 0 < Fintype.card V) {s : ℕ} (hs : 1 ≤ s)
    (hsn : (s : ℝ) ≤ ε ^ 2 / 32 * Fintype.card V) (G : Set (Sym2 V)) (hG : Contracted p α ε G)
    (hα : α * Fintype.card V ≤ #(vcore (cls p G) s)ᶜ) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    Pr η (fun Q : Finset (Sym2 V) =>
      (1 - ε ^ 2 / 32) * #(vcore (cls p G) s)ᶜ < #(vcore (cls p (G ∪ Q)) s)ᶜ) ≤
      Real.exp (⌊(d : ℝ) ^ 2 * Fintype.card V / s⌋₊ * Real.log (1 / x) +
        x * η * Fintype.card (Sym2 V) - η * (ε ^ 2 / 16 * α * (Fintype.card V : ℝ) ^ 2)) := by
  classical
  set T := vcore (cls p G) s with hT
  have hb := rk_union_core_le hp G hs
  refine le_trans (Pr_mono h0 h1 fun Q hQ X hX => ?_) (Pr_gap_le h0 h1 p G (clq T) univ
    (fun e he => absurd (mem_univ e) he) hb _ hx hx1)
  by_contra hc
  rw [not_le] at hc
  refine absurd hQ (not_lt.2 ?_)
  have hGX : cls p G ⊆ cls p (G ∪ X) := cls_mono p Set.subset_union_left
  have h2 : outside (cls p (clq T ∪ G)) T ⊆ outside (cls p (G ∪ X)) T ∪ gap p (G ∪ X) (clq T) := by
    intro e he
    obtain ⟨he1, he2⟩ := mem_outside.1 he
    by_cases h : e ∈ cls p (G ∪ X)
    · exact mem_union_left _ (mem_outside.2 ⟨h, he2⟩)
    · refine mem_union_right _ (mem_gap.2 ⟨CodegreeRigidity.rs_mono p ?_ he1, h⟩)
      rintro f (hf | hf)
      · exact Or.inr hf
      · exact Or.inl (Or.inl hf)
  have h3 : (#(outside (cls p (clq T ∪ G)) T) : ℝ) ≤ #(outside (cls p (G ∪ X)) T) +
      #(gap p (G ∪ X) (clq T)) := by
    exact_mod_cast (card_le_card h2).trans (card_union_le _ _)
  have h4 := hG T hα
  have h5 := le_card_outside' T
  have h6 : ε ^ 2 / 16 * #Tᶜ * Fintype.card V ≤ #(outside (cls p (G ∪ X)) T) := by
    have h7 : ε ^ 2 / 16 * α * (Fintype.card V : ℝ) ^ 2 ≤ ε ^ 2 / 16 * #Tᶜ * Fintype.card V := by
      calc _ = ε ^ 2 / 16 * (α * Fintype.card V) * Fintype.card V := by ring
        _ ≤ _ := by gcongr
    have h8 : ε ^ 2 / 4 * (#Tᶜ * Fintype.card V / 2) ≤ ε ^ 2 / 4 * #(outside Set.univ T) := by
      gcongr
    linarith
  have h7 := core_grows hGX hn (s := s) (ρ := ε ^ 2 / 16) (by linarith) h6
  have h8 : (#(vcore (cls p (G ∪ Q)) s)ᶜ : ℝ) ≤ #(vcore (cls p (G ∪ X)) s)ᶜ :=
    Nat.cast_le.2 (card_le_card (compl_subset_compl.2 (core_mono (cls_mono p
      (Set.union_subset_union_right _ (coe_subset.2 hX))) s)))
  have h9 : ε ^ 2 / 16 / 2 = ε ^ 2 / 32 := by ring
  rw [h9] at h7
  exact h8.trans h7

/-- Lemma 10 is applied in `j` successive rounds. -/
theorem Pr_rounds_le {q η ε α : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (hε1 : ε < 1) (hε0 : 0 < ε) (p : Cfg d V) (s : ℕ) {e₁ e₂ : ℝ} (he₂ : 0 ≤ e₂)
    (h9 : Pr q (fun Q : Finset (Sym2 V) => ¬ Contracted p α ε Q) ≤ e₁)
    (h10 : ∀ G : Finset (Sym2 V), Contracted p α ε G →
      α * Fintype.card V ≤ #(vcore (cls p G) s)ᶜ →
      Pr η (fun Q : Finset (Sym2 V) => (1 - ε ^ 2 / 32) * #(vcore (cls p G) s)ᶜ <
        #(vcore (cls p (G ∪ Q)) s)ᶜ) ≤ e₂) (j : ℕ) :
    Pr (1 - (1 - q) * (1 - η) ^ j) (fun G : Finset (Sym2 V) => ¬ Contracted p α ε G ∨
      (α * Fintype.card V ≤ #(vcore (cls p G) s)ᶜ ∧
        (1 - ε ^ 2 / 32) ^ j * Fintype.card V < #(vcore (cls p G) s)ᶜ)) ≤ e₁ + j * e₂ := by
  have hc0 : 0 ≤ 1 - ε ^ 2 / 32 := by nlinarith
  induction j with
  | zero =>
    rw [pow_zero, mul_one, sub_sub_cancel, Nat.cast_zero, zero_mul, add_zero]
    refine (Pr_mono hq0 hq1 fun G hG => ?_).trans h9
    refine hG.resolve_right fun h => absurd h.2 (not_lt.2 ?_)
    rw [pow_zero, one_mul]
    exact Nat.cast_le.2 (card_le_univ _)
  | succ j ih =>
    have hj0 : 0 ≤ (1 - q) * (1 - η) ^ j := mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
    have hj1 : (1 - q) * (1 - η) ^ j ≤ 1 :=
      (mul_le_of_le_one_right (by linarith)
        (pow_le_one₀ (by linarith) (by linarith))).trans (by linarith)
    have hr : 1 - (1 - (1 - q) * (1 - η) ^ (j + 1)) =
        (1 - (1 - (1 - q) * (1 - η) ^ j)) * (1 - η) := by ring
    unfold Pr at ih ⊢
    rw [← Ex_union hr]
    refine le_trans ?_ ((add_le_add_left ih e₂).trans_eq (by push_cast; ring))
    rw [← Ex_const (α := Sym2 V) (1 - (1 - q) * (1 - η) ^ j) e₂, ← Ex_add]
    refine Ex_mono (by linarith) (by linarith) fun G => ?_
    by_cases hG : ¬ Contracted p α ε G ∨ (α * Fintype.card V ≤ #(vcore (cls p G) s)ᶜ ∧
        (1 - ε ^ 2 / 32) ^ j * Fintype.card V < #(vcore (cls p G) s)ᶜ)
    · rw [ind_true hG]
      exact (Pr_le_one h0 h1 _).trans (le_add_of_nonneg_right he₂)
    · rw [ind_false hG, zero_add]
      push Not at hG
      obtain ⟨hG1, hG2⟩ := hG
      have hanti : ∀ Q : Finset (Sym2 V), (#(vcore (cls p ((G ∪ Q : Finset _) : Set (Sym2 V))) s)ᶜ :
          ℝ) ≤ #(vcore (cls p G) s)ᶜ := fun Q =>
        Nat.cast_le.2 (card_le_card (compl_subset_compl.2 (core_mono (cls_mono p
          (coe_subset.2 subset_union_left)) s)))
      by_cases hα : α * Fintype.card V ≤ #(vcore (cls p G) s)ᶜ
      · refine le_trans (Pr_mono h0 h1 fun Q hQ => ?_) (h10 G hG1 hα)
        rcases hQ with hQ | ⟨-, hQ⟩
        · exact absurd (hG1.mono (coe_subset.2 subset_union_left)) hQ
        · rw [coe_union] at hQ
          refine lt_of_le_of_lt ?_ hQ
          calc _ ≤ (1 - ε ^ 2 / 32) * ((1 - ε ^ 2 / 32) ^ j * Fintype.card V) := by
                gcongr; exact hG2 hα
            _ = _ := by ring
      · refine le_trans (Pr_mono h0 h1 (B := fun _ => False) fun Q hQ => ?_) ?_
        · rcases hQ with hQ | ⟨hQ, -⟩
          · exact hQ (hG1.mono (coe_subset.2 subset_union_left))
          · exact hα (hQ.trans (hanti Q))
        · refine (Ex_const η (ind False)).trans_le ?_
          rw [ind_false not_false]
          exact he₂

/-- The rank after the rounds. -/
theorem rk_after_rounds {p : Cfg d V} (hp : IsGen p) {α : ℝ} {s : ℕ} (hs : 1 ≤ s)
    (G : Set (Sym2 V)) (h : (#(vcore (cls p G) s)ᶜ : ℝ) ≤ α * Fintype.card V) :
    R d (Fintype.card V) ≤ rk p G + ⌊d * (α * Fintype.card V) +
      (d : ℝ) ^ 2 * Fintype.card V / s⌋₊ := by
  classical
  set T := vcore (cls p G) s
  have h1 := R_add_le d #T #Tᶜ
  rw [card_compl, Nat.add_sub_cancel' (card_le_univ _), ← card_compl] at h1
  have h1' : ((R d (Fintype.card V) : ℕ) : ℝ) ≤ (R d #T : ℕ) + d * #Tᶜ := by exact_mod_cast h1
  have h2 : ((R d #T : ℕ) : ℝ) ≤ rk p (cls p G ∩ clq T) + (d : ℝ) ^ 2 * Fintype.card V / s :=
    rk_core hp G hs
  have h3 : rk p (cls p G ∩ clq T) ≤ rk p G :=
    (CodegreeRigidity.rk_mono p Set.inter_subset_left).trans_eq (rk_closure p G)
  have h3' : (rk p (cls p G ∩ clq T) : ℝ) ≤ rk p G := by exact_mod_cast h3
  have h4 : (d : ℝ) * #Tᶜ ≤ d * (α * Fintype.card V) := by gcongr
  by_contra hc
  have h5 : (rk p G : ℝ) + ⌊d * (α * Fintype.card V) + (d : ℝ) ^ 2 * Fintype.card V / s⌋₊ + 1 ≤
      R d (Fintype.card V) := by exact_mod_cast not_le.1 hc
  linarith [Nat.lt_floor_add_one (d * (α * Fintype.card V) + (d : ℝ) ^ 2 * Fintype.card V / s)]

end RandomGraphRigidity
