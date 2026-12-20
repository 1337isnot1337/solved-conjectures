import Conjectures.CliqueFreePackingResourceStep
import Conjectures.CliqueFreePackingRound

/-!
# Testing all rows and columns of one board

The trial uses both the adjustment flags and an individual drop
flag per cell. The latter contributes one read on its board and
only its own weight to the global support estimate.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

variable {I A : Type} {P : ℝ}

private theorem with_drops [Fintype I] {S : Finset I} {J : I → Finset A} {x : I → ℝ}
    (hP : 1 ≤ P) (small : ∀ i, x i ≤ P)
    (count : ∀ a, readsCount S J a ≤ P) (weight : ∀ a, ∑ i, x i * incident (J i) a ≤ P) :
    ∀ a, readsCount S (Adjustment.touching J) a ≤ P ∧
      ∑ i, x i * incident (Adjustment.touching J i) a ≤ P := by
  intro a
  cases a with
  | inl a =>
    simpa only [readsCount,Adjustment.touching,incident,inl_mem_disjSum] using
      And.intro (count a) (weight a)
  | inr j =>
    have h : (S.filter (fun i => j = i)).card ≤ 1 :=
      card_le_one.mpr fun _ hi _ hi' => (mem_filter.mp hi).2.symm.trans (mem_filter.mp hi').2
    simp only [readsCount,Adjustment.touching,incident,inr_mem_disjSum,mem_singleton]
    refine ⟨le_trans (by exact_mod_cast h) hP,?_⟩
    simpa only [mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true] using small j

theorem all_tests {Ω : Type} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ σ, 0 ≤ w σ)
    (X : Finset I) (test : I → Ω → Prop) {C : ℝ}
    {ok : Ω → Prop} [DecidablePred ok] (cover : ∀ σ, (∀ i ∈ X, test i σ) → ok σ)
    (bound : ∀ i ∈ X, prob w (univ.filter fun σ => ¬test i σ) ≤ C) :
    prob w (univ.filter fun σ => ¬ok σ) ≤ X.card*C := by
  refine le_trans (cover_bound hw _ X (fun i => univ.filter fun σ => ¬test i σ)
    (fun _ => C) ?_ bound) (by rw [sum_const,nsmul_eq_mul])
  intro σ h
  have hn := (mem_filter.mp h).2
  by_contra bad
  exact hn (cover σ fun i hi => Classical.byContradiction fun ne =>
    bad ⟨i,hi,mem_filter.mpr ⟨mem_univ _,ne⟩⟩)

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V}
    {x q b : Cell B k V → ℝ} {J : Cell B k V → Finset A}
    {d : Adjustment (Cell B k V) A} {t : B}
    {θ τ p Λ μ U L H C K r u α : ℝ}

private theorem on_board {i : Cell B k V} (hi : i ∈ support D t) : i ∈ support D i.1 := by
  rw [(supported_iff.mp hi).1]
  exact hi

variable [Fintype A] [DecidableEq A] [DecidableEq B] [DecidableEq V]

structure BoardBounds (G : SimpleGraph V) (D : B → Board k V) (t : B)
    (x q : Cell B k V → ℝ) (d : Adjustment (Cell B k V) A) (J : Cell B k V → Finset A)
    (b : Cell B k V → ℝ) (θ τ p Λ μ U L P C : ℝ) : Prop where
  proposals : ProposalBounds G D x q θ τ
  caps : StepCaps G D d x Λ μ C
  trial : Trial d J b U L τ
  hp : 0 < p
  hp' : p ≤ 1
  hμ : 0 < μ
  hΛ : 0 ≤ Λ
  hU : 0 < U
  hL : 0 ≤ L
  hP : 1 ≤ P
  hx : ∀ i, 0 ≤ x i
  small : ∀ i, x i ≤ P
  count : ∀ a, readsCount (support D t) J a ≤ P
  weight : ∀ a, ∑ i, x i * incident (J i) a ≤ P
  rows : ∀ t, ∀ i ∈ (D t).rows, p*(∑ j ∈ resource (support D t) row i, x j) ≤ 2
  cols : ∀ t, ∀ i ∈ (D t).cols, p*(∑ j ∈ resource (support D t) col i, x j) ≤ 2

namespace BoardBounds

variable (h : BoardBounds G D t x q d J b θ τ p Λ μ U L P C)
include h

theorem site {R : Finset (Cell B k V)} {T : Cell B k V → Finset (Cell B k V)}
    (sub : R ⊆ support D t) (other : Other D q θ R T)
    (disj : Set.PairwiseDisjoint (↑R) T) (mass : p*(∑ i ∈ R, x i) ≤ 2) :
    Site G D t R T q x θ τ p μ Λ :=
  ⟨h.proposals,sub,other,disj,h.hp.le,h.hμ.le,h.hΛ,h.hx,
    fun i hi => h.caps.weight i (on_board (sub hi)),h.caps.exposure,mass,
    fun i hi => h.rows i.1 (row i) (supported_iff.mp hi).2.1,
    fun i hi => h.cols i.1 (col i) (supported_iff.mp hi).2.2.1⟩

theorem row_site {a : Fin k} (ha : a ∈ (D t).rows) :
    Site G D t (resource (support D t) row a) (colSet D) q x θ τ p μ Λ := by
  refine h.site (fun _ hi => (resource_iff.mp hi).1) ?_ (distinct_on_row D t a) (h.rows t a ha)
  intro i hi
  have hs := on_board (resource_iff.mp hi).1
  exact ⟨resource_iff.mpr ⟨hs,rfl⟩,fun _ hj => (resource_iff.mp hj).1,h.proposals.col i hs⟩

theorem col_site {a : V} (ha : a ∈ (D t).cols) :
    Site G D t (resource (support D t) col a) (rowSet D) q x θ τ p μ Λ := by
  refine h.site (fun _ hi => (resource_iff.mp hi).1) ?_ (distinct_on_col D t a) (h.cols t a ha)
  intro i hi
  have hs := on_board (resource_iff.mp hi).1
  exact ⟨resource_iff.mpr ⟨hs,rfl⟩,fun _ hj => (resource_iff.mp hj).1,h.proposals.row i hs⟩

theorem nonneg (σ) : 0 ≤ law (Sum.elim (d.probability τ) q) σ :=
  law_nonneg (Sum.rec h.trial.nonneg h.proposals.q_nonneg)
    (Sum.rec h.trial.prob_le fun i => (h.proposals.q_lt i).le) σ

theorem single {R : Finset (Cell B k V)} {T : Cell B k V → Finset (Cell B k V)}
    (s : Site G D t R T q x θ τ p μ Λ) (hK : 0 < K)
    (hH : 0 ≤ H) (hlog : log (K*(16*U*μ)) ≤ H)
    (hr : 0 < r) (hu : 0 ≤ u) (small : (2*θ+τ*Λ)*(2*θ*(2+2*Λ)) ≤ u/32)
    (ha : 0 ≤ α) (h₁ : α*(μ*(p+4)) ≤ 1) (h₂ : α*((2*θ+τ*Λ)*(μ*(p+4))) ≤ 1) :
    prob (law (Sum.elim (d.probability τ) q)) (univ.filter fun σ =>
      ¬resourceGood G D R T (d.probability τ) q x (d.realized J b) K θ p Λ r u
        (fun a => σ (.inl a)) (fun i => σ (.inr i))) ≤
    failureBound (nextCap μ p P Λ) (totalRate (τ*L) θ τ Λ) U Λ H r u α := by
  have bounds := with_drops h.hP h.small h.count h.weight
  have hC : 0 < nextCap μ p P Λ := by
    refine lt_of_lt_of_le ?_ (le_max_left _ _)
    exact mul_pos h.hμ (mul_pos (mul_pos (by norm_num) h.hp) (lt_of_lt_of_le zero_lt_one h.hP))
  exact resource_failure s h.trial.nonneg h.trial.prob_le
    (fun i z => ⟨h.trial.moments.nonneg i z,h.trial.bounded i z⟩)
    hK h.hU hH hlog (fun i _ z z' => Adjustment.realized_local b i z z')
    (fun a => (bounds a).1) (fun a => (bounds a).2)
    (mul_nonneg h.proposals.tau h.hL) h.trial.touched hC hr hu small ha h₁ h₂

end BoardBounds

abbrev FlagSample (A B : Type) (k : ℕ) (V : Type) :=
  (A ⊕ Cell B k V) ⊕ Cell B k V → Bool

def lineTest (G : SimpleGraph V) (D : B → Board k V) (t : B)
    (x q : Cell B k V → ℝ) (d : Adjustment (Cell B k V) A) (J : Cell B k V → Finset A)
    (b : Cell B k V → ℝ) (K θ τ p Λ r u : ℝ) (a : Fin k ⊕ V) (σ : FlagSample A B k V) :=
  let R := Sum.elim (resource (support D t) row) (resource (support D t) col) a
  let T := Sum.elim (fun _ => colSet D) (fun _ => rowSet D) a
  resourceGood G D R T (d.probability τ) q x (d.realized J b) K θ p Λ r u
    (fun i => σ (.inl i)) (fun i => σ (.inr i))

def linesGood (G : SimpleGraph V) (D : B → Board k V) (t : B)
    (x q : Cell B k V → ℝ) (d : Adjustment (Cell B k V) A) (J : Cell B k V → Finset A)
    (b : Cell B k V → ℝ) (K θ τ p Λ r u : ℝ) (σ : FlagSample A B k V) :=
  ∀ a ∈ (D t).rows.disjSum (D t).cols, lineTest G D t x q d J b K θ τ p Λ r u a σ

theorem BoardBounds.lines (h : BoardBounds G D t x q d J b θ τ p Λ μ U L P C)
    (hK : 0 < K) (hH : 0 ≤ H) (hlog : log (K*(16*U*μ)) ≤ H)
    (hr : 0 < r) (hu : 0 ≤ u) (small : (2*θ+τ*Λ)*(2*θ*(2+2*Λ)) ≤ u/32)
    (ha : 0 ≤ α) (h₁ : α*(μ*(p+4)) ≤ 1) (h₂ : α*((2*θ+τ*Λ)*(μ*(p+4))) ≤ 1) :
    prob (law (Sum.elim (d.probability τ) q)) (univ.filter fun σ =>
      ¬linesGood G D t x q d J b K θ τ p Λ r u σ) ≤
    (2*(D t).rows.card)*failureBound (nextCap μ p P Λ) (totalRate (τ*L) θ τ Λ) U Λ H r u α := by
  have eq : (((D t).rows.disjSum (D t).cols).card : ℝ) = 2*(D t).rows.card := by
    rw [card_disjSum,(D t).square,Nat.cast_add,two_mul]
  rw [← eq]
  refine all_tests h.nonneg ((D t).rows.disjSum (D t).cols)
    (lineTest G D t x q d J b K θ τ p Λ r u) (ok:=linesGood G D t x q d J b K θ τ p Λ r u)
    (fun _ e => e) ?_
  intro i hi
  cases i with
  | inl a => exact h.single (h.row_site (inl_mem_disjSum.mp hi)) hK hH hlog hr hu small ha h₁ h₂
  | inr a => exact h.single (h.col_site (inr_mem_disjSum.mp hi)) hK hH hlog hr hu small ha h₁ h₂

end
end CliqueFreePacking.Drift
