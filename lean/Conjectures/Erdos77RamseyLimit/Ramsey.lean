import Conjectures.Erdos77RamseyLimit.Covers
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Ramsey numbers and the two threshold functions

Ramsey numbers `R s t` for graphs on `Fin n`, the recurrence, the binomial upper bound, the
first-moment lower bound, and the order thresholds `r k` (both homogeneous numbers at most `k`)
and `q k` (product of the homogeneous numbers at most `k ^ 2`).
-/

set_option linter.unusedSectionVars false

namespace Erdos77RamseyLimit

open Finset

/-- Base-two logarithm. -/
noncomputable abbrev lg (x : ℝ) : ℝ := Real.logb 2 x

/-- Every graph of order `n` has a clique of order `s` or an independent set of order `t`. -/
def Forced (n s t : ℕ) : Prop := ∀ G : SimpleGraph (Fin n), s ≤ G.cliqueNum ∨ t ≤ G.indepNum

/-- The ordinary two-colour graph Ramsey number. -/
noncomputable def R (s t : ℕ) : ℕ := sInf {n | Forced n s t}

/-- The largest order of a graph with independence and clique numbers at most `k`. -/
noncomputable def r (k : ℕ) : ℕ := sSup {n | ∃ G : SimpleGraph (Fin n), hom G ≤ k}

/-- The largest order of a graph with `α ω ≤ k ^ 2`. -/
noncomputable def q (k : ℕ) : ℕ :=
  sSup {n | ∃ G : SimpleGraph (Fin n), G.indepNum * G.cliqueNum ≤ k ^ 2}

section Transfer

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

theorem exists_fin (n : ℕ) (h : Fintype.card V = n) :
    ∃ G' : SimpleGraph (Fin n), Nonempty (G ≃g G') := ⟨_, ⟨G.overFinIso h⟩⟩

theorem clique_induce_le (U : Finset V) : (G.induce (U : Set V)).cliqueNum ≤ G.cliqueNum :=
  (clique_induce_le_iff G U _).2 fun _ _ h => h.card_le_cliqueNum

theorem indep_induce_le (U : Finset V) : (G.induce (U : Set V)).indepNum ≤ G.indepNum :=
  (indep_induce_le_iff G U _).2 fun _ _ h => SimpleGraph.IsIndepSet.card_le_indepNum h

theorem hom_induce_le (U : Finset V) : hom (G.induce (U : Set V)) ≤ hom G :=
  max_le_max (indep_induce_le G U) (clique_induce_le G U)

theorem Forced.apply {n s t : ℕ} (h : Forced n s t) (hn : n ≤ Fintype.card V) :
    s ≤ G.cliqueNum ∨ t ≤ G.indepNum := by
  obtain ⟨U, -, hU⟩ := exists_subset_card_eq (s := (univ : Finset V)) (by simpa using hn)
  obtain ⟨G', ⟨e⟩⟩ := exists_fin (G.induce (U : Set V)) n (by simpa using hU)
  refine (h G').imp (fun h => ?_) fun h => ?_
  · rw [← clique_iso e] at h; exact h.trans (clique_induce_le G U)
  · rw [← indep_iso e] at h; exact h.trans (indep_induce_le G U)

theorem Forced.apply_set {n s t : ℕ} (h : Forced n s t) (U : Finset V) (hn : n ≤ U.card) :
    (∃ S ⊆ U, G.IsClique (S : Set V) ∧ s ≤ S.card) ∨ ∃ S ⊆ U, Ind G S ∧ t ≤ S.card := by
  by_contra hc
  push Not at hc
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact absurd (hc.1 ∅ (by simp) (by simp)) (by simp)
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact absurd (hc.2 ∅ (by simp) (hered_ind G).emp) (by simp)
  rcases h.apply (G.induce (U : Set V)) (by simpa using hn) with h | h
  · have := (clique_induce_le_iff G U (s - 1)).2 fun S hS hi => by have := hc.1 S hS hi; omega
    omega
  · have := (indep_induce_le_iff G U (t - 1)).2 fun S hS hi => by have := hc.2 S hS hi; omega
    omega

end Transfer

theorem Forced.mono {m n s t : ℕ} (h : Forced m s t) (hmn : m ≤ n) : Forced n s t :=
  fun G => h.apply G (by simpa using hmn)

/-- The two-term Ramsey recurrence. -/
theorem Forced.rec {a b s t : ℕ} (ha : Forced a s (t + 1)) (hb : Forced b (s + 1) t)
    (hab : 1 ≤ a + b) : Forced (a + b) (s + 1) (t + 1) := by
  classical
  intro G
  let v : Fin (a + b) := ⟨0, hab⟩
  let A := (univ : Finset (Fin (a + b))).filter (fun w => G.Adj v w)
  let B := (univ : Finset (Fin (a + b))).filter (fun w => w ≠ v ∧ ¬ G.Adj v w)
  have hc : 1 + A.card + B.card = a + b := by
    have h1 : ({v} ∪ A ∪ B : Finset (Fin (a + b))) = univ := by
      ext w; simp [A, B]; tauto
    have h2 : Disjoint ({v} ∪ A) B := by
      rw [disjoint_left]; intro w; simp [A, B]; rintro (rfl | h)
      · simp
      · simp [h]
    have h3 : Disjoint {v} A := by simp [A]
    have := congrArg card h1
    rwa [card_union_of_disjoint h2, card_union_of_disjoint h3, card_singleton, card_univ,
      Fintype.card_fin] at this
  have hA : ∀ S ⊆ A, ∀ x ∈ S, G.Adj v x := fun S hS x hx => by simpa [A] using hS hx
  have hB : ∀ S ⊆ B, ∀ x ∈ S, x ≠ v ∧ ¬ G.Adj v x := fun S hS x hx => by simpa [B] using hS hx
  rcases le_or_gt a A.card with h | h
  · rcases ha.apply_set G A h with ⟨S, hS, hi, hs⟩ | ⟨S, hS, hi, hs⟩
    · left
      have hv : v ∉ S := fun h => (hA S hS v h).ne rfl
      have : G.IsClique ((insert v S : Finset _) : Set (Fin (a + b))) := by
        rw [coe_insert, SimpleGraph.isClique_insert]
        exact ⟨hi, fun x hx _ => hA S hS x hx⟩
      have := this.card_le_cliqueNum
      rw [card_insert_of_notMem hv] at this
      omega
    · right; exact hs.trans (SimpleGraph.IsIndepSet.card_le_indepNum hi)
  · rcases hb.apply_set G B (by omega) with ⟨S, hS, hi, hs⟩ | ⟨S, hS, hi, hs⟩
    · left; exact hs.trans hi.card_le_cliqueNum
    · right
      have hv : v ∉ S := fun h => (hB S hS v h).1 rfl
      have : G.IsIndepSet ((insert v S : Finset _) : Set (Fin (a + b))) := by
        rw [coe_insert, SimpleGraph.isIndepSet_iff, Set.pairwise_insert]
        exact ⟨hi, fun x hx _ => ⟨(hB S hS x hx).2, fun h => (hB S hS x hx).2 h.symm⟩⟩
      have := SimpleGraph.IsIndepSet.card_le_indepNum this
      rw [card_insert_of_notMem hv] at this
      omega

theorem forced_one_left (t : ℕ) : Forced 1 1 t := fun G => by
  left; have := G.cliqueNum_ne_zero_of_finite; omega

theorem forced_one_right (s : ℕ) : Forced 1 s 1 := fun G => by
  right; rw [← SimpleGraph.cliqueNum_compl]; have := Gᶜ.cliqueNum_ne_zero_of_finite; omega

theorem forced_choose (s t : ℕ) : Forced ((s + t).choose s) (s + 1) (t + 1) := by
  induction s generalizing t with
  | zero => simpa using forced_one_left (t + 1)
  | succ s ihs =>
    induction t with
    | zero => simpa using forced_one_right (s + 2)
    | succ t iht =>
      have e : (s + 1 + (t + 1)).choose (s + 1) = (s + (t + 1)).choose s
          + (s + 1 + t).choose (s + 1) := by
        rw [show s + 1 + (t + 1) = (s + (t + 1)) + 1 by ring, Nat.choose_succ_succ,
          show s + 1 + t = s + (t + 1) by ring]
      rw [e]
      exact (ihs (t + 1)).rec iht (Nat.le_add_right_of_le (Nat.choose_pos (by omega)))

theorem forced_R (s t : ℕ) : Forced (R (s + 1) (t + 1)) (s + 1) (t + 1) :=
  Nat.sInf_mem (s := {n | Forced n (s + 1) (t + 1)}) ⟨_, forced_choose s t⟩

theorem R_le {n s t : ℕ} (h : Forced n s t) : R s t ≤ n := Nat.sInf_le h

theorem R_le_choose (s t : ℕ) : R (s + 1) (t + 1) ≤ (s + t).choose s := R_le (forced_choose s t)

theorem R_pos (s t : ℕ) : 1 ≤ R (s + 1) (t + 1) := by
  by_contra h
  have h0 : R (s + 1) (t + 1) = 0 := by omega
  have := forced_R s t
  rw [h0] at this
  rcases this ⊥ with h | h
  · simp at h
  · rw [← SimpleGraph.cliqueNum_compl] at h; simp at h

theorem lt_R_iff (n s t : ℕ) :
    n < R (s + 1) (t + 1) ↔ ∃ G : SimpleGraph (Fin n), G.cliqueNum ≤ s ∧ G.indepNum ≤ t := by
  constructor
  · intro h
    have := Nat.notMem_of_lt_sInf h
    simp only [Set.mem_ofPred_eq, Forced] at this
    push Not at this
    obtain ⟨G, h1, h2⟩ := this
    exact ⟨G, by omega, by omega⟩
  · rintro ⟨G, h1, h2⟩
    by_contra h
    rcases (forced_R s t).mono (not_lt.1 h) G with h | h <;> omega

theorem R_mono {s s' t t' : ℕ} (hs : s ≤ s') (ht : t ≤ t') :
    R (s + 1) (t + 1) ≤ R (s' + 1) (t' + 1) := by
  by_contra h
  obtain ⟨G, h1, h2⟩ := (lt_R_iff _ _ _).1 (not_le.1 h)
  exact lt_irrefl _ ((lt_R_iff _ _ _).2 ⟨G, h1.trans hs, h2.trans ht⟩)

theorem R_comm (s t : ℕ) : R s t = R t s := by
  have : ∀ n s t, Forced n s t → Forced n t s := fun n s t h G => by
    have := h Gᶜ
    rw [SimpleGraph.cliqueNum_compl, SimpleGraph.indepNum_compl] at this
    exact this.symm
  unfold R; congr 1; ext n; exact ⟨this n s t, this n t s⟩

theorem R_rec (s t : ℕ) : R (s + 2) (t + 2) ≤ R (s + 1) (t + 2) + R (s + 2) (t + 1) :=
  R_le ((forced_R s (t + 1)).rec (forced_R (s + 1) t) (Nat.le_add_right_of_le (R_pos _ _)))

theorem le_r_iff (n k : ℕ) : n ≤ r k ↔ ∃ G : SimpleGraph (Fin n), hom G ≤ k := by
  have key : ∀ m, (∃ G : SimpleGraph (Fin m), hom G ≤ k) ↔ m < R (k + 1) (k + 1) := fun m => by
    rw [lt_R_iff]; simp [hom, and_comm]
  have hb : BddAbove {n | ∃ G : SimpleGraph (Fin n), hom G ≤ k} :=
    ⟨R (k + 1) (k + 1), fun m hm => ((key m).1 hm).le⟩
  constructor
  · intro h
    have := Nat.sSup_mem (s := {n | ∃ G : SimpleGraph (Fin n), hom G ≤ k})
      ⟨0, (key 0).2 (R_pos _ _)⟩ hb
    exact (key n).2 (lt_of_le_of_lt h ((key _).1 this))
  · intro h; exact le_csSup hb h

/-- `r(k) = R(k+1,k+1) - 1`. -/
theorem r_eq (k : ℕ) : r k = R (k + 1) (k + 1) - 1 := by
  have h : ∀ n, n ≤ r k ↔ n ≤ R (k + 1) (k + 1) - 1 := fun n => by
    have := R_pos k k
    rw [le_r_iff, show n ≤ R (k + 1) (k + 1) - 1 ↔ n < R (k + 1) (k + 1) by omega, lt_R_iff]
    simp [hom, and_comm]
  exact le_antisymm ((h _).1 le_rfl) ((h _).2 le_rfl)

theorem one_le_clique {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.cliqueNum := Nat.one_le_iff_ne_zero.2 G.cliqueNum_ne_zero_of_finite

theorem one_le_indep {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.indepNum := by rw [← SimpleGraph.cliqueNum_compl]; exact one_le_clique _

theorem le_q_iff (n k : ℕ) :
    n ≤ q k ↔ ∃ G : SimpleGraph (Fin n), G.indepNum * G.cliqueNum ≤ k ^ 2 := by
  have hb : ∀ m, (∃ G : SimpleGraph (Fin m), G.indepNum * G.cliqueNum ≤ k ^ 2) →
      m < R (k ^ 2 + 1) (k ^ 2 + 1) := by
    rintro m ⟨G, hG⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact R_pos _ _
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have h1 := one_le_clique G
    have h2 := one_le_indep G
    exact (lt_R_iff _ _ _).2 ⟨G, by nlinarith, by nlinarith⟩
  have hb' : BddAbove {n | ∃ G : SimpleGraph (Fin n), G.indepNum * G.cliqueNum ≤ k ^ 2} :=
    ⟨_, fun m hm => (hb m hm).le⟩
  constructor
  · intro h
    have h0 : (0 : ℕ) ∈ {n | ∃ G : SimpleGraph (Fin n), G.indepNum * G.cliqueNum ≤ k ^ 2} :=
      ⟨⊥, by simp⟩
    obtain ⟨G, hG⟩ := Nat.sSup_mem ⟨0, h0⟩ hb'
    obtain ⟨U, -, hU⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (q k))))
      (by simpa using h)
    obtain ⟨G', ⟨e⟩⟩ := exists_fin (G.induce (U : Set (Fin (q k)))) n (by simpa using hU)
    refine ⟨G', ?_⟩
    rw [← indep_iso e, ← clique_iso e]
    exact (Nat.mul_le_mul (indep_induce_le G U) (clique_induce_le G U)).trans hG
  · intro h; exact le_csSup hb' h

/-- The product threshold is a maximum of ordinary Ramsey numbers. -/
theorem q_eq (k : ℕ) : q k = ((Icc 1 (k ^ 2) ×ˢ Icc 1 (k ^ 2)).filter
    (fun p => p.1 * p.2 ≤ k ^ 2)).sup (fun p => R (p.1 + 1) (p.2 + 1) - 1) := by
  apply le_antisymm
  · rcases Nat.eq_zero_or_pos (q k) with h | h
    · simp [h]
    obtain ⟨G, hG⟩ := (le_q_iff _ k).1 le_rfl
    have : Nonempty (Fin (q k)) := ⟨⟨0, h⟩⟩
    have h1 := one_le_clique G
    have h2 := one_le_indep G
    refine le_trans ?_ (le_sup (b := (G.cliqueNum, G.indepNum)) ?_)
    · have := (lt_R_iff (q k) _ _).2 ⟨G, le_rfl, le_rfl⟩
      dsimp only; omega
    · simp only [mem_filter, mem_product, mem_Icc]
      refine ⟨⟨⟨h1, by nlinarith⟩, h2, by nlinarith⟩, by rwa [mul_comm]⟩
  · refine Finset.sup_le fun p hp => ?_
    simp only [mem_filter] at hp
    have := R_pos p.1 p.2
    obtain ⟨G, h1, h2⟩ := (lt_R_iff (R (p.1 + 1) (p.2 + 1) - 1) p.1 p.2).1 (by omega)
    exact (le_q_iff _ _).2 ⟨G, (Nat.mul_le_mul h2 h1).trans (by rw [mul_comm]; exact hp.2)⟩

theorem r_le_q (k : ℕ) : r k ≤ q k := by
  obtain ⟨G, hG⟩ := (le_r_iff _ k).1 le_rfl
  have h := max_le_iff.1 hG
  exact (le_q_iff _ _).2 ⟨G, by rw [sq]; exact Nat.mul_le_mul h.1 h.2⟩

/-! ### The first-moment lower bound -/

theorem card_const {α : Type*} [Fintype α] [DecidableEq α] (T : Finset α) (b : Bool) :
    (univ.filter (fun f : α → Bool => ∀ x ∈ T, f x = b)).card * 2 ^ T.card
      = 2 ^ Fintype.card α := by
  have e : univ.filter (fun f : α → Bool => ∀ x ∈ T, f x = b)
      = Fintype.piFinset (fun x => if x ∈ T then {b} else univ) := by
    ext f; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun x => ?_
    by_cases h : x ∈ T <;> simp [h]
  rw [e, Fintype.card_piFinset]
  have h2 : ∀ x, (if x ∈ T then ({b} : Finset Bool) else univ).card = if x ∈ T then 1 else 2 :=
    fun x => by split_ifs <;> simp
  simp_rw [h2]
  rw [prod_ite]
  have h3 : (univ.filter (fun x => x ∉ T)).card + T.card = Fintype.card α := by
    have := card_compl_add_card T
    rwa [show Tᶜ = univ.filter (fun x => x ∉ T) by ext; simp] at this
  simp [← h3, pow_add]

theorem exists_graph (n m : ℕ) (h : 2 * n.choose m < 2 ^ m.choose 2) :
    ∃ G : SimpleGraph (Fin n), ∀ S : Finset (Fin n), S.card = m → ¬ Homog G S := by
  classical
  let E := Sym2 (Fin n)
  let pr : Finset (Fin n) → Finset E := fun S => S.offDiag.image (fun p => s(p.1, p.2))
  let bad : Finset (Fin n) → Bool → Finset (E → Bool) :=
    fun S b => univ.filter (fun f => ∀ x ∈ pr S, f x = b)
  by_contra hc
  push Not at hc
  have cov : (univ : Finset (E → Bool)) ⊆
      (powersetCard m univ).biUnion (fun S => bad S true ∪ bad S false) := by
    intro f _
    obtain ⟨S, hS, hh⟩ := hc (SimpleGraph.fromRel (fun a b => f s(a, b) = true))
    simp only [mem_biUnion, mem_powersetCard, subset_univ, true_and, mem_union]
    refine ⟨S, hS, hh.imp ?_ ?_⟩
    · intro h
      simp only [bad, pr, mem_filter, mem_univ, true_and, mem_image, mem_offDiag]
      rintro _ ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩
      have := h ha hb hab
      simp only [SimpleGraph.fromRel_adj, Sym2.eq_swap (a := b)] at this
      simpa using this.2
    · intro h
      simp only [bad, pr, mem_filter, mem_univ, true_and, mem_image, mem_offDiag]
      rintro _ ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩
      have := h ha hb hab
      simp only [SimpleGraph.fromRel_adj, Sym2.eq_swap (a := b)] at this
      simpa [hab] using this
  have hpr : ∀ S ∈ powersetCard m (univ : Finset (Fin n)), (pr S).card = m.choose 2 := by
    intro S hS
    rw [← (mem_powersetCard.1 hS).2]; exact Sym2.card_image_offDiag S
  have h1 := (card_le_card cov).trans card_biUnion_le
  have h2 : (∑ S ∈ powersetCard m (univ : Finset (Fin n)), (bad S true ∪ bad S false).card)
      * 2 ^ m.choose 2 ≤ n.choose m * (2 * 2 ^ Fintype.card E) := by
    rw [sum_mul]
    calc _ ≤ ∑ _S ∈ powersetCard m (univ : Finset (Fin n)), 2 * 2 ^ Fintype.card E := by
          refine sum_le_sum fun S hS => ?_
          have a1 := card_const (pr S) true
          have a2 := card_const (pr S) false
          rw [hpr S hS] at a1 a2
          calc _ ≤ ((bad S true).card + (bad S false).card) * 2 ^ m.choose 2 :=
                Nat.mul_le_mul_right _ (card_union_le _ _)
            _ = _ := by rw [add_mul]; simp only [bad]; rw [a1, a2]; ring
      _ = _ := by simp
  have h3 : (univ : Finset (E → Bool)).card = 2 ^ Fintype.card E := by simp
  rw [h3] at h1
  have h4 := (Nat.mul_le_mul_right (2 ^ m.choose 2) h1).trans h2
  have h5 : 0 < 2 ^ Fintype.card E := by positivity
  have h6 : 2 ^ Fintype.card E * 2 ^ m.choose 2 ≤ 2 ^ Fintype.card E * (2 * n.choose m) := by
    calc _ ≤ _ := h4
      _ = _ := by ring
  exact absurd (Nat.le_of_mul_le_mul_left h6 h5) (not_le.2 h)

/-- Exponential lower bound for the diagonal threshold. -/
theorem two_pow_le_r {k : ℕ} (hk : 3 ≤ k) : 2 ^ (k / 3) ≤ r k := by
  rw [le_r_iff]
  have hj : 3 * (k / 3) ≤ k := Nat.mul_div_le k 3
  set j := k / 3
  obtain ⟨G, hG⟩ := exists_graph (2 ^ j) (k + 1) (by
    have h1 : (2 ^ j).choose (k + 1) ≤ 2 ^ (j * (k + 1)) := by
      rw [pow_mul]; exact Nat.choose_le_pow _ _
    have h2 : (k + 1).choose 2 * 2 = (k + 1) * k := by
      rw [Nat.choose_two_right]; exact Nat.div_mul_cancel (by simpa using (Nat.even_mul_pred_self (k+1)).two_dvd)
    have h3 : j * (k + 1) + 1 < (k + 1).choose 2 := by nlinarith
    calc _ ≤ 2 * 2 ^ (j * (k + 1)) := by omega
      _ = 2 ^ (j * (k + 1) + 1) := by ring
      _ < _ := Nat.pow_lt_pow_right (by norm_num) h3)
  refine ⟨G, ?_⟩
  by_contra h
  have h := not_le.1 h
  have : ∃ S : Finset (Fin (2 ^ j)), Homog G S ∧ k + 1 ≤ S.card := by
    rcases lt_max_iff.1 h with h | h
    · obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
      exact ⟨S, .inr hS.isIndepSet, by rw [hS.card_eq]; exact h⟩
    · obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
      exact ⟨S, .inl hS.isClique, by rw [hS.card_eq]; exact h⟩
  obtain ⟨S, hS, hc⟩ := this
  obtain ⟨T, hT, hc⟩ := exists_subset_card_eq hc
  exact hG T hc ((hered_homog G).sub hT hS)

end Erdos77RamseyLimit
