import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
# Packing graphs of bounded codegree: Theorem 2

Formalization of Theorem 2 of `results/packing-bounded-codegree/PROOF.md`: if every two distinct
vertices of `F` have at most `t` common neighbours, then `n`-vertex graphs `F`, `H` with maximum
degrees at most `D`, `d ≥ 1` pack whenever `n ≥ D + C_t d²`; here `C_t = 30000 t`.

The argument follows the written proof: centres of degree above `n/(100d)` are few (codegree
double counting); a maximum-degree vertex `g` is sent to a label `z0` whose neighbourhood is filled
by an independent set of non-neighbours of `g` (minimum-degree removal under the codegree bound);
the remaining centres are placed outside the radius-two ball around `z0` on an independent set,
keeping every label's centre load at most `4n/5`; a conflict-minimal completion then has no
conflict (the switching argument).  The random placement of the written Case 1 is replaced by a
deterministic greedy placement with the same load control, and the two cases are unified.

Theorem 1 (triple codegrees, `n ≥ D + 1 + C_t Dd / log(D+2)`) is **not** formalized here; only
its bounded-degree switching criterion `packs_of_two_mul_lt` is.
-/

open Finset

universe u v

namespace PackingBoundedCodegree

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]

/-- `σ` is a packing of `F` and `H`: no edge of `F` is carried to an edge of `H`. -/
def IsPacking (F : SimpleGraph V) (H : SimpleGraph W) (σ : V ≃ W) : Prop :=
  ∀ u v, F.Adj u v → ¬ H.Adj (σ u) (σ v)

/-- Two graphs pack if some bijection between their vertex sets is a packing. -/
def Packs (F : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ σ : V ≃ W, IsPacking F H σ

section Completion

variable (F : SimpleGraph V) (H : SimpleGraph W) [DecidableRel F.Adj] [DecidableRel H.Adj]

/-- The set of conflicts (ordered pairs) of a bijection. -/
def confSet (σ : V ≃ W) : Finset (V × V) :=
  univ.filter (fun p => F.Adj p.1 p.2 ∧ H.Adj (σ p.1) (σ p.2))

omit [DecidableEq V] [Fintype W] in
lemma mem_confSet (σ : V ≃ W) (p : V × V) :
    p ∈ confSet F H σ ↔ F.Adj p.1 p.2 ∧ H.Adj (σ p.1) (σ p.2) := by
  simp [confSet]

omit [DecidableEq V] in
lemma card_filter_adj_comp (σ : V ≃ W) (w : W) :
    (univ.filter (fun u => H.Adj w (σ u))).card = H.degree w := by
  rw [← H.card_neighborFinset_eq_degree]
  have : (univ.filter (fun u => H.Adj w (σ u))) =
      (H.neighborFinset w).map σ.symm.toEmbedding := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_map, SimpleGraph.mem_neighborFinset,
      Equiv.coe_toEmbedding]
    constructor
    · intro h; exact ⟨σ u, h, by simp⟩
    · rintro ⟨x, hx, rfl⟩; simpa using hx
  rw [this, card_map]

/-- One improving swap: if `σ` (agreeing with `π` on `S`) has a conflict, there is a bijection
agreeing with `π` on `S` with strictly fewer conflicts. -/
lemma exists_better (S : Finset V) (π : V ≃ W) (d A B : ℕ) (hd : 0 < d)
    (hH : ∀ w, H.degree w ≤ d)
    (hfix : ∀ s ∈ S, ∀ s' ∈ S, F.Adj s s' → ¬ H.Adj (π s) (π s'))
    (hA : ∀ v ∉ S, d * F.degree v ≤ A)
    (hB : ∀ w, (∀ s ∈ S, π s ≠ w) →
      ∑ u ∈ S.filter (fun u => H.Adj w (π u)), F.degree u ≤ B)
    (hn : S.card + 2 + A + A + B < Fintype.card V)
    (σ : V ≃ W) (hσ : ∀ s ∈ S, σ s = π s) (hc : (confSet F H σ).Nonempty) :
    ∃ σ' : V ≃ W, (∀ s ∈ S, σ' s = π s) ∧
      (confSet F H σ').card < (confSet F H σ).card := by
  -- find a conflict with a free endpoint
  obtain ⟨x, y, hxS, hxy, hHxy⟩ : ∃ x y, x ∉ S ∧ F.Adj x y ∧ H.Adj (σ x) (σ y) := by
    obtain ⟨⟨p, q⟩, hpq⟩ := hc
    simp only [confSet, mem_filter, mem_univ, true_and] at hpq
    by_cases hp : p ∈ S
    · by_cases hq : q ∈ S
      · exact absurd (by rw [← hσ p hp, ← hσ q hq]; exact hpq.2) (hfix p hp q hq hpq.1)
      · exact ⟨q, p, hq, hpq.1.symm, hpq.2.symm⟩
    · exact ⟨p, q, hp, hpq⟩
  -- the bad set of swap partners
  set Abad : Finset V := (F.neighborFinset x).biUnion
    (fun u => (H.neighborFinset (σ u)).image σ.symm) with hAbad
  set Bbad : Finset V := (univ.filter (fun u => H.Adj (σ x) (σ u))).biUnion (fun u => F.neighborFinset u)
    with hBbad
  have hAcard : Abad.card ≤ A := by
    calc Abad.card ≤ ∑ u ∈ F.neighborFinset x, ((H.neighborFinset (σ u)).image σ.symm).card :=
          card_biUnion_le
      _ ≤ ∑ _u ∈ F.neighborFinset x, d := by
          apply sum_le_sum; intro u _
          exact (card_image_le).trans ((H.card_neighborFinset_eq_degree _).le.trans (hH _))
      _ = d * F.degree x := by
          rw [sum_const, smul_eq_mul, F.card_neighborFinset_eq_degree, mul_comm]
      _ ≤ A := hA x hxS
  have hσx : ∀ s ∈ S, π s ≠ σ x := by
    intro s hs h
    rw [← hσ s hs] at h
    exact hxS (σ.injective h ▸ hs)
  have hBcard : Bbad.card ≤ B + A := by
    calc Bbad.card ≤ ∑ u ∈ univ.filter (fun u => H.Adj (σ x) (σ u)), (F.neighborFinset u).card :=
          card_biUnion_le
      _ = ∑ u ∈ univ.filter (fun u => H.Adj (σ x) (σ u)), F.degree u := by
          simp [F.card_neighborFinset_eq_degree]
      _ = ∑ u ∈ (univ.filter (fun u => H.Adj (σ x) (σ u))).filter (· ∈ S), F.degree u +
          ∑ u ∈ (univ.filter (fun u => H.Adj (σ x) (σ u))).filter (· ∉ S), F.degree u :=
          (sum_filter_add_sum_filter_not _ _ _).symm
      _ ≤ B + A := by
          apply add_le_add
          · have heq : (univ.filter (fun u => H.Adj (σ x) (σ u))).filter (· ∈ S) =
                S.filter (fun u => H.Adj (σ x) (π u)) := by
              ext u
              simp only [mem_filter, mem_univ, true_and]
              constructor
              · rintro ⟨h1, h2⟩; exact ⟨h2, by rw [← hσ u h2]; exact h1⟩
              · rintro ⟨h1, h2⟩; exact ⟨by rw [hσ u h1]; exact h2, h1⟩
            rw [heq]; exact hB (σ x) hσx
          · set U := (univ.filter (fun u => H.Adj (σ x) (σ u))).filter (· ∉ S)
            have hU : U.card ≤ d := by
              calc U.card ≤ (univ.filter (fun u => H.Adj (σ x) (σ u))).card := card_filter_le _ _
                _ = H.degree (σ x) := card_filter_adj_comp H σ (σ x)
                _ ≤ d := hH _
            have h1 : d * ∑ u ∈ U, F.degree u ≤ d * A := by
              rw [mul_sum]
              calc ∑ u ∈ U, d * F.degree u ≤ ∑ _u ∈ U, A := by
                    apply sum_le_sum; intro u hu
                    exact hA u (mem_filter.1 hu).2
                _ = U.card * A := by rw [sum_const, smul_eq_mul]
                _ ≤ d * A := Nat.mul_le_mul_right _ hU
            exact Nat.le_of_mul_le_mul_left h1 hd
  set bad : Finset V := S ∪ {x, y} ∪ Abad ∪ Bbad with hbad
  have hbadcard : bad.card < Fintype.card V := by
    calc bad.card ≤ (S ∪ {x, y} ∪ Abad).card + Bbad.card := card_union_le _ _
      _ ≤ (S ∪ {x, y}).card + Abad.card + Bbad.card := by
          gcongr; exact card_union_le _ _
      _ ≤ S.card + ({x, y} : Finset V).card + Abad.card + Bbad.card := by
          gcongr; exact card_union_le _ _
      _ ≤ S.card + 2 + A + (B + A) := by
          gcongr
          exact card_insert_le _ _ |>.trans (by simp)
      _ < Fintype.card V := by omega
  obtain ⟨z, -, hz⟩ : ∃ z ∈ (univ : Finset V), z ∉ bad :=
    exists_mem_notMem_of_card_lt_card (by rw [card_univ]; exact hbadcard)
  simp only [hbad, mem_union, mem_insert, mem_singleton, not_or] at hz
  obtain ⟨⟨⟨hzS, hzx, hzy⟩, hzA⟩, hzB⟩ := hz
  have hA' : ∀ u, F.Adj x u → ¬ H.Adj (σ u) (σ z) := by
    intro u hu hH'
    apply hzA
    rw [hAbad, mem_biUnion]
    exact ⟨u, by simpa using hu, mem_image.2 ⟨σ z, by simpa using hH', by simp⟩⟩
  have hB' : ∀ u, H.Adj (σ x) (σ u) → ¬ F.Adj u z := by
    intro u hu hF
    apply hzB
    rw [hBbad, mem_biUnion]
    exact ⟨u, by simpa using hu, by simpa using hF⟩
  refine ⟨(Equiv.swap x z).trans σ, ?_, ?_⟩
  · intro s hs
    have h1 : s ≠ x := fun h => hxS (h ▸ hs)
    have h2 : s ≠ z := fun h => hzS (h ▸ hs)
    simp [Equiv.swap_apply_of_ne_of_ne h1 h2, hσ s hs]
  · apply card_lt_card
    rw [ssubset_iff_of_subset]
    · refine ⟨(x, y), ?_, ?_⟩
      · simp [mem_confSet, hxy, hHxy]
      · rw [mem_confSet]
        simp only [Equiv.trans_apply, not_and]
        intro _
        have hyx : y ≠ x := hxy.ne.symm
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hyx (Ne.symm hzy)]
        intro h
        exact hA' y hxy h.symm
    · rintro ⟨p, q⟩ hpq
      rw [mem_confSet] at hpq ⊢
      obtain ⟨hF, hHpq⟩ := hpq
      change F.Adj p q at hF
      change H.Adj (σ (Equiv.swap x z p)) (σ (Equiv.swap x z q)) at hHpq
      refine ⟨hF, ?_⟩
      change H.Adj (σ p) (σ q)
      have hzx' : z ≠ x := hzx
      by_cases hp1 : p = x
      · subst hp1
        rw [Equiv.swap_apply_left] at hHpq
        by_cases hq2 : q = z
        · subst hq2; rw [Equiv.swap_apply_right] at hHpq; exact hHpq.symm
        · have hqx : q ≠ p := hF.ne.symm
          rw [Equiv.swap_apply_of_ne_of_ne hqx hq2] at hHpq
          exact absurd hHpq.symm (hA' q hF)
      · by_cases hp2 : p = z
        · subst hp2
          rw [Equiv.swap_apply_right] at hHpq
          by_cases hq1 : q = x
          · subst hq1; rw [Equiv.swap_apply_left] at hHpq; exact hHpq.symm
          · have hqz : q ≠ p := hF.ne.symm
            rw [Equiv.swap_apply_of_ne_of_ne hq1 hqz] at hHpq
            exact absurd hF.symm (hB' q hHpq)
        · rw [Equiv.swap_apply_of_ne_of_ne hp1 hp2] at hHpq
          by_cases hq1 : q = x
          · subst hq1
            rw [Equiv.swap_apply_left] at hHpq
            exact absurd hHpq (hA' p hF.symm)
          · by_cases hq2 : q = z
            · subst hq2
              rw [Equiv.swap_apply_right] at hHpq
              exact absurd hF (hB' p hHpq.symm)
            · rwa [Equiv.swap_apply_of_ne_of_ne hq1 hq2] at hHpq

/-- **Completion lemma** (the switching argument of the source, relative to a fixed partial
placement).  Vertices of `S` are pinned at their `π`-images. -/
theorem packs_of_fixed (S : Finset V) (π : V ≃ W) (d A B : ℕ) (hd : 0 < d)
    (hH : ∀ w, H.degree w ≤ d)
    (hfix : ∀ s ∈ S, ∀ s' ∈ S, F.Adj s s' → ¬ H.Adj (π s) (π s'))
    (hA : ∀ v ∉ S, d * F.degree v ≤ A)
    (hB : ∀ w, (∀ s ∈ S, π s ≠ w) →
      ∑ u ∈ S.filter (fun u => H.Adj w (π u)), F.degree u ≤ B)
    (hn : S.card + 2 + A + A + B < Fintype.card V) :
    Packs F H := by
  suffices h : ∀ k, ∀ σ : V ≃ W, (∀ s ∈ S, σ s = π s) → (confSet F H σ).card = k → Packs F H
    from h _ π (fun _ _ => rfl) rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro σ hσ hk
    by_cases hc : (confSet F H σ).Nonempty
    · obtain ⟨σ', hσ', hlt⟩ := exists_better F H S π d A B hd hH hfix hA hB hn σ hσ hc
      exact ih _ (hk ▸ hlt) σ' hσ' rfl
    · refine ⟨σ, fun u v huv hH' => hc ⟨(u, v), ?_⟩⟩
      simp [mem_confSet, huv, hH']

end Completion

section Codegree

variable (F : SimpleGraph V) [DecidableRel F.Adj]

/-- Every two distinct vertices have at most `t` common neighbours. -/
def PairCodegreeLE (t : ℕ) : Prop :=
  ∀ u v, u ≠ v → (F.neighborFinset u ∩ F.neighborFinset v).card ≤ t

/-- Every three distinct vertices have at most `t` common neighbours. -/
def TripleCodegreeLE (t : ℕ) : Prop :=
  ∀ u v w, u ≠ v → u ≠ w → v ≠ w →
    (F.neighborFinset u ∩ F.neighborFinset v ∩ F.neighborFinset w).card ≤ t

lemma le_one_add_choose_two (j : ℕ) : j ≤ 1 + j.choose 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    omega

/-- Pairs of `C` with a common neighbour `v`, counted over all `v`. -/
lemma sum_choose_le (t : ℕ) (hcod : PairCodegreeLE F t) (C : Finset V) :
    ∑ v, ((C.filter (fun c => F.Adj v c)).card).choose 2 ≤ t * (C.card).choose 2 := by
  have e1 : ∀ v, ((C.filter (fun c => F.Adj v c)).card).choose 2 = ∑ p ∈ C.powersetCard 2,
      if (∀ c ∈ p, F.Adj v c) then 1 else 0 := by
    intro v
    rw [← card_powersetCard, ← card_filter]
    congr 1
    ext p
    simp only [mem_powersetCard, mem_filter, subset_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨fun x hx => (h1 hx).1, h2⟩, fun x hx => (h1 hx).2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨fun x hx => ⟨h1 hx, h3 x hx⟩, h2⟩
  simp only [e1]
  rw [sum_comm, ← card_powersetCard, card_eq_sum_ones, mul_sum, mul_one]
  apply sum_le_sum
  intro p hp
  rw [← card_filter]
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hp).2
  calc (univ.filter (fun v => ∀ c ∈ ({a, b} : Finset V), F.Adj v c)).card
      = (F.neighborFinset a ∩ F.neighborFinset b).card := by
        congr 1; ext v; simp [F.adj_comm]
    _ ≤ t := hcod a b hab

/-- Counting incidences with multiplicity: the degrees of the vertices of `C` sum to at most
`n + t * binom(|C|, 2)`. -/
lemma sum_degree_le (t : ℕ) (hcod : PairCodegreeLE F t) (C : Finset V) :
    ∑ c ∈ C, F.degree c ≤ Fintype.card V + t * (C.card).choose 2 := by
  set j : V → ℕ := fun v => (C.filter (fun c => F.Adj v c)).card with hj
  have h1 : ∑ c ∈ C, F.degree c = ∑ v, j v := by
    simp only [hj, ← F.card_neighborFinset_eq_degree, card_filter, F.neighborFinset_eq_filter]
    rw [sum_comm]
    apply sum_congr rfl; intro v _
    apply sum_congr rfl; intro c _
    simp [F.adj_comm]
  have h3 : ∑ v, (j v).choose 2 ≤ t * (C.card).choose 2 := sum_choose_le F t hcod C
  calc ∑ c ∈ C, F.degree c = ∑ v, j v := h1
    _ ≤ ∑ v, (1 + (j v).choose 2) := sum_le_sum (fun v _ => le_one_add_choose_two _)
    _ = Fintype.card V + ∑ v, (j v).choose 2 := by
        rw [sum_add_distrib]; simp
    _ ≤ Fintype.card V + t * (C.card).choose 2 := by omega

lemma choose_two_mul_two_le (m : ℕ) : m.choose 2 * 2 ≤ m * m := by
  rw [Nat.choose_two_right]
  calc m * (m - 1) / 2 * 2 ≤ m * (m - 1) := Nat.div_mul_le_self _ _
    _ ≤ m * m := Nat.mul_le_mul_left _ (Nat.sub_le _ _)

lemma choose_two_mul_two (q : ℕ) : q.choose 2 * 2 = q * (q - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_pred_self q))

/-- In a graph with pair codegrees at most `t`, every set of at least `4tk^2+4k` vertices contains
an independent set of exactly `k` vertices (repeatedly removing a vertex of small degree). -/
lemma exists_indep (t : ℕ) (hcod : PairCodegreeLE F t) :
    ∀ k : ℕ, ∀ R : Finset V, 4 * t * k * k + 4 * k ≤ R.card →
      ∃ I ⊆ R, I.card = k ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ F.Adj a b := by
  intro k
  induction k with
  | zero => intro R _; exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ k ih =>
    intro R hR
    set m := 4 * t * (k + 1) * (k + 1) + 4 * (k + 1) with hm
    obtain ⟨R0, hR0R, hR0⟩ := exists_subset_card_eq hR
    set q := 8 * t * k + 4 * t + 4 with hq
    -- a vertex of small degree inside `R0`
    obtain ⟨v, hvR0, hv⟩ : ∃ v ∈ R0, (R0.filter (fun c => F.Adj v c)).card < q := by
      by_contra hcon
      simp only [not_exists, not_and, not_lt] at hcon
      have hsum : ∑ v ∈ R0, ((R0.filter (fun c => F.Adj v c)).card).choose 2 ≤
          t * (R0.card).choose 2 :=
        (sum_le_sum_of_subset (subset_univ R0)).trans (sum_choose_le F t hcod R0)
      have hlow : R0.card * q.choose 2 ≤
          ∑ v ∈ R0, ((R0.filter (fun c => F.Adj v c)).card).choose 2 := by
        rw [← smul_eq_mul, ← sum_const]
        exact sum_le_sum (fun v hv => Nat.choose_le_choose 2 (hcon v hv))
      have h2 : R0.card * (q * (q - 1)) ≤ t * (R0.card * R0.card) := by
        have := choose_two_mul_two_le R0.card
        have h' := choose_two_mul_two q
        calc R0.card * (q * (q - 1)) = R0.card * q.choose 2 * 2 := by rw [mul_assoc, h']
          _ ≤ t * (R0.card).choose 2 * 2 := Nat.mul_le_mul_right _ (hlow.trans hsum)
          _ = t * ((R0.card).choose 2 * 2) := by ring
          _ ≤ t * (R0.card * R0.card) := Nat.mul_le_mul_left _ this
      have hm0 : 0 < R0.card := by rw [hR0]; positivity
      have h3 : q * (q - 1) ≤ t * R0.card := by
        have : R0.card * (q * (q - 1)) ≤ R0.card * (t * R0.card) := by
          calc _ ≤ t * (R0.card * R0.card) := h2
            _ = R0.card * (t * R0.card) := by ring
        exact Nat.le_of_mul_le_mul_left this hm0
      rw [hR0] at h3
      set T := t * (k + 1) with hT
      have hqT : 4 * T + 4 ≤ q := by rw [hq, hT]; nlinarith
      have hq1 : 4 * T + 3 ≤ q - 1 := by omega
      have htm : t * m = 4 * T * T + 4 * T := by rw [hm, hT]; ring
      have : (4 * T + 4) * (4 * T + 3) ≤ q * (q - 1) := Nat.mul_le_mul hqT hq1
      nlinarith
    set X := insert v (R0.filter (fun c => F.Adj v c)) with hX
    set R' := R0 \ X with hR'
    have hXc : X.card ≤ q := (card_insert_le _ _).trans (by omega)
    have hR'c : 4 * t * k * k + 4 * k ≤ R'.card := by
      have h1 : R0.card - X.card ≤ R'.card := le_card_sdiff X R0
      have key : 4 * t * k * k + 4 * k + q = R0.card := by rw [hR0, hm, hq]; ring
      omega
    obtain ⟨I', hI'R', hI'c, hI'ind⟩ := ih R' hR'c
    have hvI' : v ∉ I' := fun h => by
      have := hI'R' h
      rw [hR', mem_sdiff] at this
      exact this.2 (mem_insert_self _ _)
    have hnadj : ∀ b ∈ I', ¬ F.Adj v b := by
      intro b hb hvb
      have := hI'R' hb
      rw [hR', mem_sdiff] at this
      exact this.2 (mem_insert_of_mem (mem_filter.2 ⟨this.1, hvb⟩))
    refine ⟨insert v I', ?_, ?_, ?_⟩
    · intro a ha
      rcases mem_insert.1 ha with rfl | ha
      · exact hR0R hvR0
      · exact hR0R (mem_sdiff.1 (hI'R' ha)).1
    · rw [card_insert_of_notMem hvI', hI'c]
    · intro a ha b hb
      rcases mem_insert.1 ha with ha | ha <;> rcases mem_insert.1 hb with hb | hb
      · rw [ha, hb]; exact F.irrefl
      · rw [ha]; exact hnadj b hb
      · rw [hb]; exact fun h => hnadj a ha h.symm
      · exact hI'ind a ha b hb

end Codegree

section Placement

omit [Fintype V] [Fintype W] in
/-- Re-route a bijection so that `a ↦ v`, keeping it unchanged on `P`. -/
lemma exists_place (σ : V ≃ W) (P : Finset V) (a : V) (ha : a ∉ P) (v : W)
    (hv : ∀ p ∈ P, σ p ≠ v) : ∃ σ' : V ≃ W, σ' a = v ∧ ∀ p ∈ P, σ' p = σ p := by
  refine ⟨(Equiv.swap a (σ.symm v)).trans σ, by simp, ?_⟩
  intro p hp
  have h1 : p ≠ a := fun h => ha (h ▸ hp)
  have h2 : p ≠ σ.symm v := fun h => hv p hp (by rw [h]; simp)
  simp [Equiv.swap_apply_of_ne_of_ne h1 h2]

variable [DecidableEq W] (F : SimpleGraph V) (H : SimpleGraph W)
  [DecidableRel F.Adj] [DecidableRel H.Adj]

/-- The closed ball of radius two around `z0` in `H`. -/
def ball2 (z0 : W) : Finset W :=
  insert z0 (H.neighborFinset z0 ∪ (H.neighborFinset z0).biUnion (fun u => H.neighborFinset u))

lemma card_ball2_le (d : ℕ) (hH : ∀ w, H.degree w ≤ d) (z0 : W) :
    (ball2 H z0).card ≤ 1 + d + d * d := by
  unfold ball2
  have hN : (H.neighborFinset z0).card ≤ d := (H.card_neighborFinset_eq_degree _).le.trans (hH _)
  have hB : ((H.neighborFinset z0).biUnion (fun u => H.neighborFinset u)).card ≤ d * d := by
    calc _ ≤ ∑ u ∈ H.neighborFinset z0, (H.neighborFinset u).card := card_biUnion_le
      _ ≤ ∑ _u ∈ H.neighborFinset z0, d :=
          sum_le_sum (fun u _ => (H.card_neighborFinset_eq_degree _).le.trans (hH _))
      _ = (H.neighborFinset z0).card * d := by rw [sum_const, smul_eq_mul]
      _ ≤ d * d := Nat.mul_le_mul_right _ hN
  calc _ ≤ (H.neighborFinset z0 ∪ (H.neighborFinset z0).biUnion
        (fun u => H.neighborFinset u)).card + 1 := card_insert_le _ _
    _ ≤ (H.neighborFinset z0).card + ((H.neighborFinset z0).biUnion
        (fun u => H.neighborFinset u)).card + 1 := by gcongr; exact card_union_le _ _
    _ ≤ 1 + d + d * d := by omega

lemma far_of_notMem_ball2 {z0 w : W} (h : w ∉ ball2 H z0) :
    w ≠ z0 ∧ ¬ H.Adj z0 w ∧ ∀ u, H.Adj z0 u → ¬ H.Adj u w := by
  unfold ball2 at h
  simp only [mem_insert, mem_union, mem_biUnion, SimpleGraph.mem_neighborFinset, not_or,
    not_exists, not_and] at h
  exact ⟨h.1, h.2.1, fun u hu huw => h.2.2 u hu huw⟩

lemma mem_ball2_self (z0 : W) : z0 ∈ ball2 H z0 := mem_insert_self _ _

lemma mem_ball2_of_adj {z0 w : W} (h : H.Adj z0 w) : w ∈ ball2 H z0 :=
  mem_insert_of_mem (mem_union_left _ (by simpa using h))

/-- The total `F`-degree of the vertices of `C` whose images are adjacent to the label `w`. -/
def load (σ : V ≃ W) (C : Finset V) (w : W) : ℕ :=
  ∑ c ∈ C.filter (fun c => H.Adj w (σ c)), F.degree c

omit [DecidableEq V] [DecidableEq W] in
lemma sum_load (σ : V ≃ W) (C : Finset V) :
    ∑ w, load F H σ C w = ∑ c ∈ C, F.degree c * H.degree (σ c) := by
  unfold load
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm, ← H.card_neighborFinset_eq_degree]
  congr 2
  ext w; simp [H.adj_comm]

/-- **Greedy placement of the centres.**  Starting from a bijection `σ0`, the vertices of `C`
are re-placed one by one, outside the ball of radius two around `z0`, on an independent set of
`H`, so that every label `w` keeps `5 * load ≤ 4n`.  The values on `P0` are not changed.
This is the deterministic replacement of the random placement in the written proof. -/
lemma greedy (d : ℕ) (hd : 0 < d) (hH : ∀ w, H.degree w ≤ d)
    (hcardW : Fintype.card W = Fintype.card V)
    (z0 : W) (P0 C : Finset V) (σ0 : V ≃ W)
    (hP0 : ∀ p ∈ P0, σ0 p ∈ ball2 H z0) (hdisj : Disjoint P0 C)
    (hCdeg : ∀ c ∈ C, 5 * F.degree c ≤ 3 * Fintype.card V)
    (hCsum : ∑ c ∈ C, F.degree c ≤ 2 * Fintype.card V)
    (hCcard : C.card < 200 * d)
    (hn : 413 * (d * d) < Fintype.card V) :
    ∀ C' ⊆ C, ∃ σ : V ≃ W, (∀ p ∈ P0, σ p = σ0 p) ∧
      (∀ c ∈ C', σ c ∉ ball2 H z0) ∧
      (∀ c ∈ C', ∀ c' ∈ C', ¬ H.Adj (σ c) (σ c')) ∧
      (∀ w, 5 * load F H σ C' w ≤ 4 * Fintype.card V) := by
  intro C' hC'
  induction C' using Finset.induction_on with
  | empty =>
    refine ⟨σ0, fun _ _ => rfl, by simp, by simp, fun w => ?_⟩
    simp [load]
  | insert c C' hc ih =>
    have hC'C : C' ⊆ C := (subset_insert _ _).trans hC'
    have hcC : c ∈ C := hC' (mem_insert_self _ _)
    obtain ⟨σ, hσP0, hσfar, hσind, hσload⟩ := ih hC'C
    set n := Fintype.card V with hn_def
    set Wbad : Finset W := univ.filter (fun w => n < 5 * load F H σ C' w) with hWbad
    have hWbadcard : Wbad.card ≤ 10 * d := by
      have h1 : Wbad.card * n ≤ ∑ w ∈ Wbad, 5 * load F H σ C' w := by
        rw [← smul_eq_mul, ← sum_const]
        exact sum_le_sum (fun w hw => (mem_filter.1 hw).2.le)
      have h2 : ∑ w ∈ Wbad, 5 * load F H σ C' w ≤ 5 * ∑ w, load F H σ C' w := by
        rw [← mul_sum]
        exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _))
      have h3 : ∑ w, load F H σ C' w ≤ d * (2 * n) := by
        rw [sum_load]
        calc ∑ c ∈ C', F.degree c * H.degree (σ c) ≤ ∑ c ∈ C', F.degree c * d :=
              sum_le_sum (fun c _ => Nat.mul_le_mul_left _ (hH _))
          _ = d * ∑ c ∈ C', F.degree c := by rw [← sum_mul, mul_comm]
          _ ≤ d * ∑ c ∈ C, F.degree c :=
              Nat.mul_le_mul_left _ (sum_le_sum_of_subset hC'C)
          _ ≤ d * (2 * n) := Nat.mul_le_mul_left _ hCsum
      have hnpos : 0 < n := by
        have : 0 < d * d := Nat.mul_pos hd hd
        omega
      have : Wbad.card * n ≤ (10 * d) * n := by nlinarith
      exact Nat.le_of_mul_le_mul_right this hnpos
    set bad : Finset W := ball2 H z0 ∪ C'.image σ ∪
      C'.biUnion (fun c' => H.neighborFinset (σ c')) ∪
      Wbad.biUnion (fun w => H.neighborFinset w) with hbad
    have hC'card : C'.card < 200 * d := lt_of_le_of_lt (card_le_card hC'C) hCcard
    have hbadcard : bad.card < Fintype.card W := by
      have e1 := card_ball2_le H d hH z0
      have e2 : (C'.image σ).card ≤ C'.card := card_image_le
      have e3 : (C'.biUnion (fun c' => H.neighborFinset (σ c'))).card ≤ C'.card * d := by
        calc _ ≤ ∑ c' ∈ C', (H.neighborFinset (σ c')).card := card_biUnion_le
          _ ≤ ∑ _c' ∈ C', d :=
              sum_le_sum (fun _ _ => (H.card_neighborFinset_eq_degree _).le.trans (hH _))
          _ = C'.card * d := by rw [sum_const, smul_eq_mul]
      have e4 : (Wbad.biUnion (fun w => H.neighborFinset w)).card ≤ Wbad.card * d := by
        calc _ ≤ ∑ w ∈ Wbad, (H.neighborFinset w).card := card_biUnion_le
          _ ≤ ∑ _w ∈ Wbad, d :=
              sum_le_sum (fun _ _ => (H.card_neighborFinset_eq_degree _).le.trans (hH _))
          _ = Wbad.card * d := by rw [sum_const, smul_eq_mul]
      have e5 : bad.card ≤ (1 + d + d * d) + C'.card + C'.card * d + Wbad.card * d := by
        calc bad.card ≤ (ball2 H z0 ∪ C'.image σ ∪
              C'.biUnion (fun c' => H.neighborFinset (σ c'))).card +
              (Wbad.biUnion (fun w => H.neighborFinset w)).card := card_union_le _ _
          _ ≤ (ball2 H z0 ∪ C'.image σ).card +
              (C'.biUnion (fun c' => H.neighborFinset (σ c'))).card +
              (Wbad.biUnion (fun w => H.neighborFinset w)).card := by
                gcongr; exact card_union_le _ _
          _ ≤ (ball2 H z0).card + (C'.image σ).card +
              (C'.biUnion (fun c' => H.neighborFinset (σ c'))).card +
              (Wbad.biUnion (fun w => H.neighborFinset w)).card := by
                gcongr; exact card_union_le _ _
          _ ≤ _ := by gcongr
      have f1 : C'.card * d ≤ 200 * d * d := Nat.mul_le_mul_right _ hC'card.le
      have f2 : Wbad.card * d ≤ 10 * d * d := Nat.mul_le_mul_right _ hWbadcard
      have f3 : d ≤ d * d := Nat.le_mul_self d
      rw [hcardW]
      nlinarith
    obtain ⟨v, -, hv⟩ : ∃ v ∈ (univ : Finset W), v ∉ bad :=
      exists_mem_notMem_of_card_lt_card (by rw [card_univ]; exact hbadcard)
    simp only [hbad, mem_union, mem_image, mem_biUnion, SimpleGraph.mem_neighborFinset,
      not_or, not_exists, not_and] at hv
    obtain ⟨⟨⟨hvB, hvim⟩, hvadj⟩, hvW⟩ := hv
    have hcP0 : c ∉ P0 := fun h => disjoint_left.1 hdisj h hcC
    obtain ⟨σ', hσ'c, hσ'P⟩ := exists_place σ (P0 ∪ C') c (by
      simp only [mem_union, not_or]; exact ⟨hcP0, hc⟩) v (by
      intro p hp
      rcases mem_union.1 hp with hp | hp
      · rw [hσP0 p hp]; intro h; exact hvB (h ▸ hP0 p hp)
      · exact hvim p hp)
    have hσ'C' : ∀ c' ∈ C', σ' c' = σ c' := fun c' h => hσ'P c' (mem_union_right _ h)
    refine ⟨σ', fun p hp => (hσ'P p (mem_union_left _ hp)).trans (hσP0 p hp), ?_, ?_, ?_⟩
    · intro c' hc'
      rcases mem_insert.1 hc' with rfl | hc'
      · rw [hσ'c]; exact hvB
      · rw [hσ'C' c' hc']; exact hσfar c' hc'
    · intro a ha b hb
      rcases mem_insert.1 ha with ha | ha <;> rcases mem_insert.1 hb with hb | hb
      · rw [ha, hb]; exact H.irrefl
      · rw [ha, hσ'c, hσ'C' b hb]; exact fun h => hvadj b hb h.symm
      · rw [hb, hσ'c, hσ'C' a ha]; exact fun h => hvadj a ha h
      · rw [hσ'C' a ha, hσ'C' b hb]; exact hσind a ha b hb
    · intro w
      have hl : load F H σ' (insert c C') w =
          load F H σ C' w + (if H.Adj w v then F.degree c else 0) := by
        unfold load
        rw [filter_insert, hσ'c]
        have hfe : C'.filter (fun c => H.Adj w (σ' c)) = C'.filter (fun c => H.Adj w (σ c)) :=
          filter_congr (fun x hx => by rw [hσ'C' x hx])
        split_ifs with h
        · rw [sum_insert (fun h' => hc (mem_filter.1 h').1), hfe, add_comm]
        · rw [hfe, add_zero]
      rw [hl]
      split_ifs with h
      · have hw : w ∉ Wbad := fun hw => hvW w hw h
        simp only [hWbad, mem_filter, mem_univ, true_and, not_lt] at hw
        have := hCdeg c hcC
        omega
      · simpa using hσload w

end Placement

section Main

variable (F : SimpleGraph V) [DecidableRel F.Adj]

lemma degree_add_degree_le (t : ℕ) (hcod : PairCodegreeLE F t) {u v : V} (huv : u ≠ v) :
    F.degree u + F.degree v ≤ Fintype.card V + t := by
  rw [← F.card_neighborFinset_eq_degree, ← F.card_neighborFinset_eq_degree,
    ← card_union_add_card_inter]
  have h1 := hcod u v huv
  have h2 : (F.neighborFinset u ∪ F.neighborFinset v).card ≤ Fintype.card V := card_le_univ _
  omega

/-- Fewer than `200 d` vertices have degree above `n / (100 d)`. -/
lemma card_centers_lt (t d : ℕ) (hd : 0 < d) (hcod : PairCodegreeLE F t)
    (hn : 20000 * (t * (d * d)) ≤ Fintype.card V) (C : Finset V)
    (hC : ∀ c ∈ C, Fintype.card V < 100 * (d * F.degree c)) : C.card < 200 * d := by
  by_contra h
  obtain ⟨C0, hC0, hC0c⟩ := exists_subset_card_eq (not_lt.1 h)
  set n := Fintype.card V
  have hs := sum_degree_le F t hcod C0
  have hl : C0.card * (n + 1) ≤ 100 * d * ∑ c ∈ C0, F.degree c := by
    rw [mul_sum, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro c hc
    have := hC c (hC0 hc)
    rw [mul_assoc]; omega
  have hch := choose_two_mul_two_le C0.card
  rw [hC0c] at hs hl hch
  set ch := (200 * d).choose 2
  have h1 : 100 * d * (2 * (n + 1)) ≤ 100 * d * (n + t * ch) := by
    calc 100 * d * (2 * (n + 1)) = 200 * d * (n + 1) := by ring
      _ ≤ 100 * d * ∑ c ∈ C0, F.degree c := hl
      _ ≤ 100 * d * (n + t * ch) := Nat.mul_le_mul_left _ hs
  have h2 : 2 * (n + 1) ≤ n + t * ch := Nat.le_of_mul_le_mul_left h1 (by omega)
  have h3 : t * (ch * 2) ≤ t * (200 * d * (200 * d)) := Nat.mul_le_mul_left _ hch
  have h4 : t * (ch * 2) = 2 * (t * ch) := by ring
  have h5 : t * (200 * d * (200 * d)) = 40000 * (t * (d * d)) := by ring
  omega

lemma sum_centers_le (t d : ℕ) (hcod : PairCodegreeLE F t)
    (hn : 20000 * (t * (d * d)) ≤ Fintype.card V) (C : Finset V) (hC : C.card < 200 * d) :
    ∑ c ∈ C, F.degree c ≤ 2 * Fintype.card V := by
  have hs := sum_degree_le F t hcod C
  have hch := choose_two_mul_two_le C.card
  have h1 : C.card * C.card ≤ 200 * d * (200 * d) := Nat.mul_le_mul hC.le hC.le
  have h3 : t * ((C.card).choose 2 * 2) ≤ t * (200 * d * (200 * d)) :=
    Nat.mul_le_mul_left _ (hch.trans h1)
  have h4 : t * ((C.card).choose 2 * 2) = 2 * (t * (C.card).choose 2) := by ring
  have h5 : t * (200 * d * (200 * d)) = 40000 * (t * (d * d)) := by ring
  omega

variable [DecidableEq W]

/-- **Theorem 2 (explicit constant).**  Let `F` and `H` be graphs on `n` vertices with maximum
degrees at most `D` and `d ≥ 1`, and suppose that every two distinct vertices of `F` have at most
`t ≥ 1` common neighbours.  If `n ≥ D + 30000 t d²`, then `F` and `H` pack. -/
theorem packs_of_pairCodegree_explicit (H : SimpleGraph W) [DecidableRel H.Adj]
    (t D d : ℕ) (ht : 1 ≤ t) (hd : 1 ≤ d)
    (hF : ∀ v, F.degree v ≤ D) (hH : ∀ w, H.degree w ≤ d) (hcod : PairCodegreeLE F t)
    (hcard : Fintype.card W = Fintype.card V)
    (hn : D + 30000 * t * d ^ 2 ≤ Fintype.card V) :
    Packs F H := by
  set n := Fintype.card V with hn_def
  have hd0 : 0 < d := hd
  have hdd : d ≤ d * d := Nat.le_mul_self d
  have htdd : d * d ≤ t * (d * d) := Nat.le_mul_of_pos_left _ ht
  have hn1 : D + 30000 * (t * (d * d)) ≤ n := by
    have : 30000 * t * d ^ 2 = 30000 * (t * (d * d)) := by ring
    omega
  have hnpos : 0 < n := by omega
  have : Nonempty V := Fintype.card_pos_iff.1 hnpos
  have : Nonempty W := Fintype.card_pos_iff.1 (hcard ▸ hnpos)
  obtain ⟨g, -, hg⟩ := exists_max_image univ (fun v => F.degree v) univ_nonempty
  have hgD := hF g
  obtain ⟨z0⟩ := (inferInstance : Nonempty W)
  -- centres
  set C : Finset V := univ.filter (fun v => v ≠ g ∧ n < 100 * (d * F.degree v)) with hC_def
  have hn20 : 20000 * (t * (d * d)) ≤ n := by omega
  have hCcard : C.card < 200 * d :=
    card_centers_lt F t d hd0 hcod hn20 C (fun c hc => (mem_filter.1 hc).2.2)
  have hCsum : ∑ c ∈ C, F.degree c ≤ 2 * n := sum_centers_le F t d hcod hn20 C hCcard
  have hCdeg : ∀ c ∈ C, 5 * F.degree c ≤ 3 * n := by
    intro c hc
    have hcg : c ≠ g := (mem_filter.1 hc).2.1
    have h1 := degree_add_degree_le F t hcod hcg
    have h2 := hg c (mem_univ _)
    have h3 : t ≤ t * (d * d) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hnoncenter : ∀ v, v ≠ g → v ∉ C → d * F.degree v ≤ n / 100 := by
    intro v hvg hvC
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have : ¬ (n < 100 * (d * F.degree v)) := fun h => hvC (mem_filter.2 ⟨mem_univ _, hvg, h⟩)
    omega
  -- the pool of non-neighbours of `g`
  set P : Finset V := univ.filter (fun v => v ≠ g ∧ ¬ F.Adj g v ∧ v ∉ C) with hP_def
  have hPcard : n ≤ P.card + 1 + D + C.card := by
    have hsub : (univ : Finset V) ⊆ P ∪ insert g (F.neighborFinset g ∪ C) := by
      intro v _
      by_cases h1 : v = g
      · exact mem_union_right _ (h1 ▸ mem_insert_self _ _)
      by_cases h2 : F.Adj g v
      · exact mem_union_right _ (mem_insert_of_mem (mem_union_left _ (by simpa using h2)))
      by_cases h3 : v ∈ C
      · exact mem_union_right _ (mem_insert_of_mem (mem_union_right _ h3))
      exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1, h2, h3⟩)
    have e1 := card_le_card hsub
    have e2 := card_union_le P (insert g (F.neighborFinset g ∪ C))
    have e3 := card_insert_le g (F.neighborFinset g ∪ C)
    have e4 := card_union_le (F.neighborFinset g) C
    rw [F.card_neighborFinset_eq_degree, ] at e4
    rw [card_univ] at e1
    omega
  set k := H.degree z0 with hk_def
  have hk : k ≤ d := hH z0
  have hPk : 4 * t * k * k + 4 * k ≤ P.card := by
    have h1 : 4 * t * k * k ≤ 4 * (t * (d * d)) := by
      have : k * k ≤ d * d := Nat.mul_le_mul hk hk
      calc 4 * t * k * k = 4 * (t * (k * k)) := by ring
        _ ≤ 4 * (t * (d * d)) := by gcongr
    omega
  obtain ⟨I, hIP, hIcard, hIind⟩ := exists_indep F t hcod k P hPk
  have hIg : ∀ i ∈ I, i ≠ g := fun i hi => (mem_filter.1 (hIP hi)).2.1
  have hgI : ∀ i ∈ I, ¬ F.Adj g i := fun i hi => (mem_filter.1 (hIP hi)).2.2.1
  have hIC : ∀ i ∈ I, i ∉ C := fun i hi => (mem_filter.1 (hIP hi)).2.2.2
  -- step 1: send `g` to `z0`
  obtain ⟨σ1, hσ1g, -⟩ := exists_place (Fintype.equivOfCardEq hcard.symm) ∅ g
    (notMem_empty _) z0 (by simp)
  -- step 2: fill the neighbourhood of `z0` by the independent set `I`
  have step2 : ∀ I' ⊆ I, ∃ σ : V ≃ W, σ g = z0 ∧ ∀ i ∈ I', H.Adj z0 (σ i) := by
    intro I' hI'
    induction I' using Finset.induction_on with
    | empty => exact ⟨σ1, hσ1g, by simp⟩
    | insert i I' hi ih =>
      obtain ⟨σ, hσg, hσI⟩ := ih ((subset_insert _ _).trans hI')
      have hiI : i ∈ I := hI' (mem_insert_self _ _)
      have hlt : (I'.image σ).card < (H.neighborFinset z0).card := by
        calc (I'.image σ).card ≤ I'.card := card_image_le
          _ < (insert i I').card := by rw [card_insert_of_notMem hi]; omega
          _ ≤ I.card := card_le_card hI'
          _ = _ := by rw [hIcard, H.card_neighborFinset_eq_degree]
      obtain ⟨v, hvN, hvI⟩ := exists_mem_notMem_of_card_lt_card hlt
      rw [SimpleGraph.mem_neighborFinset] at hvN
      obtain ⟨σ', hσ'i, hσ'P⟩ := exists_place σ (insert g I') i (by
        simp only [mem_insert, not_or]; exact ⟨hIg i hiI, hi⟩) v (by
        intro p hp
        rcases mem_insert.1 hp with hp | hp
        · rw [hp, hσg]; exact hvN.ne
        · intro h; exact hvI (mem_image.2 ⟨p, hp, h⟩))
      refine ⟨σ', by rw [hσ'P g (mem_insert_self _ _), hσg], ?_⟩
      intro j hj
      rcases mem_insert.1 hj with hj | hj
      · rw [hj, hσ'i]; exact hvN
      · rw [hσ'P j (mem_insert_of_mem hj)]; exact hσI j hj
  obtain ⟨σ2, hσ2g, hσ2I⟩ := step2 I subset_rfl
  have hNimg : H.neighborFinset z0 ⊆ I.image σ2 := by
    have hsub : I.image σ2 ⊆ H.neighborFinset z0 := by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hw
      simpa using hσ2I i hi
    rw [eq_of_subset_of_card_le hsub (by
      rw [card_image_of_injective _ σ2.injective, hIcard, H.card_neighborFinset_eq_degree])]
  -- step 3: greedy placement of the centres
  have hP0 : ∀ p ∈ insert g I, σ2 p ∈ ball2 H z0 := by
    intro p hp
    rcases mem_insert.1 hp with hp | hp
    · rw [hp, hσ2g]; exact mem_ball2_self H z0
    · exact mem_ball2_of_adj H (hσ2I p hp)
  have hdisj : Disjoint (insert g I) C := by
    rw [disjoint_left]
    intro p hp hpC
    rcases mem_insert.1 hp with hp | hp
    · exact (mem_filter.1 hpC).2.1 hp
    · exact hIC p hp hpC
  have hn413 : 413 * (d * d) < n := by omega
  obtain ⟨σ3, hσ3P0, hσ3far, hσ3ind, hσ3load⟩ :=
    greedy F H d hd0 hH hcard z0 (insert g I) C σ2 hP0 hdisj hCdeg hCsum hCcard hn413 C subset_rfl
  have hσ3g : σ3 g = z0 := (hσ3P0 g (mem_insert_self _ _)).trans hσ2g
  have hσ3I : ∀ i ∈ I, σ3 i = σ2 i := fun i hi => hσ3P0 i (mem_insert_of_mem hi)
  have hσ3Iadj : ∀ i ∈ I, H.Adj z0 (σ3 i) := fun i hi => (hσ3I i hi).symm ▸ hσ2I i hi
  have far : ∀ c ∈ C, σ3 c ≠ z0 ∧ ¬ H.Adj z0 (σ3 c) ∧ ∀ u, H.Adj z0 u → ¬ H.Adj u (σ3 c) :=
    fun c hc => far_of_notMem_ball2 H (hσ3far c hc)
  -- step 4: the completion lemma
  apply packs_of_fixed F H (insert g (I ∪ C)) σ3 d (n / 100) (n / 100 + 4 * n / 5) hd0 hH
  · -- the fixed placement has no conflicts
    intro s hs s' hs' hss'
    simp only [mem_insert, mem_union] at hs hs'
    rcases hs with hs | hs | hs <;> rcases hs' with hs' | hs' | hs'
    · rw [hs, hs'] at hss'; exact absurd hss' F.irrefl
    · rw [hs] at hss'; exact absurd hss' (hgI s' hs')
    · rw [hs, hσ3g]; exact (far s' hs').2.1
    · rw [hs'] at hss'; exact absurd hss'.symm (hgI s hs)
    · exact absurd hss' (hIind s hs s' hs')
    · exact (far s' hs').2.2 _ (hσ3Iadj s hs)
    · rw [hs', hσ3g]; exact fun h => (far s hs).2.1 h.symm
    · exact fun h => (far s hs).2.2 _ (hσ3Iadj s' hs') h.symm
    · exact hσ3ind s (by simpa using hs) s' (by simpa using hs')
  · -- unpinned vertices have small degree
    intro v hv
    simp only [mem_insert, mem_union, not_or] at hv
    exact hnoncenter v hv.1 hv.2.2
  · -- the neighbourhood of a free label carries little pinned degree
    intro w hw
    have hwz : ¬ H.Adj w z0 := by
      intro h
      obtain ⟨i, hi, hiw⟩ := mem_image.1 (hNimg (by simpa using h.symm))
      exact hw i (mem_insert_of_mem (mem_union_left _ hi)) (by rw [hσ3I i hi]; exact hiw)
    have hsplit : (insert g (I ∪ C)).filter (fun u => H.Adj w (σ3 u)) =
        I.filter (fun u => H.Adj w (σ3 u)) ∪ C.filter (fun u => H.Adj w (σ3 u)) := by
      rw [filter_insert, hσ3g]; simp only [hwz, ↓reduceIte, filter_union]
    have hIC' : Disjoint (I.filter (fun u => H.Adj w (σ3 u)))
        (C.filter (fun u => H.Adj w (σ3 u))) :=
      disjoint_filter_filter (disjoint_left.2 hIC)
    rw [hsplit, sum_union hIC']
    apply add_le_add
    · set U := I.filter (fun u => H.Adj w (σ3 u))
      have hU : U.card ≤ d := by
        calc U.card ≤ (univ.filter (fun u => H.Adj w (σ3 u))).card :=
              card_le_card (fun u hu => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2⟩)
          _ = H.degree w := card_filter_adj_comp H σ3 w
          _ ≤ d := hH w
      have h1 : d * ∑ u ∈ U, F.degree u ≤ d * (n / 100) := by
        rw [mul_sum]
        calc ∑ u ∈ U, d * F.degree u ≤ ∑ _u ∈ U, n / 100 := by
              apply sum_le_sum; intro u hu
              have hu' := (mem_filter.1 hu).1
              exact hnoncenter u (hIg u hu') (hIC u hu')
          _ = U.card * (n / 100) := by rw [sum_const, smul_eq_mul]
          _ ≤ d * (n / 100) := Nat.mul_le_mul_right _ hU
      exact Nat.le_of_mul_le_mul_left h1 hd0
    · have := hσ3load w
      unfold load at this
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      omega
  · -- the final counting inequality
    have e1 := card_insert_le g (I ∪ C)
    have e2 := card_union_le I C
    rw [hIcard] at e2
    omega

end Main

section Statements

/-- The switching criterion used for bounded first degree in the written proof: graphs on `n`
vertices with maximum degrees at most `D` and `d ≥ 1` pack when `n > 2Dd + 2`.  This is a slightly
weaker variant of the Sauer–Spencer theorem (which only needs `n > 2Dd`), matching the written
proof's hypothesis. -/
theorem packs_of_two_mul_lt [DecidableEq W] (F : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel F.Adj] [DecidableRel H.Adj] (D d : ℕ) (hd : 1 ≤ d)
    (hF : ∀ v, F.degree v ≤ D) (hH : ∀ w, H.degree w ≤ d)
    (hcard : Fintype.card W = Fintype.card V) (hn : 2 * D * d + 2 < Fintype.card V) :
    Packs F H := by
  apply packs_of_fixed F H ∅ (Fintype.equivOfCardEq hcard.symm) d (D * d) 0 hd hH (by simp)
  · intro v _
    rw [mul_comm D d]; exact Nat.mul_le_mul_left _ (hF v)
  · intro w _; simp
  · have : 2 * D * d = D * d + D * d := by ring
    simp only [card_empty]
    omega

end Statements

end PackingBoundedCodegree

open PackingBoundedCodegree in
/-- **Theorem 2 of `results/packing-bounded-codegree`.**  For every positive integer `t` there is
a constant `C` (one may take `C = 30000 t`) such that: if `F` and `H` are simple graphs on `n`
vertices with maximum degrees at most `D ≥ 1` and `d ≥ 1`, and every two distinct vertices of `F`
have at most `t` common neighbours, then `F` and `H` pack whenever `n ≥ D + C d²`.
The hypothesis `1 ≤ D` mirrors the written statement and is not needed by the proof
(see `packs_of_pairCodegree_explicit`). -/
theorem PackingBoundedCodegree.theorem2 (t : ℕ) (ht : 1 ≤ t) :
    ∃ C : ℕ, ∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
      (F : SimpleGraph V) (H : SimpleGraph W) [DecidableRel F.Adj] [DecidableRel H.Adj]
      (n D d : ℕ), Fintype.card V = n → Fintype.card W = n → 1 ≤ D → 1 ≤ d →
      (∀ v, F.degree v ≤ D) → (∀ w, H.degree w ≤ d) → PairCodegreeLE F t →
      D + C * d ^ 2 ≤ n → Packs F H := by
  refine ⟨30000 * t, ?_⟩
  intro V W _ _ _ _ F H _ _ n D d hV hW _ hd hF hH hcod hn
  exact packs_of_pairCodegree_explicit F H t D d ht hd hF hH hcod (hW.trans hV.symm)
    (by rw [hV]; exact hn)

