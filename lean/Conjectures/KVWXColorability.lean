import Conjectures.KVWXColorability.Count

/-!
# Colorable graphs with exactly independent edge sets

For every `ε > 0` there are `κ > 0` and `N` such that for all `n ≥ N` and all integers
`q ≥ n^(1/2+ε)` some probability law on `q`-colorable graphs on `n` labelled vertices makes every
set of at most `κ (log n)^2` edge indicators jointly uniform and independent
(`exact_moments`). Consequently no polynomial of degree at most `κ (log n)^2` which is at least one
on every `q`-colorable graph has mean less than one under `G(n,1/2)` (`no_weak_separation`), which
is Conjecture 2.19 of Kothari, Vempala, Wein and Xu.

The written proof is `results/kvwx-colorability/ROOTED.md` and `EXACT.md`.

* `KVWXColorability/Moments.lean`: the general correction from approximate to exact moments.
* `KVWXColorability/Blocks.lean`: two-connected blocks and hypergraph forests.
* `KVWXColorability/Cube.lean`: hypercontractivity on the sign cube.
* `KVWXColorability/Rows.lean`: the rooted-block row densities.
* `KVWXColorability/Expansion.lean`, `Trees.lean`, `Glue.lean`, `Bound.lean`, `Count.lean`: the
  signed expansion, the tree classes, their cancellation and the count.
-/

open Finset
open scoped BigOperators

namespace KVWXColorability

variable {n q T : ℕ}

/-! ### From sign moments to graphs -/

/-- The pairs `(i, j)` with `i < j`. -/
def pairs (n : ℕ) : Finset (Fin n × Fin n) := univ.filter (fun e => e.1 < e.2)

/-- A law on sign vectors with fair moments up to degree `d`, all of whose outcomes are properly
colored, gives a law on colorable graphs with independent edge sets of size at most `d`. -/
lemma graph_law {Ω : Type*} [Fintype Ω] (x : Ω → Sym2 (Fin n) → ℝ)
    (hx : ∀ ω e, x ω e = 1 ∨ x ω e = -1) (W : Ω → ℝ) (hW : ∀ ω, 0 ≤ W ω) (d : ℝ) (hd : 0 ≤ d)
    (hmom : ∀ A ⊆ allPairs (univ : Finset (Fin n)), (A.card : ℝ) ≤ d →
      ∑ ω, W ω * chi x A ω = if A = ∅ then 1 else 0)
    (hcol : ∀ ω, ∃ c : Fin n → Fin q, ∀ a b, a < b → x ω s(a, b) = 1 → c a ≠ c b) :
    ∃ S : Finset (Finset (Fin n × Fin n)), ∃ w : Finset (Fin n × Fin n) → ℝ,
      (∀ E ∈ S, 0 ≤ w E ∧ ∃ c : Fin n → Fin q, ∀ e ∈ E, e.1 < e.2 ∧ c e.1 ≠ c e.2) ∧
      (∑ E ∈ S, w E) = 1 ∧
      ∀ A : Finset (Fin n × Fin n), (∀ e ∈ A, e.1 < e.2) → (A.card : ℝ) ≤ d →
        ∀ B : Finset (Fin n × Fin n), B ⊆ A →
          (∑ E ∈ S, if E ∩ A = B then w E else 0) = ((1 : ℝ) / 2) ^ A.card := by
  classical
  set graph : Ω → Finset (Fin n × Fin n) := fun ω =>
    (pairs n).filter (fun p => x ω s(p.1, p.2) = 1) with hgraph
  set S := univ.image graph with hS
  set w : Finset (Fin n × Fin n) → ℝ := fun E => ∑ ω ∈ univ.filter (fun ω => graph ω = E), W ω
    with hw
  have hmaps : ∀ ω ∈ (univ : Finset Ω), graph ω ∈ S := fun ω _ => mem_image_of_mem _ (mem_univ _)
  have htotal : ∑ E ∈ S, w E = 1 := by
    rw [hw, sum_fiberwise_of_maps_to hmaps]
    have := hmom ∅ (empty_subset _) (by simpa using hd)
    simpa using this
  refine ⟨S, w, fun E hE => ⟨sum_nonneg fun ω _ => hW ω, ?_⟩, htotal, fun A hA hAd B hB => ?_⟩
  · obtain ⟨ω, _, rfl⟩ := mem_image.1 hE
    obtain ⟨c, hc⟩ := hcol ω
    refine ⟨c, fun e he => ?_⟩
    obtain ⟨h1, h2⟩ := mem_filter.1 he
    have h3 := (mem_filter.1 h1).2
    exact ⟨h3, hc _ _ h3 h2⟩
  have h1 : (∑ E ∈ S, if E ∩ A = B then w E else 0)
      = ∑ ω, if graph ω ∩ A = B then W ω else 0 := by
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun E _ => ?_
    rw [sum_congr rfl (g := fun ω => if E ∩ A = B then W ω else 0)
      (fun ω h => by rw [(mem_filter.1 h).2])]
    split
    · rfl
    · rw [sum_const_zero]
  set σ : Fin n × Fin n → ℝ := fun p => if p ∈ B then 1 else -1 with hσ
  have h2 : ∀ ω, (if graph ω ∩ A = B then (1 : ℝ) else 0)
      = (1 / 2) ^ A.card * ∏ p ∈ A, (σ p * x ω s(p.1, p.2) + 1) := by
    intro ω
    have hmem : ∀ p ∈ A, (p ∈ graph ω ↔ x ω s(p.1, p.2) = 1) := by
      intro p hp
      rw [hgraph]
      dsimp only
      rw [mem_filter, pairs, mem_filter]
      exact ⟨And.right, fun h => ⟨⟨mem_univ _, hA p hp⟩, h⟩⟩
    have hfac : ∀ p ∈ A, σ p * x ω s(p.1, p.2) + 1
        = if (p ∈ graph ω ↔ p ∈ B) then 2 else 0 := by
      intro p hp
      simp only [hmem p hp]
      rcases hx ω s(p.1, p.2) with h | h <;> by_cases hB' : p ∈ B <;>
        simp only [hσ, h, hB', ite_true, ite_false] <;> norm_num
    have heq : (graph ω ∩ A = B) ↔ ∀ p ∈ A, (p ∈ graph ω ↔ p ∈ B) := by
      constructor
      · intro h p hp
        rw [← h, mem_inter]
        exact ⟨fun h' => ⟨h', hp⟩, And.left⟩
      · intro h
        ext p
        rw [mem_inter]
        exact ⟨fun h' => (h p h'.2).1 h'.1, fun h' => ⟨(h p (hB h')).2 h', hB h'⟩⟩
    rw [prod_congr rfl hfac]
    split
    · next hc =>
      rw [prod_congr rfl (g := fun _ => (2 : ℝ)) (fun p hp => ite_eq_left ((heq.1 hc) p hp)),
        prod_const, ← mul_pow]
      norm_num
    · next hc =>
      have : ∃ p ∈ A, ¬ (p ∈ graph ω ↔ p ∈ B) := by
        by_contra h
        push Not at h
        exact hc (heq.2 h)
      obtain ⟨p, hp, hn⟩ := this
      rw [prod_eq_zero hp (ite_eq_right hn), mul_zero]
  have h3 : ∑ ω, W ω * ∏ p ∈ A, (σ p * x ω s(p.1, p.2) + 1) = 1 := by
    have hinj : Set.InjOn (Sym2.mk.uncurry) (A : Set (Fin n × Fin n)) := by
      intro p hp p' hp' h
      rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso
        have a := hA p hp
        have b := hA p' hp'
        rw [h1, h2] at a
        exact lt_asymm a b
    have hterm : ∀ t ∈ A.powerset,
        ∑ ω, W ω * ∏ p ∈ t, (σ p * x ω s(p.1, p.2)) = if t = ∅ then 1 else 0 := by
      intro t ht
      rw [mem_powerset] at ht
      set At := t.image (Sym2.mk.uncurry) with hAt
      have hsub : At ⊆ allPairs univ := by
        intro e he
        obtain ⟨p, hp, rfl⟩ := mem_image.1 he
        refine mem_allPairs.2 ⟨?_, fun _ _ => mem_univ _⟩
        rw [Function.uncurry_apply_pair, Sym2.mk_isDiag_iff]
        exact (hA p (ht hp)).ne
      have hcard : (At.card : ℝ) ≤ d :=
        le_trans (by exact_mod_cast card_image_le.trans (card_le_card ht)) hAd
      have h4 : ∀ ω, chi x At ω = ∏ p ∈ t, x ω s(p.1, p.2) := by
        intro ω
        unfold chi
        rw [hAt, prod_image (hinj.mono (coe_subset.2 ht))]
        rfl
      have h5 : ∑ ω, W ω * ∏ p ∈ t, (σ p * x ω s(p.1, p.2))
          = (∏ p ∈ t, σ p) * ∑ ω, W ω * chi x At ω := by
        rw [mul_sum]
        refine sum_congr rfl fun ω _ => ?_
        rw [prod_mul_distrib, h4]; ring
      rw [h5, hmom At hsub hcard]
      by_cases h0 : t = ∅
      · subst h0; simp [hAt]
      · rw [ite_eq_right h0, ite_eq_right, mul_zero]
        rwa [hAt, image_eq_empty]
    simp only [prod_add, prod_const_one, mul_one, mul_sum]
    rw [sum_comm, sum_congr rfl hterm, sum_ite_eq' A.powerset ∅ (fun _ => (1 : ℝ)),
      ite_eq_left (empty_mem_powerset A)]
  rw [h1]
  have h4 : ∀ ω, (if graph ω ∩ A = B then W ω else 0)
      = (1 / 2) ^ A.card * (W ω * ∏ p ∈ A, (σ p * x ω s(p.1, p.2) + 1)) := by
    intro ω
    have := h2 ω
    have e : (if graph ω ∩ A = B then W ω else 0)
        = W ω * (if graph ω ∩ A = B then (1 : ℝ) else 0) := by
      split <;> simp
    rw [e, this]; ring
  simp only [h4]
  rw [← mul_sum, h3, mul_one]

/-! ### The planted law before correction -/

/-- An outcome: background signs, row signs, colors and tags. -/
abbrev Outcome (n q : ℕ) :=
  (Sym2 (Fin n) → Bool) × (Fin n → Fin n → Bool) × (Fin n → Fin q) × (Sym2 (Fin n) → Fin 3)

/-- The sign of the pair `e`: `-1` if its ends have the same color, else the sign selected by the
tag. -/
def sample (ω : Outcome n q) (e : Sym2 (Fin n)) : ℝ :=
  if Mono ω.2.2.1 e then -1
  else if ω.2.2.2 e = 0 then sgn (ω.1 e)
  else if ω.2.2.2 e = 1 then sgn (ω.2.1 e.inf e.sup)
  else sgn (ω.2.1 e.sup e.inf)

/-- The weight of an outcome, with the clipped and normalised rows. -/
noncomputable def law (q T : ℕ) (ω : Outcome n q) : ℝ :=
  (∏ i, rhoHat q T i ω.1 (ω.2.1 i)) / Fintype.card (Outcome n q)

lemma sample_cases (ω : Outcome n q) (e : Sym2 (Fin n)) : sample ω e = 1 ∨ sample ω e = -1 := by
  unfold sample
  split_ifs
  · exact Or.inr rfl
  all_goals exact sgn_eq _

lemma sample_proper (ω : Outcome n q) (a b : Fin n) (_ : a < b) (h : sample ω s(a, b) = 1) :
    ω.2.2.1 a ≠ ω.2.2.1 b := by
  intro hc
  rw [sample, ite_eq_left ((mono_mk _ a b).2 hc)] at h
  norm_num at h

lemma law_nonneg (ω : Outcome n q) : 0 ≤ law q T ω :=
  div_nonneg (prod_nonneg fun _ _ => rhoHat_nonneg _ _ _ _ _) (Nat.cast_nonneg _)

/-- The sign of a test set splits into a part independent of the rows and one monomial per row. -/
lemma chi_sample {A : Finset (Sym2 (Fin n))} (hA : ∀ e ∈ A, ¬ e.IsDiag) (ω : Outcome n q) :
    chi sample A ω = (∏ e ∈ A, baseSign ω.1 ω.2.2.1 ω.2.2.2 e) *
      ∏ i, mono (outN A ω.2.2.1 ω.2.2.2 i) (ω.2.1 i) := by
  classical
  obtain ⟨X, Z, L, τ⟩ := ω
  dsimp only
  set G := A.filter (fun e => ¬ Mono L e ∧ ¬ τ e = 0) with hG
  set D := (univ : Finset (Fin n × Fin n)).filter (fun p => p.2 ∈ outN A L τ p.1) with hD
  set val : Sym2 (Fin n) → ℝ := fun e =>
    if τ e = 1 then sgn (Z e.inf e.sup) else sgn (Z e.sup e.inf) with hval
  have h1 : ∏ i, mono (outN A L τ i) (Z i) = ∏ p ∈ D, sgn (Z p.1 p.2) := by
    refine (prod_finset_product D univ (fun i => outN A L τ i) (fun p => ?_)
      (f := fun p => sgn (Z p.1 p.2))).symm
    simp [hD]
  have hmemD : ∀ p : Fin n × Fin n, p ∈ D ↔ s(p.1, p.2) ∈ A ∧ ¬ Mono L s(p.1, p.2) ∧
      τ s(p.1, p.2) = if p.1 < p.2 then 1 else 2 := by
    intro p
    simp [hD, outN]
  have hdir : ∀ a b : Fin n, a ≠ b → τ s(a, b) = (if a < b then 1 else 2) →
      sgn (Z a b) = val s(a, b) := by
    intro a b hab ht
    rcases lt_or_gt_of_ne hab with h | h
    · rw [ite_eq_left h] at ht
      simp only [hval, ht, ite_true]
      rw [show (s(a, b) : Sym2 (Fin n)).inf = a by simp [inf_eq_left.2 h.le],
        show (s(a, b) : Sym2 (Fin n)).sup = b by simp [sup_eq_right.2 h.le]]
    · rw [ite_eq_right (not_lt_of_gt h)] at ht
      simp only [hval, ht]
      rw [ite_eq_right (by decide),
        show (s(a, b) : Sym2 (Fin n)).inf = b by simp [inf_eq_right.2 h.le],
        show (s(a, b) : Sym2 (Fin n)).sup = a by simp [sup_eq_left.2 h.le]]
  have h2 : ∏ p ∈ D, sgn (Z p.1 p.2) = ∏ e ∈ G, val e := by
    refine prod_bij (fun p _ => s(p.1, p.2)) (fun p hp => ?_) (fun p hp p' hp' h => ?_)
      (fun e he => ?_) (fun p hp => ?_)
    · obtain ⟨h1, h2, h3⟩ := (hmemD p).1 hp
      refine mem_filter.2 ⟨h1, h2, ?_⟩
      rw [h3]; split <;> decide
    · obtain ⟨h1, _, h3⟩ := (hmemD p).1 hp
      obtain ⟨_, _, h3'⟩ := (hmemD p').1 hp'
      rcases Sym2.eq_iff.1 h with ⟨a, b⟩ | ⟨a, b⟩
      · exact Prod.ext a b
      exfalso
      have hne : p.1 ≠ p.2 := fun c => hA _ h1 (by rw [Sym2.mk_isDiag_iff, c])
      rw [h, h3', ← a, ← b] at h3
      rcases lt_or_gt_of_ne hne with hl | hl
      · rw [ite_eq_right (not_lt_of_gt hl), ite_eq_left hl] at h3
        exact absurd h3 (by decide)
      · rw [ite_eq_left hl, ite_eq_right (not_lt_of_gt hl)] at h3
        exact absurd h3 (by decide)
    · obtain ⟨heA, hm, ht⟩ := mem_filter.1 he
      have hd := hA e heA
      clear he
      induction e using Sym2.ind with
      | _ x y =>
        rw [Sym2.mk_isDiag_iff] at hd
        obtain ⟨a, b, hab, he'⟩ : ∃ a b : Fin n, a < b ∧ s(x, y) = s(a, b) := by
          rcases lt_or_gt_of_ne hd with h | h
          · exact ⟨x, y, h, rfl⟩
          · exact ⟨y, x, h, Sym2.eq_swap⟩
        rw [he'] at heA hm ht ⊢
        have : τ s(a, b) = 1 ∨ τ s(a, b) = 2 := by
          have key : ∀ k : Fin 3, ¬ k = 0 → k = 1 ∨ k = 2 := by decide
          exact key _ ht
        rcases this with h | h
        · exact ⟨(a, b), (hmemD _).2 ⟨heA, hm, by rw [ite_eq_left hab]; exact h⟩, rfl⟩
        · refine ⟨(b, a), (hmemD _).2 ?_, Sym2.eq_swap⟩
          dsimp only
          rw [Sym2.eq_swap, ite_eq_right (not_lt_of_gt hab)]
          exact ⟨heA, hm, h⟩
    · obtain ⟨h1, _, h3⟩ := (hmemD p).1 hp
      exact hdir _ _ (fun c => hA _ h1 (by rw [Sym2.mk_isDiag_iff, c])) h3
  have h3 : ∀ e ∈ A, sample (X, Z, L, τ) e
      = baseSign X L τ e * (if ¬ Mono L e ∧ ¬ τ e = 0 then val e else 1) := by
    intro e _
    unfold sample baseSign
    dsimp only
    by_cases hm : Mono L e
    · simp [hm]
    by_cases ht : τ e = 0
    · simp [hm, ht]
    simp only [hm, ht, ite_false, not_false_eq_true, and_self, ite_true, one_mul, hval]
  unfold chi
  rw [prod_congr rfl h3, prod_mul_distrib, h1, h2, hG, prod_filter]

/-- A sum over outcomes is an average over its four components. -/
lemma sum_law (f : Outcome n q → ℝ) :
    ∑ ω, law q T ω * f ω = 𝔼 X : Sym2 (Fin n) → Bool, 𝔼 L : Fin n → Fin q,
      𝔼 τ : Sym2 (Fin n) → Fin 3, 𝔼 Z : Fin n → Fin n → Bool,
        (∏ i, rhoHat q T i X (Z i)) * f (X, Z, L, τ) := by
  have h1 : ∑ ω, law q T ω * f ω
      = 𝔼 ω : Outcome n q, (∏ i, rhoHat q T i ω.1 (ω.2.1 i)) * f ω := by
    rw [Fintype.expect_eq_sum_div_card, sum_div]
    exact sum_congr rfl fun ω _ => by unfold law; ring
  rw [h1, ← univ_product_univ, expect_product]
  refine expect_congr rfl fun X _ => ?_
  rw [← univ_product_univ, expect_product, expect_comm]
  rw [← univ_product_univ, expect_product]

/-- The clipped and normalised rows give a probability law. -/
lemma sum_law_eq_one (hq : 0 < q) : ∑ ω : Outcome n q, law q T ω = 1 := by
  have : Nonempty (Fin q) := Fin.pos_iff_nonempty.1 hq
  have h := sum_law (n := n) (q := q) (T := T) (fun _ => 1)
  simp only [mul_one] at h
  have h1 : ∀ X : Sym2 (Fin n) → Bool,
      𝔼 Z : Fin n → Fin n → Bool, ∏ i, rhoHat q T i X (Z i) = 1 := by
    intro X
    rw [expect_pi_prod (fun i z => rhoHat q T i X z)]
    exact prod_eq_one fun i _ => expect_rhoHat q T i X
  rw [h]
  simp only [h1, Fintype.expect_const]

/-- The difference of two products. -/
lemma abs_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℝ) (M : ℝ)
    (hM : 1 ≤ M) (ha : ∀ i ∈ s, |a i| ≤ M) (hb : ∀ i ∈ s, |b i| ≤ M) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ M ^ s.card * ∑ i ∈ s, |a i - b i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hM0 : 0 ≤ M := le_trans zero_le_one hM
    have h1 := ih (fun i hi => ha i (mem_insert_of_mem hi))
      (fun i hi => hb i (mem_insert_of_mem hi))
    have h2 : |∏ i ∈ s, b i| ≤ M ^ s.card := by
      rw [abs_prod, ← prod_const]
      exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => hb i (mem_insert_of_mem hi)
    rw [prod_insert hj, prod_insert hj, sum_insert hj, card_insert_of_notMem hj]
    have h3 : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i
        = a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i := by ring
    rw [h3]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, pow_succ]
    have h4 := mul_le_mul (ha j (mem_insert_self _ _)) h1 (abs_nonneg _) hM0
    have h5 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (a j - b j))
    have h6 : M ^ s.card * |a j - b j| ≤ M ^ s.card * M * |a j - b j| :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (pow_nonneg hM0 _) hM) (abs_nonneg _)
    linear_combination h4 + h5 + h6

/-- Clipping and normalising the rows changes a moment very little. -/
lemma moment_sub_le (hq : 1 ≤ q) (hn : 1 ≤ n) {A : Finset (Sym2 (Fin n))}
    (hA : ∀ e ∈ A, ¬ e.IsDiag) (η : ℝ)
    (hη : ∀ i : Fin n, 𝔼 X : Sym2 (Fin n) → Bool, negMass q T i X ≤ η) :
    |∑ ω : Outcome n q, law q T ω * chi sample A ω - ∑ κ ∈ valids T A, wt q A κ|
      ≤ ((6 * (n : ℝ) ^ 2) ^ (T + 1) ^ 2) ^ (verts A).card * (2 * (verts A).card * η) := by
  classical
  set R : ℝ := (6 * (n : ℝ) ^ 2) ^ (T + 1) ^ 2 with hR
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact one_le_pow₀ (by nlinarith)
  set a : (Sym2 (Fin n) → Bool) → (Fin n → Fin q) → (Sym2 (Fin n) → Fin 3) → Fin n → ℝ :=
    fun X L τ i => 𝔼 z : Fin n → Bool, rhoHat q T i X z * mono (outN A L τ i) z with ha
  set b : (Sym2 (Fin n) → Bool) → (Fin n → Fin q) → (Sym2 (Fin n) → Fin 3) → Fin n → ℝ :=
    fun X L τ i => 𝔼 z : Fin n → Bool, rho q T i X z * mono (outN A L τ i) z with hb
  have h1 : ∑ ω : Outcome n q, law q T ω * chi sample A ω
      = 𝔼 X : Sym2 (Fin n) → Bool, 𝔼 L : Fin n → Fin q, 𝔼 τ : Sym2 (Fin n) → Fin 3,
        (∏ e ∈ A, baseSign X L τ e) * ∏ i, a X L τ i := by
    rw [sum_law]
    refine expect_congr rfl fun X _ => expect_congr rfl fun L _ => expect_congr rfl fun τ _ => ?_
    simp only [ha]
    rw [← expect_pi_prod (fun i z => rhoHat q T i X z * mono (outN A L τ i) z), mul_expect]
    refine expect_congr rfl fun Z _ => ?_
    rw [chi_sample hA, prod_mul_distrib]
    dsimp only
    ring
  have h2 := signed_expansion (q := q) T hA
  change (𝔼 X : Sym2 (Fin n) → Bool, 𝔼 L : Fin n → Fin q, 𝔼 τ : Sym2 (Fin n) → Fin 3,
    (∏ e ∈ A, baseSign X L τ e) * ∏ i, b X L τ i) = _ at h2
  have h3 : ∀ X L τ, |(∏ e ∈ A, baseSign X L τ e) * ∏ i, a X L τ i
        - (∏ e ∈ A, baseSign X L τ e) * ∏ i, b X L τ i|
      ≤ R ^ (verts A).card * ∑ i ∈ verts A, 2 * negMass q T i X := by
    intro X L τ
    have hbase : |∏ e ∈ A, baseSign X L τ e| = 1 := by
      rw [abs_prod]
      refine prod_eq_one fun e _ => ?_
      unfold baseSign
      split_ifs
      · simp
      · rcases sgn_eq (X e) with h | h <;> simp [h]
      · simp
    have hout : ∀ i ∉ verts A, outN A L τ i = ∅ := by
      intro i hi
      refine eq_empty_of_forall_notMem fun j hj => hi ?_
      exact mem_verts.2 ⟨_, (mem_filter.1 hj).2.1, Sym2.mem_mk_left _ _⟩
    have hres : ∀ f : Fin n → ℝ, (∀ i ∉ verts A, f i = 1) → ∏ i, f i = ∏ i ∈ verts A, f i :=
      fun f hf => (prod_subset (subset_univ _) fun i _ hi => hf i hi).symm
    have ha1 : ∀ i ∉ verts A, a X L τ i = 1 := by
      intro i hi
      simp only [ha, hout i hi, mono, prod_empty, mul_one, expect_rhoHat]
    have hb1 : ∀ i ∉ verts A, b X L τ i = 1 := by
      intro i hi
      simp only [hb, hout i hi, mono, prod_empty, mul_one, expect_rho]
    have hab : ∀ i, |a X L τ i| ≤ R ∧ |b X L τ i| ≤ R ∧
        |a X L τ i - b X L τ i| ≤ 2 * negMass q T i X := by
      intro i
      have habs : ∀ z : Fin n → Bool, |mono (outN A L τ i) z| = 1 := fun z => abs_mono _ _
      refine ⟨?_, ?_, ?_⟩
      · refine (abs_expect_le _ _).trans (le_trans ?_ hR1)
        refine le_of_eq_of_le (expect_congr rfl (g := fun z => rhoHat q T i X z) fun z _ => ?_)
          (expect_rhoHat q T i X).le
        rw [abs_mul, habs, mul_one, abs_of_nonneg (rhoHat_nonneg _ _ _ _ _)]
      · refine (abs_expect_le _ _).trans
          (expect_le univ_nonempty fun z _ => ?_)
        rw [abs_mul, habs, mul_one]
        exact abs_rho_le q T hq hn i X z
      · simp only [ha, hb]
        rw [← expect_sub_distrib]
        refine (abs_expect_le _ _).trans (le_trans ?_ (expect_abs_sub_le q T i X))
        refine expect_le_expect fun z _ => ?_
        rw [← sub_mul, abs_mul, habs, mul_one]
    rw [← mul_sub, abs_mul, hbase, one_mul, hres _ ha1, hres _ hb1]
    refine (abs_prod_sub_prod_le _ _ _ R hR1 (fun i _ => (hab i).1)
      (fun i _ => (hab i).2.1)).trans ?_
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => (hab i).2.2)
      (pow_nonneg (le_trans zero_le_one hR1) _)
  rw [h1, ← h2, ← expect_sub_distrib]
  have h4 : ∀ X : Sym2 (Fin n) → Bool,
      |(𝔼 L : Fin n → Fin q, 𝔼 τ : Sym2 (Fin n) → Fin 3,
          (∏ e ∈ A, baseSign X L τ e) * ∏ i, a X L τ i)
        - 𝔼 L : Fin n → Fin q, 𝔼 τ : Sym2 (Fin n) → Fin 3,
          (∏ e ∈ A, baseSign X L τ e) * ∏ i, b X L τ i|
      ≤ R ^ (verts A).card * ∑ i ∈ verts A, 2 * negMass q T i X := by
    intro X
    have : Nonempty (Fin q) := Fin.pos_iff_nonempty.1 hq
    rw [← expect_sub_distrib]
    refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun L _ => ?_)
    rw [← expect_sub_distrib]
    exact (abs_expect_le _ _).trans (expect_le univ_nonempty fun τ _ => h3 X L τ)
  refine (abs_expect_le _ _).trans ((expect_le_expect fun X _ => h4 X).trans ?_)
  rw [← mul_expect, expect_sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (le_trans zero_le_one hR1) _)
  have h5 : ∀ i ∈ verts A, 𝔼 X : Sym2 (Fin n) → Bool, 2 * negMass q T i X ≤ 2 * η := by
    intro i _
    rw [← mul_expect]
    exact mul_le_mul_of_nonneg_left (hη i) zero_le_two
  refine (sum_le_sum h5).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]; ring

/-- **Approximate moments** (Lemma 1 of `ROOTED.md`), in the range `q < n` and for `|A| ≤ (log n)^6`.
Here `T` is any integer with `T ≥ 1/ε` bounding the number of non-root vertices in a row. The law
is `law q T` on `Outcome n q`; see `law_nonneg`, `sum_law_eq_one` and `sample_proper`. -/
theorem approximate_moments (ε : ℝ) (hε : 0 < ε) (T : ℕ) (hT : 1 ≤ T) (hTε : 1 / ε ≤ T) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ q : ℕ, (n : ℝ) ^ (1 / 2 + ε) ≤ q → q < n →
      ∀ A ⊆ allPairs (univ : Finset (Fin n)), (A.card : ℝ) ≤ Real.log n ^ 6 →
        |∑ ω : Outcome n q, law q T ω * chi sample A ω|
          ≤ (n : ℝ) ^ (-((1 / 2 + ε / 2) * (verts A).card)) *
            Real.exp (K * ((verts A).card * Real.log (2 + (verts A).card) + A.card)) := by
  obtain ⟨K, hK, hsb⟩ := signed_bound ε T hT
  refine ⟨K + 1, by linarith, ?_⟩
  set M := (T + 1) ^ 2 with hM
  have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  set c : ℝ := ε / M with hc
  have hc0 : 0 < c := div_pos hε (by linarith)
  have htend : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbig : ∀ (C : ℝ) (k : ℕ) (d : ℝ), 0 < d → ∀ᶠ n : ℕ in Filter.atTop,
      C * Real.log n ^ k ≤ (n : ℝ) ^ d := fun C k d hd => eventually_log_pow_le C k hd
  filter_upwards [htend.eventually (Filter.eventually_ge_atTop 2), hbig (6 + 8 * M) 7 c hc0,
    hbig (T * 36 ^ M * Real.exp 2) 0 ε hε, Filter.eventually_ge_atTop 1]
    with n hL2 hpoly hsmall hn q hq hqn A hA hAm
  set L := Real.log n with hL
  have hL1 : 1 ≤ L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hε2 : ε ≤ 1 / 2 := by
    by_contra h
    have h1 : (n : ℝ) ^ (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [not_le.1 h])
    rw [Real.rpow_one] at h1
    have h2 : n ≤ q := by exact_mod_cast h1.trans hq
    omega
  have hlarge : Large n q T ε := ⟨hε, hε2, hn, hq, hTε⟩
  have hq0 := hlarge.q_pos
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  have hAd : ∀ e ∈ A, ¬ e.IsDiag := fun e he => (mem_allPairs.1 (hA he)).1
  set t := (verts A).card with ht
  set b : ℝ := 1 / 2 + ε / 2 with hb
  have hb1 : b ≤ 1 := by rw [hb]; linarith
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · have h0 : t = 0 := by rw [ht]; simp [verts]
    have hsum : ∑ ω : Outcome n q, law q T ω * chi sample ∅ ω = 1 := by
      simp only [chi_empty, mul_one]
      exact sum_law_eq_one hq0
    rw [hsum, h0]
    simp
  have ht2 : 2 ≤ t := two_le_card_verts hAne hAd
  have htm : t ≤ 2 * A.card := card_verts_le A
  have htr : (2 : ℝ) ≤ t := by exact_mod_cast ht2
  have htL : (t : ℝ) ≤ 2 * L ^ 6 := by
    have h1 : (t : ℝ) ≤ 2 * A.card := by exact_mod_cast htm
    linarith
  -- the average negative mass
  set k := ⌈(n : ℝ) ^ c / 2⌉₊ with hk
  have hnc1 : 1 ≤ (n : ℝ) ^ c := Real.one_le_rpow hn1 hc0.le
  have hk1 : 1 ≤ k := by
    rw [hk, Nat.one_le_ceil_iff]; linarith
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkl : (n : ℝ) ^ c ≤ 2 * k := by
    have := Nat.le_ceil ((n : ℝ) ^ c / 2)
    rw [← hk] at this
    linarith
  have hku : 2 * (k : ℝ) - 1 ≤ 2 * (n : ℝ) ^ c := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (n : ℝ) ^ c / 2 by positivity)
    rw [← hk] at this
    linarith
  have hη : ∀ i : Fin n, 𝔼 X : Sym2 (Fin n) → Bool, negMass q T i X
      ≤ Real.exp (-(n : ℝ) ^ c) := by
    intro i
    refine (expect_negMass_le q T hq0 hlarge.n_le i k hk1).trans ?_
    rw [← hM]
    have h1 : (2 * (k : ℝ) - 1) ^ M ≤ 2 ^ M * (n : ℝ) ^ ε := by
      refine (pow_le_pow_left₀ (by linarith) hku M).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ c), ← Real.rpow_mul hn0.le, hc,
        div_mul_cancel₀ _ (by positivity : (M : ℝ) ≠ 0)]
    have h2 : (n : ℝ) / (q : ℝ) ^ 2 ≤ (n : ℝ) ^ (-(2 * ε)) := by
      rw [div_le_iff₀ (pow_pos hqr _)]
      have h3 := pow_le_pow_left₀ (Real.rpow_nonneg hn0.le _) hq 2
      rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 + ε)), ← Real.rpow_mul hn0.le] at h3
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hn0.le _))
      rw [← Real.rpow_add hn0]
      conv_lhs => rw [← Real.rpow_one (n : ℝ)]
      congr 1
      push_cast; ring
    have h4 : (2 * (k : ℝ) - 1) ^ M * (T * 18 ^ M * (n / (q : ℝ) ^ 2)) ≤ Real.exp (-2) := by
      refine (mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
        (by positivity)).trans ?_
      have h5 : (2 : ℝ) ^ M * (n : ℝ) ^ ε * (T * 18 ^ M * (n : ℝ) ^ (-(2 * ε)))
          = (T * 36 ^ M) * ((n : ℝ) ^ ε * (n : ℝ) ^ (-(2 * ε))) := by
        rw [show (36 : ℝ) = 2 * 18 by norm_num, mul_pow]; ring
      rw [h5, ← Real.rpow_add hn0, show ε + -(2 * ε) = -ε by ring, Real.rpow_neg hn0.le,
        Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hn0 _)]
      rw [pow_zero, mul_one] at hsmall
      rw [← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
      exact hsmall
    refine (pow_le_pow_left₀ (mul_nonneg (pow_nonneg (by linarith) _)
      (by positivity)) h4 k).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    linarith
  have herr := moment_sub_le (T := T) hq0 hn hAd _ hη
  have herr2 : ((6 * (n : ℝ) ^ 2) ^ M) ^ t * (2 * t * Real.exp (-(n : ℝ) ^ c))
      ≤ (n : ℝ) ^ (-(b * t)) := by
    have h1 : (6 : ℝ) * (n : ℝ) ^ 2 ≤ Real.exp (4 * L) := by
      have h2 : Real.exp L = n := Real.exp_log hn0
      have h3 : Real.exp (4 * L) = Real.exp L ^ 2 * Real.exp L ^ 2 := by
        rw [← pow_add, ← Real.exp_nat_mul]; norm_num
      rw [h3, h2]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h4 : 3 ≤ (n : ℝ) := by
        have := Real.add_one_le_exp L
        have h5 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ L by linarith)
        nlinarith
      nlinarith
    have h6 : (2 : ℝ) * t ≤ Real.exp (2 * t) := by
      have := Real.add_one_le_exp (2 * (t : ℝ))
      linarith
    have h7 : ((6 * (n : ℝ) ^ 2) ^ M) ^ t ≤ Real.exp (4 * L * M * t) := by
      rw [← pow_mul]
      refine (pow_le_pow_left₀ (by positivity) h1 _).trans_eq ?_
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    refine (mul_le_mul h7 (mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le) (by positivity)
      (Real.exp_pos _).le).trans ?_
    rw [Real.rpow_def_of_pos hn0 (-(b * t)), ← hL, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h8 : 4 * L * M * t + 2 * t + t * L ≤ (6 + 8 * M) * L ^ 7 := by
      have hL67 : L ^ 6 ≤ L ^ 7 := pow_le_pow_right₀ hL1 (by norm_num)
      have h9 := mul_le_mul_of_nonneg_left htL (show (0 : ℝ) ≤ 4 * L * M by positivity)
      have h10 := mul_le_mul_of_nonneg_left htL (show (0 : ℝ) ≤ L by linarith)
      linear_combination h9 + h10 + 2 * htL + 4 * hL67
    have h11 : b * t * L ≤ t * L := by
      have := mul_le_mul_of_nonneg_right hb1 (show (0 : ℝ) ≤ t * L by positivity)
      linarith
    linarith
  have hsigned := hsb n q hlarge A hAd
  rw [← ht] at hsigned
  set X := (t : ℝ) * Real.log (2 + t) + A.card with hX
  have hX1 : 1 ≤ X := by
    have h1 : (1 : ℝ) ≤ A.card := by exact_mod_cast hAne.card_pos
    have h2 : 0 ≤ (t : ℝ) * Real.log (2 + t) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
    linarith
  have htot : |∑ ω : Outcome n q, law q T ω * chi sample A ω|
      ≤ (n : ℝ) ^ (-(b * t)) * (Real.exp (K * X) + 1) := by
    have h1 := herr.trans (show _ ≤ (n : ℝ) ^ (-(b * t)) by rw [← ht, ← hM]; exact herr2)
    have h2 := abs_sub_abs_le_abs_sub (∑ ω : Outcome n q, law q T ω * chi sample A ω)
      (∑ κ ∈ valids T A, wt q A κ)
    rw [mul_add, mul_one]
    linarith
  refine htot.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hn0.le _))
  have h1 : Real.exp (K * X) + 1 ≤ Real.exp (K * X) * Real.exp 1 := by
    have h2 : 1 ≤ Real.exp (K * X) := Real.one_le_exp (mul_nonneg (by linarith) (by linarith))
    have h3 : 2 ≤ Real.exp 1 := by
      have := Real.add_one_le_exp 1
      linarith
    nlinarith
  refine h1.trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linear_combination hX1

/-! ### The theorem -/

/-- **Exact edge independence in colorable graphs.** For every `ε > 0` there are `κ > 0` and `N`
such that for all `n ≥ N` and all integers `q ≥ n^(1/2+ε)` there is a probability law, given by
finitely many graphs with nonnegative weights of total mass one, supported on `q`-colorable graphs
on `Fin n`, under which every set `A` of at most `κ (log n)^2` pairs has each of its `2^|A|`
patterns with probability exactly `2^(-|A|)`. -/
theorem exact_moments (ε : ℝ) (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ q : ℕ, (n : ℝ) ^ ((1 : ℝ) / 2 + ε) ≤ (q : ℝ) →
        ∃ S : Finset (Finset (Fin n × Fin n)),
        ∃ w : Finset (Fin n × Fin n) → ℝ,
          (∀ E ∈ S, 0 ≤ w E ∧
            ∃ c : Fin n → Fin q, ∀ e ∈ E, e.1 < e.2 ∧ c e.1 ≠ c e.2) ∧
          (∑ E ∈ S, w E) = 1 ∧
          ∀ A : Finset (Fin n × Fin n), (∀ e ∈ A, e.1 < e.2) →
            (A.card : ℝ) ≤ κ * (Real.log n) ^ 2 →
            ∀ B : Finset (Fin n × Fin n), B ⊆ A →
              (∑ E ∈ S, if E ∩ A = B then w E else 0) = ((1 : ℝ) / 2) ^ A.card := by
  classical
  set T := ⌈1 / ε⌉₊ + 1 with hT
  have hT1 : 1 ≤ T := by omega
  have hTε : 1 / ε ≤ T := by
    have := Nat.le_ceil (1 / ε)
    rw [hT]; push_cast; linarith
  obtain ⟨K, hK, happ⟩ := approximate_moments ε hε T hT1 hTε
  set b : ℝ := 1 / 2 + min ε (1 / 2) / 2 with hb
  have hbl : 1 / 2 < b := by
    have : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
    rw [hb]; linarith
  obtain ⟨κ, hκ, hcorr⟩ := correction b K hbl hK
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (happ.and hcorr)
  refine ⟨κ, hκ, N, fun n hn q hq => ?_⟩
  obtain ⟨happn, hcorrn⟩ := hN n hn
  have hd : 0 ≤ κ * Real.log n ^ 2 := mul_nonneg hκ.le (sq_nonneg _)
  by_cases hqn : n ≤ q
  · set x : (Sym2 (Fin n) → Bool) → Sym2 (Fin n) → ℝ := fun ω e => sgn (ω e) with hx
    set W : (Sym2 (Fin n) → Bool) → ℝ := fun _ => 1 / Fintype.card (Sym2 (Fin n) → Bool) with hW
    refine graph_law x (fun ω e => sgn_eq _) W (fun _ => by positivity) _ hd (fun A _ _ => ?_)
      (fun ω => ⟨fun v => Fin.castLE hqn v, fun a b hab _ h => ?_⟩)
    · have h1 : ∑ ω, W ω * chi x A ω = 𝔼 ω : Sym2 (Fin n) → Bool, mono A ω := by
        rw [Fintype.expect_eq_sum_div_card, sum_div]
        exact sum_congr rfl fun ω _ => by
          change 1 / _ * mono A ω = _
          ring
      rw [h1, expect_mono]
    · exact hab.ne (Fin.castLE_injective hqn h)
  · push Not at hqn
    have hεmin : min ε (1 / 2) = ε := by
      refine min_eq_left ?_
      by_contra h
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have h1 : (n : ℝ) ^ (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 + ε) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [not_le.1 h])
      rw [Real.rpow_one] at h1
      have h2 : n ≤ q := by exact_mod_cast h1.trans hq
      omega
    have hbε : b = 1 / 2 + ε / 2 := by rw [hb, hεmin]
    have hq0 : 0 < q := by
      have h1 : (0 : ℝ) < (n : ℝ) ^ (1 / 2 + ε) :=
        Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _
      exact_mod_cast h1.trans_le hq
    have hsum : ∑ ω : Outcome n q, law q T ω = 1 := sum_law_eq_one hq0
    obtain ⟨r, hr, _, hmom⟩ := hcorrn (Outcome n q) sample (law q T) sample_cases law_nonneg hsum
      (fun A hA hAm => by
        rw [hbε]
        exact happn q hq hqn A hA hAm)
    refine graph_law sample sample_cases (fun ω => law q T ω * (1 - r ω))
      (fun ω => mul_nonneg (law_nonneg ω) ?_) _ hd hmom
      (fun ω => ⟨ω.2.2.1, fun a b hab h => sample_proper ω a b hab h⟩)
    have := (abs_le.1 (hr ω)).2
    linarith

/-- **No weak separation in degree `κ (log n)^2`** (Conjecture 2.19 of Kothari, Vempala, Wein and
Xu). A polynomial in the edge indicators, with monomials of at most `κ (log n)^2` pairs, which is
at least one on every `q`-colorable graph, has mean at least one under `G(n,1/2)`. In particular
its mean is not zero, whatever its variance. -/
theorem no_weak_separation (ε : ℝ) (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ q : ℕ, (n : ℝ) ^ ((1 : ℝ) / 2 + ε) ≤ (q : ℝ) →
        ∀ f : Finset (Fin n × Fin n) → ℝ,
          (∀ A, f A ≠ 0 → A ⊆ pairs n ∧ (A.card : ℝ) ≤ κ * (Real.log n) ^ 2) →
          (∀ E ⊆ pairs n, (∃ c : Fin n → Fin q, ∀ e ∈ E, c e.1 ≠ c e.2) →
            1 ≤ ∑ A ∈ E.powerset, f A) →
          1 ≤ 𝔼 E ∈ (pairs n).powerset, ∑ A ∈ E.powerset, f A := by
  classical
  obtain ⟨κ, hκ, N, hN⟩ := exact_moments ε hε
  refine ⟨κ, hκ, N, fun n hn q hq f hf hsep => ?_⟩
  obtain ⟨S, w, hS, hw1, hmarg⟩ := hN n hn q hq
  have hSsub : ∀ E ∈ S, E ⊆ pairs n := fun E hE e he => by
    obtain ⟨_, c, hc⟩ := hS E hE
    exact mem_filter.2 ⟨mem_univ _, (hc e he).1⟩
  have hval : ∀ E ⊆ pairs n, ∑ A ∈ E.powerset, f A
      = ∑ A ∈ (pairs n).powerset, f A * (if A ⊆ E then 1 else 0) := by
    intro E hE
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext A
    rw [mem_powerset, mem_filter, mem_powerset]
    exact ⟨fun h => ⟨h.trans hE, h⟩, And.right⟩
  have h1 : 1 ≤ ∑ E ∈ S, w E * ∑ A ∈ E.powerset, f A := by
    rw [← hw1]
    refine sum_le_sum fun E hE => ?_
    obtain ⟨h0, c, hc⟩ := hS E hE
    exact le_mul_of_one_le_right h0 (hsep E (hSsub E hE) ⟨c, fun e he => (hc e he).2⟩)
  have h2 : ∀ A ∈ (pairs n).powerset,
      ∑ E ∈ S, w E * (f A * (if A ⊆ E then 1 else 0)) = f A * (1 / 2) ^ A.card := by
    intro A hA
    by_cases h0 : f A = 0
    · simp [h0]
    obtain ⟨_, hcard⟩ := hf A h0
    have h3 := hmarg A (fun e he => (mem_filter.1 (mem_powerset.1 hA he)).2) hcard A
      (Subset.refl _)
    rw [← h3, mul_sum]
    refine sum_congr rfl fun E _ => ?_
    simp only [inter_eq_right]
    split <;> simp [mul_comm]
  have h4 : ∀ A ∈ (pairs n).powerset,
      𝔼 E ∈ (pairs n).powerset, f A * (if A ⊆ E then (1 : ℝ) else 0) = f A * (1 / 2) ^ A.card := by
    intro A hA
    rw [mem_powerset] at hA
    rw [← mul_expect]
    congr 1
    have h5 : ((pairs n).powerset.filter (fun E => A ⊆ E)).card
        = 2 ^ ((pairs n).card - A.card) := by
      rw [← card_sdiff_of_subset hA, ← card_powerset]
      refine card_bij' (fun E _ => E \ A) (fun E _ => E ∪ A) (fun E hE => ?_) (fun E hE => ?_)
        (fun E hE => ?_) (fun E hE => ?_)
      · obtain ⟨h1, _⟩ := mem_filter.1 hE
        exact mem_powerset.2 (sdiff_subset_sdiff (mem_powerset.1 h1) (Subset.refl _))
      · rw [mem_powerset] at hE
        exact mem_filter.2 ⟨mem_powerset.2 (union_subset (hE.trans sdiff_subset) hA),
          subset_union_right⟩
      · exact sdiff_union_of_subset (mem_filter.1 hE).2
      · rw [mem_powerset] at hE
        exact union_sdiff_cancel_right (disjoint_of_subset_left hE sdiff_disjoint)
    rw [expect_eq_sum_div_card, sum_boole, h5, card_powerset]
    have h6 : A.card ≤ (pairs n).card := card_le_card hA
    have h7 : ((2 ^ (pairs n).card : ℕ) : ℝ)
        = ((2 ^ ((pairs n).card - A.card) : ℕ) : ℝ) * 2 ^ A.card := by
      push_cast
      rw [← pow_add, Nat.sub_add_cancel h6]
    rw [h7, div_mul_cancel_left₀ (by positivity), one_div, inv_pow]
  refine h1.trans_eq ?_
  rw [expect_congr rfl (g := fun E => ∑ A ∈ (pairs n).powerset, f A * (if A ⊆ E then 1 else 0))
    (fun E hE => hval E (mem_powerset.1 hE)), expect_sum_comm, sum_congr rfl h4,
    sum_congr rfl (g := fun E => ∑ A ∈ (pairs n).powerset, w E * (f A * (if A ⊆ E then 1 else 0)))
      (fun E hE => by rw [hval E (hSsub E hE), mul_sum]), sum_comm]
  exact sum_congr rfl h2

/-! ### The signed moments of the exact law -/

open Finset

namespace Extra

/-- Under any weights whose marginals on `A` are uniform, the signed (Fourier) moment of a nonempty
set `A` of pairs vanishes. -/
theorem signed_moment_zero {n : ℕ} (S : Finset (Finset (Fin n × Fin n)))
    (w : Finset (Fin n × Fin n) → ℝ) (A : Finset (Fin n × Fin n)) (hA : A.Nonempty)
    (hmarg : ∀ B ⊆ A, (∑ E ∈ S, if E ∩ A = B then w E else 0) = ((1 : ℝ) / 2) ^ A.card) :
    ∑ E ∈ S, w E * ∏ e ∈ A, (if e ∈ E then (1 : ℝ) else -1) = 0 := by
  classical
  have hprod : ∀ E : Finset (Fin n × Fin n),
      ∏ e ∈ A, (if e ∈ E then (1 : ℝ) else -1) = (-1) ^ (A \ (E ∩ A)).card := by
    intro E
    rw [prod_ite, prod_const_one, one_mul, prod_const]
    congr 2
    ext e
    simp only [mem_filter, mem_sdiff, mem_inter]
    tauto
  have hmaps : ∀ E ∈ S, E ∩ A ∈ A.powerset := fun E _ => mem_powerset.2 inter_subset_right
  have h1 : ∑ E ∈ S, w E * ∏ e ∈ A, (if e ∈ E then (1 : ℝ) else -1)
      = ∑ B ∈ A.powerset, (-1) ^ (A \ B).card * ∑ E ∈ S, (if E ∩ A = B then w E else 0) := by
    simp only [hprod]
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun B _ => ?_
    rw [mul_sum, sum_filter]
    refine sum_congr rfl fun E _ => ?_
    split_ifs with h
    · rw [h]; ring
    · simp
  rw [h1]
  have h2 : ∀ B ∈ A.powerset, (-1 : ℝ) ^ (A \ B).card * ∑ E ∈ S, (if E ∩ A = B then w E else 0)
      = (-1) ^ A.card * (1 / 2) ^ A.card * (-1) ^ B.card := by
    intro B hB
    rw [mem_powerset] at hB
    rw [hmarg B hB, card_sdiff_of_subset hB]
    have hle : B.card ≤ A.card := card_le_card hB
    have : (-1 : ℝ) ^ (A.card - B.card) = (-1) ^ A.card * (-1) ^ B.card := by
      have e : (-1 : ℝ) ^ A.card = (-1) ^ (A.card - B.card) * (-1) ^ B.card := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [e, mul_assoc, ← mul_pow]; simp
    rw [this]; ring
  rw [sum_congr rfl h2, ← mul_sum, (by exact_mod_cast (sum_powerset_neg_one_pow_card_of_nonempty hA :
      ∑ m ∈ A.powerset, (-1 : ℤ) ^ m.card = 0) : ∑ m ∈ A.powerset, (-1 : ℝ) ^ m.card = 0), mul_zero]

/-- The sum of squares of the signed edge moments over nonempty edge sets of size at most `d`
vanishes for any law with uniform marginals on those sets. -/
theorem sum_sq_signed_moments_zero {n : ℕ} (S : Finset (Finset (Fin n × Fin n)))
    (w : Finset (Fin n × Fin n) → ℝ) (d : ℝ)
    (hmarg : ∀ A : Finset (Fin n × Fin n), (∀ e ∈ A, e.1 < e.2) → (A.card : ℝ) ≤ d →
      ∀ B ⊆ A, (∑ E ∈ S, if E ∩ A = B then w E else 0) = ((1 : ℝ) / 2) ^ A.card) :
    ∑ A ∈ (pairs n).powerset.filter (fun A => A.Nonempty ∧ (A.card : ℝ) ≤ d),
      (∑ E ∈ S, w E * ∏ e ∈ A, (if e ∈ E then (1 : ℝ) else -1)) ^ 2 = 0 := by
  refine sum_eq_zero fun A hA => ?_
  obtain ⟨hp, h2, h3⟩ := mem_filter.1 hA
  have h1 := mem_powerset.1 hp
  rw [signed_moment_zero S w A h2 (hmarg A (fun e he => (mem_filter.1 (h1 he)).2) h3)]
  simp

end Extra

end KVWXColorability
