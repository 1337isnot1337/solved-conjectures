/-
Clique weight polynomials: Maclaurin's inequality and the Fisher–Ryan theorem.
-/
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Algebra.Polynomial.BigOperators

namespace GtzExpansionMatching

open Finset

set_option maxHeartbeats 1000000 in
-- the polynomial coefficient manipulations are slow to elaborate
open scoped Classical in
/-- **Maclaurin's inequality**. -/
theorem maclaurin {ι : Type*} [Fintype ι] (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) (t : ℕ) :
    ∑ S ∈ (univ : Finset ι).powersetCard t, ∏ i ∈ S, z i
      ≤ (Fintype.card ι).choose t * ((∑ i, z i) / Fintype.card ι) ^ t := by
  set M := ∑ i, z i with hM
  have hM0 : 0 ≤ M := sum_nonneg fun i _ => hz i
  let e : (ι → ℝ) → ℝ := fun y => ∑ S ∈ (univ : Finset ι).powersetCard t, ∏ i ∈ S, y i
  let K : Set (ι → ℝ) := {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = M}
  have hK : IsCompact K := by
    have h1 : K ⊆ Set.pi Set.univ (fun _ : ι => Set.Icc 0 M) := fun y hy i _ =>
      ⟨hy.1 i, hy.2 ▸ single_le_sum (fun j _ => hy.1 j) (mem_univ i)⟩
    have h2 : IsClosed K := by
      apply IsClosed.inter (s₁ := {y : ι → ℝ | ∀ i, 0 ≤ y i}) (s₂ := {y | ∑ i, y i = M})
      · rw [Set.ofPred_forall]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      · exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset h2 h1
  have he : Continuous e := continuous_finsetSum _ fun S _ =>
    continuous_finsetProd _ fun i _ => continuous_apply i
  have hne : K.Nonempty := ⟨z, hz, rfl⟩
  obtain ⟨y0, hy0, hmax⟩ := hK.exists_isMaxOn hne he.continuousOn
  let K' := K ∩ {y | e y = e y0}
  have hK' : IsCompact K' := hK.inter_right (isClosed_eq he continuous_const)
  obtain ⟨y, hy, hmin⟩ := hK'.exists_isMinOn ⟨y0, hy0, rfl⟩
    (f := fun y => ∑ i, y i ^ 2)
    (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).continuousOn
  have hconst : ∀ i j, y i = y j := by
    intro i j
    by_contra hij
    have hne' : i ≠ j := fun h => hij (h ▸ rfl)
    set a := (y i + y j) / 2 with ha
    let y' : ι → ℝ := Function.update (Function.update y i a) j a
    have hy'i : y' i = a := by simp [y', hne']
    have hy'j : y' j = a := by simp [y']
    have hy'o : ∀ k, k ≠ i → k ≠ j → y' k = y k := fun k h1 h2 => by simp [y', h1, h2]
    set R := (univ.erase i).erase j with hR
    have hj : j ∈ univ.erase i := mem_erase.2 ⟨hne'.symm, mem_univ _⟩
    have split : ∀ f : ι → ℝ, ∑ k, f k = f i + f j + ∑ k ∈ R, f k := fun f => by
      rw [← add_sum_erase _ f (mem_univ i), ← add_sum_erase _ f hj, add_assoc]
    have hR' : ∀ k ∈ R, y' k = y k := fun k hk => by
      rw [hR, mem_erase, mem_erase] at hk
      exact hy'o k hk.2.1 hk.1
    have hsum : ∑ k, y' k = M := by
      rw [split, hy'i, hy'j, sum_congr rfl hR', ← hy.1.2, split y, ha]; ring
    have hy'K : y' ∈ K := by
      refine ⟨fun k => ?_, hsum⟩
      have ha0 : 0 ≤ a := by have := hy.1.1 i; have := hy.1.1 j; positivity
      by_cases h1 : k = i
      · rw [h1, hy'i]; exact ha0
      by_cases h2 : k = j
      · rw [h2, hy'j]; exact ha0
      rw [hy'o k h1 h2]; exact hy.1.1 k
    open Polynomial in
    have gen : ∀ f : ι → ℝ, e f = (∏ k, (1 + C (f k) * X) : Polynomial ℝ).coeff t := by
      intro f
      rw [prod_one_add, Polynomial.finsetSum_coeff]
      have : ∀ S : Finset ι, (∏ k ∈ S, (C (f k) * X) : Polynomial ℝ).coeff t
          = if S.card = t then ∏ k ∈ S, f k else 0 := by
        intro S
        rw [prod_mul_distrib, prod_const, ← map_prod, coeff_C_mul_X_pow]
        simp only [eq_comm]
      simp_rw [this]
      rw [← sum_filter]
      exact sum_congr (powersetCard_eq_filter) fun _ _ => rfl
    have hge : e y ≤ e y' := by
      rw [gen, gen]
      open Polynomial in
      set P : Polynomial ℝ := ∏ k ∈ R, (1 + C (y k) * X) with hP
      have hP0 : ∀ n, 0 ≤ P.coeff n := by
        have : ∀ T : Finset ι, ∀ n, 0 ≤ (∏ k ∈ T, (1 + Polynomial.C (y k) * Polynomial.X)
            : Polynomial ℝ).coeff n := by
          intro T
          induction T using Finset.induction with
          | empty => intro n; simp only [prod_empty, Polynomial.coeff_one]; positivity
          | insert k T hk ih =>
            intro n
            rw [prod_insert hk, add_mul, one_mul, Polynomial.coeff_add, mul_assoc,
              Polynomial.coeff_C_mul]
            refine add_nonneg (ih n) (mul_nonneg (hy.1.1 k) ?_)
            cases n with
            | zero => simp
            | succ n => rw [Polynomial.coeff_X_mul]; exact ih n
        exact this R
      have form : ∀ f : ι → ℝ, (∀ k ∈ R, f k = y k) →
          (∏ k, (1 + Polynomial.C (f k) * Polynomial.X) : Polynomial ℝ)
            = P + Polynomial.C (f i + f j) * (Polynomial.X * P)
              + Polynomial.C (f i * f j) * (Polynomial.X * (Polynomial.X * P)) := by
        intro f hf
        rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ hj, ← hR,
          prod_congr rfl (g := fun k => 1 + Polynomial.C (y k) * Polynomial.X)
            (fun k hk => by rw [hf k hk]), ← hP, map_add, map_mul]
        ring
      rw [form y (fun _ _ => rfl), form y' hR']
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul]
      rw [show y' i + y' j = y i + y j by rw [hy'i, hy'j, ha]; ring]
      have h1 : y i * y j ≤ y' i * y' j := by
        rw [hy'i, hy'j, ha]; nlinarith [sq_nonneg (y i - y j)]
      have h2 : 0 ≤ (Polynomial.X * (Polynomial.X * P)).coeff t := by
        cases t with
        | zero => simp
        | succ n =>
          rw [Polynomial.coeff_X_mul]
          cases n with
          | zero => simp
          | succ m => rw [Polynomial.coeff_X_mul]; exact hP0 m
      have := mul_le_mul_of_nonneg_right h1 h2
      linarith
    have hey' : e y' = e y0 := le_antisymm (hmax hy'K) (hy.2 ▸ hge)
    have hlt : ∑ k, y' k ^ 2 < ∑ k, y k ^ 2 := by
      rw [split fun k => y' k ^ 2, split fun k => y k ^ 2, hy'i, hy'j,
        sum_congr rfl fun k hk => by rw [hR' k hk]]
      have : 0 < (y i - y j) ^ 2 := by
        have := sub_ne_zero.2 hij
        positivity
      rw [ha]; nlinarith
    exact absurd (isMinOn_iff.1 hmin y' ⟨hy'K, hey'⟩) (not_le.2 hlt)
  have h1 : e z ≤ e y := by rw [hy.2]; exact hmax ⟨hz, rfl⟩
  refine h1.trans (le_of_eq ?_)
  cases isEmpty_or_nonempty ι with
  | inl h =>
    have : ∀ f : ι → ℝ, f = 0 := fun f => Subsingleton.elim _ _
    rw [this y]
    cases t with
    | zero => simp [e]
    | succ n =>
      have : (univ : Finset ι).powersetCard (n + 1) = ∅ :=
        powersetCard_eq_empty.2 (by simp)
      simp only [e]
      rw [this]
      simp [Fintype.card_eq_zero]
  | inr h =>
    obtain ⟨i0⟩ := h
    have hc : (Fintype.card ι : ℝ) ≠ 0 := by
      have : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i0⟩
      positivity
    have hy0' : y i0 = M / Fintype.card ι := by
      rw [eq_div_iff hc, ← hy.1.2, sum_congr rfl fun k _ => hconst k i0]
      simp [mul_comm]
    have : ∀ S ∈ (univ : Finset ι).powersetCard t, ∏ i ∈ S, y i = (M / Fintype.card ι) ^ t := by
      intro S hS
      rw [prod_congr rfl fun k _ => (hconst k i0).trans hy0', prod_const,
        (mem_powersetCard.1 hS).2]
    simp [e, sum_congr rfl this]

variable {V : Type*} [Fintype V] [DecidableEq V]

open scoped Classical in
lemma mem_cl {G : SimpleGraph V} {n : ℕ} {S : Finset V} :
    S ∈ G.cliqueFinset n ↔ G.IsNClique n S := by simp

open scoped Classical in
/-- The weighted number of `t`-cliques. -/
noncomputable def cq (G : SimpleGraph V) (t : ℕ) (w : V → ℝ) : ℝ :=
  ∑ S ∈ G.cliqueFinset t, ∏ v ∈ S, w v

open scoped Classical in
/-- The partial derivative of `cq G t` in the direction of `u`. -/
noncomputable def cqd (G : SimpleGraph V) (t : ℕ) (w : V → ℝ) (u : V) : ℝ :=
  ∑ S ∈ (G.cliqueFinset t).filter (fun S => u ∈ S), ∏ v ∈ S.erase u, w v

lemma cq_nonneg (G : SimpleGraph V) (t : ℕ) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) : 0 ≤ cq G t w :=
  sum_nonneg fun _ _ => prod_nonneg fun v _ => hw v

lemma cqd_nonneg (G : SimpleGraph V) (t : ℕ) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (u : V) :
    0 ≤ cqd G t w u :=
  sum_nonneg fun _ _ => prod_nonneg fun v _ => hw v

lemma continuous_cq (G : SimpleGraph V) (t : ℕ) : Continuous (cq G t) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetProd _ fun i _ => continuous_apply i

omit [Fintype V] in
lemma prod_add_single (S : Finset V) (w : V → ℝ) (u : V) (θ : ℝ) :
    ∏ v ∈ S, (w + Pi.single u θ : V → ℝ) v
      = ∏ v ∈ S, w v + if u ∈ S then θ * ∏ v ∈ S.erase u, w v else 0 := by
  split_ifs with h
  · rw [← mul_prod_erase _ _ h, ← mul_prod_erase _ w h]
    have : ∏ v ∈ S.erase u, (w + Pi.single u θ : V → ℝ) v = ∏ v ∈ S.erase u, w v :=
      prod_congr rfl fun v hv => by simp [(mem_erase.1 hv).1]
    rw [this]; simp; ring
  · rw [add_zero]
    refine prod_congr rfl fun v hv => ?_
    have : v ≠ u := fun e => h (e ▸ hv)
    simp [this]

lemma cq_add_single (G : SimpleGraph V) (t : ℕ) (w : V → ℝ) (u : V) (θ : ℝ) :
    cq G t (w + Pi.single u θ) = cq G t w + θ * cqd G t w u := by
  classical
  simp only [cq, cqd]
  simp_rw [prod_add_single]
  rw [sum_add_distrib, ← sum_filter, mul_sum]

lemma sum_mul_cqd (G : SimpleGraph V) (t : ℕ) (w : V → ℝ) :
    ∑ u, w u * cqd G t w u = t * cq G t w := by
  classical
  have : ∀ u, w u * cqd G t w u
      = ∑ S ∈ G.cliqueFinset t, if u ∈ S then ∏ v ∈ S, w v else 0 := by
    intro u
    rw [cqd, mul_sum, sum_filter]
    exact sum_congr rfl fun S _ => by
      split_ifs with h
      · exact mul_prod_erase _ _ h
      · rfl
  simp_rw [this]
  rw [sum_comm, cq, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [sum_ite_mem, univ_inter, sum_const,
    (mem_cl.1 hS).card_eq, nsmul_eq_mul]

/-- **Motzkin–Straus / Zykov**: the weighted number of `t`-cliques in a `K_{q+1}`-free graph. -/
theorem cq_le_of_cliqueFree (G : SimpleGraph V) {q t : ℕ} (hG : G.CliqueFree (q + 1))
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    cq G t w ≤ q.choose t * ((∑ v, w v) / q) ^ t := by
  classical
  set M := ∑ v, w v with hM
  have hM0 : 0 ≤ M := sum_nonneg fun v _ => hw v
  let K : Set (V → ℝ) := {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = M}
  have hK : IsCompact K := by
    have h1 : K ⊆ Set.pi Set.univ (fun _ : V => Set.Icc 0 M) := fun y hy i _ =>
      ⟨hy.1 i, hy.2 ▸ single_le_sum (fun j _ => hy.1 j) (mem_univ i)⟩
    have h2 : IsClosed K := by
      apply IsClosed.inter (s₁ := {y : V → ℝ | ∀ i, 0 ≤ y i}) (s₂ := {y | ∑ i, y i = M})
      · rw [Set.ofPred_forall]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      · exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset h2 h1
  obtain ⟨y0, hy0, hmax⟩ := hK.exists_isMaxOn ⟨w, hw, rfl⟩ (continuous_cq G t).continuousOn
  have hex : ∃ n, ∃ y ∈ K, cq G t y = cq G t y0 ∧ (univ.filter fun v => y v ≠ 0).card = n :=
    ⟨_, y0, hy0, rfl, rfl⟩
  obtain ⟨y, hyK, hye, hcard⟩ := Nat.find_spec hex
  set supp := univ.filter fun v => y v ≠ 0 with hsupp
  have hclique : ∀ u ∈ supp, ∀ v ∈ supp, u ≠ v → G.Adj u v := by
    intro u hu v hv huv
    by_contra hadj
    -- shift all the weight from one of two non-adjacent vertices to the other
    have shift : ∀ a b, a ∈ supp → b ∈ supp → a ≠ b → ¬G.Adj a b →
        cqd G t y b ≤ cqd G t y a → False := by
      intro a b ha hb hab hnadj hle
      set y1 := y + Pi.single b (-y b) with hy1
      set y2 := y1 + Pi.single a (y b) with hy2
      have hy2v : ∀ x, y2 x = if x = b then 0 else if x = a then y a + y b else y x := by
        intro x
        by_cases h1 : x = b
        · subst h1; simp [hy2, hy1, hab.symm]
        by_cases h2 : x = a
        · subst h2; simp [hy2, hy1, h1]
        simp [hy2, hy1, h1, h2]
      have hd : cqd G t y1 a = cqd G t y a := by
        refine sum_congr rfl fun S hS => prod_congr rfl fun x hx => ?_
        rw [mem_filter, mem_cl] at hS
        have : x ≠ b := by
          rintro rfl
          exact hnadj (hS.1.isClique hS.2 (mem_of_mem_erase hx) hab)
        simp [hy1, this]
      have hval : cq G t y2 = cq G t y + y b * (cqd G t y a - cqd G t y b) := by
        rw [hy2, cq_add_single, hd, hy1, cq_add_single]; ring
      have hy2K : y2 ∈ K := by
        refine ⟨fun x => ?_, ?_⟩
        · rw [hy2v]; split_ifs
          exacts [le_rfl, add_nonneg (hyK.1 a) (hyK.1 b), hyK.1 x]
        · have : ∑ x, y2 x = ∑ x, y x := by
            simp [hy2, hy1, sum_add_distrib]
          rw [this, hyK.2]
      have hge : cq G t y ≤ cq G t y2 := by
        rw [hval]
        have := mul_nonneg (hyK.1 b) (sub_nonneg.2 hle)
        linarith
      have heq : cq G t y2 = cq G t y0 := le_antisymm (hmax hy2K) (hye ▸ hge)
      have hsub : (univ.filter fun v => y2 v ≠ 0) ⊆ supp.erase b := by
        intro x hx
        rw [mem_filter, hy2v] at hx
        have hxb : x ≠ b := fun h => by simp [h] at hx
        refine mem_erase.2 ⟨hxb, ?_⟩
        by_cases hxa : x = a
        · exact hxa ▸ ha
        rw [hsupp, mem_filter]
        simp only [hxb, hxa, ite_false] at hx
        exact ⟨mem_univ _, hx.2⟩
      have hlt := (card_le_card hsub).trans_lt (card_erase_lt_of_mem hb)
      exact Nat.find_min hex (hcard ▸ hlt) ⟨y2, hy2K, heq, rfl⟩
    rcases le_total (cqd G t y v) (cqd G t y u) with h | h
    · exact shift u v hu hv huv hadj h
    · exact shift v u hv hu huv.symm (fun a => hadj a.symm) h
  have hsq : supp.card ≤ q := by
    by_contra h
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (show q + 1 ≤ supp.card by omega)
    exact hG T ⟨fun a ha b hb hab => hclique a (hT ha) b (hT hb) hab, hTc⟩
  obtain ⟨emb⟩ : Nonempty (supp ↪ Fin q) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hsq)
  set z : Fin q → ℝ := Function.extend emb (fun v => y v.1) 0 with hz
  have hz0 : ∀ i, 0 ≤ z i := by
    intro i
    rw [hz, Function.extend_def]
    split_ifs
    exacts [hyK.1 _, le_rfl]
  have hze : ∀ v : supp, z (emb v) = y v.1 := fun v => emb.injective.extend_apply _ _ v
  have hzsum : ∑ i, z i = M := by
    have h1 : ∑ i, z i = ∑ i ∈ univ.map emb, z i := by
      symm
      refine sum_subset (subset_univ _) fun i _ hi => ?_
      rw [hz, Function.extend_apply' _ _ _ (by simpa using hi)]; rfl
    rw [h1, sum_map, ← hyK.2, sum_congr rfl fun v _ => hze v,
      sum_coe_sort supp (fun v => y v)]
    exact sum_subset (subset_univ _) fun v _ hv => by
      simpa [hsupp] using hv
  have h2 : cq G t y ≤ ∑ S ∈ (univ : Finset (Fin q)).powersetCard t, ∏ i ∈ S, z i := by
    have h3 : cq G t y = ∑ S ∈ (G.cliqueFinset t).filter (fun S => S ⊆ supp), ∏ v ∈ S, y v := by
      symm
      refine sum_subset (filter_subset _ _) fun S hS h => ?_
      rw [mem_filter, not_and] at h
      obtain ⟨x, hx, hxs⟩ := not_subset.1 (h hS)
      exact prod_eq_zero hx (by simpa [hsupp] using hxs)
    let im : Finset V → Finset (Fin q) := fun S => (S.subtype (· ∈ supp)).map emb
    have himp : ∀ S ⊆ supp, ∏ i ∈ im S, z i = ∏ v ∈ S, y v := by
      intro S hS
      simp only [im, prod_map, hze]
      exact prod_subtype_of_mem (fun v => y v) hS
    have himc : ∀ S ⊆ supp, (im S).card = S.card := by
      intro S hS
      simp only [im, card_map, card_subtype]
      rw [filter_true_of_mem hS]
    rw [h3, ← sum_congr rfl fun S hS => himp S (mem_filter.1 hS).2,
      ← sum_image (f := fun T => ∏ i ∈ T, z i) (g := im)]
    · refine sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) fun _ _ _ =>
        prod_nonneg fun i _ => hz0 i
      obtain ⟨S, hS, rfl⟩ := mem_image.1 hT
      rw [mem_filter, mem_cl] at hS
      exact mem_powersetCard.2 ⟨subset_univ _, (himc S hS.2).trans hS.1.card_eq⟩
    · intro S hS T hT h
      have hS' := (mem_filter.1 hS).2
      have hT' := (mem_filter.1 hT).2
      have h' := map_injective emb h
      ext v
      by_cases hv : v ∈ supp
      · have := Finset.ext_iff.1 h' ⟨v, hv⟩
        simpa using this
      · exact ⟨fun h => absurd (hS' h) hv, fun h => absurd (hT' h) hv⟩
  have h4 := maclaurin z hz0 t
  rw [hzsum, Fintype.card_fin] at h4
  calc cq G t w ≤ cq G t y := hye ▸ hmax ⟨hw, rfl⟩
    _ ≤ _ := h2.trans h4

open scoped Classical in
/-- Cliques containing `u` are cliques of the neighbourhood of `u`. -/
lemma cqd_eq_cq_nbr (G : SimpleGraph V) (t : ℕ) (w : V → ℝ) (u : V) :
    cqd G (t + 1) w u = cq G t (fun v => if G.Adj u v then w v else 0) := by
  classical
  have h1 : cq G t (fun v => if G.Adj u v then w v else 0)
      = ∑ T ∈ (G.cliqueFinset t).filter (fun T => ∀ v ∈ T, G.Adj u v), ∏ v ∈ T, w v := by
    rw [cq, sum_filter]
    refine sum_congr rfl fun T _ => ?_
    split_ifs with h
    · exact prod_congr rfl fun v hv => ite_eq_left (h v hv)
    · push Not at h
      obtain ⟨v, hv, hn⟩ := h
      exact prod_eq_zero hv (ite_eq_right hn)
  rw [h1, cqd]
  refine sum_bij' (fun S _ => S.erase u) (fun T _ => insert u T) ?_ ?_ ?_ ?_ fun _ _ => rfl
  · intro S hS
    rw [mem_filter, mem_cl] at hS
    rw [mem_filter, mem_cl]
    refine ⟨⟨hS.1.isClique.subset (by simp), ?_⟩, fun v hv => ?_⟩
    · rw [card_erase_of_mem hS.2, hS.1.card_eq]; rfl
    · rw [mem_erase] at hv
      exact hS.1.isClique hS.2 hv.2 hv.1.symm
  · intro T hT
    rw [mem_filter, mem_cl] at hT
    rw [mem_filter, mem_cl]
    exact ⟨hT.1.insert hT.2, mem_insert_self _ _⟩
  · intro S hS
    exact insert_erase (mem_filter.1 hS).2
  · intro T hT
    exact erase_insert fun h => G.irrefl ((mem_filter.1 hT).2 u h)

lemma choose_step {q t : ℕ} (ht : 1 ≤ t) (hq : t + 1 ≤ q) :
    ((q - 1).choose (t - 1) : ℝ) = q.choose t * t / q ∧
    ((q - 1).choose t : ℝ) = (q - 1).choose (t - 1) * (q - t) / t ∧
    (q.choose (t + 1) : ℝ) * (t + 1) = q.choose t * (q - t) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  have h1 : (p + 1) * p.choose s = (p + 1).choose (s + 1) * (s + 1) :=
    Nat.add_one_mul_choose_eq p s
  have h2 : p.choose (s + 1) * (s + 1) = p.choose s * (p - s) := Nat.choose_succ_right_eq p s
  have h3 := Nat.choose_succ_right_eq (p + 1) (s + 1)
  have hsp : s ≤ p := by omega
  have h1' := congrArg (Nat.cast (R := ℝ)) h1
  have h2' := congrArg (Nat.cast (R := ℝ)) h2
  have h3' := congrArg (Nat.cast (R := ℝ)) h3
  push_cast [Nat.cast_sub hsp, Nat.cast_sub (show s + 1 ≤ p + 1 by omega)] at h1' h2' h3'
  simp only [add_tsub_cancel_right]
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_div_iff (by positivity)]; push_cast; linarith
  · rw [eq_div_iff (by positivity)]; push_cast; linear_combination h2'
  · push_cast; linear_combination h3'

/-- **Fisher–Ryan**, weighted form. -/
theorem cq_fisher_ryan {t : ℕ} (ht : 1 ≤ t) : ∀ (q : ℕ), t + 1 ≤ q → ∀ (G : SimpleGraph V),
    G.CliqueFree (q + 1) → ∀ w : V → ℝ, (∀ v, 0 ≤ w v) →
    cq G (t + 1) w ≤ q.choose (t + 1) * (cq G t w / q.choose t) ^ (((t : ℝ) + 1) / t) := by
  classical
  induction t, ht using Nat.le_induction with
  | base =>
    intro q hq G hG w hw
    have h1 : cq G 1 w = ∑ v, w v := by
      have : G.cliqueFinset 1 = univ.image fun v => {v} := by
        ext S
        simp [SimpleGraph.isNClique_one, eq_comm]
      rw [cq, this, sum_image (fun a _ b _ h => singleton_injective h)]
      simp
    have := cq_le_of_cliqueFree G (t := 2) hG w hw
    rw [h1, Nat.choose_one_right]
    norm_num
    exact this
  | succ t ht ih =>
    intro q hq G hG w hw
    set s := t + 1 with hs
    have hs2 : 2 ≤ s := by omega
    set e : ℝ := ((s : ℝ) + 1) / s with he
    have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs2
    have he1 : 1 ≤ e := by
      rw [he, le_div_iff₀ (by positivity)]; linarith
    have he0 : e ≠ 0 := by linarith
    set c : ℝ := (q.choose s : ℝ) with hc
    have hc0 : 0 < c := by
      rw [hc]; exact_mod_cast Nat.choose_pos (by omega)
    set lam : ℝ := q.choose (s + 1) / c ^ e with hlam
    have hlam0 : 0 < lam := by
      have : 0 < q.choose (s + 1) := Nat.choose_pos hq
      have : (0 : ℝ) < q.choose (s + 1) := by exact_mod_cast this
      positivity
    set h : (V → ℝ) → ℝ := fun y => cq G (s + 1) y - lam * cq G s y ^ e with hh
    have hrw : ∀ y : V → ℝ, (∀ v, 0 ≤ y v) →
        (q.choose (s + 1) : ℝ) * (cq G s y / c) ^ e = lam * cq G s y ^ e := by
      intro y hy
      rw [Real.div_rpow (cq_nonneg G s hy) hc0.le, hlam]
      ring
    -- homogeneity
    have hsmul : ∀ (n : ℕ) (y : V → ℝ) (a : ℝ), cq G n (a • y) = a ^ n * cq G n y := by
      intro n y a
      rw [cq, cq, mul_sum]
      refine sum_congr rfl fun S hS => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [prod_mul_distrib, prod_const, (mem_cl.1 hS).card_eq]
    have hom : ∀ (y : V → ℝ), (∀ v, 0 ≤ y v) → ∀ a : ℝ, 0 ≤ a →
        h (a • y) = a ^ (s + 1) * h y := by
      intro y hy a ha
      simp only [hh, hsmul]
      rw [Real.mul_rpow (pow_nonneg ha _) (cq_nonneg G s hy), ← Real.rpow_natCast a s,
        ← Real.rpow_mul ha]
      have : (s : ℝ) * e = ((s + 1 : ℕ) : ℝ) := by
        rw [he]; push_cast; field_simp
      rw [this, Real.rpow_natCast]
      ring
    have main : ∀ y : V → ℝ, (∀ v, 0 ≤ y v) → ∑ v, y v = 1 → h y ≤ 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨y1, hy1, hy1s, hy1p⟩ := hcon
      let K : Set (V → ℝ) := {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1}
      have hK : IsCompact K := by
        have h1 : K ⊆ Set.pi Set.univ (fun _ : V => Set.Icc 0 1) := fun y hy i _ =>
          ⟨hy.1 i, hy.2 ▸ single_le_sum (fun j _ => hy.1 j) (mem_univ i)⟩
        have h2 : IsClosed K := by
          apply IsClosed.inter (s₁ := {y : V → ℝ | ∀ i, 0 ≤ y i}) (s₂ := {y | ∑ i, y i = 1})
          · rw [Set.ofPred_forall]
            exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
          · exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i)
              continuous_const
        exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset h2 h1
      have hcont : Continuous h :=
        (continuous_cq G (s + 1)).sub
          (continuous_const.mul ((continuous_cq G s).rpow_const fun _ => Or.inr (by linarith)))
      obtain ⟨y, hyK, hmax⟩ := hK.exists_isMaxOn ⟨y1, hy1, hy1s⟩ hcont.continuousOn
      have hy := hyK.1
      set H := h y with hH
      have hH0 : 0 < H := lt_of_lt_of_le hy1p (hmax ⟨hy1, hy1s⟩)
      have hbound : ∀ z : V → ℝ, (∀ v, 0 ≤ z v) → 0 < ∑ v, z v →
          h z ≤ H * (∑ v, z v) ^ (s + 1) := by
        intro z hz hS
        set S := ∑ v, z v with hSd
        have hmem : S⁻¹ • z ∈ K := by
          refine ⟨fun v => mul_nonneg (inv_nonneg.2 hS.le) (hz v), ?_⟩
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [← mul_sum, ← hSd, inv_mul_cancel₀ hS.ne']
        have h1 : h (S⁻¹ • z) ≤ H := hmax hmem
        rw [hom z hz _ (inv_nonneg.2 hS.le), inv_pow, inv_mul_le_iff₀ (by positivity)] at h1
        linarith
      set P := cq G s y with hP
      have hP0 : 0 ≤ P := cq_nonneg G s hy
      -- the first order conditions
      have key : ∀ u, 0 < y u →
          lam * e * P ^ (e - 1) * cqd G s y u < cqd G (s + 1) y u := by
        intro u hu
        set a := cqd G s y u with ha
        set b := cqd G (s + 1) y u with hb
        set φ : ℝ → ℝ := fun θ =>
          H * (1 + θ) ^ (s + 1) - ((cq G (s + 1) y + θ * b) - lam * (P + θ * a) ^ e) with hφ
        have hmin : IsLocalMin φ 0 := by
          have h0 : φ 0 = 0 := by
            simp only [hφ, add_zero, zero_mul, one_pow, mul_one]
            rw [hH]; simp [hh, ← hP]
          have hev : ∀ᶠ θ in nhds (0 : ℝ), max (-y u) (-1) < θ :=
            eventually_gt_nhds (max_lt (by linarith) (by norm_num))
          filter_upwards [hev] with θ hθ
          have h1 : -y u < θ := lt_of_le_of_lt (le_max_left _ _) hθ
          have h2 : -1 < θ := lt_of_le_of_lt (le_max_right _ _) hθ
          have hz : ∀ v, 0 ≤ (y + Pi.single u θ : V → ℝ) v := by
            intro v
            by_cases hv : v = u
            · subst hv; simp; linarith
            · simpa [hv] using hy v
          have hzs : ∑ v, (y + Pi.single u θ : V → ℝ) v = 1 + θ := by
            simp [sum_add_distrib, hyK.2]
          have := hbound _ hz (by rw [hzs]; linarith)
          rw [hzs] at this
          rw [h0]
          simp only [hh, cq_add_single, ← hP, ← ha, ← hb] at this
          simp only [hφ]; linarith
        have hder : HasDerivAt φ (H * (s + 1) - (b - lam * (a * e * P ^ (e - 1)))) 0 := by
          have d1 : HasDerivAt (fun θ : ℝ => H * (1 + θ) ^ (s + 1)) (H * (s + 1)) 0 := by
            have := (((hasDerivAt_id (0 : ℝ)).const_add 1).pow (s + 1)).const_mul H
            simpa using this
          have d2 : HasDerivAt (fun θ : ℝ => cq G (s + 1) y + θ * b) b 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add (cq G (s + 1) y)
          have d3 : HasDerivAt (fun θ : ℝ => P + θ * a) a 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add P
          have d4 := (d3.rpow_const (p := e) (Or.inr he1)).const_mul lam
          simp only [zero_mul, add_zero] at d4
          exact d1.sub (d2.sub d4)
        have := hmin.hasDerivAt_eq_zero hder
        have : 0 < H * ((s : ℝ) + 1) := by positivity
        have e1 : lam * e * P ^ (e - 1) * a = lam * (a * e * P ^ (e - 1)) := by ring
        rw [e1]; linarith
      -- apply induction in the neighbourhoods
      obtain ⟨hA, hB, hC⟩ := choose_step (q := q) (t := s) (by omega) hq
      set C'' : ℝ := ((q - 1).choose (s - 1) : ℝ) with hC''
      set C' : ℝ := ((q - 1).choose s : ℝ) with hC'
      have hC''0 : 0 < C'' := by
        rw [hC'']; exact_mod_cast Nat.choose_pos (by omega)
      have hC'0 : 0 < C' := by
        rw [hC']; exact_mod_cast Nat.choose_pos (by omega)
      set α : ℝ := (s : ℝ) / t with hα
      have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
      have hst : (s : ℝ) = t + 1 := by rw [hs]; push_cast; ring
      have hα1 : α - 1 = 1 / t := by rw [hα, hst]; field_simp; ring
      have hα0 : α ≠ 0 := by
        rw [hα]; exact div_ne_zero (by positivity) (by positivity)
      set K0 : ℝ := C'' / c ^ (((s : ℝ) - 1) / s) with hK0
      have hK00 : 0 < K0 := by positivity
      have hkey2 : ∀ u, 0 < y u → K0 * P ^ (((s : ℝ) - 1) / s) < cqd G s y u := by
        intro u hu
        set a := cqd G s y u with ha
        have ha0 : 0 ≤ a := cqd_nonneg G s hy u
        set N : V → ℝ := fun v => if G.Adj u v then y v else 0 with hN
        have hN0 : ∀ v, 0 ≤ N v := fun v => by
          simp only [hN]; split_ifs; exacts [hy v, le_rfl]
        have hsub : ∀ n, cq (G ⊓ SimpleGraph.fromRel (fun x z => G.Adj u x ∧ G.Adj u z)) n N
            = cq G n N := by
          intro n
          refine sum_subset (fun S hS => ?_) fun S hS hS' => ?_
          · rw [mem_cl] at hS ⊢
            exact ⟨hS.isClique.mono inf_le_left, hS.card_eq⟩
          · by_contra hne
            apply hS'
            rw [mem_cl] at hS ⊢
            have hadj : ∀ v ∈ S, G.Adj u v := by
              intro v hv
              by_contra hnv
              exact hne (prod_eq_zero hv (ite_eq_right hnv))
            refine ⟨fun x hx z hz hxz => ?_, hS.card_eq⟩
            exact ⟨hS.isClique hx hz hxz, hxz, Or.inl ⟨hadj x hx, hadj z hz⟩⟩
        have hfree : (G ⊓ SimpleGraph.fromRel (fun x z => G.Adj u x ∧ G.Adj u z)).CliqueFree
            (q - 1 + 1) := by
          intro S hS
          have hadj : ∀ v ∈ S, G.Adj u v := by
            intro v hv
            obtain ⟨z, hz, hzv⟩ := exists_mem_ne (s := S) (by rw [hS.card_eq]; omega) v
            have := hS.isClique hv hz hzv.symm
            rcases this.2.2 with h | h
            exacts [h.1, h.2]
          have : G.IsNClique (q - 1 + 1 + 1) (insert u S) :=
            SimpleGraph.IsNClique.insert
              ⟨hS.isClique.mono inf_le_left, hS.card_eq⟩ hadj
          rw [show q - 1 + 1 + 1 = q + 1 by omega] at this
          exact hG _ this
        have hIH := ih (q - 1) (by omega) _ hfree N hN0
        rw [hsub, hsub] at hIH
        have e1 : cqd G (s + 1) y u = cq G s N := cqd_eq_cq_nbr G s y u
        have e2 : a = cq G t N := cqd_eq_cq_nbr G t y u
        rw [← e2, show (((t : ℝ) + 1) / t) = α by rw [hα, hst],
          show (q - 1).choose t = (q - 1).choose (s - 1) by rw [hs]; rfl, ← hC'', ← hC', ← e1]
          at hIH
        have h1 := (key u hu).trans_le hIH
        rw [← ha] at h1
        have hapos : 0 < a := by
          rcases ha0.lt_or_eq with h | h
          · exact h
          · rw [← h, zero_div, Real.zero_rpow hα0, mul_zero, mul_zero] at h1
            exact absurd h1 (lt_irrefl _)
        have hPpos : 0 < P := by
          have h2 := sum_mul_cqd G s y
          have h3 : y u * a ≤ ∑ v, y v * cqd G s y v :=
            single_le_sum (fun v _ => mul_nonneg (hy v) (cqd_nonneg G s hy v)) (mem_univ u)
          have h4 := mul_pos hu hapos
          rw [h2, ← hP] at h3
          exact pos_of_mul_pos_right (h4.trans_le h3) (by positivity)
        have hcoef : lam * e / C' = C'' ^ (1 / (t : ℝ)) / c ^ (1 / (s : ℝ)) / C'' ^ α := by
          have hce : c ^ e = c * c ^ (1 / (s : ℝ)) := by
            rw [show e = 1 + 1 / s by rw [he]; field_simp, Real.rpow_add hc0, Real.rpow_one]
          have hCα : C'' ^ α = C'' * C'' ^ (1 / (t : ℝ)) := by
            rw [show α = 1 + 1 / t by rw [← hα1]; ring, Real.rpow_add hC''0, Real.rpow_one]
          have hx : (q.choose (s + 1) : ℝ) * e = c * (q - s) / s := by
            rw [he, hc, ← hC]; ring
          have hlam' : lam * e = c * (q - s) / s / c ^ e := by
            rw [hlam, ← hx]; ring
          rw [hlam', hB, hce, hCα]
          have hqs : (q : ℝ) - s ≠ 0 := by
            have : (s : ℝ) + 1 ≤ q := by exact_mod_cast hq
            linarith
          have : 0 < c ^ (1 / (s : ℝ)) := by positivity
          have : 0 < C'' ^ (1 / (t : ℝ)) := by positivity
          field_simp
        have h2 : lam * e / C' * P ^ (e - 1) * a * C'' ^ α < a ^ α := by
          rw [Real.div_rpow ha0 hC''0.le] at h1
          have h3 : 0 < C'' ^ α := by positivity
          calc lam * e / C' * P ^ (e - 1) * a * C'' ^ α
              = (lam * e * P ^ (e - 1) * a) * (C'' ^ α / C') := by ring
            _ < (C' * (a ^ α / C'' ^ α)) * (C'' ^ α / C') :=
                mul_lt_mul_of_pos_right h1 (by positivity)
            _ = a ^ α := by field_simp
        have e3 : a ^ α = a * a ^ (1 / (t : ℝ)) := by
          rw [show α = 1 + 1 / t by rw [← hα1]; ring, Real.rpow_add hapos, Real.rpow_one]
        have e4 : e - 1 = 1 / (s : ℝ) := by rw [he]; field_simp; ring
        have h5 : C'' ^ (1 / (t : ℝ)) / c ^ (1 / (s : ℝ)) * P ^ (1 / (s : ℝ))
            < a ^ (1 / (t : ℝ)) := by
          rw [hcoef, e4, e3] at h2
          have h3 : 0 < C'' ^ α := by positivity
          have : C'' ^ (1 / (t : ℝ)) / c ^ (1 / (s : ℝ)) / C'' ^ α * P ^ (1 / (s : ℝ)) * a
              * C'' ^ α = a * (C'' ^ (1 / (t : ℝ)) / c ^ (1 / (s : ℝ)) * P ^ (1 / (s : ℝ))) := by
            field_simp
          rw [this] at h2
          exact lt_of_mul_lt_mul_left h2 ha0
        have h6 := Real.rpow_lt_rpow (by positivity) h5 (show (0 : ℝ) < t by positivity)
        have htne : (t : ℝ) ≠ 0 := by positivity
        rw [← Real.rpow_mul ha0, one_div_mul_cancel htne, Real.rpow_one] at h6
        have h7 : (C'' ^ (1 / (t : ℝ)) / c ^ (1 / (s : ℝ)) * P ^ (1 / (s : ℝ))) ^ (t : ℝ)
            = K0 * P ^ (((s : ℝ) - 1) / s) := by
          have e5 : (1 / (s : ℝ)) * t = ((s : ℝ) - 1) / s := by rw [hst]; ring
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hC''0.le,
            ← Real.rpow_mul hc0.le, ← Real.rpow_mul hP0, one_div_mul_cancel htne,
            Real.rpow_one, e5, hK0]
        rw [h7] at h6
        exact h6
      obtain ⟨u0, -, hu0⟩ : ∃ u ∈ (univ : Finset V), (0 : ℝ) < y u := by
        by_contra hn
        push Not at hn
        have : ∑ v, y v ≤ 0 := sum_nonpos hn
        rw [hyK.2] at this; linarith
      have hsum : K0 * P ^ (((s : ℝ) - 1) / s) < s * P := by
        rw [hP, ← sum_mul_cqd G s y, ← hP]
        calc K0 * P ^ (((s : ℝ) - 1) / s)
            = ∑ u, y u * (K0 * P ^ (((s : ℝ) - 1) / s)) := by
              rw [← sum_mul, hyK.2, one_mul]
          _ < _ := by
              refine sum_lt_sum (fun u _ => ?_) ⟨u0, mem_univ _, ?_⟩
              · rcases (hy u).lt_or_eq with h | h
                · exact mul_le_mul_of_nonneg_left (hkey2 u h).le (hy u)
                · simp [← h]
              · exact mul_lt_mul_of_pos_left (hkey2 u0 hu0) hu0
      have hPpos : 0 < P := by
        rcases hP0.lt_or_eq with h | h
        · exact h
        rw [← h, mul_zero] at hsum
        have : (0 : ℝ) ≤ K0 * 0 ^ (((s : ℝ) - 1) / s) :=
          mul_nonneg hK00.le (Real.rpow_nonneg le_rfl _)
        linarith
      have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
      have hsR0 : (s : ℝ) ≠ 0 := by positivity
      have hsplit : P = P ^ (((s : ℝ) - 1) / s) * P ^ (1 / (s : ℝ)) := by
        rw [← Real.rpow_add hPpos, show ((s : ℝ) - 1) / s + 1 / s = 1 by field_simp; ring,
          Real.rpow_one]
      have h1 : K0 < s * P ^ (1 / (s : ℝ)) := by
        have h2 : 0 < P ^ (((s : ℝ) - 1) / s) := by positivity
        have h3 : K0 * P ^ (((s : ℝ) - 1) / s)
            < (s * P ^ (1 / (s : ℝ))) * P ^ (((s : ℝ) - 1) / s) := by
          refine hsum.trans_eq ?_
          conv_lhs => rw [hsplit]
          ring
        exact lt_of_mul_lt_mul_right h3 h2.le
      have hMS : P ≤ c * (1 / q) ^ s := by
        have := cq_le_of_cliqueFree G (t := s) hG y hy
        rwa [hyK.2] at this
      have h4 : P ^ (1 / (s : ℝ)) ≤ c ^ (1 / (s : ℝ)) / q := by
        refine (Real.rpow_le_rpow hP0 hMS (by positivity)).trans_eq ?_
        rw [Real.mul_rpow hc0.le (by positivity), ← Real.rpow_natCast (1 / (q : ℝ)) s,
          ← Real.rpow_mul (by positivity), mul_one_div_cancel hsR0, Real.rpow_one]
        ring
      have h5 : (s : ℝ) * (c ^ (1 / (s : ℝ)) / q) = K0 := by
        have : c = c ^ (((s : ℝ) - 1) / s) * c ^ (1 / (s : ℝ)) := by
          rw [← Real.rpow_add hc0, show ((s : ℝ) - 1) / s + 1 / s = 1 by field_simp; ring,
            Real.rpow_one]
        have h6 : 0 < c ^ (((s : ℝ) - 1) / s) := by positivity
        rw [hK0, hA, ← hc, eq_div_iff h6.ne']
        conv_rhs => rw [this]
        ring
      have := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ s by positivity)
      linarith
    rw [hrw w hw]
    have hS0 : 0 ≤ ∑ v, w v := sum_nonneg fun v _ => hw v
    rcases hS0.lt_or_eq with hS | hS
    · set S := ∑ v, w v with hSd
      have h1 := main (S⁻¹ • w) (fun v => mul_nonneg (inv_nonneg.2 hS.le) (hw v)) (by
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [← mul_sum, ← hSd, inv_mul_cancel₀ hS.ne'])
      rw [hom w hw _ (inv_nonneg.2 hS.le)] at h1
      have h2 : h w ≤ 0 := nonpos_of_mul_nonpos_right h1 (by positivity)
      exact sub_nonpos.1 h2
    · have hw0 : w = 0 := by
        funext v
        exact (sum_eq_zero_iff_of_nonneg fun v _ => hw v).1 hS.symm v (mem_univ _)
      have : cq G (s + 1) w = 0 := by
        refine sum_eq_zero fun S hS => ?_
        have : S.Nonempty := card_pos.1 (by
          rw [(mem_cl.1 hS).card_eq]; omega)
        obtain ⟨v, hv⟩ := this
        exact prod_eq_zero hv (by rw [hw0]; rfl)
      rw [this]
      exact mul_nonneg hlam0.le (Real.rpow_nonneg (cq_nonneg G s hw) _)

open scoped Classical in
/-- The number of `t`-cliques. -/
noncomputable def kt (G : SimpleGraph V) (t : ℕ) : ℕ := (G.cliqueFinset t).card

lemma cq_one (G : SimpleGraph V) (t : ℕ) : cq G t (fun _ => 1) = kt G t := by
  classical
  simp [cq, kt]

/-- The Fisher–Ryan inequalities for a `K_{q+1}`-free graph. -/
theorem fisher_ryan (G : SimpleGraph V) {q t : ℕ} (hG : G.CliqueFree (q + 1)) (ht : 1 ≤ t)
    (htq : t + 1 ≤ q) :
    ((kt G (t + 1) : ℝ) / q.choose (t + 1)) ^ (((t + 1 : ℕ) : ℝ)⁻¹)
      ≤ ((kt G t : ℝ) / q.choose t) ^ ((t : ℝ)⁻¹) := by
  have h := cq_fisher_ryan ht q htq G hG (fun _ => 1) fun _ => zero_le_one
  rw [cq_one, cq_one] at h
  have h1 : (0 : ℝ) < q.choose (t + 1) := by exact_mod_cast Nat.choose_pos htq
  have h2 : (0 : ℝ) ≤ (kt G t : ℝ) / q.choose t := by positivity
  have h3 : (kt G (t + 1) : ℝ) / q.choose (t + 1)
      ≤ ((kt G t : ℝ) / q.choose t) ^ (((t : ℝ) + 1) / t) := by
    rw [div_le_iff₀ h1, mul_comm]; exact h
  refine (Real.rpow_le_rpow (by positivity) h3 (by positivity)).trans_eq ?_
  rw [← Real.rpow_mul h2]
  congr 1
  have : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
  have : ((t : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

/-- The Fisher–Ryan inequalities, chained down to edges. -/
theorem fisher_ryan_two (G : SimpleGraph V) {q t : ℕ} (hG : G.CliqueFree (q + 1)) (ht : 2 ≤ t)
    (htq : t ≤ q) :
    ((kt G t : ℝ) / q.choose t) ^ ((t : ℝ)⁻¹) ≤ ((kt G 2 : ℝ) / q.choose 2) ^ ((2 : ℝ)⁻¹) := by
  induction t, ht using Nat.le_induction with
  | base => exact le_rfl
  | succ t ht ih => exact (fisher_ryan G hG (by omega) htq).trans (ih (by omega))

end GtzExpansionMatching
