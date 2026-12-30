/-
Lemma 5: global stability of the shadow graph and of `E₂*`.
-/
import Conjectures.GtzExpansionMatching.Links
import Conjectures.GtzExpansionMatching.Extremal

namespace GtzExpansionMatching

open Finset
open Filter (atTop eventually_ge_atTop)

/-- `β = C(k-2, r-1) (r-1)! / (k-2)^(r-1)`. -/
noncomputable def bet (r k : ℕ) : ℝ :=
  (k - 2).choose (r - 1) * (r - 1).factorial / ((k - 2 : ℕ) : ℝ) ^ (r - 1)

lemma bet_pos {r k : ℕ} (hr : 3 ≤ r) (hk : r < k) : 0 < bet r k := by
  have h1 : 0 < (k - 2).choose (r - 1) := Nat.choose_pos (by omega)
  have h2 : (0 : ℝ) < (k - 2).choose (r - 1) := by exact_mod_cast h1
  have h3 : (0 : ℝ) < ((k - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 2 by omega)
  have h4 : (0 : ℝ) < (r - 1).factorial := by exact_mod_cast (r - 1).factorial_pos
  unfold bet
  positivity

lemma bet_le_one {r k : ℕ} (hr : 3 ≤ r) (hk : r < k) : bet r k ≤ 1 := by
  have h3 : (0 : ℝ) < ((k - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 2 by omega)
  have h := Nat.choose_le_pow_div (α := ℝ) (r - 1) (k - 2)
  rw [le_div_iff₀ (by exact_mod_cast (r - 1).factorial_pos)] at h
  unfold bet
  rw [div_le_one (by positivity)]
  exact h

lemma eventually_le_choose_pred (j : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (1 - η) * (n : ℝ) ^ j / j.factorial ≤ (n - 1).choose j := by
  set η' := min (η / (j + 1)) 1 with hη'
  have hη'0 : 0 < η' := lt_min (by positivity) one_pos
  have hη'1 : η' ≤ 1 := min_le_right _ _
  have h := (Filter.tendsto_sub_atTop_nat 1).eventually (eventually_le_choose j hη'0)
  filter_upwards [h, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / η'),
    eventually_ge_atTop 1] with n h1 h2 h3
  refine le_trans ?_ h1
  have h4 : (1 - η') * (n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub h3]
    rw [div_le_iff₀ hη'0] at h2
    push_cast; linarith
  have h5 : 1 - η ≤ (1 - η') ^ (j + 1) := by
    have h6 := one_add_mul_le_pow (a := -η') (by linarith) (j + 1)
    have h7 : ((j : ℝ) + 1) * η' ≤ η := by
      have h8 : η' ≤ η / (j + 1) := min_le_left _ _
      rw [le_div_iff₀ (by positivity)] at h8
      linarith
    rw [← sub_eq_add_neg] at h6
    push_cast at h6
    linarith
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc (1 - η) * (n : ℝ) ^ j ≤ (1 - η') ^ (j + 1) * (n : ℝ) ^ j :=
        mul_le_mul_of_nonneg_right h5 (by positivity)
    _ = (1 - η') * ((1 - η') * n) ^ j := by rw [pow_succ', mul_pow]; ring
    _ ≤ (1 - η') * ((n - 1 : ℕ) : ℝ) ^ j :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) h4 _) (by linarith)

lemma eventually_mul_le_pow (C : ℝ) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ j ≤ (n : ℝ) ^ (j + 1) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop C] with n hn
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right hn (by positivity)

variable {r k s : ℕ}

/-- The hypotheses carried from Lemma 2 to the later lemmas. -/
structure Clean {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r k : ℕ) {s : ℕ}
    {W : Type} [Fintype W] [DecidableEq W] (L : Fin s → Finset (Finset W)) : Prop where
  uniform : ∀ a, ∀ e ∈ L a, e.card = r - 1
  free : ¬HasExpansion G r (hyper L)
  total : (s : ℝ) * bet r k * (Fintype.card W).choose (r - 1)
    ≤ ∑ e ∈ univ.powersetCard (r - 1), (dg L e : ℝ)
  degree : ∀ v, (s : ℝ) * bet r k * (Fintype.card W - 1).choose (r - 2) ≤ (wd r L v : ℝ)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma two_mul_kt_two {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] : 2 * (kt H 2 : ℝ) = (pr univ univ H.Adj : ℝ) := by
  classical
  have h1 := sum_mul_cqd H 2 (fun _ => 1)
  have e1 : ∀ w : W → ℝ, cq H 1 w = ∑ v, w v := by
    intro w
    rw [cq]
    refine (sum_congr (s₂ := univ.image fun v : W => ({v} : Finset W)) ?_ fun _ _ => rfl).trans ?_
    · ext S
      rw [mem_cl]
      simp [SimpleGraph.isNClique_one, eq_comm]
    · rw [sum_image fun a _ b _ h => singleton_injective h]
      exact sum_congr rfl fun v _ => prod_singleton _ _
  have h2 : ∀ u, cqd H 2 (fun _ => 1) u = ∑ v, if H.Adj u v then (1 : ℝ) else 0 := by
    intro u
    rw [cqd_eq_cq_nbr H 1, e1]
    exact sum_congr rfl fun _ _ => by congr
  simp only [one_mul, h2, cq_one] at h1
  push_cast at h1
  rw [← h1, pr]
  push_cast
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by congr

/-- Every `t`-clique is the image of an adjacent tuple. -/
lemma card_le_kt {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (t : ℕ) : kt H t ≤ (tup H fun _ : Fin t => univ).card := by
  unfold kt
  refine (card_le_card (t := (tup H fun _ : Fin t => univ).image fun f => univ.image f)
    fun S hS => ?_).trans card_image_le
  rw [mem_cl] at hS
  have e : Fin t ≃ S := (equivFinOfCardEq hS.card_eq).symm
  refine mem_image.2 ⟨fun i => (e i : W), mem_tup.2 ⟨fun _ => mem_univ _, fun i j h => ?_⟩, ?_⟩
  · exact hS.isClique (e i).2 (e j).2 fun h' => h (e.injective (Subtype.ext h'))
  · ext x
    rw [mem_image]
    constructor
    · rintro ⟨i, -, rfl⟩
      exact (e i).2
    · intro hx
      exact ⟨e.symm ⟨x, hx⟩, mem_univ _, by simp⟩

/-- The bound on `|E₂*|` in Lemma 5. -/
lemma card_E2_le {W : Type} [Fintype W] [DecidableEq W] {q N : ℕ} {β τ C : ℝ} (hr : 3 ≤ r)
    (hW : Fintype.card W = N) (F F' : Finset (Finset W)) (H : SimpleGraph W) [DecidableRel H.Adj]
    (hF'F : F' ⊆ F) (hFu : ∀ e ∈ F, e.card = r - 1)
    (hcl : ∀ e ∈ F', H.IsClique (e : Set W)) (f : W → Fin q)
    (hsd : (pr univ univ (fun x y => ¬(H.Adj x y ↔ f x ≠ f y)) : ℝ) ≤ 2 * τ * (N : ℝ) ^ 2)
    (hτ : 0 ≤ τ) (hC0 : 0 ≤ C)
    (hβq : β * (N : ℝ) ^ (r - 1) / (r - 1).factorial
      = q.choose (r - 1) * ((N : ℝ) / q) ^ (r - 1))
    (h10 : β * (N : ℝ) ^ (r - 1) / (r - 1).factorial ≤ (β + τ) * C)
    (hC2 : (N : ℝ) ^ (r - 1) ≤ 2 * (r - 1).factorial * C)
    (hFF' : ((F \ F').card : ℝ) ≤ τ / 4 * (N : ℝ) ^ (r - 1)) :
    (F.card : ℝ) ≤ (β + 3 * (r - 1).factorial * τ) * C := by
  classical
  set T := (univ.powersetCard (r - 1) : Finset (Finset W)).filter
    fun e : Finset W => Set.InjOn f (e : Set W) with hT
  set X := F'.filter fun e : Finset W => ¬Set.InjOn f (e : Set W) with hX
  have h1 : F ⊆ T ∪ X ∪ (F \ F') := by
    intro e he
    by_cases h : e ∈ F'
    · by_cases hi : Set.InjOn f (e : Set W)
      · exact mem_union_left _ (mem_union_left _
          (mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hFu e he⟩, hi⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨h, hi⟩))
    · exact mem_union_right _ (mem_sdiff.2 ⟨he, h⟩)
  have h2 : (T.card : ℝ) ≤ β * (N : ℝ) ^ (r - 1) / (r - 1).factorial := by
    have := card_transversal_le_maclaurin (univ : Finset W) f (r - 1)
    rw [card_univ, hW] at this
    rw [hβq]; exact this
  -- each unordered bad pair is taken once
  set o := Fintype.equivFin W with ho
  set bp := (univ ×ˢ univ : Finset (W × W)).filter
    fun p => ¬(H.Adj p.1 p.2 ↔ f p.1 ≠ f p.2) with hbp
  set bp1 := bp.filter fun p => o p.1 < o p.2 with hbp1
  have hbpc : (bp.card : ℝ) ≤ 2 * τ * (N : ℝ) ^ 2 := by
    refine le_trans (le_of_eq ?_) hsd
    rw [hbp, card_filter, sum_product, pr]
  have hbp1c : (bp1.card : ℝ) ≤ τ * (N : ℝ) ^ 2 := by
    have h4 : bp1.card + bp1.card ≤ bp.card := by
      have h5 : (bp1.image Prod.swap).card = bp1.card :=
        card_image_of_injective _ Prod.swap_injective
      have h6 : Disjoint bp1 (bp1.image Prod.swap) := by
        rw [disjoint_left]
        rintro p hp hp'
        obtain ⟨p', hp'', rfl⟩ := mem_image.1 hp'
        exact lt_asymm (mem_filter.1 hp'').2 (mem_filter.1 hp).2
      have h7 : bp1 ∪ bp1.image Prod.swap ⊆ bp := by
        refine union_subset (filter_subset _ _) fun p hp => ?_
        obtain ⟨p', hp', rfl⟩ := mem_image.1 hp
        have := (mem_filter.1 (mem_filter.1 hp').1).2
        refine mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_univ _⟩, ?_⟩
        rwa [Prod.fst_swap, Prod.snd_swap, H.adj_comm, ne_comm]
      have h8 := card_le_card h7
      rwa [card_union_of_disjoint h6, h5] at h8
    have h5 : (bp1.card : ℝ) + bp1.card ≤ bp.card := by exact_mod_cast h4
    linarith only [h5, hbpc]
  have h3 : (X.card : ℝ) ≤ τ * (N : ℝ) ^ (r - 1) := by
    have h4 : X.card ≤ bp1.card * N ^ (r - 1 - 2) := by
      rw [← hW]
      refine card_le_pairs X (r - 1) (fun e he => ?_) bp1 fun e he => ?_
      · exact hFu e (hF'F (mem_filter.1 he).1)
      obtain ⟨heF', hni⟩ := mem_filter.1 he
      rw [Set.InjOn] at hni
      push Not at hni
      obtain ⟨x, hx, y, hy, hfxy, hxy⟩ := hni
      have key : ∀ x ∈ e, ∀ y ∈ e, f x = f y → o x < o y → ∃ p ∈ bp1,
          p.1 ∈ e ∧ p.2 ∈ e ∧ p.1 ≠ p.2 := by
        intro x hx y hy hfxy hlt
        have hxy : x ≠ y := fun h => lt_irrefl _ (h ▸ hlt)
        have := hcl e heF' hx hy hxy
        refine ⟨(x, y), mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2
          ⟨mem_univ _, mem_univ _⟩, ?_⟩, hlt⟩, hx, hy, hxy⟩
        simp [this, hfxy]
      rcases lt_or_gt_of_ne (fun h => hxy (o.injective h)) with h | h
      · exact key x hx y hy hfxy h
      · exact key y hy x hx hfxy.symm h
    have h5 := (Nat.cast_le (α := ℝ)).2 h4
    push_cast at h5
    refine h5.trans ((mul_le_mul_of_nonneg_right hbp1c (by positivity)).trans (le_of_eq ?_))
    rw [mul_assoc, ← pow_add, show 2 + (r - 1 - 2) = r - 1 by omega]
  have h9 : (F.card : ℝ) ≤ T.card + X.card + (F \ F').card := by
    exact_mod_cast (card_le_card h1).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have h17 := mul_le_mul_of_nonneg_left hC2 (show (0 : ℝ) ≤ 5 / 4 * τ by positivity)
  have h18 : (2 : ℝ) ≤ (r - 1).factorial := by
    exact_mod_cast Nat.factorial_le (show 2 ≤ r - 1 by omega)
  have h19 := mul_le_mul_of_nonneg_right h18 (mul_nonneg hτ hC0)
  linarith only [h9, h2, h10, h3, hFF', h17, h19]

/-- The bound on the number of indices missing many members of `E₂*` in Lemma 5. -/
lemma card_bad_le {W : Type} [Fintype W] [DecidableEq W] {β τ C ε1 : ℝ} {K : ℕ}
    (L : Fin s → Finset (Finset W)) (F : Finset (Finset W))
    (hC0 : 0 < C) (hε1 : 0 < ε1) (hτε : τ ≤ β * ε1 / (300 * (r - 1).factorial))
    (hs40 : 40 * (K : ℝ) ≤ β * ε1 * s) (htot : (s : ℝ) * β * C ≤ ∑ a, ((L a).card : ℝ))
    (hlow : ∑ a, ((L a \ F).card : ℝ) ≤ (K : ℝ) * C)
    (hE2 : (F.card : ℝ) ≤ (β + 3 * (r - 1).factorial * τ) * C) :
    ((univ.filter fun a => ε1 * C < ((F \ L a).card : ℝ)).card : ℝ) ≤ β / 25 * s := by
  have hfac : (0 : ℝ) < (r - 1).factorial := by exact_mod_cast (r - 1).factorial_pos
  have hsR : (0 : ℝ) ≤ s := by positivity
  set Bd := univ.filter fun a => ε1 * C < ((F \ L a).card : ℝ) with hBd
  have h1 : (Bd.card : ℝ) * (ε1 * C) ≤ ∑ a, ((F \ L a).card : ℝ) := by
    have h2 := card_nsmul_le_sum Bd (fun a => ((F \ L a).card : ℝ)) (ε1 * C)
      fun a ha => (mem_filter.1 ha).2.le
    rw [nsmul_eq_mul] at h2
    exact h2.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity)
  have e1 : ∑ e ∈ F, dg L e = ∑ a, (F.filter fun e => e ∈ L a).card := by
    simp only [dg, card_filter]
    exact sum_comm
  have h3 : ∑ a, ((F \ L a).card : ℝ) + ∑ e ∈ F, (dg L e : ℝ) = s * F.card := by
    have h4 : ∑ a, (F \ L a).card + ∑ e ∈ F, dg L e = s * F.card := by
      rw [e1, ← sum_add_distrib]
      have e2 : ∀ a, (F \ L a).card + (F.filter fun e => e ∈ L a).card = F.card := by
        intro a
        rw [add_comm, filter_mem_eq_inter, card_inter_add_card_sdiff]
      simp [e2]
    exact_mod_cast h4
  have h6 : ∑ a, ((L a).card : ℝ) = ∑ e ∈ F, (dg L e : ℝ) + ∑ a, ((L a \ F).card : ℝ) := by
    have e2 : ∀ a, (L a).card = (F.filter fun e => e ∈ L a).card + (L a \ F).card := by
      intro a
      rw [filter_mem_eq_inter, inter_comm, card_inter_add_card_sdiff]
    have : ∑ a, (L a).card = ∑ e ∈ F, dg L e + ∑ a, (L a \ F).card := by
      rw [e1, ← sum_add_distrib]
      exact sum_congr rfl fun a _ => e2 a
    exact_mod_cast this
  have h7 : (Bd.card : ℝ) * ε1 ≤ 3 * (r - 1).factorial * τ * s + K := by
    refine le_of_mul_le_mul_right ?_ hC0
    have h8 := mul_le_mul_of_nonneg_left hE2 hsR
    linarith only [h1, h3, h6, htot, hlow, h8]
  have h9 : 300 * (r - 1).factorial * τ ≤ β * ε1 := by
    have := hτε
    rw [le_div_iff₀ (by positivity)] at this
    linarith only [this]
  have h10 := mul_le_mul_of_nonneg_right h9 hsR
  have h11 : (Bd.card : ℝ) * ε1 ≤ (β / 25 * s) * ε1 := by
    have h12 : 0 ≤ β * ε1 * s := le_trans (by positivity) hs40
    linarith only [h7, h10, hs40, h12]
  exact le_of_mul_le_mul_right h11 hε1

set_option maxHeartbeats 600000 in
-- a long proof with many casts
open scoped Classical in
/-- **Lemma 5** (global stability of `Γ` and `E₂*`). -/
theorem lemma5 (hr : 3 ≤ r) (hk : r < k) {U : Finset V} (hU : G.IsIndepSet U) (hUne : U.Nonempty)
    (col : V → Fin (k - 1)) (hcol : ProperOff G U col) {K : ℕ}
    (hK : Fintype.card V + G.edgeFinset.card ≤ K) {τ ε1 : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hε1 : 0 < ε1) (hτε : τ ≤ bet r k * ε1 / (300 * (r - 1).factorial)) :
    ∃ s1 : ℕ, ∀ s ≥ s1, ∀ᶠ N : ℕ in atTop, ∀ (W : Type) [Fintype W] [DecidableEq W],
      Fintype.card W = N → ∀ L : Fin s → Finset (Finset W), Clean G r k L →
      ∃ f : W → Fin (k - 2),
        (∀ i, |((univ.filter fun v => f v = i).card : ℝ) - N / (k - 2 : ℕ)| ≤ τ * N) ∧
        (pr univ univ (fun x y => ¬((Γ r L (vexp G r) K).Adj x y ↔ f x ≠ f y)) : ℝ)
          ≤ 2 * τ * (N : ℝ) ^ 2 ∧
        ((E2 r L K).card : ℝ) ≤ (bet r k + 3 * (r - 1).factorial * τ) * N.choose (r - 1) ∧
        ((univ.filter fun a => ε1 * (N.choose (r - 1) : ℝ) < ((E2 r L K \ L a).card : ℝ)).card : ℝ)
          ≤ bet r k / 25 * s := by
  have hβ := bet_pos hr hk
  have hβ1 := bet_le_one hr hk
  set β := bet r k with hβd
  obtain ⟨q, hq⟩ : ∃ q, q = k - 2 := ⟨_, rfl⟩
  have hq2 : r - 1 ≤ q := by omega
  have hq1 : 1 ≤ q := by omega
  have hkq : k - 1 = q + 1 := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
  set u := U.card with hu
  have hu1 : 1 ≤ u := hUne.card_pos
  set v := Fintype.card V with hv
  have hv1 : 1 ≤ v := by
    obtain ⟨x, -⟩ := hUne
    exact Fintype.card_pos_iff.2 ⟨x⟩
  set ξ : ℝ := min (τ ^ 2 / 2) (τ / 12) with hξ
  have hξ0 : 0 < ξ := lt_min (by positivity) (by positivity)
  have hξτ : ξ ≤ τ / 12 := min_le_right _ _
  have hξ1 : ξ ≤ 1 / 12 := by linarith
  set η3 : ℝ := β * ξ / 3 with hη3
  have hη30 : 0 < η3 := by positivity
  set η1 : ℝ := min (τ / 4) (η3 / (2 * (r - 1).factorial)) with hη1
  have hfac : (0 : ℝ) < (r - 1).factorial := by exact_mod_cast (r - 1).factorial_pos
  have hη10 : 0 < η1 := lt_min (by positivity) (by positivity)
  obtain ⟨δ, hδ, hrem⟩ := clique_removal (q + 1) η1 hη10
  set B0 : ℕ := ⌊((u : ℝ) - 1) / δ⌋₊ + 1 with hB0
  refine ⟨⌈4 * ((K : ℝ) + B0) / η3⌉₊ + ⌈40 * (K : ℝ) / (β * ε1)⌉₊ + u + 1, fun s hs => ?_⟩
  have hs4 : 4 * ((K : ℝ) + B0) ≤ η3 * s := by
    have h1 : 4 * ((K : ℝ) + B0) / η3 ≤ s :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈4 * ((K : ℝ) + B0) / η3⌉₊ ≤ s by omega))
    rw [div_le_iff₀ hη30] at h1; linarith
  have hs40 : 40 * (K : ℝ) ≤ β * ε1 * s := by
    have h1 : 40 * (K : ℝ) / (β * ε1) ≤ s :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈40 * (K : ℝ) / (β * ε1)⌉₊ ≤ s by omega))
    rw [div_le_iff₀ (mul_pos hβ hε1)] at h1; linarith
  have hsu : u ≤ s := by omega
  have hs0 : 0 < s := by omega
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs0
  set δ' : ℝ := δ / (2 * s * s.choose u) with hδ'
  have hcsu : (0 : ℝ) < s.choose u := by exact_mod_cast Nat.choose_pos hsu
  have hδ'0 : 0 < δ' := by positivity
  obtain ⟨N0, herd⟩ := erdos_box v (q + 1) δ' hδ'0
  have hηc : 0 < min (η3 / β) τ := lt_min (by positivity) hτ
  have hsmall : 0 < min (η3 / β) (min (τ / (2 * (β + 1))) (1 / 2)) :=
    lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  filter_upwards [eventually_ge_atTop N0, eventually_ge_atTop 1,
    eventually_le_choose (r - 1) hsmall,
    eventually_mul_le_pow (2 * (r - 1).factorial *
      (s * (s * ((r - 3 : ℕ) * vexp G r) + (r - 2 : ℕ) * vexp G r))) (r - 2),
    eventually_mul_le_pow (4 * (s * ((r - 3 : ℕ) * vexp G r)) / τ) (r - 2)]
    with N hNN0 hN1 hcho herr herr2
  intro W _ _ hW L hL
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN1
  set M := vexp G r with hM
  set C : ℝ := (N.choose (r - 1) : ℝ) with hC
  set Γ' := Γ r L M K with hΓ
  have hηs1 : min (η3 / β) (min (τ / (2 * (β + 1))) (1 / 2)) ≤ η3 / β := min_le_left _ _
  have hηs2 : min (η3 / β) (min (τ / (2 * (β + 1))) (1 / 2)) ≤ τ / (2 * (β + 1)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hηs3 : min (η3 / β) (min (τ / (2 * (β + 1))) (1 / 2)) ≤ 1 / 2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  set ηs := min (η3 / β) (min (τ / (2 * (β + 1))) (1 / 2)) with hηs
  have hpow0 : (0 : ℝ) ≤ (N : ℝ) ^ (r - 1) := by positivity
  have hCl : (1 - ηs) * (N : ℝ) ^ (r - 1) ≤ (r - 1).factorial * C := by
    rw [div_le_iff₀ hfac] at hcho; linarith
  have hC2 : (N : ℝ) ^ (r - 1) ≤ 2 * (r - 1).factorial * C := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ 1 - ηs by linarith) hpow0
    linarith
  have hC0 : 0 < C := by
    have : (0 : ℝ) < (N : ℝ) ^ (r - 1) := by positivity
    have h1 := this.trans_le hC2
    exact pos_of_mul_pos_right h1 (by positivity)
  have hpw : (N : ℝ) ^ (r - 2 + 1) = (N : ℝ) ^ (r - 1) := by
    rw [show r - 2 + 1 = r - 1 by omega]
  rw [hpw] at herr herr2
  -- cliques of `Γ` inside the supports
  let cl := Γ'.cliqueFinset (q + 1)
  let Ga : Finset W → SimpleGraph W := fun S =>
    Γ' ⊓ SimpleGraph.fromRel fun x y => x ∈ S ∧ y ∈ S
  have hGa : ∀ S x y, (Ga S).Adj x y ↔ Γ'.Adj x y ∧ x ∈ S ∧ y ∈ S := by
    intro S x y
    simp only [Ga, SimpleGraph.inf_adj, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨h, -, h' | h'⟩
      exacts [⟨h, h'.1, h'.2⟩, ⟨h, h'.2, h'.1⟩]
    · rintro ⟨h, h1, h2⟩
      exact ⟨h, h.ne, Or.inl ⟨h1, h2⟩⟩
  have hktGa : ∀ S, kt (Ga S) (q + 1) = (cl.filter fun Q => Q ⊆ S).card := by
    intro S
    unfold kt
    congr 1
    ext Q
    rw [mem_cl, mem_filter, mem_cl]
    constructor
    · intro h
      refine ⟨⟨h.isClique.mono inf_le_left, h.card_eq⟩, fun x hx => ?_⟩
      obtain ⟨y, hy, hyx⟩ := exists_mem_ne (s := Q) (by rw [h.card_eq]; omega) x
      exact ((hGa _ _ _).1 (h.isClique hx hy hyx.symm)).2.1
    · rintro ⟨h, hQ⟩
      exact ⟨fun x hx y hy hxy => (hGa _ _ _).2 ⟨h.isClique hx hy hxy, hQ hx, hQ hy⟩,
        h.card_eq⟩
  let Ssup : Finset (Fin s) → Finset W := fun A => univ.filter fun x => ∀ a ∈ A, x ∈ supp r L M a
  have hbox : ∀ A ∈ (univ : Finset (Fin s)).powersetCard u,
      (kt (Ga (Ssup A)) (q + 1) : ℝ) < δ' * (N : ℝ) ^ (q + 1) := by
    intro A hA
    by_contra hcon
    have hbig : δ' * (Fintype.card W : ℝ) ^ (q + 1)
        ≤ ((tup (Ga (Ssup A)) fun _ : Fin (q + 1) => univ).card : ℝ) := by
      rw [hW]
      exact (not_lt.1 hcon).trans (by exact_mod_cast card_le_kt _ _)
    obtain ⟨B, hB, hBE⟩ := herd W (by omega) _ hbig
    have hBne : ∀ i, (B i).Nonempty := fun i => card_pos.1 (by rw [hB i]; omega)
    choose b hb using hBne
    have hpair : ∀ i j, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, (Ga (Ssup A)).Adj x y := by
      intro i j hij x hx y hy
      have h := hBE (Function.update (Function.update b i x) j y) fun l => by
        by_cases h1 : l = j
        · subst h1; simpa using hy
        rw [Function.update_of_ne h1]
        by_cases h2 : l = i
        · subst h2; simpa using hx
        rw [Function.update_of_ne h2]; exact hb l
      have := (mem_tup.1 h).2 i j hij
      rwa [Function.update_of_ne hij, Function.update_self, Function.update_self] at this
    refine lemma4 (W := W) (L := L) hr hU col hcol hL.free hK A (mem_powersetCard.1 hA).2
      (fun i => B (finCongr hkq i)) (fun i => hB _) (fun i x hx a ha => ?_)
      (fun i j hij x hx y hy => ?_) hUne
    · have : ∃ j : Fin (q + 1), j ≠ finCongr hkq i := by
        have : Nontrivial (Fin (q + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
        exact exists_ne _
      obtain ⟨j, hj⟩ := this
      have := ((hGa _ _ _).1 (hpair _ _ hj.symm x hx (b j) (hb j))).2.1
      exact (mem_filter.1 this).2 a ha
    · exact ((hGa _ _ _).1 (hpair _ _ (fun h => hij ((finCongr hkq).injective h)) x hx y hy)).1
  have hclN : (cl.card : ℝ) ≤ (N : ℝ) ^ (q + 1) := by
    have h1 : cl ⊆ univ.powersetCard (q + 1) := fun Q hQ =>
      mem_powersetCard.2 ⟨subset_univ _, (mem_cl.1 hQ).card_eq⟩
    have h2 := card_le_card h1
    rw [card_powersetCard, card_univ, hW] at h2
    exact_mod_cast h2.trans (Nat.choose_le_pow _ _)
  have hsumk : ∑ a, (kt (Ga (supp r L M a)) (q + 1) : ℝ)
      ≤ ((u : ℝ) - 1 + δ / 2) * (N : ℝ) ^ (q + 1) := by
    have h1 : ∀ Q ∈ cl, (univ.filter fun a => Q ⊆ supp r L M a).card
        ≤ (u - 1) + s * ((univ.powersetCard u).filter fun A => Q ⊆ Ssup A).card := by
      intro Q _
      set F := univ.filter fun a => Q ⊆ supp r L M a with hF
      rcases Nat.lt_or_ge F.card u with h | h
      · omega
      obtain ⟨A, hAF, hAc⟩ := exists_subset_card_eq h
      have hA : A ∈ (univ.powersetCard u).filter fun A => Q ⊆ Ssup A :=
        mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hAc⟩, fun x hx =>
          mem_filter.2 ⟨mem_univ _, fun a ha => (mem_filter.1 (hAF ha)).2 hx⟩⟩
      have h2 : F.card ≤ s := by simpa using card_le_univ F
      have h3 := Nat.le_mul_of_pos_right s (card_pos.2 ⟨A, hA⟩)
      omega
    have h2 : ∑ a, kt (Ga (supp r L M a)) (q + 1)
        ≤ (u - 1) * cl.card + s * ∑ A ∈ univ.powersetCard u, kt (Ga (Ssup A)) (q + 1) := by
      have e1 : ∑ a, kt (Ga (supp r L M a)) (q + 1)
          = ∑ Q ∈ cl, (univ.filter fun a => Q ⊆ supp r L M a).card := by
        simp only [hktGa, card_filter]
        exact sum_comm
      have e2 : ∑ A ∈ univ.powersetCard u, kt (Ga (Ssup A)) (q + 1)
          = ∑ Q ∈ cl, ((univ.powersetCard u).filter fun A => Q ⊆ Ssup A).card := by
        simp only [hktGa, card_filter]
        exact sum_comm
      rw [e1, e2, mul_sum, mul_comm (u - 1), ← smul_eq_mul (a := cl.card), ← sum_const,
        ← sum_add_distrib]
      exact sum_le_sum h1
    have h3 : (∑ A ∈ univ.powersetCard u, (kt (Ga (Ssup A)) (q + 1) : ℝ))
        ≤ s.choose u * (δ' * (N : ℝ) ^ (q + 1)) := by
      have := sum_le_card_nsmul (univ.powersetCard u)
        (fun A => (kt (Ga (Ssup A)) (q + 1) : ℝ)) _ fun A hA => (hbox A hA).le
      rwa [card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    have h4 := (Nat.cast_le (α := ℝ)).2 h2
    push_cast [Nat.cast_sub hu1] at h4
    refine h4.trans ?_
    have h5 : (s : ℝ) * (s.choose u * (δ' * (N : ℝ) ^ (q + 1))) = δ / 2 * (N : ℝ) ^ (q + 1) := by
      rw [hδ']; field_simp
    have h6 := mul_le_mul_of_nonneg_left h3 hsR.le
    have h7 := mul_le_mul_of_nonneg_left hclN (show (0 : ℝ) ≤ (u : ℝ) - 1 by
      have : (1 : ℝ) ≤ u := by exact_mod_cast hu1
      linarith)
    linarith
  -- the good indices
  set good := univ.filter fun a => (kt (Ga (supp r L M a)) (q + 1) : ℝ) < δ * (N : ℝ) ^ (q + 1)
    with hgood
  set bad := univ.filter fun a => ¬(kt (Ga (supp r L M a)) (q + 1) : ℝ) < δ * (N : ℝ) ^ (q + 1)
    with hbad
  have hbadc : bad.card ≤ B0 := by
    have h1 : (bad.card : ℝ) * (δ * (N : ℝ) ^ (q + 1))
        ≤ ∑ a, (kt (Ga (supp r L M a)) (q + 1) : ℝ) := by
      have h2 := card_nsmul_le_sum bad (fun a => (kt (Ga (supp r L M a)) (q + 1) : ℝ))
        (δ * (N : ℝ) ^ (q + 1)) fun a ha => not_lt.1 (mem_filter.1 ha).2
      rw [nsmul_eq_mul] at h2
      exact h2.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity)
    have h3 : (bad.card : ℝ) * δ ≤ (u : ℝ) - 1 + δ / 2 :=
      le_of_mul_le_mul_right (by rw [mul_assoc]; exact h1.trans hsumk)
        (show (0 : ℝ) < (N : ℝ) ^ (q + 1) by positivity)
    have h4 : (bad.card : ℝ) ≤ ((u : ℝ) - 1) / δ + 1 / 2 := by
      have e : ((u : ℝ) - 1) / δ + 1 / 2 = ((u : ℝ) - 1 + δ / 2) / δ := by
        field_simp
      rw [e, le_div_iff₀ hδ]; exact h3
    have h5 := Nat.lt_floor_add_one (((u : ℝ) - 1) / δ)
    have h6 : (bad.card : ℝ) < (⌊((u : ℝ) - 1) / δ⌋₊ : ℝ) + 2 := by linarith
    have h7 : bad.card < ⌊((u : ℝ) - 1) / δ⌋₊ + 2 := by exact_mod_cast h6
    omega
  -- the average over good indices
  set F := E2 r L K with hF
  set F' := E2' r L M K with hF'
  have hF'F : F' ⊆ F := filter_subset _ _
  have hLa : ∀ a, (L a).card ≤ (Lo r L M a ∩ F').card + (L a \ F).card + (F \ F').card
      + (L a \ Lo r L M a).card := by
    intro a
    have : L a ⊆ (Lo r L M a ∩ F') ∪ (L a \ F) ∪ (F \ F') ∪ (L a \ Lo r L M a) := by
      intro e he
      simp only [mem_union, mem_inter, mem_sdiff]
      tauto
    refine (card_le_card this).trans ?_
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact card_union_le _ _
  have hLaC : ∀ a, ((L a).card : ℝ) ≤ C := by
    intro a
    have h1 : L a ⊆ univ.powersetCard (r - 1) := fun e he =>
      mem_powersetCard.2 ⟨subset_univ _, hL.uniform a e he⟩
    have h2 := card_le_card h1
    rw [card_powersetCard, card_univ, hW] at h2
    rw [hC]; exact_mod_cast h2
  have hlow : ∑ a, ((L a \ F).card : ℝ) ≤ (K : ℝ) * C := by
    have h1 : ∑ a, (L a \ F).card ≤ K * N.choose (r - 1) := by
      have e : ∑ a, (L a \ F).card = ∑ e ∈ univ.powersetCard (r - 1) \ F, dg L e := by
        have : ∀ a, L a \ F = (univ.powersetCard (r - 1) \ F).filter fun e => e ∈ L a := by
          intro a
          ext e
          simp only [mem_sdiff, mem_filter, mem_powersetCard, subset_univ, true_and]
          exact ⟨fun h => ⟨⟨hL.uniform a e h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
        simp only [this, card_filter, dg]
        exact sum_comm
      rw [e]
      refine (sum_le_card_nsmul _ _ K fun e he => ?_).trans ?_
      · rw [hF, E2, mem_sdiff, mem_filter, not_and] at he
        have := he.2 he.1
        omega
      rw [smul_eq_mul, mul_comm]
      refine Nat.mul_le_mul_left _ ((card_le_card sdiff_subset).trans ?_)
      rw [card_powersetCard, card_univ, hW]
    rw [hC]; exact_mod_cast h1
  have htot : (s : ℝ) * β * C ≤ ∑ a, ((L a).card : ℝ) := by
    have h1 := hL.total
    rw [hW] at h1
    refine h1.trans (le_of_eq ?_)
    exact_mod_cast sum_dg hL.uniform
  have herrs : (s : ℝ) * (((F \ F').card : ℝ) + ((r - 2 : ℕ) * M * (N : ℝ) ^ (r - 2))) ≤ C := by
    have h1 := (Nat.cast_le (α := ℝ)).2 (lemma3_shadow (r := r) (L := L) hr hL.uniform M K)
    push_cast at h1
    rw [hW, ← hF, ← hF'] at h1
    have h2 : (s : ℝ) * (((F \ F').card : ℝ) + ((r - 2 : ℕ) * M * (N : ℝ) ^ (r - 2)))
        ≤ s * (s * ((r - 3 : ℕ) * M) + (r - 2 : ℕ) * M) * (N : ℝ) ^ (r - 2) := by
      have h3 := mul_le_mul_of_nonneg_left h1 hsR.le
      linarith only [h3]
    have h3 := herr.trans hC2
    refine h2.trans (le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 2 * (r - 1).factorial by positivity))
    linarith only [h3]
  have hsumgood : ((s : ℝ) * β - K - B0 - 1) * C ≤ ∑ a ∈ good, ((Lo r L M a ∩ F').card : ℝ) := by
    set E : ℝ := ((F \ F').card : ℝ) + ((r - 2 : ℕ) * M * (N : ℝ) ^ (r - 2)) with hE
    have h1 : ∀ a, ((L a).card : ℝ) ≤ (Lo r L M a ∩ F').card + (L a \ F).card + E := by
      intro a
      have h2 := lemma3_support (r := r) (L := L) hr hL.uniform M a
      rw [hW] at h2
      have h3 := (Nat.cast_le (α := ℝ)).2 ((hLa a).trans (Nat.add_le_add_left h2 _))
      push_cast at h3
      linarith only [h3, hE]
    have h2 := sum_le_sum (s := good) fun a _ => h1 a
    have h3 := sum_le_sum (s := bad) fun a _ =>
      show ((L a).card : ℝ) ≤ C + (L a \ F).card + E from by
        have h4 : (0 : ℝ) ≤ (L a \ F).card + E := by rw [hE]; positivity
        linarith only [hLaC a, h4]
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at h2 h3
    have h5 : ∀ g : Fin s → ℝ, ∑ a ∈ good, g a + ∑ a ∈ bad, g a = ∑ a, g a :=
      fun g => sum_filter_add_sum_filter_not _ _ _
    have h6 : (good.card : ℝ) + bad.card = s := by
      have : good.card + bad.card = s := by
        rw [hgood, hbad, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
      exact_mod_cast this
    have h7 : (bad.card : ℝ) * C ≤ B0 * C :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hbadc) hC0.le
    have h8 := h5 fun a => ((L a).card : ℝ)
    have h9 := h5 fun a => ((L a \ F).card : ℝ)
    have h10 : (good.card : ℝ) * E + bad.card * E = s * E := by rw [← add_mul, h6]
    linarith only [h2, h3, h7, h8, h9, h10, htot, hlow, herrs]
  have hsβ : (K : ℝ) + B0 + 1 ≤ η3 * s := by
    have : (1 : ℝ) ≤ B0 := by exact_mod_cast (show 1 ≤ B0 by omega)
    have : (0 : ℝ) ≤ K := by positivity
    linarith
  obtain ⟨a0, ha0, ha0c⟩ : ∃ a ∈ good, (β - η3) * C ≤ ((Lo r L M a ∩ F').card : ℝ) := by
    have hξβ : η3 < β := by
      have := mul_le_mul_of_nonneg_left hξ1 hβ.le
      rw [hη3]; linarith
    have h0 : 0 ≤ (β - η3) * C := mul_nonneg (by linarith) hC0.le
    have h1 : (s : ℝ) * ((β - η3) * C) ≤ ∑ a ∈ good, ((Lo r L M a ∩ F').card : ℝ) := by
      refine le_trans ?_ hsumgood
      have := mul_le_mul_of_nonneg_right hsβ hC0.le
      linarith
    have hne : good.Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro h
      rw [h, sum_empty] at hsumgood
      have h2 : 0 < (s : ℝ) * β - K - B0 - 1 := by
        have : η3 * s < β * s := mul_lt_mul_of_pos_right hξβ hsR
        linarith
      have := mul_pos h2 hC0
      linarith
    refine exists_le_of_sum_le hne (le_trans ?_ h1)
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show good.card ≤ s by
      simpa using card_le_univ good)) h0
  -- removal of cliques
  set S0 := supp r L M a0 with hS0
  obtain ⟨H, hHle, hHfree, hlost⟩ := hrem W (Ga S0) (by
    have := (mem_filter.1 ha0).2
    rw [hW]; exact this)
  rw [hW] at hlost
  set lost := (univ ×ˢ univ : Finset (W × W)).filter fun p => (Ga S0).Adj p.1 p.2 ∧ ¬H.Adj p.1 p.2
    with hlostd
  have hlostc : (lost.card : ℝ) ≤ η1 * (N : ℝ) ^ 2 := by
    refine le_trans (le_of_eq ?_) hlost
    rw [hlostd, card_filter, sum_product, pr]
    push_cast
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by congr
  have hkt : (β - 2 * η3) * C ≤ (kt H (r - 1) : ℝ) := by
    set F0 := Lo r L M a0 ∩ F' with hF0
    set bade := F0.filter fun e : Finset W => ¬H.IsClique (e : Set W) with hbade
    have h1 : F0 ⊆ H.cliqueFinset (r - 1) ∪ bade := by
      intro e he
      by_cases h : H.IsClique (e : Set W)
      · refine mem_union_left _ (mem_cl.2 ⟨h, ?_⟩)
        exact hL.uniform a0 e (mem_filter.1 (mem_inter.1 he).1).1
      · exact mem_union_right _ (mem_filter.2 ⟨he, h⟩)
    have h2 : bade.card ≤ lost.card * N ^ (r - 1 - 2) := by
      rw [← hW]
      refine card_le_pairs bade (r - 1) (fun e he => ?_) lost fun e he => ?_
      · exact hL.uniform a0 e (mem_filter.1 (mem_inter.1 (mem_filter.1 he).1).1).1
      obtain ⟨he0, hnc⟩ := mem_filter.1 he
      obtain ⟨heLo, heF'⟩ := mem_inter.1 he0
      rw [SimpleGraph.isClique_iff, Set.Pairwise] at hnc
      push Not at hnc
      obtain ⟨x, hx, y, hy, hxy, hn⟩ := hnc
      refine ⟨(x, y), mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_univ _⟩, ?_, hn⟩, hx, hy, hxy⟩
      have h1 := (mem_filter.1 heF').2
      have h2 := (mem_filter.1 heLo).2
      exact (hGa _ _ _).2 ⟨h1 hx hy hxy, h2 hx, h2 hy⟩
    have h3 : (bade.card : ℝ) ≤ η1 * (N : ℝ) ^ (r - 1) := by
      rcases Nat.lt_or_ge r 3 with h | h
      · omega
      have h4 := (Nat.cast_le (α := ℝ)).2 h2
      push_cast at h4
      refine h4.trans ((mul_le_mul_of_nonneg_right hlostc (by positivity)).trans (le_of_eq ?_))
      rw [mul_assoc, ← pow_add, show 2 + (r - 1 - 2) = r - 1 by omega]
    have h4 : η1 * (N : ℝ) ^ (r - 1) ≤ η3 * C := by
      have h5 : η1 * (2 * (r - 1).factorial) ≤ η3 := by
        have : η1 ≤ η3 / (2 * (r - 1).factorial) := min_le_right _ _
        rwa [le_div_iff₀ (by positivity)] at this
      have h6 := mul_le_mul_of_nonneg_left hC2 hη10.le
      have h7 := mul_le_mul_of_nonneg_right h5 hC0.le
      linarith
    have h5 : (F0.card : ℝ) ≤ kt H (r - 1) + bade.card := by
      exact_mod_cast (card_le_card h1).trans (card_union_le _ _)
    linarith
  -- Fisher–Ryan and Motzkin–Straus
  set x0 : ℝ := (1 - ξ) * N / q with hx0
  have h1ξ : 0 ≤ 1 - ξ := by linarith
  have hx00 : 0 ≤ x0 := by positivity
  have hcq : (0 : ℝ) < q.choose (r - 1) := by exact_mod_cast Nat.choose_pos hq2
  have hc2 : (0 : ℝ) < q.choose 2 := by exact_mod_cast Nat.choose_pos (show 2 ≤ q by omega)
  have hβq : β * (N : ℝ) ^ (r - 1) / (r - 1).factorial =
      q.choose (r - 1) * ((N : ℝ) / q) ^ (r - 1) := by
    rw [hβd, bet, ← hq, div_pow]
    field_simp
  have hx0k : x0 ^ (r - 1) ≤ (kt H (r - 1) : ℝ) / q.choose (r - 1) := by
    rw [le_div_iff₀ hcq]
    have h1 : (β - 3 * η3) * (N : ℝ) ^ (r - 1) / (r - 1).factorial ≤ (β - 2 * η3) * C := by
      have h2 : (β - 3 * η3) ≤ (β - 2 * η3) * (1 - ηs) := by
        have h3 : β * ηs ≤ η3 := by
          have := mul_le_mul_of_nonneg_left hηs1 hβ.le
          rwa [mul_div_cancel₀ _ hβ.ne'] at this
        have h4 : (0 : ℝ) ≤ ηs := hsmall.le
        linarith only [h3, mul_nonneg hη30.le h4]
      have h5 : 0 ≤ β - 2 * η3 := by
        have := mul_le_mul_of_nonneg_left hξ1 hβ.le
        rw [hη3]; linarith only [this, hβ]
      rw [div_le_iff₀ hfac]
      have h6 := mul_le_mul_of_nonneg_right h2 hpow0
      have h7 := mul_le_mul_of_nonneg_left hCl h5
      linarith only [h6, h7]
    have h2 : (β - 3 * η3) * (N : ℝ) ^ (r - 1) / (r - 1).factorial
        = (1 - ξ) * (q.choose (r - 1) * ((N : ℝ) / q) ^ (r - 1)) := by
      rw [← hβq, hη3]; ring
    have h3 : x0 ^ (r - 1) * q.choose (r - 1)
        ≤ (1 - ξ) * (q.choose (r - 1) * ((N : ℝ) / q) ^ (r - 1)) := by
      have h4 : (1 - ξ) ^ (r - 1) ≤ 1 - ξ := pow_le_of_le_one h1ξ (by linarith) (by omega)
      rw [hx0, mul_div_assoc, mul_pow]
      have h5 := mul_le_mul_of_nonneg_right h4
        (show (0 : ℝ) ≤ q.choose (r - 1) * ((N : ℝ) / q) ^ (r - 1) by positivity)
      linarith
    linarith
  have hx02 : x0 ^ 2 ≤ (kt H 2 : ℝ) / q.choose 2 := by
    have h1 := fisher_ryan_two H hHfree (t := r - 1) (by omega) hq2
    have h2 := Real.rpow_le_rpow (by positivity) hx0k (show (0 : ℝ) ≤ ((r - 1 : ℕ) : ℝ)⁻¹ by
      positivity)
    rw [Real.pow_rpow_inv_natCast hx00 (by omega)] at h2
    have h3 := pow_le_pow_left₀ hx00 (h2.trans h1) 2
    have e : (((kt H 2 : ℝ) / q.choose 2) ^ ((2 : ℝ)⁻¹)) ^ 2 = (kt H 2 : ℝ) / q.choose 2 := by
      have := Real.rpow_inv_natCast_pow (x := (kt H 2 : ℝ) / q.choose 2) (by positivity)
        (two_ne_zero)
      exact_mod_cast this
    rwa [e] at h3
  have hS0c : (1 - ξ) * N ≤ (S0.card : ℝ) := by
    let w : W → ℝ := fun x => if x ∈ S0 then 1 else 0
    have h1 : cq H 2 w = kt H 2 := by
      rw [← cq_one]
      refine sum_congr rfl fun Q hQ => prod_congr rfl fun x hx => ?_
      have hQ' := mem_cl.1 hQ
      obtain ⟨y, hy, hyx⟩ := exists_mem_ne (s := Q) (by rw [hQ'.card_eq]; omega) x
      have := hHle (hQ'.isClique hx hy hyx.symm)
      exact ite_eq_left ((hGa _ _ _).1 this).2.1
    have h2 := cq_le_of_cliqueFree H (q := q) (t := 2) hHfree w fun x => by
      simp only [w]; split_ifs <;> norm_num
    have h3 : ∑ x, w x = S0.card := by simp [w]
    rw [h1, h3] at h2
    have h4 : x0 ^ 2 ≤ ((S0.card : ℝ) / q) ^ 2 := by
      refine hx02.trans ?_
      rw [div_le_iff₀ hc2, mul_comm]; exact h2
    have h5 := (pow_le_pow_iff_left₀ hx00 (by positivity) two_ne_zero).1 h4
    exact (div_le_div_iff_of_pos_right hqR).1 h5
  have hstab : ((q - 1 : ℝ) / q - 2 * ξ) * (Fintype.card W : ℝ) ^ 2 ≤ (pr univ univ H.Adj : ℝ) := by
    rw [hW, ← two_mul_kt_two]
    have h1 := hx02
    rw [le_div_iff₀ hc2, Nat.cast_choose_two] at h1
    have h2 : x0 ^ 2 * ((q : ℝ) * (q - 1) / 2) = (1 - ξ) ^ 2 * ((q - 1) / q) * (N : ℝ) ^ 2 / 2 := by
      rw [hx0]; field_simp
    have h3 : (q - 1 : ℝ) / q - 2 * ξ ≤ (1 - ξ) ^ 2 * ((q - 1) / q) := by
      have h4 : (q - 1 : ℝ) / q ≤ 1 := by rw [div_le_one hqR]; linarith
      have h5 : (0 : ℝ) ≤ (q - 1 : ℝ) / q := by
        have : (1 : ℝ) ≤ q := by exact_mod_cast hq1
        exact div_nonneg (by linarith) hqR.le
      nlinarith only [mul_nonneg h5 (sq_nonneg ξ), mul_le_mul_of_nonneg_left h4 hξ0.le]
    have h6 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (N : ℝ))
    linarith only [h1, h2, h6]
  obtain ⟨f, hsym, hbal⟩ := stability H hq1 hHfree hstab
  rw [hW] at hsym hbal
  subst hq
  refine ⟨f, fun i => ?_, ?_⟩
  · have h1 := (single_le_sum (fun j _ => sq_nonneg
      (((univ.filter fun x => f x = j).card : ℝ) - N / (k - 2 : ℕ))) (mem_univ i)).trans hbal
    have h2 : 2 * ξ * (N : ℝ) ^ 2 ≤ (τ * N) ^ 2 := by
      have : ξ ≤ τ ^ 2 / 2 := min_le_left _ _
      have := mul_le_mul_of_nonneg_right this (sq_nonneg (N : ℝ))
      rw [mul_pow]; linarith
    exact abs_le_of_sq_le_sq (h1.trans h2) (by positivity)
  have hsd : (pr univ univ (fun x y => ¬(Γ'.Adj x y ↔ f x ≠ f y)) : ℝ) ≤ 2 * τ * (N : ℝ) ^ 2 := by
    set T := univ \ S0 with hT
    have h1 : pr univ univ (fun x y => ¬(Γ'.Adj x y ↔ f x ≠ f y))
        ≤ pr univ univ (fun x y => ¬(H.Adj x y ↔ f x ≠ f y)) + lost.card
          + (T.card * N + N * T.card) := by
      have e1 : lost.card = pr univ univ (fun x y => (Ga S0).Adj x y ∧ ¬H.Adj x y) := by
        rw [hlostd, card_filter, sum_product, pr]
      have e2 : T.card * N = pr univ univ (fun x _ : W => x ∈ T) := by
        rw [pr]
        simp [sum_ite_mem, hW, mul_comm]
      have e3 : N * T.card = pr univ univ (fun _ y : W => y ∈ T) := by
        rw [pr]
        simp [sum_ite_mem, hW]
      rw [e1, e2, e3]
      simp only [pr, ← sum_add_distrib]
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      by_cases h1 : x ∈ T
      · rw [ite_eq_left h1]; split_ifs <;> omega
      by_cases h2 : y ∈ T
      · rw [ite_eq_left h2]; split_ifs <;> omega
      rw [hT, mem_sdiff, not_and_not_right] at h1 h2
      have h3 : (Ga S0).Adj x y ↔ Γ'.Adj x y := by
        rw [hGa]; simp [h1 (mem_univ _), h2 (mem_univ _)]
      have h4 : H.Adj x y → Γ'.Adj x y := fun h => h3.1 (hHle h)
      by_cases h5 : H.Adj x y <;> by_cases h6 : Γ'.Adj x y <;> by_cases h7 : f x = f y <;>
        first | exact absurd (h4 h5) h6 | (simp [h3, h5, h6, h7])
    have h2 : (T.card : ℝ) ≤ ξ * N := by
      have h3 : T.card + S0.card = N := by
        rw [hT, card_sdiff_add_card_eq_card (subset_univ _), card_univ, hW]
      have h4 : (T.card : ℝ) + S0.card = N := by exact_mod_cast h3
      linarith
    have h5 := (Nat.cast_le (α := ℝ)).2 h1
    push_cast at h5
    have h6 := mul_le_mul_of_nonneg_right h2 hNR.le
    have h7 : η1 ≤ τ / 4 := min_le_left _ _
    have h8 := mul_le_mul_of_nonneg_right h7 (sq_nonneg (N : ℝ))
    have h9 := mul_le_mul_of_nonneg_right hξτ (sq_nonneg (N : ℝ))
    have h10 := mul_nonneg hτ.le (sq_nonneg (N : ℝ))
    linarith
  have hFF' : ((F \ F').card : ℝ) ≤ τ / 4 * (N : ℝ) ^ (r - 1) := by
    have h7 := (Nat.cast_le (α := ℝ)).2 (lemma3_shadow (r := r) (L := L) hr hL.uniform M K)
    push_cast at h7
    rw [hW, ← hF, ← hF'] at h7
    have h8 := mul_le_mul_of_nonneg_left herr2 (show 0 ≤ τ / 4 by positivity)
    have e : τ / 4 * (4 * (s * ((r - 3 : ℕ) * M)) / τ * (N : ℝ) ^ (r - 2))
        = s * (r - 3 : ℕ) * M * (N : ℝ) ^ (r - 2) := by
      field_simp
    linarith only [h7, h8, e]
  have h10 : β * (N : ℝ) ^ (r - 1) / (r - 1).factorial ≤ (β + τ) * C := by
    rw [div_le_iff₀ hfac]
    have h11 : β ≤ (β + τ) * (1 - ηs) := by
      have h12 : ηs * (2 * (β + 1)) ≤ τ := by
        have := hηs2
        rwa [le_div_iff₀ (by positivity)] at this
      have h13 : (0 : ℝ) ≤ ηs := hsmall.le
      have h14 := mul_le_mul_of_nonneg_left hτ1 h13
      nlinarith only [h12, h13, h14, mul_nonneg h13 hβ.le]
    have h15 := mul_le_mul_of_nonneg_right h11 hpow0
    have h16 := mul_le_mul_of_nonneg_left hCl (show 0 ≤ β + τ by linarith only [hβ, hτ])
    linarith only [h15, h16]
  have hE2 := card_E2_le (β := β) (τ := τ) (C := C) (N := N) hr hW F F' Γ' hF'F
    (fun e he => (mem_powersetCard.1 (mem_filter.1 he).1).2) (fun e he => (mem_filter.1 he).2)
    f hsd hτ.le hC0.le hβq h10 hC2 hFF'
  exact ⟨hsd, hE2, card_bad_le (β := β) (τ := τ) (C := C) (K := K) (ε1 := ε1) L F hC0 hε1 hτε
    hs40 htot hlow hE2⟩

end GtzExpansionMatching
