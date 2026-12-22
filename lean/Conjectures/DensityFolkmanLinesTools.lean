import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
import Conjectures.DensityFolkmanDefs
import Conjectures.DensityFolkmanSymplectic

/-!
# Generalized Quadrangle Probabilistic Lifting: Core Tools (`lines.md` §§1, 4, 5)

Provides the three finite-combinatorial and probabilistic lemmas used by
`DensityFolkmanLinesColor.lean` and `DensityFolkmanLinesProb.lean`:

1. Color-class equalization & padding (`exists_equalizedBaseGraph`, `lines.md` §1):
   Given a graph `F` on `Fin V` with `α(F) = s`, `h(F) ≥ h`, and a proper
   `r`-coloring (`r ≥ 1`), padding each color class to size `s` with complete
   cross-class edges yields `F'` on `Fin r × Fin s` with independent classes
   `{i} × Fin s`, `α(F') = s`, and `h(F') ≥ h`.
2. Finite-space multiplicative Chernoff lower tail (`chernoff_lower_tail_fin`,
   `lines.md` §4): exact exponent `-μ / 8` on uniform product spaces `ι → Fin r`.
3. Without-replacement permutation avoidance bound (`card_perm_avoiding_le_exp`,
   `lines.md` §5): bounds the fraction of permutations `π : Equiv.Perm (Fin s)`
   avoiding a subset of size `u` inside a subset of size `a`.
-/

namespace DensityFolkman

open Finset SimpleGraph

noncomputable section

/-! ## 1. Color-class equalization & padding (`lines.md` §1) -/

/-- A base graph `F` on `Fin r × Fin s` whose rows `{i} × Fin s` are
independent sets of size `s`, with `α(F) = s` and `h(F) ≥ h`. -/
structure EqualizedBaseGraph (r s h : ℕ) where
  graph : SimpleGraph (Fin r × Fin s)
  row_indep : ∀ i : Fin r, graph.IsIndepSet (Set.range (fun a : Fin s => (i, a)))
  indep_num : HasIndepNum graph s
  hitting : HasHittingAtLeast graph s h

/-- Padding any `r`-colored graph `F` with `α(F) = s` and `h(F) ≥ h` into an
`EqualizedBaseGraph r s h` (`lines.md` §1). Since every color class is independent,
its cardinality is already `≤ s`, so padding each class to size `s` with vertices
joined completely outside their class preserves `α = s` and `h ≥ h`. -/
theorem exists_equalizedBaseGraph {V r s h : ℕ} (_hr : 0 < r)
    (F : SimpleGraph (Fin V)) (col : Fin V → Fin r)
    (hcol : ∀ u v : Fin V, F.Adj u v → col u ≠ col v)
    (hα : HasIndepNum F s) (hhit : HasHittingAtLeast F s h) :
    Nonempty (EqualizedBaseGraph r s h) := by
  classical
  -- For each color `i : Fin r`, its color class `S i` has size `≤ s`.
  let S : Fin r → Finset (Fin V) := fun i => Finset.univ.filter (fun v => col v = i)
  have hScard : ∀ i : Fin r, (S i).card ≤ s := by
    intro i
    apply hα.2 (S i)
    intro u hu v hv _ hadj
    have hu' : col u = i := (Finset.mem_filter.mp hu).2
    have hv' : col v = i := (Finset.mem_filter.mp hv).2
    exact hcol u v hadj (hu'.trans hv'.symm)
  -- Embed each `S i` into `Fin s` via `Fintype.equivFinOfCardEq`.
  let eqv : ∀ i : Fin r, {v : Fin V // v ∈ S i} ≃ Fin (S i).card :=
    fun i => Fintype.equivFinOfCardEq (Fintype.card_coe (S i))
  let toOrig : Fin r × Fin s → Option (Fin V) := fun ⟨i, a⟩ =>
    if ha : a.1 < (S i).card then some ((eqv i).symm ⟨a.1, ha⟩).1 else none
  let fromOrig : Fin V → Fin r × Fin s := fun v =>
    let i := col v
    let hv : v ∈ S i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    let k := eqv i ⟨v, hv⟩
    (i, ⟨k.1, lt_of_lt_of_le k.2 (hScard i)⟩)
  have hto_from : ∀ v : Fin V, toOrig (fromOrig v) = some v := by
    intro v
    dsimp only [toOrig, fromOrig]
    set hv : v ∈ S (col v) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hlt : (eqv (col v) ⟨v, hv⟩).1 < (S (col v)).card := (eqv (col v) ⟨v, hv⟩).2
    simp only [hlt, ↓reduceDIte]
    congr 1
    have hfin : (⟨(eqv (col v) ⟨v, hv⟩).1, hlt⟩ : Fin (S (col v)).card) =
        eqv (col v) ⟨v, hv⟩ := Fin.ext rfl
    rw [hfin, Equiv.symm_apply_apply]
  have hfrom_to : ∀ x : Fin r × Fin s, ∀ v : Fin V, toOrig x = some v → fromOrig v = x := by
    rintro ⟨i, a⟩ v h
    dsimp only [toOrig] at h
    by_cases ha : a.1 < (S i).card
    · simp only [ha, ↓reduceDIte] at h
      have hv_eq : ((eqv i).symm ⟨a.1, ha⟩).1 = v := Option.some.inj h
      have hvS : v ∈ S i := hv_eq ▸ ((eqv i).symm ⟨a.1, ha⟩).2
      have hcolv : col v = i := (Finset.mem_filter.mp hvS).2
      dsimp only [fromOrig]
      refine Prod.ext hcolv ?_
      apply Fin.ext
      dsimp only
      subst hcolv
      have hsub : (⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ : {u // u ∈ S (col v)}) =
          (eqv (col v)).symm ⟨a.1, ha⟩ := Subtype.ext hv_eq.symm
      rw [hsub, Equiv.apply_symm_apply]
    · simp only [ha, ↓reduceDIte] at h
      cases h
  -- Define the padded graph `F'` on `Fin r × Fin s`.
  let F' : SimpleGraph (Fin r × Fin s) := {
    Adj := fun x y =>
      x.1 ≠ y.1 ∧
      match toOrig x, toOrig y with
      | some u, some v => F.Adj u v
      | _, _ => True
    symm := ⟨by
      intro x y ⟨hne, h⟩
      refine ⟨hne.symm, ?_⟩
      cases hx : toOrig x <;> cases hy : toOrig y <;> simp_all
      exact (F.adj_comm _ _).mp h⟩
    loopless := ⟨fun x hx => hx.1 rfl⟩
  }
  have hrow : ∀ i : Fin r, F'.IsIndepSet (Set.range (fun a : Fin s => (i, a))) := by
    rintro i _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ hadj
    exact hadj.1 rfl
  have hfrom_inj : Function.Injective fromOrig := fun u v h => by
    have := congrArg toOrig h
    rw [hto_from u, hto_from v] at this
    exact Option.some.inj this
  have hlift_ind : ∀ I : Finset (Fin V), F.IsIndepSet (I : Set (Fin V)) →
      F'.IsIndepSet ((I.image fromOrig : Finset (Fin r × Fin s)) : Set (Fin r × Fin s)) := by
    intro I hI x hx y hy hne hadj
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    have huv : u ≠ v := fun h => hne (congrArg fromOrig h)
    have hadj' := hadj.2
    rw [hto_from u, hto_from v] at hadj'
    exact hI hu hv huv hadj'
  have hα' : HasIndepNum F' s := by
    constructor
    · obtain ⟨I, hI, hcard⟩ := hα.1
      refine ⟨I.image fromOrig, hlift_ind I hI, ?_⟩
      rw [Finset.card_image_of_injective _ hfrom_inj, hcard]
    · intro I hI
      by_cases hpad : ∃ x ∈ I, toOrig x = none
      · obtain ⟨x₀, hx₀, hnone⟩ := hpad
        have hsame : ∀ y ∈ I, y.1 = x₀.1 := by
          intro y hy
          by_contra hne1
          have hne : y ≠ x₀ := fun h => hne1 (congrArg Prod.fst h)
          apply hI hy hx₀ hne
          refine ⟨hne1, ?_⟩
          cases toOrig y <;> simp [hnone]
        have hsub : I ⊆ (Finset.univ : Finset (Fin s)).image (fun a => (x₀.1, a)) := by
          intro y hy
          exact Finset.mem_image.mpr ⟨y.2, Finset.mem_univ _, Prod.ext (hsame y hy).symm rfl⟩
        calc I.card
            ≤ ((Finset.univ : Finset (Fin s)).image (fun a => (x₀.1, a))).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_image_le
          _ = s := by simp
      · push Not at hpad
        have hsome : ∀ x ∈ I, ∃ v : Fin V, toOrig x = some v := fun x hx =>
          Option.ne_none_iff_exists'.mp (hpad x hx)
        let J : Finset (Fin V) := I.attach.image (fun x => (hsome x.1 x.2).choose)
        have hJ_inj : Set.InjOn (fun x : {x // x ∈ I} => (hsome x.1 x.2).choose)
            (I.attach : Set {x // x ∈ I}) := by
          intro x _ y _ hxy
          dsimp only at hxy
          apply Subtype.ext
          have hx := hfrom_to x.1 _ (hsome x.1 x.2).choose_spec
          have hy := hfrom_to y.1 _ (hsome y.1 y.2).choose_spec
          rw [← hx, ← hy, hxy]
        have hJ_ind : F.IsIndepSet (J : Set (Fin V)) := by
          intro u hu v hv huv hadj
          rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
          rcases Finset.mem_image.mp hv with ⟨y, _, rfl⟩
          have hx := (hsome x.1 x.2).choose_spec
          have hy := (hsome y.1 y.2).choose_spec
          have hxy : x.1 ≠ y.1 := fun h => huv (by
            have : x = y := Subtype.ext h; subst this; rfl)
          have hcol_ne : x.1.1 ≠ y.1.1 := by
            have h1 := congrArg Prod.fst (hfrom_to x.1 _ hx)
            have h2 := congrArg Prod.fst (hfrom_to y.1 _ hy)
            dsimp only [fromOrig] at h1 h2
            rw [← h1, ← h2]
            exact hcol _ _ hadj
          apply hI x.2 y.2 hxy
          refine ⟨hcol_ne, ?_⟩
          rw [hx, hy]
          exact hadj
        calc I.card = I.attach.card := (Finset.card_attach).symm
          _ = J.card := (Finset.card_image_of_injOn hJ_inj).symm
          _ ≤ s := hα.2 J hJ_ind
  have hhit' : HasHittingAtLeast F' s h := by
    intro T' hT'
    let T : Finset (Fin V) := Finset.univ.filter (fun v => fromOrig v ∈ T')
    have hT_hit : HittingSet F s T := by
      intro I hI hcard
      have hcard' : (I.image fromOrig).card = s := by
        rw [Finset.card_image_of_injective _ hfrom_inj, hcard]
      obtain ⟨x, hx⟩ := hT' (I.image fromOrig) (hlift_ind I hI) hcard'
      rcases Finset.mem_inter.mp hx with ⟨hxI, hxT'⟩
      rcases Finset.mem_image.mp hxI with ⟨v, hvI, rfl⟩
      exact ⟨v, Finset.mem_inter.mpr ⟨hvI, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxT'⟩⟩⟩
    have hcard_le : T.card ≤ T'.card := by
      calc T.card = (T.image fromOrig).card := (Finset.card_image_of_injective _ hfrom_inj).symm
        _ ≤ T'.card := Finset.card_le_card (fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
            exact (Finset.mem_filter.mp hv).2)
    exact le_trans (hhit T hT_hit) hcard_le
  exact ⟨⟨F', hrow, hα', hhit'⟩⟩

private def smallEqGraph (s : ℕ) : SimpleGraph (Fin s × Fin s) where
  Adj x y := x.1 ≠ y.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- Trivial small-`s` equalized base graph (`lines.md` §1): `s` independent sets
of size `s`, completely joined across distinct rows, giving `r = s`, `α = s`,
and `h = s ≥ 1`. -/
def smallEqualizedBaseGraph (s : ℕ) (hs : 0 < s) : EqualizedBaseGraph s s s where
  graph := smallEqGraph s
  row_indep := fun i _ ⟨a, ha⟩ _ ⟨b, hb⟩ _ h => by subst ha; subst hb; exact h rfl
  indep_num := by
    refine ⟨⟨(Finset.univ : Finset (Fin s)).image (fun a => (⟨0, hs⟩, a)), ?_, ?_⟩, ?_⟩
    · rintro _ hx _ hy _ hadj
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
      exact hadj rfl
    · rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h),
        Finset.card_univ, Fintype.card_fin]
    · intro I hI
      by_cases hne : I.Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        have hsame : ∀ y ∈ I, y.1 = x₀.1 := by
          intro y hy
          by_contra hne1
          exact hI hy hx₀ (fun h => hne1 (congrArg Prod.fst h)) hne1
        have hsub : I ⊆ (Finset.univ : Finset (Fin s)).image (fun a => (x₀.1, a)) := by
          intro y hy
          exact Finset.mem_image.mpr ⟨y.2, Finset.mem_univ _, Prod.ext (hsame y hy).symm rfl⟩
        calc I.card ≤ ((Finset.univ : Finset (Fin s)).image (fun a => (x₀.1, a))).card :=
              Finset.card_le_card hsub
          _ ≤ s := by
              rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h),
                Finset.card_univ, Fintype.card_fin]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le s
  hitting := by
    intro T hT
    -- For each row `i : Fin s`, `{i} × Fin s` is an independent `s`-set, so `T` hits every row!
    have hrow_hit : ∀ i : Fin s, ∃ a : Fin s, (i, a) ∈ T := by
      intro i
      let R : Finset (Fin s × Fin s) := (Finset.univ : Finset (Fin s)).image (fun a => (i, a))
      have hR_ind : (smallEqGraph s).IsIndepSet (R : Set (Fin s × Fin s)) := by
        rintro _ hx _ hy _ hadj
        rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
        exact hadj rfl
      have hR_card : R.card = s := by
        rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h),
          Finset.card_univ, Fintype.card_fin]
      obtain ⟨x, hx⟩ := hT R hR_ind hR_card
      rcases Finset.mem_inter.mp hx with ⟨hxR, hxT⟩
      rcases Finset.mem_image.mp hxR with ⟨a, _, rfl⟩
      exact ⟨a, hxT⟩
    have hsurj : (Finset.univ : Finset (Fin s)) ⊆ T.image Prod.fst := by
      intro i _
      obtain ⟨a, ha⟩ := hrow_hit i
      exact Finset.mem_image.mpr ⟨(i, a), ha, rfl⟩
    calc s = (Finset.univ : Finset (Fin s)).card := by simp
      _ ≤ (T.image Prod.fst).card := Finset.card_le_card hsurj
      _ ≤ T.card := Finset.card_image_le

/-! ## 2. Finite-space multiplicative Chernoff lower tail (`lines.md` §4) -/

/-- Convexity bound for `exp(-t * x)` on `[0, 1]`. -/
lemma exp_neg_mul_le_linear (t x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-t * x) ≤ 1 - (1 - Real.exp (-t)) * x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-t))
    (show 0 ≤ 1 - x by linarith) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have harg : x * (-t) = -t * x := by ring
  rw [harg] at hconv
  linarith

/-- Multiplicative Chernoff lower tail on the finite uniform space `Fin d → Fin r`
(`lines.md` §4): for weights `a : Fin d → ℝ` in `[0, 1]`, color `i : Fin r`, and
`μ = (∑ k, a k) / r`, the number of colorings `c` with
`∑_{c k = i} a k < μ / 2` is at most `r^d * exp(-μ / 8)`. -/
theorem chernoff_lower_tail_fin {d r : ℕ} (hr : 0 < r)
    (a : Fin d → ℝ) (ha0 : ∀ k, 0 ≤ a k) (ha1 : ∀ k, a k ≤ 1) (i : Fin r) :
    let μ : ℝ := (∑ k : Fin d, a k) / (r : ℝ)
    ((Finset.univ.filter (fun c : Fin d → Fin r =>
        (∑ k : Fin d, if c k = i then a k else 0) < μ / 2)).card : ℝ) ≤
      (r : ℝ) ^ d * Real.exp (-μ / 8) := by
  intro μ
  let t : ℝ := Real.log 2
  have ht_pos : 0 < t := Real.log_pos (by norm_num)
  have hexp_t : Real.exp (-t) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  -- Step 1: Single-coordinate exponential moment bound.
  have hcoord : ∀ k : Fin d,
      (∑ j : Fin r, Real.exp (-t * (if j = i then a k else 0))) ≤
        (r : ℝ) * Real.exp (-(1 / 2) * a k / (r : ℝ)) := by
    intro k
    have hsplit : (∑ j : Fin r, Real.exp (-t * (if j = i then a k else 0))) =
        ((r : ℝ) - 1) + Real.exp (-t * a k) := by
      have h1 : ∀ j : Fin r, Real.exp (-t * (if j = i then a k else 0)) =
          1 + (if j = i then Real.exp (-t * a k) - 1 else 0) := by
        intro j; split_ifs <;> simp
      simp only [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hlin : Real.exp (-t * a k) ≤ 1 - (1 / 2) * a k := by
      have h := exp_neg_mul_le_linear t (a k) (ha0 k) (ha1 k)
      rw [hexp_t] at h
      linarith
    have hsum_le : ((r : ℝ) - 1) + Real.exp (-t * a k) ≤
        (r : ℝ) * (1 + (-(1 / 2) * a k / (r : ℝ))) := by
      have hmul : (r : ℝ) * (1 + (-(1 / 2) * a k / (r : ℝ))) = (r : ℝ) - (1 / 2) * a k := by
        field_simp [ne_of_gt hr_pos]; ring
      linarith
    have hexp_ineq : 1 + (-(1 / 2) * a k / (r : ℝ)) ≤ Real.exp (-(1 / 2) * a k / (r : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2) * a k / (r : ℝ))]
    rw [hsplit]
    exact le_trans hsum_le (mul_le_mul_of_nonneg_left hexp_ineq (le_of_lt hr_pos))
  -- Step 2: Factor the sum over `c : Fin d → Fin r` as a product over `k : Fin d`.
  have hmgf : ∑ c : Fin d → Fin r,
      Real.exp (-t * ∑ k : Fin d, if c k = i then a k else 0) ≤
        (r : ℝ) ^ d * Real.exp (-(1 / 2) * μ) := by
    have hprod_eq : ∑ c : Fin d → Fin r,
        Real.exp (-t * ∑ k : Fin d, if c k = i then a k else 0) =
        ∏ k : Fin d, ∑ j : Fin r, Real.exp (-t * (if j = i then a k else 0)) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum, Real.exp_sum]
    rw [hprod_eq]
    calc ∏ k : Fin d, ∑ j : Fin r, Real.exp (-t * (if j = i then a k else 0))
        ≤ ∏ k : Fin d, ((r : ℝ) * Real.exp (-(1 / 2) * a k / (r : ℝ))) :=
          Finset.prod_le_prod₀ (fun k _ => Finset.sum_nonneg fun j _ => le_of_lt (Real.exp_pos _))
            (fun k _ => hcoord k)
      _ = (r : ℝ) ^ d * Real.exp (∑ k : Fin d, -(1 / 2) * a k / (r : ℝ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Real.exp_sum]
      _ = (r : ℝ) ^ d * Real.exp (-(1 / 2) * μ) := by
          congr 2
          dsimp only [μ]
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
          ring
  -- Step 3: Markov's inequality on the bad event `S c < μ / 2`.
  let Bad := Finset.univ.filter (fun c : Fin d → Fin r =>
    (∑ k : Fin d, if c k = i then a k else 0) < μ / 2)
  have hmarkov : (Bad.card : ℝ) * Real.exp (-t * (μ / 2)) ≤
      ∑ c : Fin d → Fin r, Real.exp (-t * ∑ k : Fin d, if c k = i then a k else 0) := by
    calc (Bad.card : ℝ) * Real.exp (-t * (μ / 2))
        = ∑ _c ∈ Bad, Real.exp (-t * (μ / 2)) := by simp
      _ ≤ ∑ c ∈ Bad, Real.exp (-t * ∑ k : Fin d, if c k = i then a k else 0) := by
          refine Finset.sum_le_sum fun c hc => Real.exp_le_exp.mpr ?_
          have hlt := (Finset.mem_filter.mp hc).2
          nlinarith
      _ ≤ ∑ c : Fin d → Fin r, Real.exp (-t * ∑ k : Fin d, if c k = i then a k else 0) :=
          Finset.sum_le_univ_sum_of_nonneg (fun c => le_of_lt (Real.exp_pos _))
  have hμ_nonneg : 0 ≤ μ := div_nonneg (Finset.sum_nonneg fun k _ => ha0 k) (le_of_lt hr_pos)
  have hrate : -(1 / 2) * μ + t * (μ / 2) ≤ -μ / 8 := by
    have hlog2 : t < 3 / 4 := by
      have := Real.log_two_lt_d9
      dsimp only [t]
      linarith
    nlinarith
  have hcomb : (Bad.card : ℝ) * Real.exp (-t * (μ / 2)) ≤
      (r : ℝ) ^ d * Real.exp (-(1 / 2) * μ) := le_trans hmarkov hmgf
  have hdiv : (Bad.card : ℝ) ≤
      (r : ℝ) ^ d * Real.exp (-(1 / 2) * μ + t * (μ / 2)) := by
    have hpos : 0 < Real.exp (-t * (μ / 2)) := Real.exp_pos _
    have h1 := (le_div_iff₀ hpos).mpr hcomb
    rw [mul_div_assoc, ← Real.exp_sub] at h1
    have hsub : -(1 / 2) * μ - -t * (μ / 2) = -(1 / 2) * μ + t * (μ / 2) := by ring
    rwa [hsub] at h1
  exact le_trans hdiv (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrate) (by positivity))

/-! ## 3. Without-replacement sampling bound (`lines.md` §5) -/

/-- Exact binomial inequality for sampling without replacement (`lines.md` §5,
verified in `check_lines.py`):
`(s - u).choose a * s^u ≤ s.choose a * (s - a)^u`. -/
lemma choose_sub_mul_pow_le (s a u : ℕ) :
    ((s - u).choose a : ℝ) * (s : ℝ) ^ u ≤ (s.choose a : ℝ) * ((s - a : ℕ) : ℝ) ^ u := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  induction u with
  | zero => simp
  | succ u ih =>
    by_cases hlt : s - (u + 1) < a
    · rw [Nat.choose_eq_zero_of_lt hlt]
      simp only [Nat.cast_zero, zero_mul]
      positivity
    · push Not at hlt
      have hu_lt : u < s := by omega
      have ha_le : a ≤ s - u := by omega
      have hstep : (s - (u + 1)).choose a * (s - u) = (s - u).choose a * (s - u - a) := by
        have hsub_id : (s - (u + 1)) + 1 = s - u := by omega
        have hchoose_symm := Nat.choose_symm ha_le
        have hchoose_symm2 : (s - (u + 1)).choose a = (s - (u + 1)).choose (s - (u + 1) - a) :=
          (Nat.choose_symm hlt).symm
        have hstep_nat : (s - u - a) * (s - u).choose (s - u - a) =
            (s - u) * (s - (u + 1)).choose (s - (u + 1) - a) := by
          have hk : s - u - a = (s - (u + 1) - a) + 1 := by omega
          rw [hk, ← hsub_id]
          simpa [Nat.mul_comm] using
            (Nat.add_one_mul_choose_eq (s - (u + 1)) (s - (u + 1) - a)).symm
        rw [← hchoose_symm2, hchoose_symm] at hstep_nat
        linarith
      have hsu_pos : (0 : ℝ) < ((s - u : ℕ) : ℝ) := by
        have : 0 < s - u := by omega
        exact_mod_cast this
      have hineq_real : ((s - u - a : ℕ) : ℝ) * (s : ℝ) ≤
          ((s - u : ℕ) : ℝ) * ((s - a : ℕ) : ℝ) := by
        have hnat : (s - u - a) * s ≤ (s - u) * (s - a) := by
          zify [show a ≤ s by omega, show u ≤ s by omega, show a ≤ s - u by omega]
          nlinarith
        exact_mod_cast hnat
      have hstep_real : ((s - (u + 1)).choose a : ℝ) * ((s - u : ℕ) : ℝ) =
          ((s - u).choose a : ℝ) * ((s - u - a : ℕ) : ℝ) := by exact_mod_cast hstep
      have hmul_le : (((s - (u + 1)).choose a : ℝ) * (s : ℝ) ^ (u + 1)) * ((s - u : ℕ) : ℝ) ≤
          ((s.choose a : ℝ) * ((s - a : ℕ) : ℝ) ^ (u + 1)) * ((s - u : ℕ) : ℝ) := by
        calc (((s - (u + 1)).choose a : ℝ) * (s : ℝ) ^ (u + 1)) * ((s - u : ℕ) : ℝ)
            = (((s - (u + 1)).choose a : ℝ) * ((s - u : ℕ) : ℝ)) * (s : ℝ) ^ u * (s : ℝ) := by
              ring
          _ = ((s - u).choose a : ℝ) * (s : ℝ) ^ u * (((s - u - a : ℕ) : ℝ) * (s : ℝ)) := by
              rw [hstep_real]; ring
          _ ≤ ((s.choose a : ℝ) * ((s - a : ℕ) : ℝ) ^ u) *
              (((s - u : ℕ) : ℝ) * ((s - a : ℕ) : ℝ)) :=
              mul_le_mul ih hineq_real (by positivity) (by positivity)
          _ = ((s.choose a : ℝ) * ((s - a : ℕ) : ℝ) ^ (u + 1)) * ((s - u : ℕ) : ℝ) := by ring
      exact le_of_mul_le_mul_right hmul_le hsu_pos

/-- Number of permutations `π : Equiv.Perm (Fin s)` mapping `A` completely into
`Uᶜ` is `(s - U.card).choose A.card * A.card! * (s - A.card)!`. -/
lemma card_perm_avoiding {s : ℕ} (A U : Finset (Fin s)) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin s) => ∀ x ∈ A, π x ∉ U)).card =
      (s - U.card).choose A.card * A.card.factorial * (s - A.card).factorial := by
  classical
  let P := Finset.univ.filter (fun π : Equiv.Perm (Fin s) => ∀ x ∈ A, π x ∉ U)
  let Images := (Uᶜ).powersetCard A.card
  have hfib : P.card = ∑ B ∈ Images, (P.filter (fun π => A.image (fun x => π x) = B)).card := by
    refine Finset.card_eq_sum_card_fiberwise fun π hπ => ?_
    have havoid := (Finset.mem_filter.mp hπ).2
    refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_image_of_injective A π.injective⟩
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact Finset.mem_compl.mpr (havoid x hx)
  have heach : ∀ B ∈ Images,
      (P.filter (fun π => A.image (fun x => π x) = B)).card =
        A.card.factorial * (s - A.card).factorial := by
    intro B hB
    rcases Finset.mem_powersetCard.mp hB with ⟨hBsub, hBcard⟩
    let Fiber := P.filter (fun π => A.image (fun x => π x) = B)
    let Pairs := (Finset.univ : Finset (({x // x ∈ A} ≃ {y // y ∈ B}) ×
      ({x // x ∈ Aᶜ} ≃ {y // y ∈ Bᶜ})))
    have hbij : Fiber.card = Pairs.card := by
      refine Finset.card_bij
        (fun π hπ =>
          have hAB : A.image (fun x => π x) = B := (Finset.mem_filter.mp hπ).2
          have hmemB : ∀ x, x ∈ A → π x ∈ B := fun x hx =>
            hAB ▸ Finset.mem_image_of_mem (fun x => π x) hx
          have hmemBc : ∀ x, x ∈ Aᶜ → π x ∈ Bᶜ := fun x hx => by
            rw [Finset.mem_compl] at hx ⊢
            intro hy
            rw [← hAB] at hy
            rcases Finset.mem_image.mp hy with ⟨x', hx', hxx'⟩
            exact hx (π.injective hxx' ▸ hx')
          have hmemA : ∀ y, y ∈ B → π.symm y ∈ A := fun y hy => by
            rw [← hAB] at hy
            rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
            simpa using hx
          have hmemAc : ∀ y, y ∈ Bᶜ → π.symm y ∈ Aᶜ := fun y hy => by
            rw [Finset.mem_compl] at hy ⊢
            intro hx
            exact hy (by simpa using hmemB (π.symm y) hx)
          (⟨fun x => ⟨π x.1, hmemB x.1 x.2⟩, fun y => ⟨π.symm y.1, hmemA y.1 y.2⟩,
            fun x => Subtype.ext (π.symm_apply_apply x.1),
            fun y => Subtype.ext (π.apply_symm_apply y.1)⟩,
           ⟨fun x => ⟨π x.1, hmemBc x.1 x.2⟩, fun y => ⟨π.symm y.1, hmemAc y.1 y.2⟩,
            fun x => Subtype.ext (π.symm_apply_apply x.1),
            fun y => Subtype.ext (π.apply_symm_apply y.1)⟩))
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro π₁ _ π₂ _ heq
        apply Equiv.ext; intro x
        by_cases hx : x ∈ A
        · have h1 := congrArg (fun p => (p.1 ⟨x, hx⟩).1) heq
          simpa using h1
        · have hx' : x ∈ Aᶜ := Finset.mem_compl.mpr hx
          have h2 := congrArg (fun p => (p.2 ⟨x, hx'⟩).1) heq
          simpa using h2
      · rintro ⟨e₁, e₂⟩ _
        let π : Equiv.Perm (Fin s) := {
          toFun := fun x => if hx : x ∈ A then (e₁ ⟨x, hx⟩).1
            else (e₂ ⟨x, Finset.mem_compl.mpr hx⟩).1
          invFun := fun y => if hy : y ∈ B then (e₁.symm ⟨y, hy⟩).1
            else (e₂.symm ⟨y, Finset.mem_compl.mpr hy⟩).1
          left_inv := fun x => by
            by_cases hx : x ∈ A
            · simp only [hx, ↓reduceDIte, (e₁ ⟨x, hx⟩).2]
              exact congrArg Subtype.val (e₁.symm_apply_apply ⟨x, hx⟩)
            · have hnot : (e₂ ⟨x, Finset.mem_compl.mpr hx⟩).1 ∉ B :=
                Finset.mem_compl.mp (e₂ ⟨x, Finset.mem_compl.mpr hx⟩).2
              simp only [hx, hnot, ↓reduceDIte]
              exact congrArg Subtype.val (e₂.symm_apply_apply ⟨x, Finset.mem_compl.mpr hx⟩)
          right_inv := fun y => by
            by_cases hy : y ∈ B
            · simp only [hy, ↓reduceDIte, (e₁.symm ⟨y, hy⟩).2]
              exact congrArg Subtype.val (e₁.apply_symm_apply ⟨y, hy⟩)
            · have hnot : (e₂.symm ⟨y, Finset.mem_compl.mpr hy⟩).1 ∉ A :=
                Finset.mem_compl.mp (e₂.symm ⟨y, Finset.mem_compl.mpr hy⟩).2
              simp only [hy, hnot, ↓reduceDIte]
              exact congrArg Subtype.val (e₂.apply_symm_apply ⟨y, Finset.mem_compl.mpr hy⟩)
        }
        have hπ_img : A.image (fun x => π x) = B := by
          ext y
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨x, hx, rfl⟩
            simp only [π, Equiv.coe_fn_mk, hx, ↓reduceDIte]
            exact (e₁ ⟨x, hx⟩).2
          · intro hy
            refine ⟨(e₁.symm ⟨y, hy⟩).1, (e₁.symm ⟨y, hy⟩).2, ?_⟩
            simp only [π, Equiv.coe_fn_mk, (e₁.symm ⟨y, hy⟩).2, ↓reduceDIte]
            exact congrArg Subtype.val (e₁.apply_symm_apply ⟨y, hy⟩)
        refine ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hπ_img⟩, ?_⟩
        · intro x hx
          have hyB : π x ∈ B := hπ_img ▸ Finset.mem_image_of_mem (fun x => π x) hx
          exact Finset.mem_compl.mp (hBsub hyB)
        · apply Prod.ext
          · ext ⟨x, hx⟩; simp [π]
          · ext ⟨x, hx⟩; simp [π, Finset.mem_compl.mp hx]
    rw [hbij, Finset.card_univ, Fintype.card_prod]
    have hcA : Fintype.card {x // x ∈ A} = A.card := Fintype.card_coe A
    have hcB : Fintype.card {y // y ∈ B} = A.card := by rw [Fintype.card_coe, hBcard]
    have hcAc : Fintype.card {x // x ∈ Aᶜ} = s - A.card := by
      rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
    have hcBc : Fintype.card {y // y ∈ Bᶜ} = s - A.card := by
      rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hBcard]
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (hcA.trans hcB.symm)),
      Fintype.card_equiv (Fintype.equivOfCardEq (hcAc.trans hcBc.symm)), hcA, hcAc]
  rw [hfib, Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul,
    Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, mul_assoc]

/-- Exponential upper bound for missing a subset `U` under a uniform permutation
of `Fin s` (`lines.md` §5):
`#{π : Perm (Fin s) | ∀ x ∈ A, π x ∉ U} ≤ s! * exp(-(|A| / s) * |U|)`. -/
theorem card_perm_avoiding_le_exp {s : ℕ} (hs : 0 < s) (A U : Finset (Fin s)) :
    ((Finset.univ.filter (fun π : Equiv.Perm (Fin s) => ∀ x ∈ A, π x ∉ U)).card : ℝ) ≤
      (s.factorial : ℝ) * Real.exp (-((A.card : ℝ) / (s : ℝ)) * (U.card : ℝ)) := by
  rw [card_perm_avoiding A U]
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hA_le : A.card ≤ s := by
    simpa [Fintype.card_fin] using Finset.card_le_univ A
  have hfact : (s.factorial : ℝ) =
      (s.choose A.card : ℝ) * (A.card.factorial : ℝ) * ((s - A.card).factorial : ℝ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hA_le).symm
  have hch := choose_sub_mul_pow_le s A.card U.card
  have hpow_le : (((s - A.card : ℕ) : ℝ) / (s : ℝ)) ^ U.card ≤
      Real.exp (-((A.card : ℝ) / (s : ℝ)) * (U.card : ℝ)) := by
    have h1 : ((s - A.card : ℕ) : ℝ) / (s : ℝ) = 1 - (A.card : ℝ) / (s : ℝ) := by
      rw [Nat.cast_sub hA_le, sub_div, div_self (ne_of_gt hs_pos)]
    have h2 : 1 - (A.card : ℝ) / (s : ℝ) ≤ Real.exp (-((A.card : ℝ) / (s : ℝ))) := by
      linarith [Real.add_one_le_exp (-((A.card : ℝ) / (s : ℝ)))]
    have hnonneg : 0 ≤ 1 - (A.card : ℝ) / (s : ℝ) := by
      rw [← h1]; positivity
    calc (((s - A.card : ℕ) : ℝ) / (s : ℝ)) ^ U.card
        = (1 - (A.card : ℝ) / (s : ℝ)) ^ U.card := by rw [h1]
      _ ≤ (Real.exp (-((A.card : ℝ) / (s : ℝ)))) ^ U.card :=
          pow_le_pow_left₀ hnonneg h2 U.card
      _ = Real.exp ((U.card : ℝ) * (-((A.card : ℝ) / (s : ℝ)))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-((A.card : ℝ) / (s : ℝ)) * (U.card : ℝ)) := by ring_nf
  have hchoose_le : ((s - U.card).choose A.card : ℝ) ≤
      (s.choose A.card : ℝ) * (((s - A.card : ℕ) : ℝ) / (s : ℝ)) ^ U.card := by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    exact hch
  rw [hfact]
  push_cast
  calc ((s - U.card).choose A.card : ℝ) * (A.card.factorial : ℝ) * ((s - A.card).factorial : ℝ)
      ≤ ((s.choose A.card : ℝ) * (((s - A.card : ℕ) : ℝ) / (s : ℝ)) ^ U.card) *
          (A.card.factorial : ℝ) * ((s - A.card).factorial : ℝ) := by
        gcongr
    _ ≤ ((s.choose A.card : ℝ) * Real.exp (-((A.card : ℝ) / (s : ℝ)) * (U.card : ℝ))) *
          (A.card.factorial : ℝ) * ((s - A.card).factorial : ℝ) := by
        gcongr
    _ = (s.choose A.card : ℝ) * (A.card.factorial : ℝ) * ((s - A.card).factorial : ℝ) *
          Real.exp (-((A.card : ℝ) / (s : ℝ)) * (U.card : ℝ)) := by ring

/-- Elementary upper bound `(N.choose u : ℝ) ≤ (Real.exp 1 * N / u) ^ u` for `1 ≤ u`. -/
lemma choose_le_exp_pow (N u : ℕ) (hu : 0 < u) :
    (N.choose u : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (u : ℝ)) ^ u := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hdesc : (N.choose u : ℝ) * (u.factorial : ℝ) ≤ (N : ℝ) ^ u := by
    have hnat : N.choose u * u.factorial ≤ N ^ u := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow N u
    exact_mod_cast hnat
  have hfact_lower : ((u : ℝ) ^ u) / (u.factorial : ℝ) ≤ Real.exp (u : ℝ) := by
    simpa using Real.pow_div_factorial_le_exp (u : ℝ) (le_of_lt hu_pos) u
  have hfact_pos : (0 : ℝ) < (u.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos u
  have h1 : (N.choose u : ℝ) ≤ (N : ℝ) ^ u / (u.factorial : ℝ) :=
    (le_div_iff₀ hfact_pos).mpr hdesc
  have h2 : (N : ℝ) ^ u / (u.factorial : ℝ) ≤ ((N : ℝ) / (u : ℝ)) ^ u * Real.exp (u : ℝ) := by
    have hmul : (N : ℝ) ^ u / (u.factorial : ℝ) =
        ((N : ℝ) / (u : ℝ)) ^ u * ((u : ℝ) ^ u / (u.factorial : ℝ)) := by
      rw [div_pow]
      field_simp [ne_of_gt hu_pos]
    rw [hmul]
    exact mul_le_mul_of_nonneg_left hfact_lower (by positivity)
  have h3 : ((N : ℝ) / (u : ℝ)) ^ u * Real.exp (u : ℝ) =
      (Real.exp 1 * (N : ℝ) / (u : ℝ)) ^ u := by
    have hexp : Real.exp (u : ℝ) = (Real.exp 1) ^ u := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [hexp, mul_div_assoc, mul_pow, mul_comm]
  exact le_trans h1 (h3 ▸ h2)

/-! ## 4. Product counting helper for finite probabilistic method -/

/-- For a family of finite spaces `Ω i` and bad events `Bad i ⊆ Ω i` with
`|Bad i| ≤ p_i * |Ω i|`, the number of tuples `ω : ∀ i, Ω i` failing on at
least `m` coordinates is at most `∑_{B : Finset ι, |B| = m} (∏_{i ∈ B} p_i) * ∏_i |Ω i|`. -/
lemma card_many_bad_coords {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (Bad : ∀ i, Finset (α i)) (p : ι → ℝ) (_hp : ∀ i, 0 ≤ p i)
    (hbad : ∀ i, ((Bad i).card : ℝ) ≤ p i * (Fintype.card (α i) : ℝ))
    (S : Finset ι) (m : ℕ) :
    ((Finset.univ.filter (fun ω : ∀ i, α i =>
        m ≤ (S.filter (fun i => ω i ∈ Bad i)).card)).card : ℝ) ≤
      (∑ B ∈ S.powersetCard m, ∏ i ∈ B, p i) * (Fintype.card (∀ i, α i) : ℝ) := by
  classical
  let E : Finset ι → Finset (∀ i, α i) := fun B =>
    Finset.univ.filter (fun ω : ∀ i, α i => ∀ i ∈ B, ω i ∈ Bad i)
  have hsub : Finset.univ.filter (fun ω : ∀ i, α i =>
        m ≤ (S.filter (fun i => ω i ∈ Bad i)).card) ⊆
      (S.powersetCard m).biUnion E := by
    intro ω hω
    have hge : m ≤ (S.filter (fun i => ω i ∈ Bad i)).card := (Finset.mem_filter.mp hω).2
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hge
    refine Finset.mem_biUnion.mpr ⟨B, ?_, ?_⟩
    · exact Finset.mem_powersetCard.mpr ⟨hBsub.trans (Finset.filter_subset _ S), hBcard⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
      exact (Finset.mem_filter.mp (hBsub hi)).2
  have hcard_E : ∀ B : Finset ι, ((E B).card : ℝ) ≤
      (∏ i ∈ B, p i) * (Fintype.card (∀ i, α i) : ℝ) := by
    intro B
    let fset : ∀ i : ι, Finset (α i) := fun i => if i ∈ B then Bad i else Finset.univ
    have hE_eq : E B = Fintype.piFinset fset := by
      ext ω
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, fset]
      constructor
      · intro h i; split_ifs with hi
        · exact h i hi
        · exact Finset.mem_univ _
      · intro h i hi
        have := h i; simpa [hi] using this
    rw [hE_eq, Fintype.card_piFinset, Fintype.card_pi]
    push_cast
    calc ∏ i : ι, ((fset i).card : ℝ)
        ≤ ∏ i : ι, ((if i ∈ B then p i else 1) * (Fintype.card (α i) : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => ?_
          dsimp only [fset]
          split_ifs with hi
          · exact hbad i
          · simp
      _ = (∏ i : ι, if i ∈ B then p i else 1) * ∏ i : ι, (Fintype.card (α i) : ℝ) :=
          Finset.prod_mul_distrib
      _ = (∏ i ∈ B, p i) * ∏ i : ι, (Fintype.card (α i) : ℝ) := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
          congr 2
          ext i; simp
  calc ((Finset.univ.filter (fun ω : ∀ i, α i =>
          m ≤ (S.filter (fun i => ω i ∈ Bad i)).card)).card : ℝ)
      ≤ (((S.powersetCard m).biUnion E).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ B ∈ S.powersetCard m, ((E B).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ B ∈ S.powersetCard m, ((∏ i ∈ B, p i) * (Fintype.card (∀ i, α i) : ℝ)) :=
        Finset.sum_le_sum fun B _ => hcard_E B
    _ = (∑ B ∈ S.powersetCard m, ∏ i ∈ B, p i) * (Fintype.card (∀ i, α i) : ℝ) :=
        (Finset.sum_mul _ _ _).symm


end

end DensityFolkman
