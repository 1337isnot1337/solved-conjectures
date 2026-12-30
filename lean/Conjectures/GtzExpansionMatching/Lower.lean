/-
The lower-bound construction `G₂` of Gerbner–Tompkins–Zhou and the examples of Section 8.
-/
import Conjectures.GtzExpansionMatching.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Push
import Mathlib.Tactic.Set
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Sigma
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Algebra.Order.Ring.Pow

namespace GtzExpansionMatching

open Finset
open Filter (atTop eventually_ge_atTop)

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

open scoped Classical in
/-- `ex_r(n, {G^r, M_{s+1}^r})`. -/
noncomputable def exNumber (r s n : ℕ) : ℕ :=
  (((univ : Finset (Fin n)).powersetCard r).powerset.filter fun H =>
    ¬HasExpansion G r H ∧ ¬HasMatching H (s + 1)).sup card

/-- `f_m(n,s) = (m-1) C(n,r-1) + (s-m+1) C(k-2,r-1) (n/(k-2))^{r-1}`. -/
noncomputable def fval (k r m s n : ℕ) : ℝ :=
  ((m : ℝ) - 1) * n.choose (r - 1)
    + ((s : ℝ) - m + 1) * (k - 2).choose (r - 1) * ((n : ℝ) / (k - 2 : ℕ)) ^ (r - 1)

lemma eventually_le_choose (j : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (1 - η) * (n : ℝ) ^ j / j.factorial ≤ n.choose j := by
  set η' := min (η / (j + 1)) 1 with hη'
  have hη'0 : 0 < η' := lt_min (by positivity) one_pos
  have hη'1 : η' ≤ 1 := min_le_right _ _
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((j : ℝ) / η')]
      with n hn
  have h1 : (j : ℝ) ≤ η' * n := by rw [div_le_iff₀ hη'0] at hn; linarith
  have h2 : j ≤ n := by
    have : (j : ℝ) ≤ n := h1.trans (mul_le_of_le_one_left (by positivity) hη'1)
    exact_mod_cast this
  refine le_trans ?_ (Nat.pow_le_choose (α := ℝ) j n)
  gcongr
  have h3 : (1 - η') * (n : ℝ) ≤ ((n + 1 - j : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; linarith
  have h4 : 1 - η ≤ (1 - η') ^ j := by
    have h5 := one_add_mul_le_pow (a := -η') (by linarith) j
    have h6 : (j : ℝ) * η' ≤ η := by
      have h7 : η' ≤ η / (j + 1) := min_le_left _ _
      rw [le_div_iff₀ (by positivity)] at h7
      nlinarith
    rw [← sub_eq_add_neg] at h5
    linarith
  calc (1 - η) * (n : ℝ) ^ j ≤ (1 - η') ^ j * (n : ℝ) ^ j :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = ((1 - η') * n) ^ j := (mul_pow _ _ _).symm
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) h3 _

/-! ### The construction -/

/-- The hypergraph `G₂`: the vertices `< s` form `A`, those `< m - 1` form `A₁`; the other
vertices are split by residue mod `q`. -/
def construction (n r s m q : ℕ) : Finset (Finset (Fin n)) :=
  ((univ : Finset (Fin n)).powersetCard r).filter fun e =>
    (e.filter fun x => x.val < s).card = 1 ∧
      ∀ a ∈ e, a.val < s → m - 1 ≤ a.val → ∀ x ∈ e, ∀ y ∈ e,
        s ≤ x.val → s ≤ y.val → x ≠ y → x.val % q ≠ y.val % q

lemma construction_matching (n r s m q : ℕ) :
    ¬HasMatching (construction n r s m q) (s + 1) := by
  rintro ⟨M, hM, hc, hd⟩
  have h1 : ∀ e ∈ M, ∃ x ∈ e, x.val < s := fun e he => by
    have := (mem_filter.1 (hM he)).2.1
    obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < (e.filter fun x => x.val < s).card)
    exact ⟨x, (mem_filter.1 hx).1, (mem_filter.1 hx).2⟩
  have h2 : M.card ≤ (M.biUnion fun e => e.filter fun x => x.val < s).card := by
    rw [card_biUnion]
    · rw [card_eq_sum_ones]
      refine sum_le_sum fun e he => card_pos.2 ?_
      obtain ⟨x, hx, h⟩ := h1 e he
      exact ⟨x, mem_filter.2 ⟨hx, h⟩⟩
    · intro a ha b hb hab
      exact (hd ha hb hab).mono (filter_subset _ _) (filter_subset _ _)
  have h3 : (M.biUnion fun e => e.filter fun x => x.val < s).card ≤ s := by
    have : (M.biUnion fun e => e.filter fun x => x.val < s).card ≤ (range s).card := by
      refine card_le_card_of_injOn Fin.val (fun x hx => ?_) Fin.val_injective.injOn
      rw [mem_coe, mem_biUnion] at hx
      obtain ⟨_, _, h⟩ := hx
      simpa using (mem_filter.1 h).2
    simpa using this
  omega

lemma construction_expansion {k r s n : ℕ} (hr : 3 ≤ r) (hk : r < k)
    (hχ : G.chromaticNumber = k) :
    ¬HasExpansion G r (construction n r s (mPrime G k) (k - 2)) := by
  classical
  rintro ⟨f, hf⟩
  set m := mPrime G k with hm
  set U := univ.filter fun x => (f (Sum.inl x)).val < s with hU
  have hm1 : 1 ≤ m := one_le_mPrime (by omega) hχ
  have mem_edge : ∀ (e : G.edgeSet) (x : V), x ∈ e.1 →
      f (Sum.inl x) ∈ (expansionEdge G r e).map f := fun e x hx =>
    mem_map_of_mem _ (mem_union_left _ (mem_map_of_mem _ (Sym2.mem_toFinset.2 hx)))
  have hind : G.IsIndepSet U := by
    intro x hx y hy hxy hadj
    rw [hU, mem_coe, mem_filter] at hx hy
    set e : G.edgeSet := ⟨s(x, y), hadj⟩
    have h1 := (mem_filter.1 (hf e)).2.1
    have h2 : f (Sum.inl x) = f (Sum.inl y) := by
      refine card_le_one.1 h1.le _ (mem_filter.2 ⟨mem_edge e x (Sym2.mem_mk_left _ _), hx.2⟩) _
        (mem_filter.2 ⟨mem_edge e y (Sym2.mem_mk_right _ _), hy.2⟩)
    exact hxy (Sum.inl_injective (f.injective h2))
  -- the new vertex of an edge of `G - U` which lies in `A`
  have key : ∀ e : G.edgeSet, (∀ x ∈ e.1, x ∉ U) →
      ∃ j : Fin (r - 2), (f (Sum.inr (e, j))).val < s := by
    intro e he
    have h1 := (mem_filter.1 (hf e)).2.1
    obtain ⟨z, hz⟩ := card_pos.1 (h1.symm ▸ Nat.one_pos)
    rw [mem_filter, mem_map] at hz
    obtain ⟨⟨w, hw, rfl⟩, hzs⟩ := hz
    rw [expansionEdge, mem_union, mem_map, mem_image] at hw
    rcases hw with ⟨x, hx, rfl⟩ | ⟨j, -, rfl⟩
    · have : x ∈ U := mem_filter.2 ⟨mem_univ _, by exact hzs⟩
      exact absurd this (he x (Sym2.mem_toFinset.1 hx))
    · exact ⟨j, hzs⟩
  set Z := G.edgeFinset.filter fun z => ∃ h : z ∈ G.edgeSet, (∀ x ∈ z, x ∉ U) ∧
    ∃ j : Fin (r - 2), (f (Sum.inr (⟨z, h⟩, j))).val < m - 1 with hZ
  have hZc : Z.card ≤ m - 1 := by
    have hn : ∀ z ∈ Z, ∃ a : Fin n, a.val < m - 1 ∧
        ∃ (h : z ∈ G.edgeSet) (j : Fin (r - 2)), f (Sum.inr (⟨z, h⟩, j)) = a := by
      intro z hz
      obtain ⟨h, -, j, hj⟩ := (mem_filter.1 hz).2
      exact ⟨_, hj, h, j, rfl⟩
    rcases Z.eq_empty_or_nonempty with h0 | ⟨z0, hz0⟩
    · simp [h0]
    obtain ⟨a0, -⟩ := hn z0 hz0
    have : Nonempty (Fin n) := ⟨a0⟩
    choose! g hg using hn
    have : Z.card ≤ (range (m - 1)).card := by
      refine card_le_card_of_injOn (fun z => (g z).val) (fun z hz => ?_) fun a ha b hb h => ?_
      · simpa using (hg z hz).1
      · obtain ⟨-, h1, j1, e1⟩ := hg a ha
        obtain ⟨-, h2, j2, e2⟩ := hg b hb
        have h' : g a = g b := Fin.val_injective h
        rw [← e1, ← e2] at h'
        have := Sum.inr_injective (f.injective h')
        exact congrArg (fun p => p.1.1) this
    simpa using this
  have hZG : ↑Z ⊆ G.edgeSet := fun z hz => SimpleGraph.mem_edgeFinset.1 (mem_filter.1 hz).1
  have hq : 0 < k - 2 := by omega
  have hcol : ((G.deleteEdges Z).induce (↑U)ᶜ).Colorable (k - 2) := by
    refine ⟨SimpleGraph.Coloring.mk
      (fun x => ⟨(f (Sum.inl x.1)).val % (k - 2), Nat.mod_lt _ hq⟩) fun {x y} hxy h => ?_⟩
    have hxy' : G.Adj x.1 y.1 ∧ s(x.1, y.1) ∉ Z := by simpa using hxy
    have hx : x.1 ∉ U := x.2
    have hy : y.1 ∉ U := y.2
    set e : G.edgeSet := ⟨s(x.1, y.1), hxy'.1⟩
    have he : ∀ z ∈ e.1, z ∉ U := by
      intro z hz
      rcases Sym2.mem_iff.1 hz with rfl | rfl
      exacts [hx, hy]
    obtain ⟨j, hj⟩ := key e he
    have hj2 : m - 1 ≤ (f (Sum.inr (e, j))).val := by
      by_contra hc
      exact hxy'.2 (mem_filter.2 ⟨SimpleGraph.mem_edgeFinset.2 hxy'.1, hxy'.1, he, j, not_le.1 hc⟩)
    have hsx : s ≤ (f (Sum.inl x.1)).val :=
      not_lt.1 fun h => hx (mem_filter.2 ⟨mem_univ _, h⟩)
    have hsy : s ≤ (f (Sum.inl y.1)).val :=
      not_lt.1 fun h => hy (mem_filter.2 ⟨mem_univ _, h⟩)
    have hne : f (Sum.inl x.1) ≠ f (Sum.inl y.1) := fun h =>
      hxy'.1.ne (Sum.inl_injective (f.injective h))
    have ha : f (Sum.inr (e, j)) ∈ (expansionEdge G r e).map f :=
      mem_map_of_mem _ (mem_union_right _ (mem_image_of_mem _ (mem_univ j)))
    exact (mem_filter.1 (hf e)).2.2 _ ha hj hj2 _ (mem_edge e _ (Sym2.mem_mk_left _ _)) _
      (mem_edge e _ (Sym2.mem_mk_right _ _)) hsx hsy hne (Fin.val_eq_of_eq h)
  have := mPrime_le (by omega) hχ hind hZG hcol
  omega

lemma card_construction {n r s m q : ℕ} (hr : 1 ≤ r) (hq : 0 < q) (hs : s ≤ n)
    (hms : m - 1 ≤ s) :
    (m - 1) * (n - s).choose (r - 1) + (s - (m - 1)) * (q.choose (r - 1) * ((n - s) / q) ^ (r - 1))
      ≤ (construction n r s m q).card := by
  classical
  set C := univ.filter fun x : Fin n => s ≤ x.val with hC
  set A1 := univ.filter fun x : Fin n => x.val < m - 1 with hA1
  set A2 := univ.filter fun x : Fin n => m - 1 ≤ x.val ∧ x.val < s with hA2
  have hval : ∀ a b : ℕ, a ≤ b → b ≤ n →
      (univ.filter fun x : Fin n => a ≤ x.val ∧ x.val < b).card = b - a := by
    intro a b hab hbn
    rw [← Nat.card_Ico]
    refine card_bij (fun x _ => x.val) (fun x hx => by simpa using hx)
      (fun x _ y _ h => Fin.val_injective h) fun y hy => ?_
    rw [mem_Ico] at hy
    exact ⟨⟨y, by omega⟩, by simpa using hy, rfl⟩
  have hCc : C.card = n - s := by
    rw [← hval s n hs le_rfl, hC]
    congr 1; ext x; simp
  have hA1c : A1.card = m - 1 := by
    rw [show m - 1 = m - 1 - 0 by omega, ← hval 0 (m - 1) (Nat.zero_le _) (by omega), hA1]
    congr 1
  have hA2c : A2.card = s - (m - 1) := hval _ _ hms hs
  set L := (n - s) / q with hL
  -- transversal `(r-1)`-sets of `C`
  set D := ((univ : Finset (Fin q)).powersetCard (r - 1)).sigma fun I =>
    I.pi fun _ => range L with hD
  have hlt : ∀ (i : Fin q) (a : ℕ), a < L → s + a * q + i.val < n := by
    intro i a ha
    have h1 : (a + 1) * q ≤ n - s := (Nat.mul_le_mul_right q ha).trans (Nat.div_mul_le_self _ _)
    have := i.isLt
    nlinarith [Nat.sub_add_cancel hs]
  let T : (Σ I : Finset (Fin q), ∀ i ∈ I, ℕ) → Finset (Fin n) := fun p =>
    univ.filter fun v => ∃ i, ∃ h : i ∈ p.1, v.val = s + p.2 i h * q + i.val
  have hmem : ∀ p ∈ D, ∀ i (h : i ∈ p.1), p.2 i h < L := fun p hp i h => by
    simpa using mem_pi.1 (mem_sigma.1 hp).2 i h
  have hres : ∀ (a a' : ℕ) (i i' : Fin q), s + a * q + i.val = s + a' * q + i'.val →
      i = i' ∧ a = a' := by
    intro a a' i i' h
    have h1 : i.val + a * q = i'.val + a' * q := by omega
    have h2 := congrArg (· % q) h1
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt i'.isLt] at h2
    refine ⟨Fin.val_injective h2, ?_⟩
    rw [h2] at h1
    exact Nat.eq_of_mul_eq_mul_right hq (by omega)
  have hTmem : ∀ p ∈ D, ∀ i (h : i ∈ p.1), ∃ v ∈ T p, v.val = s + p.2 i h * q + i.val :=
    fun p hp i h => ⟨⟨_, hlt i _ (hmem p hp i h)⟩, mem_filter.2 ⟨mem_univ _, i, h, rfl⟩, rfl⟩
  have hTC : ∀ p, T p ⊆ C := fun p v hv => by
    obtain ⟨i, h, e⟩ := (mem_filter.1 hv).2
    exact mem_filter.2 ⟨mem_univ _, by omega⟩
  have hTc : ∀ p ∈ D, (T p).card = r - 1 := by
    intro p hp
    have h1 : (T p).card = p.1.card := by
      symm
      refine card_bij (fun i h => ⟨_, hlt i _ (hmem p hp i h)⟩)
        (fun i h => mem_filter.2 ⟨mem_univ _, i, h, rfl⟩)
        (fun i h i' h' e => (hres _ _ _ _ (Fin.val_eq_of_eq e)).1) fun v hv => ?_
      obtain ⟨i, h, e⟩ := (mem_filter.1 hv).2
      exact ⟨i, h, Fin.val_injective e.symm⟩
    rw [h1]; exact (mem_powersetCard.1 (mem_sigma.1 hp).1).2
  have hTmod : ∀ p, ∀ x ∈ T p, ∀ y ∈ T p, x ≠ y → x.val % q ≠ y.val % q := by
    rintro p x hx y hy hxy h
    obtain ⟨i, hi, ex⟩ := (mem_filter.1 hx).2
    obtain ⟨j, hj, ey⟩ := (mem_filter.1 hy).2
    have h1 : (s + i.val) % q = (s + j.val) % q := by
      have e1 : ∀ a b : ℕ, (s + a * q + b) % q = (s + b) % q := fun a b => by
        rw [show s + a * q + b = s + b + a * q by ring, Nat.add_mul_mod_self_right]
      rw [ex, ey, e1, e1] at h
      exact h
    have h2 : i.val % q = j.val % q := Nat.ModEq.add_left_cancel' s h1
    rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at h2
    obtain rfl := Fin.val_injective h2
    exact hxy (Fin.val_injective (ex.trans ey.symm))
  have hTinj : Set.InjOn T D := by
    intro p hp p' hp' h
    have sub : ∀ p ∈ D, ∀ p' ∈ D, T p = T p' → ∀ i (hi : i ∈ p.1),
        ∃ hi' : i ∈ p'.1, p.2 i hi = p'.2 i hi' := by
      intro p hp p' _ h i hi
      obtain ⟨v, hv, e⟩ := hTmem p hp i hi
      rw [h] at hv
      obtain ⟨j, hj, e'⟩ := (mem_filter.1 hv).2
      obtain ⟨rfl, ha⟩ := hres _ _ _ _ (e.symm.trans e')
      exact ⟨hj, ha⟩
    obtain ⟨I, g⟩ := p
    obtain ⟨I', g'⟩ := p'
    have h1 : I = I' := by
      ext i
      exact ⟨fun hi => (sub _ hp _ hp' h i hi).1, fun hi => (sub _ hp' _ hp h.symm i hi).1⟩
    subst h1
    have h2 : g = g' := by
      funext i hi
      exact (sub _ hp _ hp' h i hi).2
    rw [h2]
  have hDc : (D.image T).card = q.choose (r - 1) * L ^ (r - 1) := by
    rw [card_image_of_injOn hTinj, hD, card_sigma]
    rw [sum_congr rfl (g := fun _ => L ^ (r - 1)) fun I hI => by
      rw [card_pi, prod_const, card_range, (mem_powersetCard.1 hI).2]]
    rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
  -- the two families of hyperedges
  have hAC : ∀ (a : Fin n) (S : Finset (Fin n)), a.val < s → S ⊆ C →
      (insert a S).filter (fun x => x.val < s) = {a} ∧ a ∉ S ∧ (insert a S).erase a = S := by
    intro a S ha hS
    have haS : a ∉ S := fun h => absurd (mem_filter.1 (hS h)).2 (by omega)
    refine ⟨?_, haS, erase_insert haS⟩
    rw [filter_insert, ite_eq_left ha, filter_false_of_mem, insert_empty]
    intro x hx
    have := (mem_filter.1 (hS hx)).2
    omega
  have fam : ∀ (A : Finset (Fin n)) (F : Finset (Finset (Fin n))), (∀ a ∈ A, a.val < s) →
      (∀ S ∈ F, S ⊆ C) →
      ((A ×ˢ F).image fun p => insert p.1 p.2).card = A.card * F.card := by
    intro A F hA hF
    rw [card_image_of_injOn, card_product]
    intro p hp p' hp' h
    rw [mem_coe, mem_product] at hp hp'
    have h1 := hAC p.1 p.2 (hA _ hp.1) (hF _ hp.2)
    have h2 := hAC p'.1 p'.2 (hA _ hp'.1) (hF _ hp'.2)
    have h' : insert p.1 p.2 = insert p'.1 p'.2 := h
    have h3 : p.1 = p'.1 := by
      have := h1.1
      rw [h', h2.1, singleton_inj] at this
      exact this.symm
    refine Prod.ext h3 ?_
    rw [← h1.2.2, ← h2.2.2, h', h3]
  have hA1s : ∀ a ∈ A1, a.val < s := fun a ha => lt_of_lt_of_le (mem_filter.1 ha).2 hms
  have hA2s : ∀ a ∈ A2, a.val < s := fun a ha => (mem_filter.1 ha).2.2
  have hF1 : ∀ S ∈ C.powersetCard (r - 1), S ⊆ C := fun S hS => (mem_powersetCard.1 hS).1
  have hF2 : ∀ S ∈ D.image T, S ⊆ C := fun S hS => by
    obtain ⟨p, -, rfl⟩ := mem_image.1 hS
    exact hTC p
  set E1 := (A1 ×ˢ C.powersetCard (r - 1)).image fun p => insert p.1 p.2 with hE1
  set E2 := (A2 ×ˢ D.image T).image fun p => insert p.1 p.2 with hE2
  have hE1c : E1.card = (m - 1) * (n - s).choose (r - 1) := by
    rw [hE1, fam _ _ hA1s hF1, hA1c, card_powersetCard, hCc]
  have hE2c : E2.card = (s - (m - 1)) * (q.choose (r - 1) * L ^ (r - 1)) := by
    rw [hE2, fam _ _ hA2s hF2, hA2c, hDc]
  have hdisj : Disjoint E1 E2 := by
    rw [disjoint_left]
    intro e h1 h2
    obtain ⟨p, hp, rfl⟩ := mem_image.1 h1
    obtain ⟨p', hp', h⟩ := mem_image.1 h2
    rw [mem_product] at hp hp'
    have e1 := (hAC p.1 p.2 (hA1s _ hp.1) (hF1 _ hp.2)).1
    have e2 := (hAC p'.1 p'.2 (hA2s _ hp'.1) (hF2 _ hp'.2)).1
    rw [← h, e2, singleton_inj] at e1
    have := (mem_filter.1 hp.1).2
    have := (mem_filter.1 hp'.1).2.1
    rw [e1] at this
    omega
  have hsub : E1 ∪ E2 ⊆ construction n r s m q := by
    intro e he
    rcases mem_union.1 he with he | he
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 he
      rw [mem_product] at hp
      have h1 := hAC p.1 p.2 (hA1s _ hp.1) (hF1 _ hp.2)
      refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, by rw [h1.1]; rfl, ?_⟩
      · rw [card_insert_of_notMem h1.2.1, (mem_powersetCard.1 hp.2).2]; omega
      · intro a ha has ham
        have : a ∈ (insert p.1 p.2).filter (fun x => x.val < s) := mem_filter.2 ⟨ha, has⟩
        rw [h1.1, mem_singleton] at this
        have := (mem_filter.1 hp.1).2
        subst_vars
        omega
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 he
      rw [mem_product] at hp
      have h1 := hAC p.1 p.2 (hA2s _ hp.1) (hF2 _ hp.2)
      obtain ⟨d, hd, hdT⟩ := mem_image.1 hp.2
      refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, by rw [h1.1]; rfl, ?_⟩
      · rw [card_insert_of_notMem h1.2.1, ← hdT, hTc d hd]; omega
      · intro a _ _ _ x hx y hy hsx hsy hxy
        have mem : ∀ z ∈ insert p.1 p.2, s ≤ z.val → z ∈ p.2 := by
          intro z hz hsz
          rcases mem_insert.1 hz with rfl | h
          · exact absurd (hA2s _ hp.1) (by omega)
          · exact h
        have h2 := mem x hx hsx
        have h3 := mem y hy hsy
        rw [← hdT] at h2 h3
        exact hTmod d x h2 y h3 hxy
  have := card_le_card hsub
  rwa [card_union_of_disjoint hdisj, hE1c, hE2c] at this

/-- **The lower bound of Theorem 1.** -/
theorem lower_bound {k r s : ℕ} (hr : 3 ≤ r) (hk : r < k) (hχ : G.chromaticNumber = k)
    (hs : mPrime G k ≤ s) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop,
      fval k r (mPrime G k) s n - γ * (n : ℝ) ^ (r - 1) ≤ exNumber G r s n := by
  classical
  set m := mPrime G k with hm
  have hm1 : 1 ≤ m := one_le_mPrime (by omega) hχ
  set q := k - 2 with hq
  set j := r - 1 with hj
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmsR : (m : ℝ) ≤ s := by exact_mod_cast hs
  set c : ℝ := ((m : ℝ) - 1) / j.factorial + ((s : ℝ) - m + 1) * q.choose j / (q : ℝ) ^ j with hc
  have hc1 : 0 ≤ ((m : ℝ) - 1) / j.factorial := div_nonneg (by linarith) (by positivity)
  have hc2 : 0 ≤ ((s : ℝ) - m + 1) * q.choose j / (q : ℝ) ^ j :=
    div_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
  set η : ℝ := min (γ / ((j + 1) * (c + 1))) (1 / 2) with hη
  have hη0 : 0 < η := lt_min (div_pos hγ (mul_pos (by positivity) (by linarith))) (by norm_num)
  have hη2 : η ≤ 1 / 2 := min_le_right _ _
  have hcho := (Filter.tendsto_sub_atTop_nat s).eventually (eventually_le_choose j hη0)
  filter_upwards [hcho,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (((s : ℝ) + q) / η),
    eventually_ge_atTop s] with n h1 h2 hsn
  have h2' : (s : ℝ) + q ≤ η * n := by rw [div_le_iff₀ hη0] at h2; linarith
  have h1η : 0 ≤ 1 - η := by linarith
  have hsub : (1 - η) * (n : ℝ) ≤ ((n - s : ℕ) : ℝ) := by
    rw [Nat.cast_sub hsn]; linarith [hqR]
  have hdiv : (1 - η) * ((n : ℝ) / q) ≤ (((n - s) / q : ℕ) : ℝ) := by
    have h3 : n - s < q * ((n - s) / q) + q := by
      have := Nat.lt_div_mul_add (a := n - s) hq0
      rwa [mul_comm] at this
    have h4 : ((n - s : ℕ) : ℝ) ≤ q * (((n - s) / q : ℕ) : ℝ) + q := by exact_mod_cast h3.le
    rw [Nat.cast_sub hsn] at h4
    rw [mul_div_assoc', div_le_iff₀ hqR]; linarith
  set w := (1 - η) ^ (j + 1) with hw
  have hA : w * ((n : ℝ) ^ j / j.factorial) ≤ ((n - s).choose j : ℝ) := by
    refine le_trans ?_ h1
    rw [hw, pow_succ']
    have h5 := pow_le_pow_left₀ (mul_nonneg h1η (by positivity)) hsub j
    rw [mul_pow] at h5
    have := mul_le_mul_of_nonneg_left h5 h1η
    rw [mul_div_assoc', mul_assoc]
    exact div_le_div_of_nonneg_right this (by positivity)
  have hB : w * ((n : ℝ) / q) ^ j ≤ ((((n - s) / q : ℕ) : ℝ)) ^ j := by
    have h5 := pow_le_pow_left₀ (mul_nonneg h1η (by positivity)) hdiv j
    rw [mul_pow] at h5
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h5
    exact pow_le_pow_of_le_one h1η (by linarith) (Nat.le_succ _)
  have hH : (construction n r s m q).card ≤ exNumber G r s n := by
    refine le_sup (f := card) (mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), ?_,
      construction_matching _ _ _ _ _⟩)
    exact construction_expansion G hr hk hχ
  have hcount := (card_construction (n := n) (r := r) (s := s) (m := m) (q := q)
    (by omega) hq0 hsn (by omega)).trans hH
  have hcountR := (Nat.cast_le (α := ℝ)).2 hcount
  push_cast [Nat.cast_sub (show m - 1 ≤ s by omega), Nat.cast_sub hm1] at hcountR
  rw [← hj] at hcountR
  have hf : fval k r m s n ≤ c * (n : ℝ) ^ j := by
    have h6 : (n.choose j : ℝ) ≤ (n : ℝ) ^ j / j.factorial := Nat.choose_le_pow_div _ _
    have h7 := mul_le_mul_of_nonneg_left h6 (show (0 : ℝ) ≤ (m : ℝ) - 1 by linarith)
    unfold fval
    rw [← hq, ← hj, hc, div_pow]
    refine (add_le_add h7 le_rfl).trans_eq ?_
    ring
  have hlow : w * (c * (n : ℝ) ^ j)
      ≤ ((m : ℝ) - 1) * ((n - s).choose j : ℝ)
        + ((s : ℝ) - (m - 1)) * (q.choose j * (((n - s) / q : ℕ) : ℝ) ^ j) := by
    have h8 := mul_le_mul_of_nonneg_left hA (show (0 : ℝ) ≤ (m : ℝ) - 1 by linarith)
    have h9 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB
      (Nat.cast_nonneg (α := ℝ) (q.choose j))) (show (0 : ℝ) ≤ (s : ℝ) - (m - 1) by linarith)
    refine le_trans (le_of_eq ?_) (add_le_add h8 h9)
    rw [hc, div_pow]; ring
  have hwb : 1 - (j + 1) * η ≤ w := by
    have := one_add_mul_le_pow (a := -η) (by linarith) (j + 1)
    rw [← sub_eq_add_neg] at this
    push_cast at this
    linarith
  have herr : (j + 1) * η * c ≤ γ := by
    have h10 : η ≤ γ / ((j + 1) * (c + 1)) := min_le_left _ _
    rw [le_div_iff₀ (mul_pos (by positivity) (by linarith))] at h10
    have : (0 : ℝ) ≤ (j + 1) * η := by positivity
    nlinarith
  have hcn : 0 ≤ c * (n : ℝ) ^ j := mul_nonneg (by linarith) (by positivity)
  have h11 := mul_le_mul_of_nonneg_right hwb hcn
  have h12 := mul_le_mul_of_nonneg_right herr (show (0 : ℝ) ≤ (n : ℝ) ^ j by positivity)
  have e1 : (1 - (j + 1) * η) * (c * (n : ℝ) ^ j)
      = c * (n : ℝ) ^ j - (j + 1) * η * c * (n : ℝ) ^ j := by ring
  linarith [hf, hlow, hcountR]

/-! ### Section 8: examples -/

/-- The part sizes: one vertex, `k - 2` parts of size `m`, one part of size `u`. -/
def partSize (k m u : ℕ) (i : Fin k) : ℕ := if i.val = 0 then 1 else if i.val = k - 1 then u else m

/-- **Section 8.** For the complete `k`-partite graph with parts of sizes `1, m, …, m, u`
(`u ≥ m ≥ 1`): `χ = k`, `m'(G) = m`, and the last part `U` (of size `u`) satisfies the hypothesis
of Corollary 2. -/
theorem example_complete_multipartite {k m u : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m) (hu : m ≤ u) :
    let G := SimpleGraph.completeMultipartiteGraph fun i : Fin k => Fin (partSize k m u i)
    G.chromaticNumber = k ∧ mPrime G k = m ∧
      ∃ U : Finset (Σ i : Fin k, Fin (partSize k m u i)), G.IsIndepSet U ∧ U.card = u ∧
        (G.induce (↑U)ᶜ).chromaticNumber = (k - 1 : ℕ) ∧
        ∃ col : (Σ i : Fin k, Fin (partSize k m u i)) → Fin (k - 1), ProperOff G U col ∧
          ∃ i j, i ≠ j ∧ between G U col i j = m := by
  classical
  intro G
  have hadj : ∀ a b : Σ i : Fin k, Fin (partSize k m u i), G.Adj a b ↔ a.1 ≠ b.1 :=
    fun a b => Iff.rfl
  have hsize : ∀ i : Fin k, i.val ≠ 0 → m ≤ partSize k m u i := by
    intro i hi
    unfold partSize
    rw [ite_eq_right hi]
    split_ifs
    exacts [hu, le_rfl]
  have hpos : ∀ i : Fin k, 0 < partSize k m u i := by
    intro i
    by_cases h : i.val = 0
    · simp [partSize, h]
    · exact lt_of_lt_of_le hm (hsize i h)
  have hχ : G.chromaticNumber = k := by
    refine le_antisymm (SimpleGraph.Colorable.chromaticNumber_le
      ⟨SimpleGraph.Coloring.mk (fun a => a.1) fun h => (hadj _ _).1 h⟩) ?_
    let f : Fin k → Σ i : Fin k, Fin (partSize k m u i) := fun i => ⟨i, ⟨0, hpos i⟩⟩
    have hf : Function.Injective f := fun a b h => congrArg Sigma.fst h
    have : G.IsClique (univ.image f : Set _) := by
      intro a ha b hb hab
      rw [mem_coe, mem_image] at ha hb
      obtain ⟨i, -, rfl⟩ := ha
      obtain ⟨j, -, rfl⟩ := hb
      exact (hadj _ _).2 fun h => hab (congrArg f h)
    have := this.card_le_chromaticNumber
    rwa [card_image_of_injective _ hf, card_univ, Fintype.card_fin] at this
  set last : Fin k := ⟨k - 1, by omega⟩ with hlast
  set U := univ.filter fun a : Σ i : Fin k, Fin (partSize k m u i) => a.1 = last with hU
  have hUi : G.IsIndepSet U := by
    intro a ha b hb _ h
    rw [hU, mem_coe, mem_filter] at ha hb
    exact (hadj _ _).1 h (ha.2.trans hb.2.symm)
  have hfib : ∀ p : Fin k,
      (univ.filter fun a : Σ i : Fin k, Fin (partSize k m u i) => a.1 = p).card
        = partSize k m u p := by
    intro p
    have : (univ.filter fun a : Σ i : Fin k, Fin (partSize k m u i) => a.1 = p)
        = univ.image fun x : Fin (partSize k m u p) => ⟨p, x⟩ := by
      ext ⟨i, x⟩
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · rintro rfl; exact ⟨x, rfl⟩
      · rintro ⟨y, h⟩; exact (congrArg Sigma.fst h).symm
    rw [this, card_image_of_injective _ sigma_mk_injective, card_univ, Fintype.card_fin]
  have hUc : U.card = u := by
    rw [hU, hfib]
    unfold partSize
    rw [ite_eq_right (show last.val ≠ 0 by rw [hlast]; change k - 1 ≠ 0; omega),
      ite_eq_left (show last.val = k - 1 from rfl)]
  have hlt : ∀ a : Σ i : Fin k, Fin (partSize k m u i), a ∉ U → a.1.val < k - 1 := by
    intro a ha
    have h1 : a.1 ≠ last := fun h => ha (mem_filter.2 ⟨mem_univ _, h⟩)
    have h2 : a.1.val ≠ k - 1 := fun h => h1 (Fin.ext h)
    have := a.1.isLt
    omega
  let col : (Σ i : Fin k, Fin (partSize k m u i)) → Fin (k - 1) := fun a =>
    if h : a.1.val < k - 1 then ⟨a.1.val, h⟩ else ⟨0, by omega⟩
  have hcolv : ∀ a, a ∉ U → (col a).val = a.1.val := fun a ha => by
    simp only [col, dite_eq_left (hlt a ha)]
  have hcol : ProperOff G U col := by
    intro a b ha hb h e
    refine (hadj _ _).1 h (Fin.ext ?_)
    rw [← hcolv a ha, ← hcolv b hb, e]
  have hχU : (G.induce (↑U : Set _)ᶜ).chromaticNumber = (k - 1 : ℕ) := by
    refine le_antisymm (SimpleGraph.Colorable.chromaticNumber_le
      ⟨SimpleGraph.Coloring.mk (fun a => col a.1) fun {a b} h => hcol _ _ a.2 b.2 h⟩) ?_
    have hnU : ∀ i : Fin (k - 1), (⟨⟨i.val, by omega⟩, ⟨0, hpos _⟩⟩ :
        Σ i : Fin k, Fin (partSize k m u i)) ∈ (↑U : Set _)ᶜ := by
      intro i h
      rw [mem_coe, hU, mem_filter] at h
      have := Fin.val_eq_of_eq h.2
      simp only [hlast] at this
      omega
    let f : Fin (k - 1) → ((↑U : Set (Σ i : Fin k, Fin (partSize k m u i)))ᶜ : Set _) :=
      fun i => ⟨_, hnU i⟩
    have hf : Function.Injective f := fun a b h =>
      Fin.ext (congrArg (fun z => z.1.1.val) h)
    have : (G.induce (↑U : Set _)ᶜ).IsClique (univ.image f : Set _) := by
      intro a ha b hb hab
      rw [mem_coe, mem_image] at ha hb
      obtain ⟨i, -, rfl⟩ := ha
      obtain ⟨j, -, rfl⟩ := hb
      exact (hadj _ _).2 fun h => hab (congrArg f
          (Fin.ext (by have := congrArg Fin.val h; exact this)))
    have := this.card_le_chromaticNumber
    rwa [card_image_of_injective _ hf, card_univ, Fintype.card_fin] at this
  -- the `m` edges between the single vertex and the first part of size `m`
  set i0 : Fin (k - 1) := ⟨0, by omega⟩ with hi0
  set i1 : Fin (k - 1) := ⟨1, by omega⟩ with hi1
  have hi01 : i0 ≠ i1 := by simp [hi0, hi1, Fin.ext_iff]
  set p0 : Fin k := ⟨0, by omega⟩ with hp0
  set p1 : Fin k := ⟨1, by omega⟩ with hp1
  set v0 : Σ i : Fin k, Fin (partSize k m u i) := ⟨p0, ⟨0, hpos _⟩⟩ with hv0
  have hv0U : v0 ∉ U := fun h => by
    have := Fin.val_eq_of_eq (mem_filter.1 h).2
    simp only [hv0, hp0, hlast] at this
    omega
  have h0uniq : ∀ a : Σ i : Fin k, Fin (partSize k m u i), a.1.val = 0 → a = v0 := by
    rintro ⟨i, x⟩ hi
    have hi' : i = p0 := Fin.ext hi
    subst hi'
    have hs1 : partSize k m u p0 = 1 := by simp [partSize, hp0]
    have : x = ⟨0, hpos _⟩ := Fin.ext (by
      have := x.isLt
      change x.val = 0
      omega)
    rw [this]
  have hbet : between G U col i0 i1 = m := by
    have h1 : partSize k m u p1 = m := by
      unfold partSize
      rw [ite_eq_right (show p1.val ≠ 0 by simp [hp1]),
        ite_eq_right (show p1.val ≠ k - 1 by change 1 ≠ k - 1; omega)]
    have hp1U : ∀ a : Σ i : Fin k, Fin (partSize k m u i), a.1 = p1 → a ∉ U := by
      intro a ha h
      have := Fin.val_eq_of_eq ((mem_filter.1 h).2.symm.trans ha)
      simp only [hp1, hlast] at this
      omega
    have h2 : between G U col i0 i1
        = (univ.filter fun a : Σ i : Fin k, Fin (partSize k m u i) => a.1 = p1).card := by
      symm
      refine card_bij (fun a _ => (v0, a)) (fun a ha => ?_) (fun a _ b _ h => (Prod.ext_iff.1 h).2)
        fun p hp => ?_
      · have ha' := (mem_filter.1 ha).2
        refine mem_filter.2 ⟨mem_univ _, hv0U, hp1U a ha', (hadj _ _).2 ?_,
          Fin.ext (hcolv v0 hv0U), Fin.ext ((hcolv a (hp1U a ha')).trans ?_)⟩
        · rw [ha']
          simp [hv0, hp0, hp1, Fin.ext_iff]
        · rw [ha']
      · obtain ⟨-, h3, h4, -, h5, h6⟩ := mem_filter.1 hp
        have h7 : p.1 = v0 := h0uniq _ (by rw [← hcolv _ h3, h5])
        refine ⟨p.2, mem_filter.2 ⟨mem_univ _, Fin.ext ?_⟩, Prod.ext h7.symm rfl⟩
        rw [← hcolv _ h4, h6]
    rw [h2, hfib, h1]
  have hle : mPrime G k ≤ m := (mPrime_le_between hk hχ hUi hcol hi01).trans hbet.le
  refine ⟨hχ, le_antisymm hle ?_, U, hUi, hUc, hχU, col, hcol, i0, i1, hi01, hbet⟩
  -- lower bound for `m'`
  have hne : {c | ∃ U : Finset (Σ i : Fin k, Fin (partSize k m u i)), G.IsIndepSet U ∧
      ∃ Z : Finset (Sym2 (Σ i : Fin k, Fin (partSize k m u i))), ↑Z ⊆ G.edgeSet ∧
        ((G.deleteEdges (↑Z : Set _)).induce (↑U)ᶜ).chromaticNumber = (k - 2 : ℕ) ∧
          Z.card = c}.Nonempty := by
    by_contra h
    have h0 : mPrime G k = 0 := by
      unfold mPrime
      rw [Set.not_nonempty_iff_eq_empty.1 h, Nat.sInf_empty]
    have := one_le_mPrime (G := G) hk hχ
    omega
  obtain ⟨U', hU', Z, hZ, hc, hcard⟩ := Nat.sInf_mem hne
  refine le_trans ?_ (le_of_eq (show Z.card = mPrime G k by unfold mPrime; exact hcard))
  have hcolZ : ((G.deleteEdges (↑Z : Set _)).induce (↑U')ᶜ).Colorable (k - 2) := by
    rw [← SimpleGraph.chromaticNumber_le_iff_colorable, hc]
  obtain ⟨C⟩ := hcolZ
  let cl : (Σ i : Fin k, Fin (partSize k m u i)) → Fin (k - 2) := fun a =>
    if h : a ∈ U' then ⟨0, by omega⟩ else C ⟨a, by simpa using h⟩
  have mono : ∀ a b, a ∉ U' → b ∉ U' → a.1 ≠ b.1 → cl a = cl b → s(a, b) ∈ Z := by
    intro a b ha hb hab h
    by_contra hz
    have hadj' : ((G.deleteEdges (↑Z : Set _)).induce (↑U')ᶜ).Adj ⟨a, by simpa using ha⟩
        ⟨b, by simpa using hb⟩ := by
      simp [(hadj a b).2 hab, hz]
    simp only [cl, dite_eq_right ha, dite_eq_right hb] at h
    exact C.valid hadj' h
  have indep : ∀ a ∈ U', ∀ b ∈ U', a.1 = b.1 := by
    intro a ha b hb
    by_contra h
    exact hU' ha hb (fun e => h (e ▸ rfl)) ((hadj _ _).2 h)
  by_cases hcase : ∀ a ∈ U', a.1.val = 0
  · -- `m` disjoint copies of `K_{k-1}`
    let w : Fin m → Fin (k - 1) → Σ i : Fin k, Fin (partSize k m u i) := fun t j =>
      ⟨⟨j.val + 1, by omega⟩, ⟨t.val, lt_of_lt_of_le t.isLt (hsize _ (Nat.succ_ne_zero _))⟩⟩
    have hwU : ∀ t j, w t j ∉ U' := fun t j h => Nat.succ_ne_zero _ (hcase _ h)
    have h1 : ∀ t, ∃ j1 j2 : Fin (k - 1), j1 ≠ j2 ∧ s(w t j1, w t j2) ∈ Z := by
      intro t
      obtain ⟨j1, j2, hj, h⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun j => cl (w t j))
        (by simp; omega)
      refine ⟨j1, j2, hj, mono _ _ (hwU _ _) (hwU _ _) (fun e => hj ?_) h⟩
      exact Fin.ext (Nat.succ_injective (Fin.val_eq_of_eq e))
    choose j1 j2 hj hz using h1
    have h2 : (univ.image fun t => s(w t (j1 t), w t (j2 t))).card = m := by
      rw [card_image_of_injective, card_univ, Fintype.card_fin]
      intro a b h
      have hv : ∀ x : Σ i : Fin k, Fin (partSize k m u i), x ∈ s(w a (j1 a), w a (j2 a)) →
          x.2.val = a.val := fun x hx => by
        rcases Sym2.mem_iff.1 hx with rfl | rfl <;> rfl
      have hb : w b (j1 b) ∈ s(w a (j1 a), w a (j2 a)) := by
        rw [show s(w a (j1 a), w a (j2 a)) = s(w b (j1 b), w b (j2 b)) from h]
        exact Sym2.mem_mk_left _ _
      exact Fin.ext (hv _ hb).symm
    refine h2.ge.trans ?_
    exact card_le_card fun z h => by
      obtain ⟨t, -, rfl⟩ := mem_image.1 h
      exact hz t
  · push Not at hcase
    obtain ⟨x, hx, hx0⟩ := hcase
    set p := x.1 with hp
    have hv0U' : v0 ∉ U' := fun h => by
      have := Fin.val_eq_of_eq (indep _ h _ hx)
      exact hx0 this.symm
    set J := (univ.erase p0).erase p with hJ
    have hJc : J.card = k - 2 := by
      have hpp : p ∈ univ.erase p0 := mem_erase.2
        ⟨fun h => hx0 (by rw [h]), mem_univ _⟩
      rw [hJ, card_erase_of_mem hpp, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      omega
    have hJU : ∀ a : Σ i : Fin k, Fin (partSize k m u i), a.1 ∈ J → a ∉ U' := by
      intro a ha h
      rw [hJ, mem_erase] at ha
      exact ha.1 (indep _ h _ hx)
    have hJ0 : ∀ i ∈ J, i ≠ p0 := fun i hi => (mem_erase.1 (mem_erase.1 hi).2).1
    set T := univ.filter fun a : Σ i : Fin k, Fin (partSize k m u i) =>
      a.1 ∈ J ∧ cl a = cl v0 with hT
    set Z1 := T.image fun a => s(v0, a) with hZ1
    have hZ1c : Z1.card = T.card :=
      card_image_of_injective _ fun a b h => Sym2.congr_right.1 h
    have hZ1s : Z1 ⊆ Z := by
      intro z hz
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hz
      obtain ⟨-, haJ, hac⟩ := mem_filter.1 ha
      exact mono _ _ hv0U' (hJU _ haJ) (fun h => hJ0 _ haJ h.symm) hac.symm
    have hfree : ∀ i ∈ J, ∃ h : Fin (m - T.card) → Fin (partSize k m u i),
        Function.Injective h ∧ ∀ l, cl ⟨i, h l⟩ ≠ cl v0 := by
      intro i hi
      set F := univ.filter fun y : Fin (partSize k m u i) => cl ⟨i, y⟩ ≠ cl v0 with hF
      have h1 : m - T.card ≤ F.card := by
        have h2 := card_filter_add_card_filter_not (s := univ)
          (fun y : Fin (partSize k m u i) => cl ⟨i, y⟩ ≠ cl v0)
        rw [card_univ, Fintype.card_fin, ← hF] at h2
        have h3 : (univ.filter fun y : Fin (partSize k m u i) => ¬cl ⟨i, y⟩ ≠ cl v0).card
            ≤ T.card := by
          refine card_le_card_of_injOn (fun y => ⟨i, y⟩) (fun y hy => ?_)
            fun a _ b _ h => eq_of_heq (Sigma.mk.inj_iff.1 h).2
          rw [mem_coe, mem_filter] at hy
          exact mem_filter.2 ⟨mem_univ _, hi, not_not.1 hy.2⟩
        have h4 := hsize i fun h => hJ0 i hi (Fin.ext h)
        omega
      obtain ⟨emb⟩ : Nonempty (Fin (m - T.card) ↪ F) :=
        Function.Embedding.nonempty_of_card_le (by simpa using h1)
      exact ⟨fun l => (emb l).1, fun a b h => emb.injective (Subtype.ext h),
        fun l => (mem_filter.1 (emb l).2).2⟩
    have hfree' : ∀ i, ∃ h : Fin (m - T.card) → Fin (partSize k m u i),
        i ∈ J → Function.Injective h ∧ ∀ l, cl ⟨i, h l⟩ ≠ cl v0 := by
      intro i
      by_cases hi : i ∈ J
      · obtain ⟨h, hh⟩ := hfree i hi
        exact ⟨h, fun _ => hh⟩
      · exact ⟨fun _ => ⟨0, hpos i⟩, fun h => absurd h hi⟩
    choose h hh using hfree'
    have hinj := fun i hi => (hh i hi).1
    have hne' := fun i hi => (hh i hi).2
    have h1 : ∀ l : Fin (m - T.card), ∃ i1 ∈ J, ∃ i2 ∈ J, i1 ≠ i2 ∧
        s((⟨i1, h i1 l⟩ : Σ i : Fin k, Fin (partSize k m u i)), ⟨i2, h i2 l⟩) ∈ Z := by
      intro l
      have hlt : ((univ : Finset (Fin (k - 2))).erase (cl v0)).card < J.card := by
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hJc]
        omega
      obtain ⟨i1, hi1, i2, hi2, hne12, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt
        (f := fun i => cl ⟨i, h i l⟩) fun i hi => mem_erase.2 ⟨hne' i hi l, mem_univ _⟩
      exact ⟨i1, hi1, i2, hi2, hne12,
        mono _ _ (hJU ⟨i1, _⟩ hi1) (hJU ⟨i2, _⟩ hi2) hne12 he⟩
    choose a ha b hb hab hz using h1
    set Z2 := univ.image fun l => s((⟨a l, h (a l) l⟩ : Σ i : Fin k, Fin (partSize k m u i)),
      ⟨b l, h (b l) l⟩) with hZ2
    have hZ2c : Z2.card = m - T.card := by
      rw [hZ2, card_image_of_injective, card_univ, Fintype.card_fin]
      intro l l' e
      rcases Sym2.eq_iff.1 e with ⟨e1, -⟩ | ⟨e1, -⟩
      · obtain ⟨e3, e4⟩ := Sigma.mk.inj_iff.1 e1
        rw [← e3] at e4
        exact hinj _ (ha l) (eq_of_heq e4)
      · obtain ⟨e3, e4⟩ := Sigma.mk.inj_iff.1 e1
        rw [← e3] at e4
        exact hinj _ (ha l) (eq_of_heq e4)
    have hdisj : Disjoint Z1 Z2 := by
      rw [disjoint_left]
      intro z h1 h2
      obtain ⟨y, -, rfl⟩ := mem_image.1 h1
      obtain ⟨l, -, e⟩ := mem_image.1 h2
      have : v0 ∈ s((⟨a l, h (a l) l⟩ : Σ i : Fin k, Fin (partSize k m u i)),
          ⟨b l, h (b l) l⟩) := by
        rw [e]; exact Sym2.mem_mk_left _ _
      rcases Sym2.mem_iff.1 this with e' | e'
      · exact hJ0 _ (ha l) (congrArg Sigma.fst e').symm
      · exact hJ0 _ (hb l) (congrArg Sigma.fst e').symm
    have hZ2s : Z2 ⊆ Z := by
      intro z hz'
      obtain ⟨l, -, rfl⟩ := mem_image.1 hz'
      exact hz l
    have := card_le_card (union_subset hZ1s hZ2s)
    rw [card_union_of_disjoint hdisj, hZ1c, hZ2c] at this
    omega

end GtzExpansionMatching
