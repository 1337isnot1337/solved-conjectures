import Conjectures.PolynomialRemovalThresholdsDense.Extension
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.ZMod.Units
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Tactic.FieldSimp

/-!
# Local homomorphisms to `K_{p/q}` and minimum degree

Theorem 2 of the written proof: if `2 < p/q < 3`, `G` has minimum degree at least
`(1 - 2q/p + c) n` and all bounded subgraphs of `G` are homomorphic to `K_{p/q}`, then so is `G`.
-/

namespace PolynomialRemovalThresholdsDense

open SimpleGraph Finset

variable {V : Type*} {p q : ℕ} [NeZero p]

/-! ## Solving the difference constraints -/

/-- The data of the second half of the proof: every vertex `u` has the short arc with first element
`l u` and `len u` elements. -/
structure ArcSystem (G : SimpleGraph V) (p q : ℕ) [NeZero p] (l : V → ZMod p) (len : V → ℕ) :
    Prop where
  pos : ∀ u, 1 ≤ len u
  short : ∀ u, len u ≤ p - 2 * q + 1
  /-- Property (6): any `p + 1` vertices have a common colouring by elements of their arcs. -/
  small : ∀ U : Finset V, U.card ≤ p + 1 → ∃ φ : V → ZMod p, IsPartial G q (U : Set V) φ ∧
    ∀ u ∈ U, ∃ i < len u, φ u = l u + (i : ZMod p)
  /-- Some pair `{x - 1, x}` of consecutive elements lies in none of the arcs. -/
  gap : ∃ x : ZMod p, ∀ u, ¬ ((∃ i < len u, x - 1 = l u + (i : ZMod p)) ∧
    ∃ i < len u, x = l u + (i : ZMod p))

/-- The offset between the arcs of `u` and `w`, in `[0, p)`. -/
def off (l : V → ZMod p) (u w : V) : ℤ := ((l w - l u).val : ℕ)

/-- A chain of forced positions: `x 0 = 0` and `x (i + 1) = x i + q - off (u i) (u (i + 1)) > 0`
along a walk `u` with `k` steps. -/
def IsForcedChain (G : SimpleGraph V) (q : ℕ) (l : V → ZMod p) (k : ℕ) (u : ℕ → V) (x : ℕ → ℤ) : Prop :=
  x 0 = 0 ∧ ∀ i < k, G.Adj (u i) (u (i + 1)) ∧ x (i + 1) = x i + q - off l (u i) (u (i + 1)) ∧
    0 < x (i + 1)

variable {G : SimpleGraph V} {l : V → ZMod p} {len : V → ℕ}

theorem ArcSystem.off_bounds (hA : ArcSystem G p q l len) (hq : 0 < q) (hpq : 2 * q < p)
    (hpq' : p < 3 * q) {u w : V} (h : G.Adj u w) : 0 < off l u w ∧ off l w u = p - off l u w := by
  classical
  obtain ⟨φ, h1, h2⟩ := hA.small {u, w} (card_le_two.trans (by omega))
  obtain ⟨i, hi, hi'⟩ := h2 u (by simp)
  obtain ⟨j, hj, hj'⟩ := h2 w (by simp)
  have h3 := h1 u (by simp) w (by simp) h
  rw [hi', hj'] at h3
  have hu := hA.short u
  have hw := hA.short w
  have h4 := (offset_bounds hq hpq (by omega) (by omega) h3).1
  have h5 : 0 < (l w - l u).val := by omega
  have h6 := ZMod.val_lt (l w - l u)
  refine ⟨by unfold off; exact_mod_cast h5, ?_⟩
  unfold off
  rw [offset_symm h5, Nat.cast_sub h6.le]

/-- Positions along a chain stay inside the arcs. -/
theorem ArcSystem.chain_le (hA : ArcSystem G p q l len) (hq : 0 < q) (hpq : 2 * q < p)
    (hpq' : p < 3 * q) (hco : p.Coprime q) (k : ℕ) : ∀ (u : ℕ → V) (x : ℕ → ℤ),
      IsForcedChain G q l k u x → x k < len (u k) := by
  classical
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro u x hc
  have hbelow : ∀ i < k, x i < len (u i) := fun i hi =>
    ih i hi u x ⟨hc.1, fun j hj => hc.2 j (hj.trans hi)⟩
  by_contra hlt
  push Not at hlt
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · have := hA.pos (u 0)
      rw [hc.1] at hlt
      omega
    · exact h
  by_cases hkp : k ≤ p
  · obtain ⟨φ, h1, h2⟩ := hA.small ((range (k + 1)).image u)
      (card_image_le.trans (by rw [card_range]; omega))
    have hmem : ∀ i ≤ k, u i ∈ (range (k + 1)).image u := fun i hi =>
      mem_image.2 ⟨i, mem_range.2 (by omega), rfl⟩
    have key : ∀ i ≤ k, ∃ j < len (u i), φ (u i) = l (u i) + (j : ZMod p) ∧ x i ≤ j := by
      intro i
      induction i with
      | zero =>
        intro hi
        obtain ⟨j, hj, hj'⟩ := h2 _ (hmem 0 hi)
        exact ⟨j, hj, hj', by rw [hc.1]; omega⟩
      | succ i ihi =>
        intro hi
        obtain ⟨j, hj, hj', hxj⟩ := ihi (by omega)
        obtain ⟨j', hj1, hj2⟩ := h2 _ (hmem (i + 1) hi)
        refine ⟨j', hj1, hj2, ?_⟩
        obtain ⟨ha, hx, -⟩ := hc.2 i (by omega)
        have h3 := h1 _ (hmem i (by omega)) _ (hmem (i + 1) hi) ha
        have s1 := hA.short (u i)
        have s2 := hA.short (u (i + 1))
        rw [hj', hj2, arc_adj_iff hq hpq hpq' (by omega) (by omega)] at h3
        rw [hx]
        unfold off
        omega
    obtain ⟨j, hj, -, hxj⟩ := key k le_rfl
    omega
  · push Not at hkp
    have hz : ∀ i ≤ k, l (u i) + ((x i : ℤ) : ZMod p) = l (u 0) + i * q := by
      intro i
      induction i with
      | zero => intro _; simp [hc.1]
      | succ i ihi =>
        intro hi
        obtain ⟨-, hx, -⟩ := hc.2 i (by omega)
        have h3 := ihi (by omega)
        rw [hx]
        unfold off
        push_cast
        rw [ZMod.natCast_zmod_val]
        linear_combination h3
    obtain ⟨y, hy⟩ := hA.gap
    have hunit : (q : ZMod p) * (q : ZMod p)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one q hco.symm
    obtain ⟨i, hi1, hi2, hi3⟩ : ∃ i : ℕ, 1 ≤ i ∧ i ≤ p ∧ (i : ZMod p) = (y - l (u 0)) * (q : ZMod p)⁻¹ := by
      set z := (y - l (u 0)) * (q : ZMod p)⁻¹
      by_cases h0 : z = 0
      · exact ⟨p, by omega, le_rfl, by rw [h0, ZMod.natCast_self]⟩
      · exact ⟨z.val, Nat.pos_of_ne_zero fun h => h0 ((ZMod.val_eq_zero _).1 h),
          (ZMod.val_lt z).le, ZMod.natCast_zmod_val z⟩
    have h4 := hz i (by omega)
    have h5 : l (u 0) + i * q = y := by
      rw [hi3]; linear_combination (y - l (u 0)) * hunit
    rw [h5] at h4
    have h6 : 0 < x i := by
      have := (hc.2 (i - 1) (by omega)).2.2
      rwa [Nat.sub_add_cancel hi1] at this
    have h7 := hbelow i (by omega)
    refine hy (u i) ⟨⟨(x i).toNat - 1, by omega, ?_⟩, (x i).toNat, by omega, ?_⟩
    · have : (((x i).toNat - 1 : ℕ) : ZMod p) = ((x i - 1 : ℤ) : ZMod p) := by
        have e : (((x i).toNat - 1 : ℕ) : ℤ) = x i - 1 := by omega
        rw [← e]; simp
      rw [this, ← h4]; push_cast; ring
    · have : (((x i).toNat : ℕ) : ZMod p) = ((x i : ℤ) : ZMod p) := by
        have e : (((x i).toNat : ℕ) : ℤ) = x i := by omega
        rw [← Int.cast_natCast, e]
      rw [this, h4]

/-- An arc system gives a homomorphism to `K_{p/q}`. -/
theorem ArcSystem.exists_hom (hA : ArcSystem G p q l len) (hq : 0 < q) (hpq : 2 * q < p)
    (hpq' : p < 3 * q) (hco : p.Coprime q) : Nonempty (G →g circularClique p q) := by
  have hmax : ∀ w, ∃ z : ℤ, (∃ k u x, IsForcedChain G q l k u x ∧ u k = w ∧ x k = z) ∧
      ∀ z', (∃ k u x, IsForcedChain G q l k u x ∧ u k = w ∧ x k = z') → z' ≤ z := by
    intro w
    refine Int.exists_greatest_of_bdd ⟨len w, ?_⟩
      ⟨0, 0, fun _ => w, fun _ => 0, ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩, rfl, rfl⟩
    rintro z ⟨k, u, x, hc, rfl, rfl⟩
    exact (hA.chain_le hq hpq hpq' hco k u x hc).le
  choose X hX1 hX2 using hmax
  have h0 : ∀ w, 0 ≤ X w := fun w => hX2 w 0
    ⟨0, fun _ => w, fun _ => 0, ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩, rfl, rfl⟩
  have hlt : ∀ w, X w < len w := by
    intro w
    obtain ⟨k, u, x, hc, h1, h2⟩ := hX1 w
    have h3 := hA.chain_le hq hpq hpq' hco k u x hc
    rwa [h1, h2] at h3
  have hstep : ∀ u w, G.Adj u w → X u + q - off l u w ≤ X w := by
    intro u w huw
    by_cases hneg : X u + q - off l u w ≤ 0
    · exact hneg.trans (h0 w)
    obtain ⟨k, v, x, hc, h1, h2⟩ := hX1 u
    refine hX2 w _ ⟨k + 1, fun i => if i ≤ k then v i else w,
      fun i => if i ≤ k then x i else X u + q - off l u w, ⟨by simpa using hc.1, fun i hi => ?_⟩,
      by simp, by simp⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · have := hc.2 i h
      simpa [h.le, Nat.succ_le_of_lt h] using this
    · simp only [le_refl, ite_true, Nat.not_succ_le_self, ite_false, h1, h2]
      exact ⟨huw, trivial, not_le.1 hneg⟩
  refine ⟨⟨fun u => l u + ((X u).toNat : ZMod p), fun {u w} huw => ?_⟩⟩
  have s1 := hA.short u
  have s2 := hA.short w
  have a1 := hlt u
  have a2 := hlt w
  have b1 := h0 u
  have b2 := h0 w
  rw [arc_adj_iff hq hpq hpq' (by omega) (by omega)]
  have c1 := hstep u w huw
  have c2 := hstep w u huw.symm
  rw [(hA.off_bounds hq hpq hpq' huw).2] at c2
  unfold off at c1 c2
  omega

/-! ## Constructing the arcs -/

variable [Fintype V]

open Classical in
/-- The set `Y(u)`: the colours that lie in `I(v)` for all but at most `η n` neighbours `v` of
`u`. -/
def goodColours (G : SimpleGraph V) (q : ℕ) (η : ℝ) (S : Set V) (φ : V → ZMod p) (u : V) :
    Set (ZMod p) :=
  {x | ((univ.filter fun v => G.Adj u v ∧ x ∉ nbrHull G q S φ v).card : ℝ) ≤
    η * Fintype.card V}

open Classical in
theorem card_not_goodColours_le {η : ℝ} (hη : 0 ≤ η) {S : Set V} {φ : V → ZMod p} (u : V) :
    ((univ.filter fun v => G.Adj u v ∧
      ¬ hull q (goodColours G q η S φ u) ⊆ nbrHull G q S φ v).card : ℝ) ≤
        p * (η * Fintype.card V) := by
  have h1 : (univ.filter fun v => G.Adj u v ∧
      ¬ hull q (goodColours G q η S φ u) ⊆ nbrHull G q S φ v) ⊆
      (univ.filter fun x : ZMod p => x ∈ goodColours G q η S φ u).biUnion fun x =>
        univ.filter fun v => G.Adj u v ∧ x ∉ nbrHull G q S φ v := by
    intro v hv
    obtain ⟨-, huv, hv⟩ := mem_filter.1 hv
    have : ¬ goodColours G q η S φ u ⊆ nbrHull G q S φ v := fun h =>
      hv ((hull_mono h).trans (hull_hull_subset _))
    obtain ⟨x, hx, hx'⟩ := Set.not_subset.1 this
    exact mem_biUnion.2 ⟨x, by simpa using hx, by simp [huv, hx']⟩
  have h2 : ((univ.filter fun v => G.Adj u v ∧
      ¬ hull q (goodColours G q η S φ u) ⊆ nbrHull G q S φ v).card : ℝ) ≤
      ∑ x ∈ univ.filter fun x : ZMod p => x ∈ goodColours G q η S φ u,
        ((univ.filter fun v => G.Adj u v ∧ x ∉ nbrHull G q S φ v).card : ℝ) := by
    exact_mod_cast (card_le_card h1).trans card_biUnion_le
  refine h2.trans ((sum_le_card_nsmul _ _ (η * Fintype.card V) fun x hx =>
    (mem_filter.1 hx).2).trans ?_)
  rw [nsmul_eq_mul]
  have h4 := card_le_univ (univ.filter fun x : ZMod p => x ∈ goodColours G q η S φ u)
  rw [ZMod.card] at h4
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 h4) (by positivity)

/-- In a saturated colouring the colours of the further vertices are good. -/
theorem mem_goodColours {η : ℝ} {S : Set V} {φ φ' : V → ZMod p} {U : Finset V}
    (h1 : ∀ v ∈ S, φ' v = φ v)
    (h2 : (potential G q (S ∪ U) φ' : ℝ) < potential G q S φ + η * Fintype.card V) {u : V}
    (hu : u ∈ U) : φ' u ∈ goodColours G q η S φ u := by
  classical
  have h := card_grow_le (G := G) (q := q) (S' := S ∪ U) Set.subset_union_left h1
    (fun v => G.Adj u v ∧ φ' u ∉ nbrHull G q S φ v) fun v hv =>
      ⟨φ' u, subset_hull _ ⟨u, ⟨by simp [hu], hv.1.symm⟩, rfl⟩, hv.2⟩
  have h' : ((univ.filter fun v => G.Adj u v ∧ φ' u ∉ nbrHull G q S φ v).card : ℝ) +
      potential G q S φ ≤ potential G q (S ∪ U) φ' := by exact_mod_cast h
  change ((univ.filter fun v => G.Adj u v ∧ φ' u ∉ nbrHull G q S φ v).card : ℝ) ≤ _
  linarith

open Classical in
/-- Property (5): the hull of `Y(u)` lies in `I(v)` for many vertices `v`. -/
theorem many_hulls {c : ℝ} {S : Set V} {φ : V → ZMod p} {d : ℝ} (hc : 0 ≤ c) (u : V)
    (hd : d ≤ G.degree u) :
    d - c / 2 * Fintype.card V ≤
      ((univ.filter fun v => G.Adj u v ∧
        hull q (goodColours G q (c / (2 * p)) S φ u) ⊆ nbrHull G q S φ v).card : ℝ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have h1 := card_not_goodColours_le (G := G) (q := q) (S := S) (φ := φ) (η := c / (2 * p))
    (by positivity) u
  have h2 : (p : ℝ) * (c / (2 * p) * Fintype.card V) = c / 2 * Fintype.card V := by field_simp
  rw [h2] at h1
  have h3 : (univ.filter fun v => G.Adj u v ∧
      hull q (goodColours G q (c / (2 * p)) S φ u) ⊆ nbrHull G q S φ v).card +
      (univ.filter fun v => G.Adj u v ∧
        ¬ hull q (goodColours G q (c / (2 * p)) S φ u) ⊆ nbrHull G q S φ v).card = G.degree u := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, ← filter_filter, ← filter_filter,
      card_filter_add_card_filter_not]
  have h4 : ((univ.filter fun v => G.Adj u v ∧
      hull q (goodColours G q (c / (2 * p)) S φ u) ⊆ nbrHull G q S φ v).card : ℝ) +
      (univ.filter fun v => G.Adj u v ∧
        ¬ hull q (goodColours G q (c / (2 * p)) S φ u) ⊆ nbrHull G q S φ v).card = G.degree u := by
    exact_mod_cast h3
  linarith

open Classical in
/-- A saturated colouring gives an arc system. -/
theorem exists_arcSystem [Nonempty V] (hq : 0 < q) (hpq : 2 * q < p) (hpq' : p < 3 * q) {c : ℝ}
    (hc : 0 < c) (hd : ∀ u, (1 - 2 * q / p + c) * Fintype.card V ≤ G.degree u) {S : Set V}
    {φ : V → ZMod p} (hE : Extendable G q (extNumber p 1) S φ)
    (hS : Saturated G q (c / (2 * p)) S φ) : ∃ l len, ArcSystem G p q l len := by
  have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hK : 1 ≤ extNumber p 1 := by rw [extNumber]; omega
  have hqp : (2 : ℝ) * q / p < 1 := by rw [div_lt_one hp]; exact_mod_cast hpq
  let Y : V → Set (ZMod p) := goodColours G q (c / (2 * p)) S φ
  have hne : ∀ u, (Y u).Nonempty := by
    intro u
    obtain ⟨φ', h1, -, h3⟩ := hS {u} (by simp)
    exact ⟨φ' u, mem_goodColours h1 h3 (by simp)⟩
  have hY : ∀ u, (comNbr q (Y u)).Nonempty := by
    intro u
    have h1 := many_hulls (q := q) (S := S) (φ := φ) hc.le u (hd u)
    have h2 : (0 : ℝ) < ((univ.filter fun v => G.Adj u v ∧
        hull q (goodColours G q (c / (2 * p)) S φ u) ⊆ nbrHull G q S φ v).card : ℝ) := by
      refine lt_of_lt_of_le ?_ h1
      rw [← sub_mul]
      exact mul_pos (by linarith) hn
    obtain ⟨v, hv⟩ := card_pos.1 (Nat.cast_pos.1 h2)
    obtain ⟨z, hz⟩ := hE.comNbr_nonempty hK v
    exact ⟨z, fun y hy => ((mem_filter.1 hv).2.2 (subset_hull _ hy) z hz).symm⟩
  choose l len h1 h2 h3 using fun u => hull_eq_arc hq hpq hpq' (hne u) (hY u)
  refine ⟨l, len, h1, h2, fun U hU => ?_, ?_⟩
  · obtain ⟨φ', e1, e2, e3⟩ := hS U hU
    obtain ⟨φ'', f1, f2⟩ := e2 ∅ (by simp)
    refine ⟨φ', fun u hu v hv huv => ?_, fun u hu => ?_⟩
    · rw [← f1 u (by simp [mem_coe.1 hu]), ← f1 v (by simp [mem_coe.1 hv])]
      exact f2 u (by simp [mem_coe.1 hu]) v (by simp [mem_coe.1 hv]) huv
    · exact (h3 u _).1 (subset_hull _ (mem_goodColours e1 e3 hu))
  · by_contra hgap
    push Not at hgap
    have hx : ∀ x : ZMod p, (1 - 2 * q / p + c / 2) * Fintype.card V ≤
        ((univ.filter fun v => x - 1 ∈ nbrHull G q S φ v ∧ x ∈ nbrHull G q S φ v).card : ℝ) := by
      intro x
      obtain ⟨u, hu1, hu2⟩ := hgap x
      have h4 := many_hulls (q := q) (S := S) (φ := φ) hc.le u (hd u)
      rw [← sub_mul] at h4
      refine le_trans (le_of_eq (by ring)) (h4.trans ?_)
      have : (univ.filter fun v => G.Adj u v ∧
          hull q (goodColours G q (c / (2 * p)) S φ u) ⊆ nbrHull G q S φ v) ⊆
          univ.filter fun v => x - 1 ∈ nbrHull G q S φ v ∧ x ∈ nbrHull G q S φ v := by
        intro v hv
        have hv' := (mem_filter.1 hv).2.2
        exact mem_filter.2 ⟨mem_univ _, hv' ((h3 u _).2 hu1), hv' ((h3 u _).2 hu2)⟩
      exact_mod_cast card_le_card this
    have hsum : ∑ x : ZMod p,
        (univ.filter fun v => x - 1 ∈ nbrHull G q S φ v ∧ x ∈ nbrHull G q S φ v).card ≤
          (p - 2 * q) * Fintype.card V := by
      simp_rw [card_filter]
      rw [sum_comm]
      simp_rw [← card_filter]
      refine (sum_le_card_nsmul univ _ (p - 2 * q) fun v _ => ?_).trans ?_
      · rw [← Set.ncard_coe_finset]
        refine (Set.ncard_le_ncard (fun x hx => ?_) (Set.toFinite _)).trans
          (card_pairs_le hq hpq (hE.comNbr_nonempty hK v))
        exact (mem_filter.1 (mem_coe.1 hx)).2
      · rw [card_univ, smul_eq_mul, mul_comm]
    have h5 : (p : ℝ) * ((1 - 2 * q / p + c / 2) * Fintype.card V) ≤
        ((p : ℝ) - 2 * q) * Fintype.card V := by
      calc (p : ℝ) * ((1 - 2 * q / p + c / 2) * Fintype.card V)
          = ∑ _x : ZMod p, (1 - 2 * q / p + c / 2) * Fintype.card V := by
            rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
        _ ≤ ∑ x : ZMod p, ((univ.filter fun v => x - 1 ∈ nbrHull G q S φ v ∧
              x ∈ nbrHull G q S φ v).card : ℝ) := sum_le_sum fun x _ => hx x
        _ ≤ (((p - 2 * q) * Fintype.card V : ℕ) : ℝ) := by exact_mod_cast hsum
        _ = _ := by push_cast [Nat.cast_sub hpq.le]; ring
    have h6 : (p : ℝ) * ((1 - 2 * q / p + c / 2) * Fintype.card V) =
        ((p : ℝ) - 2 * q) * Fintype.card V + p * c / 2 * Fintype.card V := by
      field_simp
    have h7 : 0 < (p : ℝ) * c / 2 * Fintype.card V := by positivity
    linarith

/-- **Theorem 2.** Let `p, q` be coprime with `2 < p/q < 3` and let `c > 0`. There is an integer
`K` such that every graph `G` with `n` vertices and minimum degree at least `(1 - 2q/p + c) n`, all
of whose subgraphs with at most `K` vertices are homomorphic to `K_{p/q}`, is homomorphic to
`K_{p/q}`. -/
theorem theorem_2 (p q : ℕ) [NeZero p] (hco : p.Coprime q) (hpq : 2 * q < p) (hpq' : p < 3 * q)
    {c : ℝ} (hc : 0 < c) :
    ∃ K : ℕ, ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (1 - 2 * q / p + c) * Fintype.card V ≤ G.minDegree →
      (∀ S : G.Subgraph, S.verts.ncard ≤ K → Nonempty (S.coe →g circularClique p q)) →
      Nonempty (G →g circularClique p q) := by
  classical
  have hq : 0 < q := by omega
  have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  refine ⟨extNumber p (⌊((p - 2 * q + 1 : ℕ) : ℝ) / (c / (2 * p))⌋₊ + 2), fun V _ G _ hd h => ?_⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨⟨fun v => isEmptyElim v, fun {u} => isEmptyElim u⟩⟩
  obtain ⟨S, φ, hE, hS⟩ := exists_saturated (G := G) hq hpq (η := c / (2 * p)) (by positivity)
    fun U hU => by
      obtain ⟨f⟩ := h ((⊤ : G.Subgraph).induce U) (by simpa [Set.ncard_coe_finset] using hU)
      refine ⟨fun v => if hv : v ∈ U then f ⟨v, by simpa using hv⟩ else 0, fun u hu v hv huv => ?_⟩
      rw [mem_coe] at hu hv
      simp only [hu, hv, dite_true]
      exact f.map_adj (by simpa [hu, hv] using huv)
  obtain ⟨l, len, hA⟩ := exists_arcSystem hq hpq hpq' hc (fun u => by
    refine hd.trans ?_
    have := G.minDegree_le_degree u
    exact_mod_cast (by convert this)) hE hS
  exact hA.exists_hom hq hpq hpq' hco

end PolynomialRemovalThresholdsDense
