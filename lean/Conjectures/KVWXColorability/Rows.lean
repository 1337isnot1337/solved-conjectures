import Conjectures.KVWXColorability.Blocks
import Conjectures.KVWXColorability.Cube
import Conjectures.KVWXColorability.Moments

/-!
# The row construction

For a vertex `i`, a *collection* rooted at `i` is a set of labelled blocks containing `i`, meeting
pairwise only at `i`, with at most `T` other vertices in total. The signed row density is the sum
over collections of `∏ c_B` times the product of the row signs on the root edges and the
background signs on the other edges.
-/

open Finset
open scoped BigOperators

namespace KVWXColorability

variable {n : ℕ}

/-- The edges of a collection. -/
def uni (𝓑 : Finset (Finset (Sym2 (Fin n)))) : Finset (Sym2 (Fin n)) := 𝓑.biUnion id

/-- A collection of blocks rooted at `i` with at most `T` non-root vertices. -/
structure IsColl (T : ℕ) (i : Fin n) (𝓑 : Finset (Finset (Sym2 (Fin n)))) : Prop where
  block : ∀ B ∈ 𝓑, IsBlock B
  root : ∀ B ∈ 𝓑, i ∈ verts B
  inter : ∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, B ≠ B' → verts B ∩ verts B' ⊆ {i}
  size : ∑ B ∈ 𝓑, ((verts B).card - 1) ≤ T

/-- All collections rooted at `i`, including the empty one. -/
noncomputable def colls (T : ℕ) (i : Fin n) : Finset (Finset (Finset (Sym2 (Fin n)))) := by
  classical exact univ.filter (IsColl T i)

lemma mem_colls {T : ℕ} {i : Fin n} {𝓑 : Finset (Finset (Sym2 (Fin n)))} :
    𝓑 ∈ colls T i ↔ IsColl T i 𝓑 := by
  classical simp [colls]

lemma empty_mem_colls (T : ℕ) (i : Fin n) : ∅ ∈ colls T i :=
  mem_colls.2 ⟨by simp, by simp, by simp, by simp⟩

/-- The coefficient `c_B = (-1)^(e+1) 3^e / (v q^(v-1))`. -/
noncomputable def coefB (q : ℕ) (B : Finset (Sym2 (Fin n))) : ℝ :=
  (-1) ^ (B.card + 1) * 3 ^ B.card / ((verts B).card * (q : ℝ) ^ ((verts B).card - 1))

noncomputable def coefC (q : ℕ) (𝓑 : Finset (Finset (Sym2 (Fin n)))) : ℝ := ∏ B ∈ 𝓑, coefB q B

/-- The neighbours of the root. -/
def roots (i : Fin n) (𝓑 : Finset (Finset (Sym2 (Fin n)))) : Finset (Fin n) :=
  univ.filter (fun j => s(i, j) ∈ uni 𝓑)

/-- The edges avoiding the root. -/
def rest (i : Fin n) (𝓑 : Finset (Finset (Sym2 (Fin n)))) : Finset (Sym2 (Fin n)) :=
  (uni 𝓑).filter (fun e => i ∉ e)

/-- The signed row density. -/
noncomputable def rho (q T : ℕ) (i : Fin n) (X : Sym2 (Fin n) → Bool) (z : Fin n → Bool) : ℝ :=
  ∑ 𝓑 ∈ colls T i, coefC q 𝓑 * mono (roots i 𝓑) z * mono (rest i 𝓑) X

lemma IsColl.disjoint {T : ℕ} {i : Fin n} {𝓑 : Finset (Finset (Sym2 (Fin n)))}
    (h : IsColl T i 𝓑) : (𝓑 : Set (Finset (Sym2 (Fin n)))).PairwiseDisjoint id := by
  intro B hB B' hB' hne
  refine disjoint_left.2 fun e he he' => ?_
  have h1 : verts {e} ⊆ {i} := by
    refine (subset_inter (verts_mono (singleton_subset_iff.2 he))
      (verts_mono (singleton_subset_iff.2 he'))).trans (h.inter B hB B' hB' hne)
  have h2 := two_le_card_verts (singleton_nonempty e) (fun x hx => by
    rw [mem_singleton] at hx; rw [hx]; exact (h.block B hB).not_diag e he)
  have h3 := h2.trans (card_le_card h1)
  rw [card_singleton] at h3
  omega

lemma IsColl.card_uni {T : ℕ} {i : Fin n} {𝓑 : Finset (Finset (Sym2 (Fin n)))}
    (h : IsColl T i 𝓑) : (uni 𝓑).card = ∑ B ∈ 𝓑, B.card :=
  card_biUnion h.disjoint

lemma verts_uni (𝓑 : Finset (Finset (Sym2 (Fin n)))) : verts (uni 𝓑) = 𝓑.biUnion verts := by
  ext v
  simp only [uni, mem_verts, mem_biUnion, id]
  exact ⟨fun ⟨e, ⟨B, hB, he⟩, hv⟩ => ⟨B, hB, e, he, hv⟩,
    fun ⟨B, hB, e, he, hv⟩ => ⟨e, ⟨B, hB, he⟩, hv⟩⟩

lemma IsColl.card_erase {T : ℕ} {i : Fin n} {𝓑 : Finset (Finset (Sym2 (Fin n)))}
    (h : IsColl T i 𝓑) :
    ((verts (uni 𝓑)).erase i).card = ∑ B ∈ 𝓑, ((verts B).card - 1) := by
  have h1 : (verts (uni 𝓑)).erase i = 𝓑.biUnion (fun B => (verts B).erase i) := by
    rw [verts_uni]
    ext v
    simp only [mem_erase, mem_biUnion]
    exact ⟨fun ⟨hv, B, hB, hvB⟩ => ⟨B, hB, hv, hvB⟩,
      fun ⟨B, hB, hv, hvB⟩ => ⟨hv, B, hB, hvB⟩⟩
  rw [h1, card_biUnion]
  · exact sum_congr rfl fun B hB => card_erase_of_mem (h.root B hB)
  · intro B hB B' hB' hne
    refine disjoint_left.2 fun v hv hv' => ?_
    obtain ⟨hvi, hvB⟩ := mem_erase.1 hv
    exact hvi (mem_singleton.1 (h.inter B hB B' hB' hne
      (mem_inter.2 ⟨hvB, (mem_erase.1 hv').2⟩)))

lemma IsColl.card_uni_le {T : ℕ} {i : Fin n} {𝓑 : Finset (Finset (Sym2 (Fin n)))}
    (h : IsColl T i 𝓑) : (uni 𝓑).card ≤ (T + 1) ^ 2 := by
  have h1 : (verts (uni 𝓑)).card ≤ T + 1 := by
    have h2 := h.card_erase.trans_le h.size
    have h3 := card_le_card (show verts (uni 𝓑) ⊆ insert i ((verts (uni 𝓑)).erase i) from
      fun v hv => by
        rw [mem_insert, mem_erase]; tauto)
    exact h3.trans ((card_insert_le _ _).trans (by omega))
  have hnd : ∀ e ∈ uni 𝓑, ¬ e.IsDiag := by
    intro e he
    obtain ⟨B, hB, heB⟩ := mem_biUnion.1 he
    exact (h.block B hB).not_diag e heB
  have h4 := card_le_sq_verts hnd
  have h5 := Nat.pow_le_pow_left h1 2
  omega

lemma IsColl.roots_nonempty {T : ℕ} {i : Fin n} {𝓑 : Finset (Finset (Sym2 (Fin n)))}
    (h : IsColl T i 𝓑) (hne : 𝓑.Nonempty) : (roots i 𝓑).Nonempty := by
  obtain ⟨B, hB⟩ := hne
  have hb := h.block B hB
  obtain ⟨w, hw, hwi⟩ := exists_mem_ne (Nat.lt_of_succ_le hb.two_le) i
  obtain ⟨p⟩ := hb.conn i (h.root B hB) w hw
  cases p with
  | nil => exact absurd rfl hwi
  | @cons _ c _ hadj p =>
    rw [SimpleGraph.fromEdgeSet_adj] at hadj
    exact ⟨c, mem_filter.2 ⟨mem_univ _, mem_biUnion.2 ⟨B, hB, mem_coe.1 hadj.1⟩⟩⟩

/-- A collection is determined by the union of its edges. -/
lemma IsColl.subset_of_uni_eq {T : ℕ} {i : Fin n} {𝓑 𝓑' : Finset (Finset (Sym2 (Fin n)))}
    (h : IsColl T i 𝓑) (h' : IsColl T i 𝓑') (hu : uni 𝓑 = uni 𝓑') : 𝓑 ⊆ 𝓑' := by
  have key : ∀ (C C' : Finset (Finset (Sym2 (Fin n)))), IsColl T i C → IsColl T i C' →
      uni C = uni C' → ∀ B ∈ C, ∀ B' ∈ C', ∀ w ≠ i, w ∈ verts B → w ∈ verts B' → B ⊆ B' := by
    intro C C' hC hC' hu B hB B' hB' w hwi hw hw'
    have hb := hC.block B hB
    -- every edge of `C` at a non-root vertex of `B'` lies in `B'`
    have hedge : ∀ e ∈ uni C, ∀ a ∈ e, a ≠ i → a ∈ verts B' → e ∈ B' := by
      intro e he a ha hai haB'
      rw [hu] at he
      obtain ⟨B'', hB'', heB''⟩ := mem_biUnion.1 he
      by_cases hBB : B'' = B'
      · exact hBB ▸ heB''
      exact absurd (mem_singleton.1 (hC'.inter B'' hB'' B' hB' hBB
        (mem_inter.2 ⟨mem_verts.2 ⟨e, heB'', ha⟩, haB'⟩))) hai
    have hreach : ∀ a b, (SimpleGraph.fromEdgeSet
        ((B.filter (fun e => i ∉ e)) : Set (Sym2 (Fin n)))).Reachable a b →
        a ∈ verts B' → a ≠ i → b ∈ verts B' := by
      intro a b ⟨p⟩
      induction p with
      | nil => exact fun h _ => h
      | @cons a c b hadj p ih =>
        intro ha hai
        rw [SimpleGraph.fromEdgeSet_adj] at hadj
        obtain ⟨heB, hie⟩ := mem_filter.1 (mem_coe.1 hadj.1)
        have heC : s(a, c) ∈ uni C := mem_biUnion.2 ⟨B, hB, heB⟩
        have heB' := hedge _ heC a (Sym2.mem_mk_left _ _) hai ha
        refine ih (mem_verts.2 ⟨_, heB', Sym2.mem_mk_right _ _⟩) (fun hc => hie ?_)
        rw [← hc]; exact Sym2.mem_mk_right _ _
    intro e he
    obtain ⟨y, hye, hyi⟩ : ∃ y ∈ e, y ≠ i := by
      have hd := hb.not_diag e he
      induction e using Sym2.ind with
      | _ a b =>
        by_cases ha : a = i
        · exact ⟨b, Sym2.mem_mk_right _ _, fun hbi => hd (by rw [Sym2.mk_isDiag_iff, ha, hbi])⟩
        · exact ⟨a, Sym2.mem_mk_left _ _, ha⟩
    have hyB : y ∈ verts B := mem_verts.2 ⟨e, he, hye⟩
    have hyB' := hreach w y (hb.conn_del i w (mem_erase.2 ⟨hwi, hw⟩) y
      (mem_erase.2 ⟨hyi, hyB⟩)) hw' hwi
    exact hedge e (mem_biUnion.2 ⟨B, hB, he⟩) y hye hyi hyB'
  intro B hB
  obtain ⟨w, hw, hwi⟩ := exists_mem_ne (Nat.lt_of_succ_le (h.block B hB).two_le) i
  have : w ∈ verts (uni 𝓑') := by
    rw [← hu, verts_uni]; exact mem_biUnion.2 ⟨B, hB, hw⟩
  rw [verts_uni] at this
  obtain ⟨B', hB', hw'⟩ := mem_biUnion.1 this
  have h1 := key 𝓑 𝓑' h h' hu B hB B' hB' w hwi hw hw'
  have h2 := key 𝓑' 𝓑 h' h hu.symm B' hB' B hB w hwi hw' hw
  exact (Subset.antisymm h1 h2) ▸ hB'

lemma uni_injOn (T : ℕ) (i : Fin n) :
    Set.InjOn uni (↑(colls T i) : Set (Finset (Finset (Sym2 (Fin n))))) := by
  intro 𝓑 h 𝓑' h' hu
  rw [mem_coe, mem_colls] at h h'
  exact Subset.antisymm (h.subset_of_uni_eq h' hu) (h'.subset_of_uni_eq h hu.symm)

/-- The joint monomial in the background and row variables. -/
def jmono (i : Fin n) (𝓑 : Finset (Finset (Sym2 (Fin n)))) : Finset (Sym2 (Fin n) ⊕ Fin n) :=
  (rest i 𝓑).disjSum (roots i 𝓑)

lemma mono_jmono (i : Fin n) (𝓑 : Finset (Finset (Sym2 (Fin n))))
    (y : Sym2 (Fin n) ⊕ Fin n → Bool) :
    mono (jmono i 𝓑) y
      = mono (rest i 𝓑) (y ∘ Sum.inl) * mono (roots i 𝓑) (y ∘ Sum.inr) := by
  rw [mono, jmono, prod_disjSum]
  rfl

lemma uni_eq (i : Fin n) (𝓑 : Finset (Finset (Sym2 (Fin n)))) :
    uni 𝓑 = rest i 𝓑 ∪ (roots i 𝓑).image (fun j => s(i, j)) := by
  ext e
  simp only [rest, roots, mem_union, mem_filter, mem_image, mem_univ, true_and]
  constructor
  · intro he
    by_cases h : i ∈ e
    · obtain ⟨j, rfl⟩ := Sym2.mem_iff_exists.1 h
      exact Or.inr ⟨j, he, rfl⟩
    · exact Or.inl ⟨he, h⟩
  · rintro (⟨h, _⟩ | ⟨j, h, rfl⟩) <;> exact h

lemma jmono_injOn (T : ℕ) (i : Fin n) :
    Set.InjOn (jmono i) (↑(colls T i) : Set (Finset (Finset (Sym2 (Fin n))))) := by
  intro 𝓑 h 𝓑' h' hj
  refine uni_injOn T i h h' ?_
  have h1 : rest i 𝓑 = rest i 𝓑' := by
    have := congrArg Finset.toLeft hj
    simpa [jmono] using this
  have h2 : roots i 𝓑 = roots i 𝓑' := by
    have := congrArg Finset.toRight hj
    simpa [jmono] using this
  rw [uni_eq i 𝓑, uni_eq i 𝓑', h1, h2]

lemma card_jmono_le {T : ℕ} {i : Fin n} {𝓑 : Finset (Finset (Sym2 (Fin n)))}
    (h : IsColl T i 𝓑) : (jmono i 𝓑).card ≤ (T + 1) ^ 2 := by
  refine le_trans ?_ h.card_uni_le
  have h1 : (roots i 𝓑).card = ((roots i 𝓑).image (fun j => s(i, j))).card :=
    (card_image_of_injective _ (fun a b hab => Sym2.congr_right.1 hab)).symm
  rw [jmono, card_disjSum, h1, ← card_union_of_disjoint, ← uni_eq]
  refine disjoint_left.2 fun e he he' => ?_
  obtain ⟨j, _, rfl⟩ := mem_image.1 he'
  exact (mem_filter.1 he).2 (Sym2.mem_mk_left _ _)

lemma abs_coefC_le {T q : ℕ} (hq : 1 ≤ q) {i : Fin n} {𝓑 : Finset (Finset (Sym2 (Fin n)))}
    (h : IsColl T i 𝓑) :
    |coefC q 𝓑| ≤ 3 ^ (T + 1) ^ 2 / (q : ℝ) ^ ((verts (uni 𝓑)).erase i).card := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : ∀ B ∈ 𝓑, |coefB q B| ≤ 3 ^ B.card / (q : ℝ) ^ ((verts B).card - 1) := by
    intro B hB
    have h2 := (h.block B hB).two_le
    have h3 : (1 : ℝ) ≤ (verts B).card := by exact_mod_cast (show 1 ≤ (verts B).card by omega)
    rw [coefB, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 ^ B.card),
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_mul_of_one_le_left (by positivity) h3)
  rw [coefC, abs_prod]
  refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) h1).trans ?_
  rw [prod_div_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, ← h.card_erase, ← h.card_uni]
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h.card_uni_le)
    (by positivity)

/-- A crude polynomial bound on the signed row density. -/
lemma abs_rho_le (q T : ℕ) (hq : 1 ≤ q) (hn : 1 ≤ n) (i : Fin n) (X : Sym2 (Fin n) → Bool)
    (z : Fin n → Bool) : |rho q T i X z| ≤ (6 * (n : ℝ) ^ 2) ^ (T + 1) ^ 2 := by
  classical
  set M := (T + 1) ^ 2 with hM
  have h1 : ∀ 𝓑 ∈ colls T i,
      |coefC q 𝓑 * mono (roots i 𝓑) z * mono (rest i 𝓑) X| ≤ 3 ^ M := by
    intro 𝓑 h
    rw [mem_colls] at h
    rw [abs_mul, abs_mul, abs_mono, abs_mono, mul_one, mul_one]
    refine (abs_coefC_le hq h).trans (div_le_self (by positivity) (one_le_pow₀ ?_))
    exact_mod_cast hq
  have h2 : (colls T i).card ≤ (2 * n ^ 2) ^ M := by
    set E : Finset (Sym2 (Fin n)) := univ with hE
    have h3 : (colls T i).card ≤ (E.powerset.filter (fun A => A.card ≤ M)).card := by
      refine card_le_card_of_injOn uni (fun 𝓑 h => ?_) (uni_injOn T i)
      rw [mem_coe, mem_colls] at h
      rw [mem_coe, mem_filter, mem_powerset]
      exact ⟨subset_univ _, h.card_uni_le⟩
    refine h3.trans ((card_powerset_le_pow E M).trans (Nat.pow_le_pow_left ?_ _))
    have h4 : E.card ≤ n * n := by
      have : E ⊆ (univ : Finset (Fin n × Fin n)).image Sym2.mk.uncurry := by
        intro e _
        induction e using Sym2.ind with
        | _ a b => exact mem_image.2 ⟨(a, b), mem_univ _, rfl⟩
      refine (card_le_card this).trans (card_image_le.trans_eq ?_)
      rw [card_univ, Fintype.card_prod, Fintype.card_fin]
    have h5 : 1 ≤ n * n := Nat.mul_le_mul hn hn
    rw [sq]; omega
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h1).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  have h6 : ((colls T i).card : ℝ) ≤ (2 * (n : ℝ) ^ 2) ^ M := by exact_mod_cast h2
  refine (mul_le_mul_of_nonneg_right h6 (by positivity)).trans_eq ?_
  rw [← mul_pow]
  congr 1; ring

/-- The number of collections with `r` non-root vertices. -/
lemma card_colls_erase_le (T : ℕ) (i : Fin n) (r : ℕ) (hr : r ≤ T) :
    ((colls T i).filter (fun 𝓑 => ((verts (uni 𝓑)).erase i).card = r)).card
      ≤ n ^ r * 2 ^ (T + 1) ^ 2 := by
  classical
  set D := (powersetCard r (univ : Finset (Fin n))).biUnion
    (fun R => (allPairs (insert i R)).powerset) with hD
  have h1 : ((colls T i).filter (fun 𝓑 => ((verts (uni 𝓑)).erase i).card = r)).card ≤ D.card := by
    refine card_le_card_of_injOn uni (fun 𝓑 h => ?_)
      ((uni_injOn T i).mono (coe_subset.2 (filter_subset _ _)))
    rw [mem_coe, mem_filter, mem_colls] at h
    refine mem_biUnion.2 ⟨(verts (uni 𝓑)).erase i, mem_powersetCard.2 ⟨subset_univ _, h.2⟩, ?_⟩
    refine mem_powerset.2 fun e he => mem_allPairs.2 ⟨?_, fun v hv => ?_⟩
    · obtain ⟨B, hB, heB⟩ := mem_biUnion.1 he
      exact (h.1.block B hB).not_diag e heB
    · rw [mem_insert, mem_erase]
      by_cases hvi : v = i
      · exact Or.inl hvi
      · exact Or.inr ⟨hvi, mem_verts.2 ⟨e, he, hv⟩⟩
  refine h1.trans (card_biUnion_le.trans ?_)
  have h2 : ∀ R ∈ powersetCard r (univ : Finset (Fin n)),
      (allPairs (insert i R)).powerset.card ≤ 2 ^ (T + 1) ^ 2 := by
    intro R hR
    rw [mem_powersetCard] at hR
    rw [card_powerset, card_allPairs]
    refine Nat.pow_le_pow_right two_pos ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left ?_ _))
    exact (card_insert_le _ _).trans (by omega)
  refine (sum_le_sum h2).trans ?_
  rw [sum_const, smul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)

/-- The squared norm of the nonconstant part of a row. -/
lemma sum_coefC_sq_le (T q : ℕ) (hq : 1 ≤ q) (hnq : n ≤ q ^ 2) (i : Fin n) :
    ∑ 𝓑 ∈ (colls T i).erase ∅, coefC q 𝓑 ^ 2
      ≤ T * 18 ^ (T + 1) ^ 2 * (n / (q : ℝ) ^ 2) := by
  classical
  set M := (T + 1) ^ 2 with hM
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set x : ℝ := n / (q : ℝ) ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one (by positivity)]; exact_mod_cast hnq
  set key : Finset (Finset (Sym2 (Fin n))) → ℕ := fun 𝓑 => ((verts (uni 𝓑)).erase i).card
    with hkey
  have hmaps : ∀ 𝓑 ∈ (colls T i).erase ∅, key 𝓑 ∈ Icc 1 T := by
    intro 𝓑 h
    obtain ⟨hne, h⟩ := mem_erase.1 h
    rw [mem_colls] at h
    refine mem_Icc.2 ⟨?_, h.card_erase.trans_le h.size⟩
    obtain ⟨B, hB⟩ := nonempty_iff_ne_empty.2 hne
    have h2 := (h.block B hB).two_le
    have h3 : (verts B).card - 1 ≤ ∑ B ∈ 𝓑, ((verts B).card - 1) :=
      single_le_sum (f := fun B => (verts B).card - 1) (fun _ _ => Nat.zero_le _) hB
    rw [← h.card_erase] at h3
    simp only [hkey]; omega
  have hfib : ∀ r ∈ Icc 1 T,
      ∑ 𝓑 ∈ ((colls T i).erase ∅).filter (fun 𝓑 => key 𝓑 = r), coefC q 𝓑 ^ 2
        ≤ 18 ^ M * x := by
    intro r hr
    rw [mem_Icc] at hr
    have h1 : ∀ 𝓑 ∈ ((colls T i).erase ∅).filter (fun 𝓑 => key 𝓑 = r),
        coefC q 𝓑 ^ 2 ≤ 9 ^ M / ((q : ℝ) ^ 2) ^ r := by
      intro 𝓑 h
      obtain ⟨h, hk⟩ := mem_filter.1 h
      have h' := mem_colls.1 (mem_of_mem_erase h)
      have h2 := abs_coefC_le hq h'
      rw [show ((verts (uni 𝓑)).erase i).card = r from hk] at h2
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans_eq ?_
      rw [div_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm r 2, mul_comm ((T + 1) ^ 2) 2,
        pow_mul (3 : ℝ), ← hM]
      norm_num
    refine (sum_le_sum h1).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have h3 : (((colls T i).erase ∅).filter (fun 𝓑 => key 𝓑 = r)).card ≤ n ^ r * 2 ^ M :=
      (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans
        (card_colls_erase_le T i r hr.2)
    have h4 : (((((colls T i).erase ∅).filter (fun 𝓑 => key 𝓑 = r)).card : ℕ) : ℝ)
        ≤ (n : ℝ) ^ r * 2 ^ M := by exact_mod_cast h3
    refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans ?_
    have h5 : (n : ℝ) ^ r * 2 ^ M * (9 ^ M / ((q : ℝ) ^ 2) ^ r) = 18 ^ M * x ^ r := by
      rw [hx, div_pow, show (18 : ℝ) = 2 * 9 by norm_num, mul_pow]
      ring
    rw [h5]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (pow_le_pow_of_le_one hx0 hx1 hr.1).trans_eq (pow_one x)
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine (sum_le_sum hfib).trans_eq ?_
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_assoc]

lemma coefC_empty (q : ℕ) : coefC (n := n) q ∅ = 1 := prod_empty

lemma roots_empty (i : Fin n) : roots i ∅ = ∅ := by
  simp [roots, uni]

lemma rest_empty (i : Fin n) : rest i ∅ = ∅ := by
  simp [rest, uni]

lemma rho_eq (q T : ℕ) (i : Fin n) (X : Sym2 (Fin n) → Bool) (z : Fin n → Bool) :
    rho q T i X z = 1 + ∑ 𝓑 ∈ (colls T i).erase ∅,
      coefC q 𝓑 * mono (roots i 𝓑) z * mono (rest i 𝓑) X := by
  rw [rho, ← add_sum_erase _ _ (empty_mem_colls T i), coefC_empty, roots_empty, rest_empty]
  simp [mono]

/-- Integrating a row against a monomial keeps the collections with exactly these neighbours. -/
lemma expect_rho_mono (q T : ℕ) (i : Fin n) (X : Sym2 (Fin n) → Bool) (N : Finset (Fin n)) :
    𝔼 z : Fin n → Bool, rho q T i X z * mono N z
      = ∑ 𝓑 ∈ colls T i, if roots i 𝓑 = N then coefC q 𝓑 * mono (rest i 𝓑) X else 0 := by
  simp only [rho, sum_mul]
  rw [expect_sum_comm]
  refine sum_congr rfl fun 𝓑 _ => ?_
  have : ∀ z : Fin n → Bool, coefC q 𝓑 * mono (roots i 𝓑) z * mono (rest i 𝓑) X * mono N z
      = (coefC q 𝓑 * mono (rest i 𝓑) X) * (mono (roots i 𝓑) z * mono N z) := fun z => by ring
  simp only [this]
  rw [← mul_expect, expect_mono_mul]
  split <;> simp

lemma expect_rho (q T : ℕ) (i : Fin n) (X : Sym2 (Fin n) → Bool) :
    𝔼 z : Fin n → Bool, rho q T i X z = 1 := by
  have h := expect_rho_mono q T i X ∅
  simp only [mono, prod_empty, mul_one] at h
  rw [h, sum_eq_single ∅]
  · rw [ite_eq_left (roots_empty i), coefC_empty, rest_empty, prod_empty, mul_one]
  · intro 𝓑 h𝓑 hne
    refine ite_eq_right (fun h => ?_)
    exact ((mem_colls.1 h𝓑).roots_nonempty (nonempty_iff_ne_empty.2 hne)).ne_empty h
  · exact fun h => absurd (empty_mem_colls T i) h

/-- The negative part of a row. -/
noncomputable def negMass (q T : ℕ) (i : Fin n) (X : Sym2 (Fin n) → Bool) : ℝ :=
  𝔼 z : Fin n → Bool, max (-rho q T i X z) 0

lemma expect_max_rho (q T : ℕ) (i : Fin n) (X : Sym2 (Fin n) → Bool) :
    𝔼 z : Fin n → Bool, max (rho q T i X z) 0 = 1 + negMass q T i X := by
  have h : ∀ z, max (rho q T i X z) 0 = rho q T i X z + max (-rho q T i X z) 0 := by
    intro z
    rcases le_total 0 (rho q T i X z) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), add_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), add_neg_cancel]
  simp only [h]
  rw [expect_add_distrib, expect_rho, negMass]

lemma negMass_nonneg (q T : ℕ) (i : Fin n) (X : Sym2 (Fin n) → Bool) : 0 ≤ negMass q T i X :=
  expect_nonneg fun _ _ => le_max_right _ _

/-- The clipped and normalised row density. -/
noncomputable def rhoHat (q T : ℕ) (i : Fin n) (X : Sym2 (Fin n) → Bool) (z : Fin n → Bool) : ℝ :=
  max (rho q T i X z) 0 / (1 + negMass q T i X)

lemma rhoHat_nonneg (q T : ℕ) (i : Fin n) (X : Sym2 (Fin n) → Bool) (z : Fin n → Bool) :
    0 ≤ rhoHat q T i X z :=
  div_nonneg (le_max_right _ _) (by linarith [negMass_nonneg q T i X])

lemma expect_rhoHat (q T : ℕ) (i : Fin n) (X : Sym2 (Fin n) → Bool) :
    𝔼 z : Fin n → Bool, rhoHat q T i X z = 1 := by
  simp only [rhoHat]
  rw [← expect_div, expect_max_rho,
    div_self (by linarith [negMass_nonneg q T i X])]

lemma expect_abs_sub_le (q T : ℕ) (i : Fin n) (X : Sym2 (Fin n) → Bool) :
    𝔼 z : Fin n → Bool, |rhoHat q T i X z - rho q T i X z| ≤ 2 * negMass q T i X := by
  set d := negMass q T i X with hd
  have hd0 : 0 ≤ d := negMass_nonneg q T i X
  have h : ∀ z, |rhoHat q T i X z - rho q T i X z|
      ≤ rhoHat q T i X z * d + max (-rho q T i X z) 0 := by
    intro z
    have h1 : max (rho q T i X z) 0 = rhoHat q T i X z * (1 + d) := by
      rw [rhoHat, ← hd, div_mul_cancel₀ _ (by linarith : (1 + d) ≠ 0)]
    have h2 : rho q T i X z = max (rho q T i X z) 0 - max (-rho q T i X z) 0 := by
      rcases le_total 0 (rho q T i X z) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub, neg_neg]
    have h3 : rhoHat q T i X z - rho q T i X z
        = max (-rho q T i X z) 0 - rhoHat q T i X z * d := by
      linear_combination -h2 - h1
    rw [h3]
    have h4 := mul_nonneg (rhoHat_nonneg q T i X z) hd0
    have h5 := le_max_right (-rho q T i X z) 0
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine (expect_le_expect fun z _ => h z).trans_eq ?_
  rw [expect_add_distrib, ← expect_mul, expect_rhoHat, ← negMass, ← hd]
  ring

/-- The average negative mass is controlled by a high moment. -/
lemma expect_negMass_le (q T : ℕ) (hq : 1 ≤ q) (hnq : n ≤ q ^ 2) (i : Fin n) (k : ℕ)
    (hk : 1 ≤ k) :
    𝔼 X : Sym2 (Fin n) → Bool, negMass q T i X
      ≤ ((2 * k - 1 : ℝ) ^ (T + 1) ^ 2 * (T * 18 ^ (T + 1) ^ 2 * (n / (q : ℝ) ^ 2))) ^ k := by
  classical
  set M := (T + 1) ^ 2 with hM
  set H : (Sym2 (Fin n) ⊕ Fin n → Bool) → ℝ := fun y =>
    ∑ 𝓑 ∈ (colls T i).erase ∅, coefC q 𝓑 * mono (jmono i 𝓑) y with hH
  have hHρ : ∀ (X : Sym2 (Fin n) → Bool) (z : Fin n → Bool),
      rho q T i X z = 1 + H (Sum.elim X z) := by
    intro X z
    rw [rho_eq]
    congr 1
    refine sum_congr rfl fun 𝓑 _ => ?_
    rw [mono_jmono, Sum.elim_comp_inl, Sum.elim_comp_inr]
    ring
  have h1 : ∀ X z, max (-rho q T i X z) 0 ≤ H (Sum.elim X z) ^ (2 * k) := by
    intro X z
    have h0 : 0 ≤ H (Sum.elim X z) ^ (2 * k) := by rw [pow_mul]; positivity
    refine max_le ?_ h0
    rw [hHρ]
    rcases le_total (-1) (H (Sum.elim X z)) with h | h
    · linarith
    have h2 : 1 ≤ -H (Sum.elim X z) := by linarith
    have h3 : -H (Sum.elim X z) ≤ (-H (Sum.elim X z)) ^ (2 * k) :=
      le_self_pow₀ h2 (by omega)
    rw [(even_two_mul k).neg_pow] at h3
    linarith
  have h2 : 𝔼 X : Sym2 (Fin n) → Bool, negMass q T i X ≤ 𝔼 y, H y ^ (2 * k) := by
    have h3 : 𝔼 y, H y ^ (2 * k)
        = 𝔼 X : Sym2 (Fin n) → Bool, 𝔼 z : Fin n → Bool, H (Sum.elim X z) ^ (2 * k) := by
      rw [← expect_product' univ univ (fun X z => H (Sum.elim X z) ^ (2 * k)),
        univ_product_univ]
      exact Fintype.expect_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _
        (fun y => by simp [Equiv.sumArrowEquivProdArrow, Sum.elim_comp_inl_inr])
    rw [h3]
    exact expect_le_expect fun X _ => expect_le_expect fun z _ => h1 X z
  refine h2.trans ?_
  set S := (colls T i).erase ∅ with hS
  set a : Finset (Sym2 (Fin n) ⊕ Fin n) → ℝ := fun U =>
    ∑ 𝓑 ∈ S.filter (fun 𝓑 => jmono i 𝓑 = U), coefC q 𝓑 with ha
  have hHa : ∀ y, H y = ∑ U ∈ univ.powerset, a U * mono U y := by
    intro y
    rw [powerset_univ, hH]
    dsimp only
    rw [← sum_fiberwise_of_maps_to (t := univ) (g := jmono i) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun U _ => ?_
    rw [ha, sum_mul]
    exact sum_congr rfl fun 𝓑 h => by rw [(mem_filter.1 h).2]
  have hinj : Set.InjOn (jmono i) (↑S : Set (Finset (Finset (Sym2 (Fin n))))) :=
    (jmono_injOn T i).mono (coe_subset.2 (erase_subset _ _))
  have haM : ∀ U, M < U.card → a U = 0 := by
    intro U hU
    change ∑ 𝓑 ∈ S.filter (fun 𝓑 => jmono i 𝓑 = U), coefC q 𝓑 = 0
    refine sum_eq_zero fun 𝓑 h => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 h
    have h3 : 𝓑 ∈ colls T i := (mem_erase.1 h1).2
    have := card_jmono_le (mem_colls.1 h3)
    rw [h2] at this
    exact absurd hU (not_lt.2 this)
  have h4 := hypercontractive k hk univ M a haM
  simp only [← hHa] at h4
  refine h4.trans ?_
  have h5 : ∑ U ∈ univ.powerset, a U ^ 2 = ∑ 𝓑 ∈ S, coefC q 𝓑 ^ 2 := by
    have h6 := expect_sq_sum (α := Sym2 (Fin n) ⊕ Fin n) univ.powerset a id
      (Set.injOn_id _)
    have h7 := expect_sq_sum S (coefC q) (jmono i) hinj
    rw [← h6, ← h7]
    refine expect_congr rfl fun y _ => ?_
    simp only [id]
    rw [← hHa]
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hc0 : (0 : ℝ) ≤ 2 * k - 1 := by linarith
  refine pow_le_pow_left₀ (mul_nonneg (pow_nonneg hc0 _)
    (sum_nonneg fun _ _ => sq_nonneg _)) ?_ _
  rw [h5]
  exact mul_le_mul_of_nonneg_left (sum_coefC_sq_le T q hq hnq i) (pow_nonneg hc0 _)

end KVWXColorability
