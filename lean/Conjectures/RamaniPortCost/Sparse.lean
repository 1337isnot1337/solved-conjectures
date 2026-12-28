import Conjectures.RamaniPortCost.Equitable
import Conjectures.RamaniPortCost.Formula
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Arrays for every number of rows on sparse graphs

Graphs with bipartite 3-core realize every label vector satisfying the product inequalities, by an
array with equitable columns.
-/

namespace RamaniPortCost

open Finset

/-! ### Intervals and residues -/

/-- The column of consecutive intervals. -/
def intervalCol (N a : ℕ) (ha : 1 ≤ a) (r : Fin N) : Fin a :=
  ⟨r * a / N, Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right r.2 ha)⟩

/-- The column of residues. -/
def residueCol (N a : ℕ) (ha : 1 ≤ a) (r : Fin N) : Fin a := ⟨r % a, Nat.mod_lt _ ha⟩

theorem fiberCard_eq_count {N m : ℕ} (c : Fin N → Fin m) (x : Fin m) (p : ℕ → Prop)
    [DecidablePred p] (h : ∀ r : Fin N, c r = x ↔ p r) :
    fiberCard c x = ((range N).filter p).card := by
  unfold fiberCard
  rw [← card_map Fin.valEmbedding]
  congr 1
  ext r
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s.2, (h s).1 hs⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨r, h1⟩, (h _).2 h2, rfl⟩

theorem residueCol_equitable (N a : ℕ) (ha : 1 ≤ a) : EquitableColumn (residueCol N a ha) := by
  have key : ∀ x : Fin a, N / a ≤ fiberCard (residueCol N a ha) x ∧
      fiberCard (residueCol N a ha) x ≤ N / a + 1 := by
    intro x
    have : fiberCard (residueCol N a ha) x = N.count (· ≡ x [MOD a]) := by
      rw [Nat.count_eq_card_filter_range]
      refine fiberCard_eq_count _ _ _ fun r => ?_
      rw [residueCol, Fin.ext_iff, Nat.ModEq, Nat.mod_eq_of_lt x.2]
    rw [this, Nat.count_modEq_card N ha]
    split_ifs <;> omega
  intro x y
  have := key x; have := key y
  omega

theorem intervalCol_equitable {N : ℕ} (a : ℕ) (ha : 1 ≤ a) : EquitableColumn (intervalCol N a ha) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · intro x y; simp [fiberCard]
  let g : ℕ → ℕ := fun x => (x * N + (a - 1)) / a
  have hg : ∀ x r, g x ≤ r ↔ x * N ≤ r * a := by
    intro x r
    change (x * N + (a - 1)) / a ≤ r ↔ _
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul ha, Nat.succ_mul]
    omega
  have key : ∀ x : Fin a, fiberCard (intervalCol N a ha) x = g (x + 1) - g x := by
    intro x
    rw [fiberCard_eq_count _ _ (fun r => g x ≤ r ∧ r < g (x + 1)) (fun r => ?_)]
    · rw [← Nat.card_Ico]
      congr 1
      ext r
      simp only [mem_filter, mem_range, mem_Ico, and_iff_right_iff_imp]
      rintro ⟨-, h⟩
      refine h.trans_le ((hg _ _).2 ?_)
      rw [mul_comm N a]
      exact Nat.mul_le_mul_right _ x.2
    · rw [← not_le, hg, hg, not_le, intervalCol, Fin.ext_iff]
      dsimp only
      rw [Nat.div_eq_iff hN]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rw [Nat.succ_mul]; omega⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rw [Nat.succ_mul] at h2; omega⟩
  have step : ∀ x, g x + N / a ≤ g (x + 1) ∧ g (x + 1) ≤ g x + N / a + 1 := by
    intro x
    have h1 : g (x + 1) = (x * N + (a - 1) + N) / a := by
      change ((x + 1) * N + (a - 1)) / a = _
      congr 1; ring
    have h2 : g x = (x * N + (a - 1)) / a := rfl
    have h3 := Nat.add_div (a := x * N + (a - 1)) (b := N) ha
    rw [h1, h2, h3]
    split_ifs <;> constructor <;> omega
  intro x y
  rw [key, key]
  have := step x; have := step y
  omega

theorem interval_residue_injective {N a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : N ≤ a * b) :
    Function.Injective fun r => (intervalCol N a ha r, residueCol N b hb r) := by
  intro r s hrs
  have hN : 0 < N := r.pos
  simp only [Prod.mk.injEq, intervalCol, residueCol, Fin.mk.injEq] at hrs
  obtain ⟨h1, h2⟩ := hrs
  have key : ∀ u v : ℕ, u ≤ v → u * a / N = v * a / N → u % b = v % b → u = v := by
    intro u v huv h1 h2
    have h3 := Nat.div_add_mod (u * a) N
    have h4 := Nat.div_add_mod (v * a) N
    have h5 := Nat.mod_lt (v * a) hN
    rw [h1] at h3
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
    have h6 : d * a < N := by
      have : (u + d) * a = u * a + d * a := by ring
      omega
    have h7 : d < b := by
      by_contra hd
      have := Nat.mul_le_mul_right a (not_lt.1 hd)
      rw [mul_comm b a] at this
      omega
    have h8 : b ∣ d := by
      have := (Nat.modEq_iff_dvd' huv).1 h2
      simpa using this
    rw [Nat.eq_zero_of_dvd_of_lt h8 h7, add_zero]
  apply Fin.ext
  rcases le_total (r : ℕ) s with h | h
  · exact key r s h h1 h2
  · exact (key s r h h1.symm h2.symm).symm

/-- The discrete column. -/
theorem id_equitable (N : ℕ) : EquitableColumn (id : Fin N → Fin N) := by
  intro x y; simp [fiberCard, filter_eq']

/-! ### The 3-core -/

variable {V : Type*} [Fintype V]

open Classical in
/-- The 3-core: the union of all vertex sets inducing a subgraph of minimum degree at least 3. -/
noncomputable def threeCore (J : SimpleGraph V) : Finset V :=
  univ.filter fun v => ∃ W : Finset V, v ∈ W ∧ ∀ u ∈ W, 3 ≤ (W.filter (J.Adj u)).card

open Classical in
/-- The 3-core has minimum degree at least 3 and contains every vertex set with this property. -/
theorem threeCore_spec (J : SimpleGraph V) :
    (∀ u ∈ threeCore J, 3 ≤ ((threeCore J).filter (J.Adj u)).card) ∧
      ∀ W : Finset V, (∀ u ∈ W, 3 ≤ (W.filter (J.Adj u)).card) → W ⊆ threeCore J := by
  have h : ∀ W : Finset V, (∀ u ∈ W, 3 ≤ (W.filter (J.Adj u)).card) → W ⊆ threeCore J :=
    fun W hW u hu => mem_filter.2 ⟨mem_univ _, W, hu, hW⟩
  refine ⟨fun u hu => ?_, h⟩
  obtain ⟨W, huW, hW⟩ := (mem_filter.1 hu).2
  exact (hW u huW).trans (card_le_card (filter_subset_filter _ (h W hW)))

/-- Equitable columns separating the rows along every edge inside `W`. -/
def EquitableOn (J : SimpleGraph V) (N : ℕ) (a : V → ℕ) (W : Finset V) : Prop :=
  ∃ ψ : ∀ i, Fin N → Fin (a i), (∀ i, EquitableColumn (ψ i)) ∧
    ∀ i ∈ W, ∀ j ∈ W, J.Adj i j → Function.Injective fun r => (ψ i r, ψ j r)

omit [Fintype V] in
open Classical in
/-- Adding a vertex with at most two neighbors among the present vertices. -/
theorem EquitableOn.insert {J : SimpleGraph V} {N : ℕ} {a : V → ℕ} (ha : ProductFeasible J N a)
    {W : Finset V} (h : EquitableOn J N a W) {v : V} (hv : v ∉ W)
    (hd : (W.filter (J.Adj v)).card ≤ 2) : EquitableOn J N a (insert v W) := by
  obtain ⟨ψ, hψ, hs⟩ := h
  obtain ⟨c, hc, hcs⟩ : ∃ c : Fin N → Fin (a v), EquitableColumn c ∧
      ∀ j ∈ W, J.Adj v j → Function.Injective fun r => (ψ j r, c r) := by
    have hav := ha.1 v
    have hNv : ∀ j, J.Adj v j → N ≤ a j * a v := fun j hj => ha.2 j v hj.symm
    have hN : N ≤ N * a v := Nat.le_mul_of_pos_right _ hav
    have mem : ∀ j ∈ W, J.Adj v j → j ∈ W.filter (J.Adj v) := fun j hj hvj =>
      mem_filter.2 ⟨hj, hvj⟩
    have adj : ∀ j ∈ W.filter (J.Adj v), J.Adj v j := fun j hj => (mem_filter.1 hj).2
    rcases Nat.lt_or_ge (W.filter (J.Adj v)).card 1 with h0 | h0
    · refine ⟨residueCol N (a v) hav, residueCol_equitable _ _ _, fun j hj hvj => ?_⟩
      have := card_pos.2 ⟨j, mem j hj hvj⟩
      omega
    rcases Nat.lt_or_ge (W.filter (J.Adj v)).card 2 with h1 | h1
    · obtain ⟨j₁, h₁⟩ := card_eq_one.1 (by omega : (W.filter (J.Adj v)).card = 1)
      obtain ⟨c, hc, i1, -⟩ := exists_equitable_extension hav (hψ j₁) (id_equitable N)
        (hNv j₁ (adj j₁ (by simp [h₁]))) hN
      refine ⟨c, hc, fun j hj hvj => ?_⟩
      have := mem j hj hvj
      rw [h₁, mem_singleton] at this
      rwa [this]
    · obtain ⟨j₁, j₂, -, h₁⟩ := card_eq_two.1 (by omega : (W.filter (J.Adj v)).card = 2)
      obtain ⟨c, hc, i1, i2⟩ := exists_equitable_extension hav (hψ j₁) (hψ j₂)
        (hNv j₁ (adj j₁ (by simp [h₁]))) (hNv j₂ (adj j₂ (by simp [h₁])))
      refine ⟨c, hc, fun j hj hvj => ?_⟩
      have := mem j hj hvj
      rw [h₁, mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> assumption
  have ne : ∀ i ∈ W, i ≠ v := fun i hi h => hv (h ▸ hi)
  refine ⟨Function.update ψ v c, fun i => ?_, ?_⟩
  · rcases eq_or_ne i v with rfl | hi
    · rw [Function.update_self]; exact hc
    · rw [Function.update_of_ne hi]; exact hψ i
  · intro i hi j hj hij
    rcases mem_insert.1 hi with rfl | hi' <;> rcases mem_insert.1 hj with rfl | hj'
    · exact absurd rfl hij.ne
    · rw [Function.update_self, Function.update_of_ne (ne j hj')]
      intro r s hrs
      exact hcs j hj' hij (Prod.ext (Prod.ext_iff.1 hrs).2 (Prod.ext_iff.1 hrs).1)
    · rw [Function.update_self, Function.update_of_ne (ne i hi')]
      exact hcs i hi' hij.symm
    · rw [Function.update_of_ne (ne i hi'), Function.update_of_ne (ne j hj')]
      exact hs i hi' j hj' hij

/-- Section 4: every label vector satisfying the product inequalities is realized equitably when
the 3-core is bipartite. -/
theorem equitablyRealizable_of_bipartite_core {J : SimpleGraph V}
    (hJ : (J.induce (threeCore J : Set V)).IsBipartite) {N : ℕ} {a : V → ℕ}
    (ha : ProductFeasible J N a) : EquitablyRealizable J N a := by
  classical
  -- the core itself
  have base : EquitableOn J N a (threeCore J) := by
    obtain ⟨col⟩ := hJ
    let side : V → Fin 2 := fun i => if h : i ∈ threeCore J then col ⟨i, h⟩ else 0
    have hside : ∀ i (_ : i ∈ threeCore J) j (_ : j ∈ threeCore J), J.Adj i j →
        side i ≠ side j := by
      intro i hi j hj hij
      simp only [side, dite_eq_left hi, dite_eq_left hj]
      exact col.valid (v := ⟨i, hi⟩) (w := ⟨j, hj⟩) hij
    refine ⟨fun i => if side i = 0 then intervalCol N (a i) (ha.1 i)
      else residueCol N (a i) (ha.1 i), fun i => ?_, fun i hi j hj hij => ?_⟩
    · dsimp only; split_ifs
      · exact intervalCol_equitable _ _
      · exact residueCol_equitable _ _ _
    · have h := hside i hi j hj hij
      by_cases h0 : side i = 0
      · have h1 : side j ≠ 0 := fun h' => h (h0.trans h'.symm)
        simp only [ite_eq_left h0, ite_eq_right h1]
        exact interval_residue_injective _ _ (ha.2 i j hij)
      · have h1 : side j = 0 := by omega
        simp only [ite_eq_left h1, ite_eq_right h0]
        intro r s hrs
        exact interval_residue_injective _ _ (ha.2 j i hij.symm)
          (Prod.ext (Prod.ext_iff.1 hrs).2 (Prod.ext_iff.1 hrs).1)
  -- restore the other vertices
  have grow : ∀ W : Finset V, EquitableOn J N a (threeCore J ∪ W) := by
    intro W
    induction W using Finset.strongInduction with
    | H W ih =>
      by_cases hsub : W ⊆ threeCore J
      · rwa [union_eq_left.2 hsub]
      by_cases hmin : ∀ u ∈ threeCore J ∪ W, 3 ≤ ((threeCore J ∪ W).filter (J.Adj u)).card
      · exact absurd (subset_union_right.trans ((threeCore_spec J).2 _ hmin)) hsub
      push Not at hmin
      obtain ⟨u, hu, hd⟩ := hmin
      have huc : u ∉ threeCore J := fun h => by
        have := (threeCore_spec J).1 u h
        have := card_le_card (filter_subset_filter (J.Adj u)
          (subset_union_left (s₁ := threeCore J) (s₂ := W)))
        omega
      have huW : u ∈ W := (mem_union.1 hu).resolve_left huc
      have h := ih (W.erase u) (erase_ssubset huW)
      have hins : insert u (threeCore J ∪ W.erase u) = threeCore J ∪ W := by
        ext x; simp only [mem_insert, mem_union, mem_erase]
        by_cases hx : x = u
        · subst hx; simp [huW]
        · simp [hx]
      rw [← hins]
      refine h.insert ha (by simp [huc]) ((card_le_card (filter_subset_filter _ ?_)).trans
        (Nat.lt_succ_iff.1 hd))
      exact union_subset_union_right (erase_subset _ _)
  obtain ⟨ψ, hψ, hs⟩ := grow univ
  exact ⟨ψ, fun i j hij => hs i (by simp) j (by simp) hij, hψ⟩

/-- **Theorem 1, sparse case.**  When the 3-core is bipartite, `P_N = L_N` for every `N ≥ 1`, and
some least-cost array is equitable. -/
theorem portCost_eq_of_bipartite_core {J : SimpleGraph V}
    (hJ : (J.induce (threeCore J : Set V)).IsBipartite) {w : V → ℝ} (hw : ∀ i, 0 < w i) {N : ℕ}
    (hN : 1 ≤ N) : portCost J w N = productCost J w N ∧
      ∃ a, EquitablyRealizable J N a ∧ cost w a = portCost J w N := by
  obtain ⟨a, ha, hc⟩ := (productCost_isLeast J hw (N := N)).1
  have h := equitablyRealizable_of_bipartite_core hJ ha
  have he := portCost_eq_of_realizable J hw hN h.realizable hc
  exact ⟨he, a, h, hc.trans he.symm⟩

end RamaniPortCost
