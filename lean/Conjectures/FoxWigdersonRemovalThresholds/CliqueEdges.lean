import Conjectures.FoxWigdersonRemovalThresholds.GoddardLyle
import Conjectures.FoxWigdersonRemovalThresholds.Embed

/-!
# Every clique has an edge in many cliques

A lemma of Fox and Wigderson: if a graph has `n` vertices and minimum degree at least
`((2r - 5)/(2r - 3) + α) n`, then every `K_r` contains an edge that lies in at least `c α n^(r-2)`
copies of `K_r`. Here `r = p + 3`.
-/

namespace FoxWigdersonRemovalThresholds

open Finset SimpleGraph GoddardLyle

local notation "‖" s "‖" => ((Finset.card s : ℕ) : ℝ)

variable {V : Type*} {G : SimpleGraph V} {m : ℕ}

/-- The vertices `z 0, …, z (m - 1)` are pairwise adjacent and adjacent to all vertices of `S`. -/
def Extends (G : SimpleGraph V) (S : Finset V) (z : Fin m → V) : Prop :=
  (∀ i, ∀ s ∈ S, G.Adj s (z i)) ∧ ∀ i j, i ≠ j → G.Adj (z i) (z j)

theorem extends_cons [DecidableEq V] {S T : Finset V} {x : V} {z : Fin m → V}
    (h : Extends G (S ∪ insert x T) z) (hx : ∀ s ∈ S ∪ T, G.Adj s x) :
    Extends G (S ∪ T) (Fin.cons x z : Fin (m + 1) → V) := by
  refine ⟨fun i s hs => ?_, fun i j => ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) i
    · exact hx s hs
    · refine h.1 i s ?_
      rw [mem_union] at hs ⊢
      exact hs.imp_right mem_insert_of_mem
  · refine Fin.cases (Fin.cases (fun h => absurd rfl h) (fun j _ => ?_) j)
      (fun i => Fin.cases (fun _ => ?_) (fun j hij => ?_) j) i
    · exact h.1 j x (by simp)
    · exact (h.1 i x (by simp)).symm
    · exact h.2 i j fun e => hij (by rw [e])

variable [Fintype V]

/-- Counting tuples by their first entry. -/
theorem sum_card_cons_le (S : Finset V) (P : V → (Fin m → V) → Prop) (P' : (Fin (m + 1) → V) → Prop)
    [∀ x, DecidablePred (P x)] [DecidablePred P']
    (h : ∀ x ∈ S, ∀ z, P x z → P' (Fin.cons x z)) :
    ∑ x ∈ S, (univ.filter (P x)).card ≤ (univ.filter P').card := by
  rw [← card_sigma]
  refine card_le_card_of_injOn (fun q => Fin.cons q.1 q.2) (fun q hq => ?_) fun q _ q' _ he => ?_
  · obtain ⟨h1, h2⟩ := mem_sigma.1 hq
    exact mem_filter.2 ⟨mem_univ _, h _ h1 _ (mem_filter.1 h2).2⟩
  · obtain ⟨h1, h2⟩ := Fin.cons_injective2 he
    exact Sigma.ext h1 (heq_of_eq h2)

open Classical in
/-- The vertices adjacent to all of `T` and to all but at most one vertex of `S`. -/
noncomputable def goodSet (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) : Finset V :=
  univ.filter fun z => (∀ t ∈ T, G.Adj t z) ∧ ∑ s ∈ S, miss G s z ≤ 1

theorem mem_goodSet [DecidableRel G.Adj] {S T : Finset V} {z : V} :
    z ∈ goodSet G S T ↔ (∀ t ∈ T, G.Adj t z) ∧ ∑ s ∈ S, miss G s z ≤ 1 := by simp [goodSet]

/-- Many vertices are adjacent to all of `T` and to all but at most one vertex of `S`. -/
theorem card_good_ge [DecidableRel G.Adj] {N α : ℝ} (hd : ∀ x, ∑ z, (miss G x z : ℝ) ≤
    (2 / N - α) * Fintype.card V) (S T : Finset V) :
    (1 - (S.card + 2 * T.card) * (1 / N - α / 2)) * Fintype.card V ≤
      ‖goodSet G S T‖ := by
  classical
  have h1 : 2 * (Fintype.card V : ℝ) ≤ ∑ z, ∑ s ∈ S, (miss G s z : ℝ) +
      2 * ∑ z, ∑ t ∈ T, (miss G t z : ℝ) +
        2 * ‖goodSet G S T‖ := by
    have h2 : 2 * Fintype.card V ≤ ∑ z, ∑ s ∈ S, miss G s z + 2 * ∑ z, ∑ t ∈ T, miss G t z +
        2 * (goodSet G S T).card := by
      rw [goodSet, card_filter, ← card_univ, card_eq_sum_ones, mul_sum, mul_sum, mul_sum, ← sum_add_distrib,
        ← sum_add_distrib]
      refine sum_le_sum fun z _ => ?_
      rcases Nat.eq_zero_or_pos (∑ t ∈ T, miss G t z) with h0 | h0
      · by_cases h3 : ∑ s ∈ S, miss G s z ≤ 1
        · rw [ite_eq_left ⟨sum_miss_eq_zero.1 h0, h3⟩]
          omega
        · omega
      · omega
    exact_mod_cast h2
  rw [sum_comm, sum_comm (t := T)] at h1
  have h2 := sum_le_card_nsmul S _ _ fun s _ => hd s
  have h3 := sum_le_card_nsmul T _ _ fun s _ => hd s
  rw [nsmul_eq_mul] at h2 h3
  linear_combination (h1 + h2 + 2 * h3) / 2

open Classical in
/-- Replacing the vertices of a clique one by one. -/
theorem card_replace_ge {p : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (hd : ∀ x, ∑ z, (miss G x z : ℝ) ≤ (2 / (2 * p + 3) - α) * Fintype.card V) :
    ∀ (m : ℕ) (S T : Finset V), S.card = m + 3 → T.card + m = p →
      α * (1 / (2 * p + 3)) ^ m * (Fintype.card V : ℝ) ^ (m + 1) ≤
        ‖univ.filter fun z : Fin (m + 1) → V => ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ Extends G ({a, b} ∪ T) z‖ := by
  have hN : (0 : ℝ) < 2 * p + 3 := by positivity
  have hsub : ∀ (S : Finset V) (k : ℕ) (z : V), S.card = k + 1 → ∑ s ∈ S, miss G s z ≤ 1 →
      ∃ S' ⊆ S, S'.card = k ∧ ∀ s ∈ S', G.Adj s z := by
    intro S k z hS h
    have h1 : (S.filter fun s => ¬ G.Adj s z).card ≤ 1 := by
      rw [card_filter]
      refine le_trans (le_of_eq (sum_congr rfl fun s _ => ?_)) h
      unfold miss; split_ifs <;> simp_all
    have h2 := card_filter_add_card_filter_not (s := S) fun s => G.Adj s z
    obtain ⟨S', h3, h4⟩ := exists_subset_card_eq (s := S.filter fun s => G.Adj s z) (n := k) (by omega)
    exact ⟨S', h3.trans (filter_subset _ _), h4, fun s hs => (mem_filter.1 (h3 hs)).2⟩
  intro m
  induction m with
  | zero =>
    intro S T hS hT
    have h1 := card_good_ge hd S T
    refine (le_trans ?_ h1).trans (Nat.cast_le.2 ?_)
    · have h2 : (T.card : ℝ) = p := by exact_mod_cast hT
      have h3 : (1 : ℝ) - (S.card + 2 * T.card) * (1 / (2 * p + 3) - α / 2) =
          (2 * p + 3) * α / 2 := by
        rw [hS, h2]
        field_simp
        push_cast
        ring
      rw [h3, pow_zero, mul_one, zero_add, pow_one]
      gcongr
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p) hα]
    · refine card_le_card_of_injOn (fun x _ => x) (fun x hx => ?_)
        fun x _ y _ h => congrFun h 0
      obtain ⟨h2, h3⟩ := mem_goodSet.1 hx
      obtain ⟨S', h4, h5, h6⟩ := hsub S 2 x hS h3
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 h5
      refine mem_filter.2 ⟨mem_univ _, a, h4 (by simp), b, h4 (by simp), hab, fun _ s hs => ?_,
        fun i j hij => absurd (by omega) hij⟩
      rcases mem_union.1 hs with hs | hs
      · exact h6 s hs
      · exact h2 s hs
  | succ m ih =>
    intro S T hS hT
    set A := goodSet G S T with hA
    have h1 : 1 / (2 * p + 3) * (Fintype.card V : ℝ) ≤ ‖A‖ := by
      refine le_trans ?_ (card_good_ge hd S T)
      have h2 : (p : ℝ) = T.card + (m + 1) := by exact_mod_cast hT.symm
      have h3 : (1 : ℝ) - (S.card + 2 * T.card) * (1 / (2 * p + 3) - α / 2) =
          (m + 1) / (2 * p + 3) + (S.card + 2 * T.card) * α / 2 := by
        have h4 : (S.card : ℝ) + 2 * T.card = 2 * p + 3 - (m + 1) := by
          rw [hS, h2]
          push_cast
          ring
        rw [h4]
        field_simp
        ring
      rw [h3]
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have h4 : (1 : ℝ) / (2 * p + 3) ≤ (m + 1) / (2 * p + 3) := by
        gcongr
        linarith [Nat.cast_nonneg (α := ℝ) m]
      have h5 : (0 : ℝ) ≤ (S.card + 2 * T.card) * α / 2 := by positivity
      linarith
    have hex : ∀ x, x ∈ A → ∃ S' ⊆ S, S'.card = m + 3 ∧ ∀ s ∈ S', G.Adj s x := fun x hx =>
      hsub S (m + 3) x hS (mem_goodSet.1 hx).2
    choose! S' h2 h3 h4 using hex
    have h5 := sum_card_cons_le A (fun x (z : Fin (m + 1) → V) => ∃ a ∈ S' x, ∃ b ∈ S' x, a ≠ b ∧
      Extends G ({a, b} ∪ insert x T) z) (fun z => ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
        Extends G ({a, b} ∪ T) z) (by
      rintro x hx z ⟨a, ha, b, hb, hab, h⟩
      refine ⟨a, h2 x hx ha, b, h2 x hx hb, hab, extends_cons h fun s hs => ?_⟩
      rcases mem_union.1 hs with hs | hs
      · rcases mem_insert.1 hs with rfl | hs
        · exact h4 x hx _ ha
        · rw [mem_singleton.1 hs]
          exact h4 x hx _ hb
      · exact (mem_goodSet.1 hx).1 s hs)
    refine le_trans ?_ (Nat.cast_le (α := ℝ).2 h5)
    rw [Nat.cast_sum]
    have h6 := card_nsmul_le_sum A _ _ fun x hx => ih (S' x) (insert x T) (h3 x hx) (by
      rw [card_insert_of_notMem fun h => ((mem_goodSet.1 hx).1 x h).ne rfl]
      omega)
    refine le_trans ?_ h6
    rw [nsmul_eq_mul]
    calc _ = 1 / (2 * p + 3) * (Fintype.card V : ℝ) *
          (α * (1 / (2 * p + 3)) ^ m * (Fintype.card V : ℝ) ^ (m + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)

open Classical in
/-- **Theorem A** (Fox and Wigderson), with `r = p + 3`. Every clique `K` with `r` vertices has an edge
`ab` such that at least `c α n^(r-2)` ordered `(r - 2)`-tuples form a `K_r` with `a` and `b`. The
constant `c` depends only on `r`. -/
theorem exists_heavy_edge (p : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ (V : Type*) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ), 0 ≤ α →
      ((2 * p + 1) / (2 * p + 3) + α) * Fintype.card V ≤ G.minDegree →
      ∀ K : Finset V, G.IsNClique (p + 3) K → ∃ a ∈ K, ∃ b ∈ K, G.Adj a b ∧
        c * α * (Fintype.card V : ℝ) ^ (p + 1) ≤
          ‖univ.filter fun z : Fin (p + 1) → V => Extends G {a, b} z‖ := by
  refine ⟨(1 / (2 * p + 3)) ^ p / (p + 3) ^ 2, by positivity, fun V _ G inst α hα hd K hK => ?_⟩
  obtain rfl : inst = fun a b => Classical.propDecidable (G.Adj a b) := Subsingleton.elim _ _
  have h1 := card_replace_ge (G := G) (p := p) hα (fun x => by
    have h1 := sum_miss_add_degree (G := G) x
    have h2 : (∑ z, (miss G x z : ℝ)) + G.degree x = Fintype.card V := by exact_mod_cast h1
    have h3 : (G.minDegree : ℝ) ≤ G.degree x := by exact_mod_cast G.minDegree_le_degree x
    have h4 : (2 : ℝ) / (2 * p + 3) = 1 - (2 * p + 1) / (2 * p + 3) := by field_simp; ring
    rw [h4]
    linarith) p K ∅ hK.card_eq (by simp)
  by_contra! hcon
  have h2 : (univ.filter fun z : Fin (p + 1) → V => ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧
      Extends G ({a, b} ∪ ∅) z) ⊆ ((K ×ˢ K).filter fun q => q.1 ≠ q.2).biUnion fun q =>
        univ.filter fun z => Extends G {q.1, q.2} z := by
    intro z hz
    obtain ⟨-, a, ha, b, hb, hab, h⟩ := mem_filter.1 hz
    rw [union_empty] at h
    exact mem_biUnion.2 ⟨(a, b), by simp [ha, hb, hab], mem_filter.2 ⟨mem_univ _, h⟩⟩
  have h3 := Nat.cast_le (α := ℝ).2 ((card_le_card h2).trans card_biUnion_le)
  rw [Nat.cast_sum] at h3
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (by rw [hK.card_eq]; omega : 1 < K.card)
  have h4 := sum_lt_sum_of_nonempty (s := (K ×ˢ K).filter fun q => q.1 ≠ q.2)
    ⟨(a, b), by simp [ha, hb, hab]⟩ fun q hq => by
      obtain ⟨h5, h6⟩ := mem_filter.1 hq
      obtain ⟨h7, h8⟩ := mem_product.1 h5
      exact hcon q.1 h7 q.2 h8 (hK.isClique h7 h8 h6)
  rw [sum_const, nsmul_eq_mul] at h4
  have h5 : ‖(K ×ˢ K).filter fun q => q.1 ≠ q.2‖ ≤ ((p : ℝ) + 3) ^ 2 := by
    have := (card_filter_le (K ×ˢ K) fun q => q.1 ≠ q.2)
    rw [card_product, hK.card_eq, ← sq] at this
    exact_mod_cast this
  have h6 := mul_le_mul_of_nonneg_right h5 (show (0 : ℝ) ≤ (1 / (2 * p + 3)) ^ p / (p + 3) ^ 2 * α *
    (Fintype.card V : ℝ) ^ (p + 1) by positivity)
  have h7 : ((p : ℝ) + 3) ^ 2 * ((1 / (2 * p + 3)) ^ p / (p + 3) ^ 2 * α *
    (Fintype.card V : ℝ) ^ (p + 1)) = α * (1 / (2 * p + 3)) ^ p * (Fintype.card V : ℝ) ^ (p + 1) := by
    field_simp
  linarith

end FoxWigdersonRemovalThresholds
