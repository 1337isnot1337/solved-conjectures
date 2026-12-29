import Conjectures.HomomorphismThresholdPositivity.Upper
import Conjectures.PolynomialRemovalThresholdsDense.Examples
import Conjectures.PolynomialRemovalThresholdsDense.UpperBound

/-!
# The polynomial removal threshold of the five-cycle

For every `α > 0` one finite graph without odd closed walks of length at most five receives a
homomorphism from every such graph with minimum degree at least `(1/5 + α) n`. With the theorem of
Gishboliner, Jin and Sudakov on polynomial removal thresholds this gives `δ_poly(H) = 1/5` for every
graph `H` that contains a five-cycle and maps to it.

The vertices are divided into boundedly many clusters in which any two vertices have a common
neighbour. The type of a vertex records the sizes of its neighbourhood in the clusters, the types of
its neighbours, and so on three times.
-/

namespace FoxWigdersonRemovalThresholds

open Finset SimpleGraph HomomorphismThresholdPositivity PolynomialRemovalThresholdsDense

variable {V : Type} [Fintype V] {G : SimpleGraph V}

open Classical in
/-- The number of neighbours of `v` in the cluster `j`. -/
noncomputable def clusterDeg {J : Type*} (G : SimpleGraph V) (c : V → J) (j : J) (v : V) : ℕ :=
  (univ.filter fun w => G.Adj v w ∧ c w = j).card

theorem clusterDeg_eq {J : Type*} (c : V → J) (j : J) (v : V)
    [DecidablePred fun w => G.Adj v w ∧ c w = j] :
    clusterDeg G c j v = (univ.filter fun w => G.Adj v w ∧ c w = j).card := by
  unfold clusterDeg
  congr!

theorem clusterDeg_pos {J : Type*} {c : V → J} {j : J} {v : V} :
    0 < clusterDeg G c j v ↔ ∃ w, G.Adj v w ∧ c w = j := by
  classical
  rw [clusterDeg_eq, card_pos]
  exact ⟨fun ⟨w, hw⟩ => ⟨w, (mem_filter.1 hw).2⟩, fun ⟨w, hw⟩ => ⟨w, by simpa using hw⟩⟩

theorem sum_clusterDeg {J : Type*} [Fintype J] [DecidableRel G.Adj] (c : V → J) (v : V) :
    ∑ j, clusterDeg G c j v = G.degree v := by
  classical
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter,
    card_eq_sum_card_fiberwise (f := c) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun j _ => ?_
  rw [clusterDeg_eq, filter_filter]

open Classical in
/-- Greedy clusters: two vertices of the same cluster have a common neighbour, and few neighbours of
any vertex are in no cluster. -/
theorem exists_star_clusters (G : SimpleGraph V) {β : ℝ} {M : ℕ} (hM : 1 < β * M)
    (hV : 0 < Fintype.card V) : ∃ c : V → Option (Fin M),
      (∀ j p p', c p = some j → c p' = some j → ∃ z, G.Adj z p ∧ G.Adj z p') ∧
      ∀ v, (clusterDeg G c none v : ℝ) ≤ β * Fintype.card V := by
  have key : ∀ t : ℕ, ∃ c : V → Option (Fin t),
      (∀ j p p', c p = some j → c p' = some j → ∃ z, G.Adj z p ∧ G.Adj z p') ∧
      ((∀ v, (clusterDeg G c none v : ℝ) ≤ β * Fintype.card V) ∨
        t * (β * Fintype.card V) ≤ ((univ.filter fun w => c w ≠ none).card : ℝ)) := by
    intro t
    induction t with
    | zero => exact ⟨fun _ => none, fun j => j.elim0, .inr (by simp)⟩
    | succ t ih =>
      obtain ⟨c, h1, h2⟩ := ih
      by_cases h3 : ∀ v, (clusterDeg G c none v : ℝ) ≤ β * Fintype.card V
      · refine ⟨fun w => (c w).map Fin.castSucc, fun j p p' hp hp' => ?_, .inl fun v => ?_⟩
        · obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 hp
          obtain ⟨i', hi', h⟩ := Option.map_eq_some_iff.1 hp'
          rw [Fin.castSucc_inj] at h
          exact h1 i p p' hi (h ▸ hi')
        · refine le_trans (le_of_eq ?_) (h3 v)
          rw [clusterDeg_eq, clusterDeg_eq]
          simp only [Option.map_eq_none_iff]
      · have h4 := h2.resolve_left h3
        push Not at h3
        obtain ⟨z, hz⟩ := h3
        let c' : V → Option (Fin (t + 1)) := fun w =>
          if G.Adj z w ∧ c w = none then some (Fin.last t) else (c w).map Fin.castSucc
        refine ⟨c', fun j p p' hp hp' => ?_, .inr ?_⟩
        · simp only [c'] at hp hp'
          split_ifs at hp hp' with g1 g2 g2
          · exact ⟨z, g1.1, g2.1⟩
          · obtain ⟨i, -, hi⟩ := Option.map_eq_some_iff.1 hp'
            rw [← hi, Option.some_inj] at hp
            exact absurd hp.symm (Fin.castSucc_lt_last i).ne
          · obtain ⟨i, -, hi⟩ := Option.map_eq_some_iff.1 hp
            rw [← hi, Option.some_inj] at hp'
            exact absurd hp'.symm (Fin.castSucc_lt_last i).ne
          · obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 hp
            obtain ⟨i', hi', h⟩ := Option.map_eq_some_iff.1 hp'
            rw [Fin.castSucc_inj] at h
            exact h1 i p p' hi (h ▸ hi')
        · have h5 : (univ.filter fun w => c' w ≠ none) =
              (univ.filter fun w => c w ≠ none) ∪ univ.filter fun w => G.Adj z w ∧ c w = none := by
            ext w
            simp only [c', mem_union, mem_filter, mem_univ, true_and]
            split_ifs with g
            · simp [g]
            · simp only [g, or_false, ne_eq, Option.map_eq_none_iff]
          rw [h5, card_union_of_disjoint (disjoint_filter.2 fun w _ g g' => g g'.2)]
          rw [clusterDeg_eq] at hz
          push_cast
          rw [add_one_mul]
          exact add_le_add h4 hz.le
  obtain ⟨c, h1, h2⟩ := key M
  refine ⟨c, h1, h2.resolve_right fun h => ?_⟩
  have h3 : ((univ.filter fun w => c w ≠ none).card : ℝ) ≤ Fintype.card V :=
    Nat.cast_le.2 (card_le_univ _)
  have h4 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  nlinarith

/-- Refine a vertex type by the set of the types of the neighbours. -/
def refineType {T : Type*} (G : SimpleGraph V) (τ : V → T) (v : V) : T × Set T :=
  (τ v, {t | ∃ w, G.Adj v w ∧ τ w = t})

omit [Fintype V] in
/-- Steps along an edge lift to vertices of the same refined type. -/
theorem lift_step {T : Type*} {τ : V → T} {v w x : V} (hvw : G.Adj v w)
    (h : refineType G τ x = refineType G τ v) : ∃ y, G.Adj x y ∧ τ y = τ w := by
  have h1 : τ w ∈ (refineType G τ v).2 := ⟨w, hvw, rfl⟩
  rw [← h] at h1
  exact h1

/-- Five numbers in cyclic order, no two consecutive ones positive. -/
theorem sum_five_le {a : ZMod 5 → ℝ} {S : ℝ} (h1 : ∀ i, a i = 0 ∨ a (i + 1) = 0)
    (h0 : ∀ i, 0 ≤ a i) (h2 : ∀ i, a (i + 2) + a i ≤ S) : ∑ i, a i ≤ S := by
  have e : ∑ i, a i = a 0 + a 1 + a 2 + a 3 + a 4 := Fin.sum_univ_five a
  rw [e]
  have k0 := h1 0
  have k1 := h1 1
  have k2 := h1 2
  have k3 := h1 3
  have k4 := h1 4
  have l0 := h2 0
  have l1 := h2 1
  have l2 := h2 2
  have l3 := h2 3
  have l4 := h2 4
  have m0 := h0 0
  have m1 := h0 1
  have m2 := h0 2
  have m3 := h0 3
  have m4 := h0 4
  rw [show (0 : ZMod 5) + 1 = 1 from rfl] at k0
  rw [show (1 : ZMod 5) + 1 = 2 from rfl] at k1
  rw [show (2 : ZMod 5) + 1 = 3 from rfl] at k2
  rw [show (3 : ZMod 5) + 1 = 4 from rfl] at k3
  rw [show (4 : ZMod 5) + 1 = 0 from rfl] at k4
  rw [show (0 : ZMod 5) + 2 = 2 from rfl] at l0
  rw [show (1 : ZMod 5) + 2 = 3 from rfl] at l1
  rw [show (2 : ZMod 5) + 2 = 4 from rfl] at l2
  rw [show (3 : ZMod 5) + 2 = 0 from rfl] at l3
  rw [show (4 : ZMod 5) + 2 = 1 from rfl] at l4
  rcases k0 with k0 | k0 <;> rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2 <;>
    rcases k3 with k3 | k3 <;> rcases k4 with k4 | k4 <;> linarith

/-- The rounded sizes of the neighbourhood in the clusters. -/
noncomputable def baseType {J : Type*} (G : SimpleGraph V) (c : V → J) (K : ℕ) (v : V) (j : J) : ℕ :=
  ⌈(clusterDeg G c j v : ℝ) * K / Fintype.card V⌉₊

theorem baseType_le {J : Type*} (c : V → J) (K : ℕ) (hV : 0 < Fintype.card V) (v : V) (j : J) :
    baseType G c K v j ≤ K := by
  classical
  have h0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  refine Nat.ceil_le.2 ((div_le_iff₀ h0).2 ?_)
  rw [mul_comm]
  gcongr
  exact card_le_univ _

theorem clusterDeg_eq_zero_of_baseType {J : Type*} {c : V → J} {K : ℕ} (hK : 0 < K) {v w : V}
    {j : J} (h : baseType G c K v j = baseType G c K w j) (hw : clusterDeg G c j w = 0) :
    clusterDeg G c j v = 0 := by
  have h1 : baseType G c K w j = 0 := by simp [baseType, hw]
  rw [h1, baseType, Nat.ceil_eq_zero] at h
  by_contra hne
  have h2 : 0 < clusterDeg G c j v := Nat.pos_of_ne_zero hne
  obtain ⟨x, -⟩ := clusterDeg_pos.1 h2
  have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨x⟩
  exact absurd h (not_le.2 (by positivity))

theorem clusterDeg_le_of_baseType {J : Type*} {c : V → J} {K : ℕ} (hK : 0 < K)
    (hV : 0 < Fintype.card V) {v w : V} {j : J} (h : baseType G c K v j = baseType G c K w j) :
    (clusterDeg G c j v : ℝ) ≤ clusterDeg G c j w + Fintype.card V / K := by
  have h0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : (clusterDeg G c j v : ℝ) * K / Fintype.card V ≤ baseType G c K v j := Nat.le_ceil _
  have h2 : (baseType G c K w j : ℝ) < (clusterDeg G c j w : ℝ) * K / Fintype.card V + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  rw [h] at h1
  have h3 := h1.trans h2.le
  rw [div_add_one h0.ne', div_le_div_iff_of_pos_right h0] at h3
  rw [← mul_le_mul_iff_of_pos_right hK0, add_mul, div_mul_cancel₀ _ hK0.ne']
  exact h3

/-- The main step: there is no closed walk of length five in the graph of types. -/
theorem no_closed_five [DecidableRel G.Adj] (hG : NoOdd G 5) {α : ℝ} (hα : 0 < α)
    (hd : ∀ v, (1 / 5 + α) * Fintype.card V ≤ G.degree v) (hV : 0 < Fintype.card V) {M K : ℕ}
    (hK : 0 < K) (hMK : M ≤ α * K) {c : V → Option (Fin M)}
    (hc : ∀ j p p', c p = some j → c p' = some j → ∃ z, G.Adj z p ∧ G.Adj z p')
    (hc' : ∀ v, (clusterDeg G c none v : ℝ) ≤ α / 2 * Fintype.card V)
    {T : Type*} {τ : V → T} (hτ' : ∀ x y, τ x = τ y → baseType G c K x = baseType G c K y)
    {v w : ZMod 5 → V} (hvw : ∀ i, G.Adj (v i) (w i))
    (hτ : ∀ i, refineType G (refineType G (refineType G τ)) (w i) =
      refineType G (refineType G (refineType G τ)) (v (i + 1))) : False := by
  classical
  have h0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have e0 : ∀ i, baseType G c K (w i) = baseType G c K (v (i + 1)) := fun i =>
    hτ' _ _ (congrArg (fun t => t.1.1.1) (hτ i))
  have e1 : ∀ i, refineType G τ (w i) = refineType G τ (v (i + 1)) :=
    fun i => congrArg (fun t => t.1.1) (hτ i)
  have e2 : ∀ i, refineType G (refineType G τ) (w i) =
      refineType G (refineType G τ) (v (i + 1)) := fun i =>
    congrArg (fun t => t.1) (hτ i)
  have hj : ∀ j : Fin M, ∑ i, (clusterDeg G c (some j) (v i) : ℝ) ≤
      (univ.filter fun p => c p = some j).card + Fintype.card V / K := by
    intro j
    refine sum_five_le (fun i => ?_) (fun i => Nat.cast_nonneg _) fun i => ?_
    · by_contra! hne
      have g1 : 0 < clusterDeg G c (some j) (v i) := Nat.pos_of_ne_zero (by exact_mod_cast hne.1)
      have g2 : 0 < clusterDeg G c (some j) (w i) := by
        refine Nat.pos_of_ne_zero fun h => hne.2 ?_
        exact_mod_cast clusterDeg_eq_zero_of_baseType hK (congrFun (e0 i).symm (some j)) h
      obtain ⟨p, hp, hpj⟩ := clusterDeg_pos.1 g1
      obtain ⟨p', hp', hpj'⟩ := clusterDeg_pos.1 g2
      obtain ⟨z, hz, hz'⟩ := hc j p p' hpj hpj'
      exact absurd (hG (v i) (.cons hp (.cons hz.symm (.cons hz' (.cons hp'.symm
        (.cons (hvw i).symm .nil))))) (by simp [Walk.length_cons]; decide)) (by simp)
    · -- three steps from `v (i + 2)` lead to a vertex of the type of `v i`
      obtain ⟨y₁, a1, b1⟩ := lift_step (hvw (i + 2)) (x := v (i + 2)) rfl
      obtain ⟨y₂, a2, b2⟩ := lift_step (hvw (i + 2 + 1)) (x := y₁) (b1.trans (e2 _))
      obtain ⟨y₃, a3, b3⟩ := lift_step (hvw (i + 2 + 1 + 1)) (x := y₂) (b2.trans (e1 _))
      have b4 : baseType G c K (v i) = baseType G c K y₃ := by
        rw [hτ' _ _ b3, e0]
        congr 1
        have h5 : ∀ i : ZMod 5, i = i + 2 + 1 + 1 + 1 := by decide
        exact congrArg v (h5 i)
      have b5 := clusterDeg_le_of_baseType hK hV (congrFun b4 (some j))
      have b6 : clusterDeg G c (some j) (v (i + 2)) + clusterDeg G c (some j) y₃ ≤
          (univ.filter fun p => c p = some j).card := by
        rw [clusterDeg_eq, clusterDeg_eq, ← card_union_of_disjoint]
        · refine card_le_card fun p hp => ?_
          rcases mem_union.1 hp with hp | hp <;> simp_all
        · refine disjoint_filter.2 fun p _ hp hp' => ?_
          exact absurd (hG p (.cons hp.1.symm (.cons a1 (.cons a2 (.cons a3
            (.cons hp'.1 .nil))))) (by simp [Walk.length_cons]; decide)) (by simp)
      have b7 : (clusterDeg G c (some j) (v (i + 2)) : ℝ) + clusterDeg G c (some j) y₃ ≤
          (univ.filter fun p => c p = some j).card := by exact_mod_cast b6
      linarith
  have h1 : ∑ i, (G.degree (v i) : ℝ) = ∑ i, (clusterDeg G c none (v i) : ℝ) +
      ∑ j : Fin M, ∑ i, (clusterDeg G c (some j) (v i) : ℝ) := by
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_clusterDeg c (v i), Fintype.sum_option]
    push_cast
    rfl
  have h2 : ∑ j : Fin M, ((univ.filter fun p => c p = some j).card : ℝ) ≤ Fintype.card V := by
    rw [← Nat.cast_sum, ← card_biUnion]
    · exact Nat.cast_le.2 (card_le_univ _)
    · intro j _ j' _ hne
      refine disjoint_filter.2 fun p _ hp hp' => hne ?_
      rw [hp] at hp'
      exact Option.some_inj.1 hp'
  have h3 : ∑ j : Fin M, ∑ i, (clusterDeg G c (some j) (v i) : ℝ) ≤
      Fintype.card V + M * (Fintype.card V / K) := by
    refine (sum_le_sum fun j _ => hj j).trans ?_
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have h4 : ∑ i, (clusterDeg G c none (v i) : ℝ) ≤ 5 * (α / 2 * Fintype.card V) := by
    refine (sum_le_sum fun i _ => hc' (v i)).trans (le_of_eq ?_)
    rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    norm_num
  have h5 : 5 * ((1 / 5 + α) * Fintype.card V) ≤ ∑ i, (G.degree (v i) : ℝ) := by
    refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ => hd (v i))
    rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    norm_num
  have h6 : (M : ℝ) * (Fintype.card V / K) ≤ α * Fintype.card V := by
    rw [mul_div_assoc', div_le_iff₀ hK0]
    nlinarith
  nlinarith

/-- For `α > 0` one finite graph without odd closed walks of length at most five receives a
homomorphism from every such graph with minimum degree at least `(1/5 + α) n`. -/
theorem exists_target_five {α : ℝ} (hα : 0 < α) :
    ∃ (X : Type) (_ : Fintype X) (F : SimpleGraph X), NoOdd F 5 ∧
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], NoOdd G 5 →
        (1 / 5 + α) * Fintype.card V ≤ G.minDegree → Nonempty (G →g F) := by
  classical
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / (α / 2))
  obtain ⟨K', hK'⟩ := exists_nat_ge (M / α)
  rw [div_lt_iff₀' (by positivity)] at hM
  rw [div_le_iff₀' hα] at hK'
  set K := K' + 1 with hK
  have hMK : (M : ℝ) ≤ α * K := by rw [hK]; push_cast; linarith
  let T := Option (Fin M) → Fin (K + 1)
  let B := ((T × Set T) × Set (T × Set T)) × Set ((T × Set T) × Set (T × Set T))
  have hB : Finite B := by
    have h1 : Finite (T × Set T) := inferInstance
    have h2 : Finite ((T × Set T) × Set (T × Set T)) := inferInstance
    exact inferInstance
  have : Finite (SimpleGraph B) := Finite.of_injective (fun F => F.Adj) fun F F' h =>
    SimpleGraph.ext h
  refine ⟨_, Fintype.ofFinite _, unionGraph B 5, unionGraph_noOdd _ _, fun V _ G _ hG hd => ?_⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨⟨fun v => isEmptyElim v, fun {u} => isEmptyElim u⟩⟩
  have hV0 : 0 < Fintype.card V := Fintype.card_pos
  obtain ⟨c, hc, hc'⟩ := exists_star_clusters G hM hV0
  let τ : V → T := fun v j => ⟨baseType G c K v j, Nat.lt_succ_of_le (baseType_le c K hV0 v j)⟩
  let σ : V → B := refineType G (refineType G (refineType G τ))
  have key : ∀ v w : ZMod 5 → V, (∀ i, G.Adj (v i) (w i)) → (∀ i, σ (w i) = σ (v (i + 1))) →
      False := fun v w h1 h2 =>
    no_closed_five hG hα (fun v => hd.trans (Nat.cast_le.2 (G.minDegree_le_degree v))) hV0
      (Nat.succ_pos K') hMK hc hc' (τ := τ) (fun x y h => funext fun j =>
        congrArg Fin.val (congrFun h j)) h1 h2
  let F : SimpleGraph B :=
    { Adj := fun t t' => ∃ v w, G.Adj v w ∧ σ v = t ∧ σ w = t'
      symm := ⟨fun _ _ ⟨v, w, h, h1, h2⟩ => ⟨w, v, h.symm, h2, h1⟩⟩
      loopless := ⟨fun _ ⟨v, w, h, h1, h2⟩ =>
        key (fun _ => v) (fun _ => w) (fun _ => h) fun _ => h2.trans h1.symm⟩ }
  have hF5 : ∀ (t : B) (p : F.Walk t t), p.length ≠ 5 := by
    intro t p hp
    choose v w h1 h2 h3 using fun i : ZMod 5 =>
      p.adj_getVert_succ (i := i.val) (by rw [hp]; exact ZMod.val_lt i)
    refine key v w h1 fun i => ?_
    rw [h3, h2]
    have hi : (i + 1).val = i.val + 1 ∨ (i.val + 1 = 5 ∧ (i + 1).val = 0) := by
      revert i; decide
    rcases hi with hi | ⟨hi, hi'⟩
    · rw [hi]
    · rw [hi, hi', ← hp, Walk.getVert_length, Walk.getVert_zero]
  have hF : NoOdd F 5 := by
    intro t p hp
    by_contra! hle
    have h1 : p.length = 1 ∨ p.length = 3 ∨ p.length = 5 := by
      obtain ⟨k, hk⟩ := hp; omega
    have hnil : p ≠ .nil := by rintro rfl; simp at h1
    obtain ⟨u, h, q, rfl⟩ := Walk.not_nil_iff.1 (fun h => hnil (Walk.eq_nil_iff_nil.2 h))
    rcases h1 with h1 | h1 | h1
    · exact hF5 _ (.cons h (.cons h.symm (.cons h (.cons h.symm (.cons h q))))) (by
        simp only [Walk.length_cons] at h1 ⊢; omega)
    · exact hF5 _ (.cons h (.cons h.symm (.cons h q))) (by
        simp only [Walk.length_cons] at h1 ⊢; omega)
    · exact hF5 _ _ h1
  exact ⟨⟨fun v => ⟨⟨F, hF⟩, σ v⟩, fun {v w} h => ⟨rfl, v, w, h, rfl, rfl⟩⟩⟩

/-- Without a homomorphic image of the five-cycle there is no odd closed walk of length at most
five. -/
theorem noOdd_five_iff {V : Type*} {G : SimpleGraph V} :
    NoOdd G 5 ↔ ¬ Nonempty (cycleGraph 5 →g G) := by
  constructor
  · rintro h ⟨f⟩
    have e : ∀ i : Fin 5, G.Adj (f i) (f (i + 1)) := fun i => f.map_adj (by revert i; decide)
    exact absurd (h _ (.cons (e 0) (.cons (e 1) (.cons (e 2) (.cons (e 3) (.cons (e 4) .nil)))))
      (by simp [Walk.length_cons]; decide)) (by simp)
  · intro h a p hp
    by_contra! hle
    have h1 : p.length = 1 ∨ p.length = 3 ∨ p.length = 5 := by
      obtain ⟨k, hk⟩ := hp; omega
    have h5 : ∀ (t : V) (p : G.Walk t t), p.length ≠ 5 := by
      intro t p hp
      refine h ⟨⟨fun i : Fin 5 => p.getVert i, fun {i j} hij => ?_⟩⟩
      have e : ∀ i : ℕ, i < 5 → G.Adj (p.getVert i) (p.getVert (i + 1)) := fun i hi =>
        p.adj_getVert_succ (by omega)
      have e5 : p.getVert 5 = p.getVert 0 := by rw [← hp, Walk.getVert_length, Walk.getVert_zero]
      have e4 := e 4 (by norm_num)
      rw [e5] at e4
      have hij' : (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1 ∨ ((i : ℕ) = 4 ∧ (j : ℕ) = 0) ∨
          ((i : ℕ) = 0 ∧ (j : ℕ) = 4) := by
        revert i j; decide
      rcases hij' with hij' | hij' | ⟨hi, hj⟩ | ⟨hi, hj⟩
      · rw [hij']; exact e i i.2
      · rw [hij']; exact (e j j.2).symm
      · rw [hi, hj]; exact e4
      · rw [hi, hj]; exact e4.symm
    have hnil : p ≠ .nil := by rintro rfl; simp at h1
    obtain ⟨u, h', q, rfl⟩ := Walk.not_nil_iff.1 (fun h => hnil (Walk.eq_nil_iff_nil.2 h))
    rcases h1 with h1 | h1 | h1
    · exact h5 _ (.cons h' (.cons h'.symm (.cons h' (.cons h'.symm (.cons h' q))))) (by
        simp only [Walk.length_cons] at h1 ⊢; omega)
    · exact h5 _ (.cons h' (.cons h'.symm (.cons h' q))) (by
        simp only [Walk.length_cons] at h1 ⊢; omega)
    · exact h5 _ _ h1

/-- A graph that contains a homomorphic image of the five-cycle and maps to the five-cycle has
polynomial removal threshold `1/5`. For `H = C₅` this is the case `k = 2` of a theorem of Gishboliner,
Jin and Sudakov. -/
theorem polyRemovalThreshold_eq_fifth {W : Type} [Fintype W] {H : SimpleGraph W}
    (h1 : Nonempty (cycleGraph 5 →g H)) (h2 : Nonempty (H →g cycleGraph 5)) :
    polyRemovalThreshold H = 1 / 5 := by
  obtain ⟨f⟩ := h1
  obtain ⟨g⟩ := h2
  refine le_antisymm (le_of_forall_pos_le_add fun α hα => ?_) ?_
  · obtain ⟨X, _, F, hF, h⟩ := exists_target_five hα
    refine polyRemovalThreshold_le_of_forcesHom (F := F)
      (fun ⟨φ⟩ => noOdd_five_iff.1 hF ⟨φ.comp f⟩) (by positivity) fun m G _ hd hG => ?_
    refine h (Fin m) G (noOdd_five_iff.2 fun ⟨φ⟩ => hG ⟨φ.comp g⟩) ?_
    rwa [Fintype.card_fin]
  · have h3 : circularChromaticNumber (cycleGraph (2 * 2 + 1)) = _ :=
      circularChromaticNumber_cycleGraph (by norm_num)
    have h4 : (5 : ℝ) / 2 ≤ circularChromaticNumber H := by
      have h5 : CircularColourable (cycleGraph (2 * 2 + 1)) (circularChromaticNumber H) :=
        (circularColourable_circularChromaticNumber H).of_hom f
      have h6 := (circularChromaticNumber_le_iff (two_le_circularChromaticNumber H)).2 h5
      rw [h3] at h6
      norm_num at h6
      exact h6
    have h7 := theorem_1 H (two_lt_circularChromaticNumber_iff.1 (by linarith))
    refine le_trans ?_ h7
    rw [le_sub_comm, div_le_iff₀ (by linarith)]
    linarith

end FoxWigdersonRemovalThresholds
