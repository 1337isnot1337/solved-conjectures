import Conjectures.NearestNeighbourProducts.Products
import Conjectures.PathwidthFourBlowups.Sweep
import Conjectures.TreePartitionsPathwidth.Defs

/-!
# From the sweep to a graph of pathwidth four

* `exists_fragments`: a set of `O(|U| / √q)` vertices leaves only components of order at most `q`.
* `exists_host`: slabs, their components, and the fragments of these components give a map to a
  graph of pathwidth at most four.
-/

namespace PathwidthFourBlowups

open Finset
open scoped Classical

universe u

/-- In a graph without a `K_h` minor, for every `q ≥ 1` a set of at most `C |U| / √q` vertices of `U`
leaves only components with at most `q` vertices. -/
theorem exists_fragments (h : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), NoMinor h G → ∀ (U : Finset V) (q : ℝ), 1 ≤ q →
      ∃ Z ⊆ U, (Z.card : ℝ) ≤ C * U.card / √q ∧
        ∀ K ⊆ U \ Z, Conn G (K : Set V) → (K.card : ℝ) ≤ q := by
  obtain ⟨C₀, hC₀, H⟩ := exists_ordered.{u} h
  refine ⟨48 * C₀, by linarith, fun {V} _ G hG U q hq => ?_⟩
  have hq0 : 0 < √q := Real.sqrt_pos.2 (by linarith)
  -- one balanced separator
  have hsep : ∀ U : Finset V, 1 ≤ U.card → ∃ Y A B : Finset V, Y ⊆ U ∧ A ⊆ U ∧ B ⊆ U ∧
      U ⊆ Y ∪ A ∪ B ∧ (Y.card : ℝ) + A.card + B.card = U.card ∧ (Y.card : ℝ) ≤ 2 * C₀ * √U.card ∧
      (5 : ℝ) * A.card ≤ 3 * U.card ∧ (5 : ℝ) * B.card ≤ 3 * U.card ∧
      ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
    intro U hU
    obtain ⟨X, pos, hXU, hX, hord, hs, -, h0, h2⟩ := H G hG U 1 1 le_rfl le_rfl
    let P : ℕ → Finset V := fun i => (U \ X).filter fun v => pos v = i
    have hP : ∀ i, P i ⊆ U := fun i => (filter_subset _ _).trans sdiff_subset
    have hdis : ∀ i j, i ≠ j → Disjoint (P i) (P j) := fun i j hij => by
      rw [disjoint_left]
      exact fun v hv hv' => hij ((mem_filter.1 hv).2.symm.trans (mem_filter.1 hv').2)
    have hXP : ∀ i, Disjoint X (P i) := fun i =>
      disjoint_of_subset_right (filter_subset _ _) disjoint_sdiff
    have hcov : U ⊆ X ∪ P 1 ∪ P 0 ∪ P 2 := fun v hv => by
      by_cases hvX : v ∈ X
      · simp [hvX]
      · have h3 := hord.le v (mem_coe.2 (mem_sdiff.2 ⟨hv, hvX⟩))
        have h4 : pos v = 0 ∨ pos v = 1 ∨ pos v = 2 := by omega
        simp only [P, mem_union, mem_filter, mem_sdiff]
        tauto
    have hcard : (X ∪ P 1).card + (P 0).card + (P 2).card = U.card := by
      rw [← card_union_of_disjoint, ← card_union_of_disjoint]
      · refine congrArg card (Subset.antisymm ?_ hcov)
        exact union_subset (union_subset (union_subset hXU (hP 1)) (hP 0)) (hP 2)
      · exact disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨hXP 2, hdis 1 2 (by omega)⟩,
          hdis 0 2 (by omega)⟩
      · exact disjoint_union_left.2 ⟨hXP 0, hdis 1 0 (by omega)⟩
    refine ⟨X ∪ P 1, P 0, P 2, union_subset hXU (hP 1), hP 0, hP 2, hcov, by exact_mod_cast hcard,
      ?_, ?_, ?_, ?_⟩
    · have h3 : ((X ∪ P 1).card : ℝ) ≤ X.card + (P 1).card := by exact_mod_cast card_union_le _ _
      have h4 := hs 0 Nat.zero_lt_one
      have h5 : (1 : ℝ) ≤ √U.card := Real.one_le_sqrt.2 (by exact_mod_cast hU)
      simp only [Nat.cast_one, one_pow, mul_one, mul_zero, zero_add] at hX h4
      change ((P 1).card : ℝ) ≤ _ at h4
      nlinarith
    · have h3 : P 0 ⊆ (U \ X).filter fun v => pos v ≠ 2 * 1 := fun v hv => by
        obtain ⟨hv, h4⟩ := mem_filter.1 hv
        exact mem_filter.2 ⟨hv, by omega⟩
      exact_mod_cast (Nat.mul_le_mul_left 5 (card_le_card h3)).trans h2
    · have h3 : P 2 ⊆ (U \ X).filter fun v => pos v ≠ 0 := fun v hv => by
        obtain ⟨hv, h4⟩ := mem_filter.1 hv
        exact mem_filter.2 ⟨hv, by omega⟩
      exact_mod_cast (Nat.mul_le_mul_left 5 (card_le_card h3)).trans h0
    · intro a ha b hb
      obtain ⟨ha, h3⟩ := mem_filter.1 ha
      obtain ⟨hb, h4⟩ := mem_filter.1 hb
      exact hord.sep 0 Nat.zero_lt_one a (mem_coe.2 ha) b (mem_coe.2 hb) (by omega) (by omega)
  rcases lt_or_ge (√q) (20 * C₀) with hsmall | hlarge
  · -- `q` is bounded
    refine ⟨U, subset_rfl, ?_, fun K hK hKc => ?_⟩
    · rw [le_div_iff₀ hq0, mul_comm (48 * C₀)]
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    · obtain ⟨x, hx⟩ := hKc.nonempty
      simpa using hK hx
  have key : ∀ m : ℕ, ∀ U : Finset V, U.card = m → 3 * q ≤ 10 * U.card → ∃ Z ⊆ U,
      (Z.card : ℝ) ≤ 48 * C₀ * U.card / √q - 24 * C₀ * √U.card ∧
        ∀ K ⊆ U \ Z, Conn G (K : Set V) → (K.card : ℝ) ≤ q := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro U hUm hUq
      have hsqU := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) U.card)
      have hsqq := Real.sq_sqrt (by linarith : 0 ≤ q)
      have hU0 := Real.sqrt_nonneg (U.card : ℝ)
      -- square roots of comparable numbers
      have hroot : ∀ x y : ℝ, 0 ≤ y → 3 * y ≤ 10 * x → 545 / 1000 * √y ≤ √x := by
        intro x y hy hxy
        refine Real.le_sqrt_of_sq_le ?_
        rw [mul_pow, Real.sq_sqrt hy]
        linarith
      rcases le_or_gt (U.card : ℝ) q with hle | hgt
      · refine ⟨∅, empty_subset _, ?_, fun K hK _ => ?_⟩
        · have h1 := hroot _ _ (by linarith) hUq
          rw [card_empty, Nat.cast_zero, sub_nonneg, le_div_iff₀ hq0]
          nlinarith [mul_nonneg (by linarith : 0 ≤ C₀) hU0]
        · exact le_trans (Nat.cast_le.2 (card_le_card (hK.trans sdiff_subset))) hle
      have hUpos : 1 ≤ U.card := by
        have : (0 : ℝ) < U.card := by linarith
        exact_mod_cast this
      obtain ⟨Y, A, B, hYU, hAU, hBU, hcov, hsum, hY, hA, hB, hAB⟩ := hsep U hUpos
      have hUr : 20 * C₀ ≤ √U.card := hlarge.trans (Real.sqrt_le_sqrt hgt.le)
      have hY' : 10 * (Y.card : ℝ) ≤ U.card := by nlinarith
      have hA3 : 3 * (U.card : ℝ) ≤ 10 * A.card := by linarith
      have hB3 : 3 * (U.card : ℝ) ≤ 10 * B.card := by linarith
      have hlt : ∀ E : Finset V, (5 : ℝ) * E.card ≤ 3 * U.card → E.card < m := by
        intro E hE
        have h1 : 5 * E.card ≤ 3 * U.card := by exact_mod_cast hE
        omega
      obtain ⟨ZA, hZA, hZA1, hZA2⟩ := ih _ (hlt A hA) A rfl (by linarith)
      obtain ⟨ZB, hZB, hZB1, hZB2⟩ := ih _ (hlt B hB) B rfl (by linarith)
      refine ⟨Y ∪ ZA ∪ ZB, union_subset (union_subset hYU (hZA.trans hAU)) (hZB.trans hBU), ?_,
        fun K hK hKc => ?_⟩
      · have h1 : ((Y ∪ ZA ∪ ZB).card : ℝ) ≤ Y.card + ZA.card + ZB.card := by
          exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
        have h2 := hroot _ _ (Nat.cast_nonneg _) hA3
        have h3 := hroot _ _ (Nat.cast_nonneg _) hB3
        have h4 : 48 * C₀ * (A.card : ℝ) / √q + 48 * C₀ * B.card / √q ≤ 48 * C₀ * U.card / √q := by
          rw [← add_div]
          refine div_le_div_of_nonneg_right ?_ hq0.le
          have : (0 : ℝ) ≤ Y.card := Nat.cast_nonneg _
          nlinarith
        have h5 : 109 / 100 * √U.card * C₀ ≤ (√A.card + √B.card) * C₀ :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have h6 : 0 ≤ √U.card * C₀ := by positivity
        linarith
      · obtain ⟨x, hx⟩ := hKc.nonempty
        have hK' : ∀ v ∈ K, v ∈ A ∨ v ∈ B := fun v hv => by
          have h1 := mem_sdiff.1 (hK hv)
          have h2 := hcov h1.1
          simp only [mem_union, not_or] at h1 h2
          tauto
        have hKZ : ∀ v ∈ K, v ∉ ZA ∧ v ∉ ZB := fun v hv => by
          have h1 := (mem_sdiff.1 (hK hv)).2
          simp only [mem_union, not_or] at h1
          exact ⟨h1.1.2, h1.2⟩
        rcases hK' x hx with hxA | hxB
        · refine hZA2 K (fun v hv => mem_sdiff.2 ⟨?_, (hKZ v hv).1⟩) hKc
          exact KrillMinorClass.subset_of_no_cut (A := (A : Set V)) hKc ⟨x, hx, hxA⟩
            (fun a _ haA b hb hab => (hK' b hb).resolve_right fun hbB => hAB a haA b hbB hab) hv
        · refine hZB2 K (fun v hv => mem_sdiff.2 ⟨?_, (hKZ v hv).2⟩) hKc
          exact KrillMinorClass.subset_of_no_cut (A := (B : Set V)) hKc ⟨x, hx, hxB⟩
            (fun a _ haA b hb hab => (hK' b hb).resolve_left fun hbB =>
              hAB b hbB a haA hab.symm) hv
  rcases le_or_gt (3 * q) (10 * U.card) with h1 | h1
  · obtain ⟨Z, hZ, hZ1, hZ2⟩ := key _ U rfl h1
    exact ⟨Z, hZ, hZ1.trans (sub_le_self _ (by positivity)), hZ2⟩
  · refine ⟨∅, empty_subset _, by simp; positivity, fun K hK _ => ?_⟩
    have h2 : (K.card : ℝ) ≤ U.card := Nat.cast_le.2 (card_le_card (hK.trans sdiff_subset))
    linarith

/-! ## The host graph -/

/-- A graph with a map to `H` whose fibres have at most `m` elements, such that the ends of each edge
go to equal or adjacent vertices, is contained in `H ⊠ K_m`. -/
lemma isContained_of_map {V W : Type*} [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W} {m : ℕ}
    (φ : V → W) (hφ : ∀ w, (univ.filter fun v => φ v = w).card ≤ m)
    (hadj : ∀ u v, G.Adj u v → φ u = φ v ∨ H.Adj (φ u) (φ v)) :
    G.IsContained (NearestNeighbourProducts.strongProduct H (⊤ : SimpleGraph (Fin m))) := by
  have hc : ∀ w, ∃ c : V → ℕ, ∀ v, φ v = w → c v < m ∧ ∀ v', φ v' = w → c v = c v' → v = v' := by
    intro w
    obtain ⟨f⟩ : Nonempty ((univ.filter fun v => φ v = w) ↪ Fin m) :=
      Function.Embedding.nonempty_of_card_le (by
        rw [Fintype.card_coe, Fintype.card_fin]; exact hφ w)
    refine ⟨fun v => if hv : v ∈ univ.filter fun v => φ v = w then f ⟨v, hv⟩ else 0, ?_⟩
    intro v hv
    have hv' : v ∈ univ.filter fun v => φ v = w := by simpa using hv
    refine ⟨by simp only [hv', dite_true]; exact (f _).2, fun v' h h' => ?_⟩
    have hv'' : v' ∈ univ.filter fun v => φ v = w := by simpa using h
    simp only [hv', hv'', dite_true] at h'
    exact congrArg Subtype.val (f.injective (Fin.ext h'))
  choose c hc using hc
  have hinj : Function.Injective fun v => (φ v, (⟨c (φ v) v, (hc _ v rfl).1⟩ : Fin m)) := by
    intro u v huv
    obtain ⟨h1, h2⟩ := Prod.mk.inj huv
    have h3 : c (φ u) u = c (φ v) v := congrArg Fin.val h2
    exact (hc _ u rfl).2 v h1.symm (by rw [h3, h1])
  refine ⟨⟨⟨fun v => (φ v, ⟨c (φ v) v, (hc _ v rfl).1⟩), fun {u v} huv => ?_⟩, hinj⟩⟩
  refine ⟨hinj.ne huv.ne, hadj u v huv, ?_⟩
  by_cases h : (⟨c (φ u) u, (hc _ u rfl).1⟩ : Fin m) = ⟨c (φ v) v, (hc _ v rfl).1⟩
  exacts [.inl h, .inr h]

/-- The labels of the vertices of the host graph: the vertex `x`, the vertices `s_i`, the centres `w`
of the components, and the leaves `l`. -/
abbrev Label := Unit ⊕ ℕ ⊕ ℕ ⊕ ℕ

/-- The first position of a label. -/
def lo (b : ℕ) : Label → ℕ
  | .inl _ => 0
  | .inr (.inl i) => i * (b * b)
  | .inr (.inr (.inl j)) => j * b
  | .inr (.inr (.inr p)) => p

/-- The last position of a label. -/
def hi (N b : ℕ) : Label → ℕ
  | .inl _ => N * (b * b)
  | .inr (.inl i) => i * (b * b) + (2 * (b * b) - 1)
  | .inr (.inr (.inl j)) => j * b + (b - 1)
  | .inr (.inr (.inr p)) => p

/-- At most five labels occur at each position. -/
lemma card_labels_le {N b : ℕ} (hb : 1 ≤ b) (E : Finset Label) (p : ℕ) :
    (E.filter fun a => lo b a ≤ p ∧ p ≤ hi N b a).card ≤ 5 := by
  have hbb : 0 < b * b := Nat.mul_pos hb hb
  have hsub : (E.filter fun a => lo b a ≤ p ∧ p ≤ hi N b a) ⊆
      {.inl (), .inr (.inl (p / (b * b))), .inr (.inl (p / (b * b) - 1)),
        .inr (.inr (.inl (p / b))), .inr (.inr (.inr p))} := by
    intro a ha
    obtain ⟨-, h1, h2⟩ := mem_filter.1 ha
    rcases a with a | i | j | q
    · simp
    · simp only [lo, hi] at h1 h2
      have h3 : i ≤ p / (b * b) := (Nat.le_div_iff_mul_le hbb).2 h1
      have h4 : p / (b * b) < i + 2 := (Nat.div_lt_iff_lt_mul hbb).2 (by
        rw [add_mul]; omega)
      have : i = p / (b * b) ∨ i = p / (b * b) - 1 := by omega
      simp only [mem_insert, mem_singleton, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, false_or,
        or_false]
      exact this
    · simp only [lo, hi] at h1 h2
      have h3 : j ≤ p / b := (Nat.le_div_iff_mul_le hb).2 h1
      have h4 : p / b < j + 1 := (Nat.div_lt_iff_lt_mul hb).2 (by rw [add_mul]; omega)
      simp only [mem_insert, mem_singleton, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, false_or,
        or_false]
      omega
    · simp only [lo, hi] at h1 h2
      simp only [mem_insert, mem_singleton, Sum.inr.injEq, reduceCtorEq, false_or]
      omega
  exact (card_le_card hsub).trans card_le_five

/-- **The host graph.**  `G - X` is cut into slabs `V_i` by a function `g`.  Suppose that every slab,
after the deletion of its boundary and of a further set, has only components of order at most `q`,
and that every set of order at most `q` is cut by `a` vertices into components of order at most
`a`.  Then `G` is contained in `H ⊠ K_a` for a graph `H` of pathwidth at most four. -/
theorem exists_host {V : Type u} [Fintype V] {G : SimpleGraph V} {X : Finset V} {g : V → ℕ} {N a : ℕ}
    {q : ℝ} (hX : X.card ≤ a) (hN : ∀ v ∉ X, g v ≤ N)
    (hstep : ∀ u ∈ univ \ X, ∀ v ∈ univ \ X, G.Adj u v → g u ≤ g v + 1) (Z : ℕ → Finset V)
    (hZ : ∀ i, (bdry G (univ \ X) g i ∪ Z i).card ≤ a)
    (hZc : ∀ i, ∀ K ⊆ (((univ \ X).filter fun v => g v = i) \ bdry G (univ \ X) g i) \ Z i,
      Conn G (K : Set V) → (K.card : ℝ) ≤ q)
    (hfrag : ∀ K : Finset V, (K.card : ℝ) ≤ q → ∃ Y ⊆ K, Y.card ≤ a ∧
      ∀ L ⊆ K \ Y, Conn G (L : Set V) → L.card ≤ a) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W), TreePartitionsPathwidth.pathwidth H ≤ 4 ∧
      G.IsContained (NearestNeighbourProducts.strongProduct H (⊤ : SimpleGraph (Fin a))) := by
  let S : ℕ → Finset V := fun i => bdry G (univ \ X) g i
  let R : ℕ → Finset V := fun i => (((univ \ X).filter fun v => g v = i) \ S i) \ Z i
  choose! Y hYK hY hYc using hfrag
  -- the component of `v` in its slab, and the component of `v` in this component
  let κ : V → Finset V := fun v => compF G (R (g v)) v
  let L : V → Finset V := fun v => compF G (κ v \ Y (κ v)) v
  let e := Fintype.equivFin (Finset V)
  let b := Fintype.card (Finset V)
  let c : Finset V → ℕ := fun s => e s
  have hcb : ∀ s, c s < b := fun s => (e s).2
  have hcinj : ∀ {s t}, c s = c t → s = t := fun h => e.injective (Fin.ext h)
  have hb : 1 ≤ b := Fintype.card_pos
  let special : V → Prop := fun v => v ∈ S (g v) ∨ v ∈ Z (g v)
  let φ : V → Label := fun v => if v ∈ X then .inl () else if special v then .inr (.inl (g v)) else
    if v ∈ Y (κ v) then .inr (.inr (.inl (g v * b + c (κ v)))) else
      .inr (.inr (.inr ((g v * b + c (κ v)) * b + c (L v))))
  have hφX : ∀ v, v ∈ X → φ v = .inl () := fun v hv => ite_eq_left hv
  have hφs : ∀ v, v ∉ X → special v → φ v = .inr (.inl (g v)) := fun v hv hs => by
    simp only [φ, hv, hs, ite_true, ite_false]
  have hφw : ∀ v, v ∉ X → ¬ special v → v ∈ Y (κ v) →
      φ v = .inr (.inr (.inl (g v * b + c (κ v)))) := fun v hv hs hy => by
    simp only [φ, hv, hs, hy, ite_true, ite_false]
  have hφl : ∀ v, v ∉ X → ¬ special v → v ∉ Y (κ v) →
      φ v = .inr (.inr (.inr ((g v * b + c (κ v)) * b + c (L v)))) := fun v hv hs hy => by
    simp only [φ, hv, hs, hy, ite_false]
  have hR : ∀ v, v ∉ X → ¬ special v → v ∈ R (g v) := fun v hv hs => by
    simp only [special, not_or] at hs
    simp only [R, mem_sdiff, mem_filter, mem_univ, true_and]
    exact ⟨⟨⟨hv, trivial⟩, hs.1⟩, hs.2⟩
  have hκ : ∀ v, v ∉ X → ¬ special v → v ∈ κ v ∧ (( κ v).card : ℝ) ≤ q := fun v hv hs => by
    have h1 := hR v hv hs
    refine ⟨mem_compF.2 (self_mem_comp (mem_coe.2 h1)), hZc (g v) _ compF_subset ?_⟩
    rw [coe_compF]; exact conn_comp (mem_coe.2 h1)
  have hL : ∀ v, v ∉ X → ¬ special v → v ∉ Y (κ v) → v ∈ L v ∧ (L v).card ≤ a := fun v hv hs hy => by
    have h1 : v ∈ κ v \ Y (κ v) := mem_sdiff.2 ⟨(hκ v hv hs).1, hy⟩
    refine ⟨mem_compF.2 (self_mem_comp (mem_coe.2 h1)), hYc _ (hκ v hv hs).2 _ compF_subset ?_⟩
    rw [coe_compF]; exact conn_comp (mem_coe.2 h1)
  -- a pair of digits
  have hdigit : ∀ {x y r s : ℕ}, r < b → s < b → x * b + r = y * b + s → x = y ∧ r = s := by
    intro x y r s hr hs hxy
    have h1 := congrArg (· / b) hxy
    have h2 := congrArg (· % b) hxy
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr,
      Nat.mod_eq_of_lt hs] at h2
    refine ⟨?_, h2⟩
    subst h2
    exact Nat.eq_of_mul_eq_mul_right hb (Nat.add_right_cancel hxy)
  -- the fibres
  have hfib : ∀ w, (univ.filter fun v => φ v = w).card ≤ a := by
    intro w
    rcases (univ.filter fun v => φ v = w).eq_empty_or_nonempty with h0 | ⟨v₀, hv₀⟩
    · rw [h0]; simp
    have h0 : φ v₀ = w := (mem_filter.1 hv₀).2
    subst h0
    by_cases hX₀ : v₀ ∈ X
    · refine (card_le_card fun v hv => ?_).trans hX
      have h1 := (mem_filter.1 hv).2
      rw [hφX v₀ hX₀] at h1
      by_contra hvX
      by_cases hs : special v
      · rw [hφs v hvX hs] at h1; simp at h1
      · by_cases hy : v ∈ Y (κ v)
        · rw [hφw v hvX hs hy] at h1; simp at h1
        · rw [hφl v hvX hs hy] at h1; simp at h1
    by_cases hs₀ : special v₀
    · refine (card_le_card fun v hv => ?_).trans (hZ (g v₀))
      have h1 := (mem_filter.1 hv).2
      rw [hφs v₀ hX₀ hs₀] at h1
      by_cases hvX : v ∈ X
      · rw [hφX v hvX] at h1; simp at h1
      by_cases hs : special v
      · rw [hφs v hvX hs] at h1
        have h2 : g v = g v₀ := by simpa using h1
        rw [← h2]; exact mem_union.2 hs
      · by_cases hy : v ∈ Y (κ v)
        · rw [hφw v hvX hs hy] at h1; simp at h1
        · rw [hφl v hvX hs hy] at h1; simp at h1
    by_cases hy₀ : v₀ ∈ Y (κ v₀)
    · refine (card_le_card fun v hv => ?_).trans (hY (κ v₀) (hκ v₀ hX₀ hs₀).2)
      have h1 := (mem_filter.1 hv).2
      rw [hφw v₀ hX₀ hs₀ hy₀] at h1
      by_cases hvX : v ∈ X
      · rw [hφX v hvX] at h1; simp at h1
      by_cases hs : special v
      · rw [hφs v hvX hs] at h1; simp at h1
      · by_cases hy : v ∈ Y (κ v)
        · rw [hφw v hvX hs hy] at h1
          have h2 : g v * b + c (κ v) = g v₀ * b + c (κ v₀) := by simpa using h1
          rw [← hcinj (hdigit (hcb _) (hcb _) h2).2]; exact hy
        · rw [hφl v hvX hs hy] at h1; simp at h1
    · refine (card_le_card fun v hv => ?_).trans (hL v₀ hX₀ hs₀ hy₀).2
      have h1 := (mem_filter.1 hv).2
      rw [hφl v₀ hX₀ hs₀ hy₀] at h1
      by_cases hvX : v ∈ X
      · rw [hφX v hvX] at h1; simp at h1
      by_cases hs : special v
      · rw [hφs v hvX hs] at h1; simp at h1
      · by_cases hy : v ∈ Y (κ v)
        · rw [hφw v hvX hs hy] at h1; simp at h1
        · rw [hφl v hvX hs hy] at h1
          have h2 : (g v * b + c (κ v)) * b + c (L v) = (g v₀ * b + c (κ v₀)) * b + c (L v₀) := by
            simpa using h1
          rw [← hcinj (hdigit (hcb _) (hcb _) h2).2]; exact (hL v hvX hs hy).1
  -- the positions of the labels
  have hbb : 1 ≤ b * b := Nat.mul_pos hb hb
  have hlohi : ∀ v, lo b (φ v) ≤ hi (N + 2) b (φ v) := by
    intro v
    rcases φ v with a | i | j | p <;> simp [lo, hi]
  have hslab : ∀ v, v ∉ X → g v * (b * b) ≤ lo b (φ v) ∧ lo b (φ v) < g v * (b * b) + b * b := by
    intro v hvX
    by_cases hs : special v
    · rw [hφs v hvX hs]; simp only [lo]; omega
    have h1 := hcb (κ v)
    have h2 := hcb (L v)
    have h3 : (c (κ v) + 1) * b ≤ b * b := Nat.mul_le_mul_right b h1
    have h4 : (g v * b + c (κ v)) * b = g v * (b * b) + c (κ v) * b := by ring
    rw [add_mul, one_mul] at h3
    by_cases hy : v ∈ Y (κ v)
    · rw [hφw v hvX hs hy]; simp only [lo]; rw [h4]; omega
    · rw [hφl v hvX hs hy]; simp only [lo]; rw [h4]; omega
  -- labels of adjacent vertices meet
  have hmeetX : ∀ u v, u ∈ X → lo b (φ u) ≤ hi (N + 2) b (φ v) ∧ lo b (φ v) ≤ hi (N + 2) b (φ u) := by
    intro u v hu
    rw [hφX u hu]
    refine ⟨Nat.zero_le _, ?_⟩
    by_cases hv : v ∈ X
    · rw [hφX v hv]; exact Nat.zero_le _
    · have h1 := (hslab v hv).2
      have h2 := Nat.mul_le_mul_right (b * b) (hN v hv)
      simp only [hi]
      rw [add_mul]; omega
  have hmeets : ∀ u v, u ∉ X → v ∉ X → special v → g v ≤ g u → g u ≤ g v + 1 →
      lo b (φ u) ≤ hi (N + 2) b (φ v) ∧ lo b (φ v) ≤ hi (N + 2) b (φ u) := by
    intro u v hu hv hs h1 h2
    have h3 := hslab u hu
    have h4 := hlohi u
    have h5 := Nat.mul_le_mul_right (b * b) h1
    have h6 := Nat.mul_le_mul_right (b * b) h2
    rw [add_mul, one_mul] at h6
    rw [hφs v hv hs]
    change lo b (φ u) ≤ g v * (b * b) + (2 * (b * b) - 1) ∧ g v * (b * b) ≤ hi (N + 2) b (φ u)
    omega
  have hmeet : ∀ u v, G.Adj u v → g v ≤ g u → φ u = φ v ∨
      lo b (φ u) ≤ hi (N + 2) b (φ v) ∧ lo b (φ v) ≤ hi (N + 2) b (φ u) := by
    intro u v huv hvu
    by_cases hu : u ∈ X
    · exact .inr (hmeetX u v hu)
    by_cases hv : v ∈ X
    · exact .inr (hmeetX v u hv).symm
    have hu' : u ∈ univ \ X := mem_sdiff.2 ⟨mem_univ _, hu⟩
    have hv' : v ∈ univ \ X := mem_sdiff.2 ⟨mem_univ _, hv⟩
    have h1 := hstep u hu' v hv' huv
    by_cases hsv : special v
    · exact .inr (hmeets u v hu hv hsv hvu h1)
    have hgg : g u = g v := by
      by_contra hne
      exact hsv (.inl (mem_bdry.2 ⟨hv', le_rfl, u, hu', huv.symm, by omega⟩))
    by_cases hsu : special u
    · exact .inr (hmeets v u hv hu hsu hgg.le (by omega)).symm
    -- both vertices are in the same component of the slab
    have hκκ : κ u = κ v := by
      refine coe_injective ?_
      simp only [κ, coe_compF, hgg]
      refine (comp_eq ?_).symm
      have h2 := hR u hu hsu
      rw [hgg] at h2
      exact comp_closed (self_mem_comp (mem_coe.2 h2)) huv (mem_coe.2 (hR v hv hsv))
    have h2 := hcb (L u)
    have h3 := hcb (L v)
    by_cases hyu : u ∈ Y (κ u) <;> by_cases hyv : v ∈ Y (κ v)
    · left; rw [hφw u hu hsu hyu, hφw v hv hsv hyv, hκκ, hgg]
    · right; rw [hφw u hu hsu hyu, hφl v hv hsv hyv, hκκ, hgg]; simp only [lo, hi]; omega
    · right; rw [hφl u hu hsu hyu, hφw v hv hsv hyv, hκκ, hgg]; simp only [lo, hi]; omega
    · left
      have hLL : L u = L v := by
        refine coe_injective ?_
        have h4 := (hκ u hu hsu).1
        rw [hκκ] at hyu h4
        simp only [L, coe_compF, hκκ]
        refine (comp_eq ?_).symm
        exact comp_closed (self_mem_comp (mem_coe.2 (mem_sdiff.2 ⟨h4, hyu⟩))) huv
          (mem_coe.2 (mem_sdiff.2 ⟨(hκ v hv hsv).1, hyv⟩))
      rw [hφl u hu hsu hyu, hφl v hv hsv hyv, hκκ, hgg, hLL]
  -- the graph `H`
  let E : Finset Label := univ.image φ
  let H : SimpleGraph E :=
    { Adj := fun x y => x ≠ y ∧ lo b x ≤ hi (N + 2) b y ∧ lo b y ≤ hi (N + 2) b x
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  refine ⟨E, inferInstance, H, TreePartitionsPathwidth.pathwidth_le_iff.2
    (TreePartitionsPathwidth.pathwidthLE_of_intervals (fun x => lo b x) (fun x => hi (N + 2) b x)
      ?_ (fun _ _ h => h.2.1) fun p => ?_), ?_⟩
  · rintro ⟨x, hx⟩
    obtain ⟨v, -, rfl⟩ := mem_image.1 hx
    exact hlohi v
  · refine le_trans ?_ (card_labels_le (N := N + 2) hb E p)
    refine card_le_card_of_injOn Subtype.val (fun x hx => ?_) Subtype.val_injective.injOn
    have := (mem_filter.1 (mem_coe.1 hx)).2
    exact mem_coe.2 (mem_filter.2 ⟨x.2, this⟩)
  · let ψ : V → E := fun v => ⟨φ v, mem_image_of_mem φ (mem_univ v)⟩
    refine isContained_of_map ψ (fun w => ?_) fun u v huv => ?_
    · refine le_trans (card_le_card fun v hv => ?_) (hfib w)
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      exact congrArg Subtype.val hv
    · by_cases h : φ u = φ v
      · exact .inl (Subtype.ext h)
      · refine .inr ⟨fun h' => h (congrArg Subtype.val h'), ?_⟩
        rcases le_total (g v) (g u) with h1 | h1
        · exact (hmeet u v huv h1).resolve_left h
        · exact ((hmeet v u huv.symm h1).resolve_left (Ne.symm h)).symm

end PathwidthFourBlowups
