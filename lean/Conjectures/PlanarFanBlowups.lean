import Conjectures.PlanarFanBlowups.Cover
import Conjectures.PlanarFanBlowups.Minors

/-!
# Planar graphs need fan blowups of order larger than `√n`

A formal proof of the theorem in `results/planar-fan-blowups/PROOF.md`.

A *fan* is a path with one more vertex joined to the whole path (`fan`).  The `b`-*blowup* of a
graph replaces vertices by cliques with `b` vertices and edges by complete bipartite graphs
(`blowup`).  Containment is `SimpleGraph.IsContained`, that is, containment as a subgraph.

* `planar_fan_blowups`: for every real `c` and every large `n` some planar graph with `n` vertices
  is not contained in the `b`-blowup of any fan for any `b ≤ c * √n`.
* `planar_bandwidth`: for every real `c` and every large `n` some planar graph `G` with `n`
  vertices is such that `G - X` has bandwidth larger than `c * √n` for every set `X` of at most
  `c * √n` vertices.
* `tendsto_fanNumber`: `β(n) / √n → ∞`, where `β(n)` is the least `b` such that every planar graph
  with `n` vertices is contained in the `b`-blowup of a fan.
* `planar_boundedly_many_centres`: Remark 2 of the written proof, for graphs that become a union of
  disjoint paths after the deletion of at most `s` vertices.
* `k5_minor_free_fans`: fans do not suffice at order `√n` for graphs without a `K₅` minor.

Planarity is `IsPlanar`, the existence of a straight-line drawing without crossings.  The first two
theorems also state that the graph has neither `K₅` nor `K₃,₃` as a minor, in the sense of
`KrillMinorClass.IsMinor`, so they hold for the definition of planarity by excluded minors too.

There is no hypothesis from the literature.  The written proof uses a theorem of Vituškin, Ivanov
and Mel'nikov on Lipschitz images of plane sets.  Here `exists_small_image` replaces it, a finite
statement with a direct proof.
-/

namespace PlanarFanBlowups

open Filter

/-- The common core: planar graphs without a fan cover of order `c * √n`. -/
theorem exists_planar_no_fanCover (c : ℝ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ G : SimpleGraph (Fin n),
    IsPlanar G ∧ ¬ KrillMinorClass.IsMinor (⊤ : SimpleGraph (Fin 5)) G ∧
      ¬ KrillMinorClass.IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G ∧
      ∀ b : ℕ, (b : ℝ) ≤ c * √n → ¬ FanCover G b := by
  obtain ⟨n₀, h⟩ := exists_hard_grid (max c 1) (by positivity)
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨Λ, _, B, par, idx, hinj, hcard, hcov⟩ := h n hn
  let e : Fin n ≃ B ⊕ Λ := (Fintype.equivFinOfCardEq hcard).symm
  let f : (pendantGrid B par).comap e ≃g pendantGrid B par := SimpleGraph.Iso.comap e _
  refine ⟨(pendantGrid B par).comap e, (isPlanar_pendantGrid hinj).of_isContained ⟨f.toCopy⟩,
    fun hm => not_isMinor_completeGraph (hm.mono ⟨f.toCopy⟩),
    fun hm => not_isMinor_completeBipartiteGraph (hm.mono ⟨f.toCopy⟩), fun b hb hG => ?_⟩
  refine hcov b (hb.trans ?_) (hG.of_copy f.symm.toCopy)
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)

/-- **Main theorem.** For every `c` and every sufficiently large `n` there is a planar graph with
`n` vertices that is not contained in the `b`-blowup of any fan for any `b ≤ c * √n`. -/
theorem planar_fan_blowups (c : ℝ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ G : SimpleGraph (Fin n),
    IsPlanar G ∧ ¬ KrillMinorClass.IsMinor (⊤ : SimpleGraph (Fin 5)) G ∧
      ¬ KrillMinorClass.IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G ∧
      ∀ p b : ℕ, (b : ℝ) ≤ c * √n → ¬ G.IsContained (blowup (fan p) b) := by
  obtain ⟨n₀, h⟩ := exists_planar_no_fanCover c
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨G, h1, h2, h3, h4⟩ := h n hn
  exact ⟨G, h1, h2, h3, fun p b hb ⟨f⟩ => h4 b hb ((fanCover_fan p b).of_copy f)⟩

/-- **Bandwidth form.** For every `c` and every sufficiently large `n` there is a planar graph `G`
with `n` vertices such that `G - X` has bandwidth larger than `c * √n` for every set `X` of at most
`c * √n` vertices. -/
theorem planar_bandwidth (c : ℝ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ G : SimpleGraph (Fin n),
    IsPlanar G ∧ ¬ KrillMinorClass.IsMinor (⊤ : SimpleGraph (Fin 5)) G ∧
      ¬ KrillMinorClass.IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G ∧
      ∀ X : Finset (Fin n), (X.card : ℝ) ≤ c * √n →
        c * √n < bandwidth (G.induce {v | v ∉ X}) := by
  obtain ⟨n₀, h⟩ := exists_planar_no_fanCover (max c 1)
  refine ⟨max n₀ 1, fun n hn => ?_⟩
  obtain ⟨G, h1, h2, h3, h4⟩ := h n (le_of_max_le_left hn)
  refine ⟨G, h1, h2, h3, fun X hX => ?_⟩
  by_contra hlt
  push Not at hlt
  have hn1 : (1 : ℝ) ≤ √n := Real.one_le_sqrt.2 (by exact_mod_cast le_of_max_le_right hn)
  have hc : c * √n ≤ max c 1 * √n :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  have h0 : (1 : ℝ) ≤ max c 1 * √n := one_le_mul_of_one_le_of_one_le (le_max_right _ _) hn1
  refine h4 ⌊max c 1 * √n⌋₊ (Nat.floor_le (by positivity)) ?_
  exact fanCover_bandwidth G X (Nat.floor_pos.2 h0) (Nat.le_floor (hX.trans hc))
    (Nat.le_floor (hlt.trans hc))

/-- `β(n)`: the least `b` such that every planar graph with `n` vertices is contained in the
`b`-blowup of a fan. -/
noncomputable def fanNumber (n : ℕ) : ℕ :=
  sInf {b | ∀ G : SimpleGraph (Fin n), IsPlanar G → ∃ p, G.IsContained (blowup (fan p) b)}

/-- The set in the definition of `fanNumber` is not empty, so the least element exists. -/
lemma fanNumber_spec (n : ℕ) (G : SimpleGraph (Fin n)) (hG : IsPlanar G) :
    ∃ p, G.IsContained (blowup (fan p) (fanNumber n)) := by
  refine Nat.sInf_mem (s := {b | ∀ G : SimpleGraph (Fin n), IsPlanar G →
    ∃ p, G.IsContained (blowup (fan p) b)}) ⟨n, fun G _ => ⟨0, ⟨⟨⟨fun v => (none, v), ?_⟩, ?_⟩⟩⟩⟩ G hG
  · intro u v huv
    exact Or.inl ⟨rfl, huv.ne⟩
  · intro u v h
    exact (Prod.mk.inj h).2

/-- **The theorem in terms of `β`.** `β(n) / √n → ∞`. -/
theorem tendsto_fanNumber : Tendsto (fun n : ℕ => (fanNumber n : ℝ) / √n) atTop atTop := by
  refine tendsto_atTop.2 fun c => ?_
  obtain ⟨n₀, h⟩ := planar_fan_blowups c
  filter_upwards [eventually_ge_atTop (max n₀ 1)] with n hn
  obtain ⟨G, hG, -, -, h4⟩ := h n (le_of_max_le_left hn)
  have hpos : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast le_of_max_le_right hn)
  rw [le_div_iff₀ hpos]
  by_contra hlt
  push Not at hlt
  obtain ⟨p, hp⟩ := fanNumber_spec n G hG
  exact h4 p _ hlt.le hp

/-- **A bounded number of centres does not help** (Remark 2).  For all `s` and `c` and all large
`n` some planar graph with `n` vertices is not contained in the `b`-blowup, `b ≤ c * √n`, of any
finite graph `H` that becomes a union of disjoint paths (a subgraph of a path) after the deletion
of a set `T` of at most `s` vertices. -/
theorem planar_boundedly_many_centres (s : ℕ) (c : ℝ) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∃ G : SimpleGraph (Fin n), IsPlanar G ∧
      ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (T : Finset W) (p b : ℕ), T.card ≤ s →
        (H.induce {w | w ∉ T}).IsContained (SimpleGraph.pathGraph p) → (b : ℝ) ≤ c * √n →
          ¬ G.IsContained (blowup H b) := by
  obtain ⟨n₀, h⟩ := exists_planar_no_fanCover ((max 1 s : ℕ) * c)
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨G, h1, -, -, h4⟩ := h n hn
  refine ⟨G, h1, fun W _ H T p b hT hH hb ⟨f⟩ => ?_⟩
  refine h4 (max 1 T.card * b) ?_ ((fanCover_blowup H T hH b).of_copy f)
  have h2 : ((max 1 T.card : ℕ) : ℝ) ≤ (max 1 s : ℕ) := by
    exact_mod_cast max_le_max le_rfl hT
  calc ((max 1 T.card * b : ℕ) : ℝ) = (max 1 T.card : ℕ) * (b : ℝ) := by push_cast; ring
    _ ≤ (max 1 s : ℕ) * (c * √n) := mul_le_mul h2 hb (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _ = (max 1 s : ℕ) * c * √n := by ring

/-- Fans do not suffice at order `√n` for graphs without a `K₅` minor: no constant `c` works for
all `n ≥ 1`. -/
theorem k5_minor_free_fans : ¬ ∃ c : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ G : SimpleGraph (Fin n),
    ¬ KrillMinorClass.IsMinor (⊤ : SimpleGraph (Fin 5)) G →
      ∃ p b : ℕ, (b : ℝ) ≤ c * √n ∧ G.IsContained (blowup (fan p) b) := by
  rintro ⟨c, hc⟩
  obtain ⟨n₀, h⟩ := planar_fan_blowups c
  obtain ⟨G, -, h2, -, h4⟩ := h (max n₀ 1) (le_max_left _ _)
  obtain ⟨p, b, hb, hG⟩ := hc _ (le_max_right _ _) G h2
  exact h4 p b hb hG

/-! ### Fan blowups and bandwidth of a single graph -/

/-- For finite graphs `FanCover G b` is the same as being contained in the `b`-blowup of a fan. -/
theorem fanCover_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (b : ℕ) :
    FanCover G b ↔ ∃ p, G.IsContained (blowup (fan p) b) := by
  classical
  refine ⟨?_, fun ⟨p, ⟨f⟩⟩ => (fanCover_fan p b).of_copy f⟩
  rintro ⟨X, φ, hX, hfib, he⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ v, |φ v| ≤ M := by
    refine ⟨∑ v, (φ v).natAbs, fun v => ?_⟩
    have := Finset.single_le_sum (f := fun v => (φ v).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ v)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this
  let k : V → Option (Fin (2 * M + 1)) := fun v =>
    if v ∈ X then none else some ⟨(φ v + M).toNat, by
      have := abs_le.1 (hM v)
      omega⟩
  have hk0 : ∀ v, v ∈ X → k v = none := fun v h => ite_eq_left h
  have hk1 : ∀ v, v ∉ X → ∃ i : Fin (2 * M + 1), k v = some i ∧ (i.val : ℤ) = φ v + M := by
    intro v h
    refine ⟨_, ite_eq_right h, ?_⟩
    have := abs_le.1 (hM v)
    simp only
    omega
  have hcard : ∀ o, Nonempty ({v // k v = o} ↪ Fin b) := by
    intro o
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_fin, Fintype.card_subtype]
    rcases o with _ | i
    · refine (Finset.card_le_card fun v hv => ?_).trans hX
      by_contra h
      obtain ⟨i, hi, -⟩ := hk1 v h
      rw [(Finset.mem_filter.1 hv).2] at hi
      cases hi
    · have hnot : ∀ v, k v = some i → v ∉ X := fun v hv h => by
        rw [hk0 v h] at hv; cases hv
      refine hfib _ ?_ ((i.val : ℤ) - M) fun v hv => ?_
      · rw [Finset.disjoint_left]
        exact fun v hv => hnot v (Finset.mem_filter.1 hv).2
      · have hv := (Finset.mem_filter.1 hv).2
        obtain ⟨j, hj, hj'⟩ := hk1 v (hnot v hv)
        rw [hv, Option.some.injEq] at hj
        subst hj
        omega
  let ι := fun o => (hcard o).some
  refine ⟨2 * M + 1, ⟨⟨⟨fun v => (k v, ι (k v) ⟨v, rfl⟩), ?_⟩, ?_⟩⟩⟩
  · intro u v huv
    by_cases h : k u = k v
    · refine Or.inl ⟨h, fun h' => huv.ne ?_⟩
      have key : ∀ o (h1 : k u = o), ι (k u) ⟨u, rfl⟩ = ι o ⟨u, h1⟩ := by rintro _ rfl; rfl
      simp only at h'
      rw [key _ h] at h'
      exact congrArg Subtype.val ((ι (k v)).injective h')
    · refine Or.inr ?_
      simp only
      by_cases hu : u ∈ X
      · by_cases hv : v ∈ X
        · exact absurd ((hk0 u hu).trans (hk0 v hv).symm) h
        · obtain ⟨j, hj, -⟩ := hk1 v hv
          rw [hk0 u hu, hj]; trivial
      · obtain ⟨i, hi, hi'⟩ := hk1 u hu
        by_cases hv : v ∈ X
        · rw [hk0 v hv, hi]; trivial
        · obtain ⟨j, hj, hj'⟩ := hk1 v hv
          have h1 := abs_le.1 (he u v hu hv huv)
          rw [hi, hj, Option.some.injEq] at h
          rw [hi, hj]
          change (SimpleGraph.pathGraph _).Adj i j
          rw [SimpleGraph.pathGraph_adj]
          have : i.val ≠ j.val := fun h' => h (Fin.ext h')
          omega
  · intro u v h
    have h0 := (Prod.mk.inj h).1
    have h' := (Prod.mk.inj h).2
    have key : ∀ o (h1 : k u = o), ι (k u) ⟨u, rfl⟩ = ι o ⟨u, h1⟩ := by rintro _ rfl; rfl
    rw [key _ h0] at h'
    exact congrArg Subtype.val ((ι (k v)).injective h')

/-- If at most `b` vertices can be deleted so that the rest has bandwidth at most `b`, then the
graph is contained in the `b`-blowup of a fan. -/
theorem isContained_of_bandwidth {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (X : Finset V) {b : ℕ} (hb : 0 < b) (hX : X.card ≤ b)
    (hG : bandwidth (G.induce {v | v ∉ X}) ≤ b) : ∃ p, G.IsContained (blowup (fan p) b) :=
  (fanCover_iff G b).1 (fanCover_bandwidth G X hb hX hG)

/-- If a graph is contained in the `b`-blowup of a fan, then at most `b` vertices can be deleted so
that the rest has bandwidth at most `2 * b - 1`. -/
theorem exists_bandwidth_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {p b : ℕ}
    (h : G.IsContained (blowup (fan p) b)) :
    ∃ X : Finset V, X.card ≤ b ∧ bandwidth (G.induce {v | v ∉ X}) ≤ 2 * b - 1 := by
  classical
  obtain ⟨X, φ, hX, hfib, he⟩ := (fanCover_iff G b).2 ⟨p, h⟩
  refine ⟨X, hX, Nat.sInf_le ?_⟩
  let U := {v | v ∉ X}
  let key : U → ℤ ×ₗ Fin (Fintype.card U) := fun v => toLex (φ v, Fintype.equivFin U v)
  have hkey : Function.Injective key := fun u v h =>
    (Fintype.equivFin U).injective (congrArg Prod.snd (toLex.injective h))
  let _ : LinearOrder U := LinearOrder.lift' key hkey
  have hmono : ∀ u v : U, u ≤ v → φ u ≤ φ v := by
    intro u v h
    have h : key u ≤ key v := h
    rcases Prod.Lex.le_iff.1 h with h | h
    · exact h.le
    · exact h.1.le
  let e : U ≃o Fin (Fintype.card U) := (Fintype.orderIsoFinOfCardEq U rfl).symm
  have hfib' : ∀ i, (Finset.univ.filter fun v : U => φ v = i).card ≤ b := by
    intro i
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    refine hfib _ ?_ i ?_
    · rw [Finset.disjoint_left]
      intro v hv
      obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hv
      exact w.2
    · intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
      exact (Finset.mem_filter.1 hw).2
  have main : ∀ u v : U, u ≤ v → φ v ≤ φ u + 1 → (e v : ℕ) - (e u : ℕ) ≤ 2 * b - 1 := by
    intro u v huv hφ
    have h1 : (Finset.Icc (e u) (e v)).card ≤ b + b := by
      rw [← Finset.card_map e.symm.toEquiv.toEmbedding]
      refine (Finset.card_le_card (t := (Finset.univ.filter fun w : U => φ w = φ u) ∪
        Finset.univ.filter fun w : U => φ w = φ u + 1) fun w hw => ?_).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add (hfib' _) (hfib' _)))
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hw
      rw [Finset.mem_Icc] at hi
      have h2 := hmono u (e.symm i) (e.le_symm_apply.2 hi.1)
      have h3 := hmono (e.symm i) v (e.symm_apply_le.2 hi.2)
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      change φ (e.symm i) = _ ∨ φ (e.symm i) = _
      omega
    rw [Fin.card_Icc] at h1
    omega
  refine ⟨e.toEquiv, fun u v huv => ?_⟩
  have h1 := abs_le.1 (he u v u.2 v.2 huv)
  change |((e u : ℕ) : ℤ) - (e v : ℕ)| ≤ _
  rcases le_total u v with h | h
  · have h2 := main u v h (by omega)
    have h3 : (e u : ℕ) ≤ e v := e.monotone h
    exact abs_le.2 ⟨by omega, by omega⟩
  · have h2 := main v u h (by omega)
    have h3 : (e v : ℕ) ≤ e u := e.monotone h
    exact abs_le.2 ⟨by omega, by omega⟩

end PlanarFanBlowups
