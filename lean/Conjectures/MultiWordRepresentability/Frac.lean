import Conjectures.FractionalErdosHajnal
import Conjectures.SampleCompressionVotes

/-!
# The fractional chromatic number

`chif G` is `FractionalErdosHajnal.fracChromaticNumber G`, the infimum of the total weight of
a fractional colouring. `exists_dual` is linear programming duality, obtained from the
finite minimax theorem of the package. The facts called (F5) in the written proof follow.
-/

namespace MultiWordRepresentability

open Finset SimpleGraph FractionalErdosHajnal

universe u v w

/-- The fractional chromatic number. -/
noncomputable abbrev chif {V : Type u} [Finite V] (G : SimpleGraph V) : ℝ := fracChromaticNumber G

variable {V : Type u} {W : Type v}

theorem chif_nonneg [Finite V] (G : SimpleGraph V) : 0 ≤ chif G := by
  have := Fintype.ofFinite V
  have := le_fracChromaticNumber G (fun _ => 0) (fun _ => le_rfl) 1 one_pos (by simp)
  simpa using this

theorem one_le_chif [Finite V] [Nonempty V] (G : SimpleGraph V) : 1 ≤ chif G := by
  classical
  have := Fintype.ofFinite V
  let a : V := Classical.arbitrary V
  have := le_fracChromaticNumber G (fun v => if v = a then 1 else 0)
    (fun _ => by split_ifs <;> simp) 1 one_pos (fun I _ => by
      rw [Finset.sum_ite_eq']; split_ifs <;> simp)
  simpa using this

theorem nonempty_of_chif_pos [Finite V] {G : SimpleGraph V} (h : 0 < chif G) : Nonempty V := by
  by_contra hV
  rw [not_nonempty_iff] at hV
  have : G.Colorable 0 := ⟨Coloring.mk (fun v => isEmptyElim v) fun {v} => isEmptyElim v⟩
  have := fracChromaticNumber_le_of_colorable this
  simp only [chif, Nat.cast_zero] at *
  linarith

/-- Linear programming duality for the fractional chromatic number: there are weights on the
vertices with total `χ_f(G)` for which every independent set has weight at most one. -/
theorem exists_dual [Fintype V] (G : SimpleGraph V) : ∃ ν : V → ℝ, (∀ v, 0 ≤ ν v) ∧
    ∑ v, ν v = chif G ∧ ∀ I : Finset V, G.IsIndepSet (I : Set V) → ∑ v ∈ I, ν v ≤ 1 := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨fun _ => 0, by simp, ?_, by simp⟩
    by_contra h
    exact (not_nonempty_iff.2 hV) (nonempty_of_chif_pos
      (lt_of_le_of_ne (chif_nonneg G) (by simpa using h)))
  have h1 : 0 < chif G := one_pos.trans_le (one_le_chif G)
  let X := {I : Finset V // G.IsIndepSet (I : Set V)}
  have : Nonempty X := ⟨⟨∅, by simp⟩⟩
  obtain ⟨ν, ⟨hν0, hν1⟩, hν⟩ := SampleCompressionVotes.finite_minimax (R := V) (X := X)
    (fun v I => if v ∈ I.1 then 1 else 0) (1 / chif G) (by
      rintro μ ⟨hμ0, hμ1⟩
      by_contra hc
      push Not at hc
      let cov : V → ℝ := fun v => ∑ I : X, μ I * if v ∈ I.1 then 1 else 0
      obtain ⟨a, -, ha⟩ := exists_min_image univ cov univ_nonempty
      have hm : 1 / chif G < cov a := hc a
      have hm0 : 0 < cov a := (by positivity : 0 < 1 / chif G).trans hm
      let w : Finset V → ℝ := fun I =>
        if h : G.IsIndepSet (I : Set V) then μ ⟨I, h⟩ / cov a else 0
      have hw0 : ∀ I, 0 ≤ w I := fun I => by
        dsimp only [w]
        split_ifs
        · exact div_nonneg (hμ0 _) hm0.le
        · exact le_rfl
      have hsum : ∀ g : Finset V → ℝ, ∑ I, g I * w I = (∑ I : X, g I.1 * μ I) / cov a := by
        intro g
        rw [sum_div, ← sum_filter_of_ne (p := fun I : Finset V => G.IsIndepSet (I : Set V))
          (fun I _ hI => by
            by_contra h
            exact hI (by simp [w, h]))]
        rw [sum_subtype (p := fun I : Finset V => G.IsIndepSet (I : Set V)) _ (by simp)]
        refine sum_congr rfl fun I _ => ?_
        simp only [w, dite_eq_left I.2, mul_div_assoc]
      have hle : chif G ≤ ∑ I, w I := by
        unfold chif
        rw [fracChromaticNumber_eq]
        refine csInf_le (bddBelow_weights G) ⟨w, ⟨hw0, fun I hI => ?_, fun v => ?_⟩, rfl⟩
        · by_contra h
          exact hI (by simp [w, h])
        · have := hsum fun I => if v ∈ I then 1 else 0
          simp only [ite_mul, one_mul, zero_mul] at this
          rw [sum_filter]
          convert (one_le_div hm0).2 (ha v (mem_univ v)) using 1
          rw [this]
          congr 1
          refine sum_congr rfl fun I _ => ?_
          simp
      have := hsum fun _ => 1
      simp only [one_mul] at this
      rw [this, hμ1, le_div_iff₀ hm0] at hle
      rw [div_lt_iff₀ h1] at hm
      linarith)
  refine ⟨fun v => chif G * ν v, fun v => mul_nonneg h1.le (hν0 v), ?_, fun I hI => ?_⟩
  · rw [← mul_sum, hν1, mul_one]
  · have := hν ⟨I, hI⟩
    simp only [mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter] at this
    rw [← mul_sum]
    calc chif G * ∑ v ∈ I, ν v ≤ chif G * (1 / chif G) := by gcongr
      _ = 1 := by field_simp

/-- The dual weights of a set are at most the fractional chromatic number of the subgraph
induced on it. -/
theorem dual_le [Fintype V] {G : SimpleGraph V} {ν : V → ℝ} (h0 : ∀ v, 0 ≤ ν v)
    (h : ∀ I : Finset V, G.IsIndepSet (I : Set V) → ∑ v ∈ I, ν v ≤ 1) (S : Set V)
    [DecidablePred (· ∈ S)] : ∑ v with v ∈ S, ν v ≤ chif (G.induce S) := by
  have := le_fracChromaticNumber (G.induce S) (fun v => ν v) (fun v => h0 v) 1 one_pos
    fun I hI => by
      have := h (I.map (Function.Embedding.subtype _)) (by
        intro x hx y hy hxy
        simp only [coe_map, Function.Embedding.subtype_apply, Set.mem_image] at hx hy
        obtain ⟨x, hx, rfl⟩ := hx
        obtain ⟨y, hy, rfl⟩ := hy
        exact hI hx hy fun h => hxy (congrArg _ h))
      simpa using this
  rw [div_one] at this
  refine le_trans (le_of_eq ?_) this
  exact (sum_subtype _ (by simp) ν)

/-- `χ_f` is monotone under embeddings, in particular under induced subgraphs. -/
theorem chif_le_of_hom [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) : chif G ≤ chif H := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  obtain ⟨ν, h0, h1, h2⟩ := exists_dual G
  have := le_fracChromaticNumber H (fun w => ∑ v with f v = w, ν v)
    (fun w => sum_nonneg fun v _ => h0 v) 1 one_pos fun I hI => by
      have h := h2 (univ.filter fun v => f v ∈ I) (by
        intro x hx y hy hxy hadj
        have hx : f x ∈ I := by simpa using hx
        have hy : f y ∈ I := by simpa using hy
        exact hI hx hy (f.map_adj hadj).ne (f.map_adj hadj))
      rw [← sum_fiberwise_of_maps_to (t := I) (g := f) (by simp)] at h
      refine le_trans (le_of_eq (sum_congr rfl fun w hw => ?_)) h
      rw [filter_filter]
      refine sum_congr (filter_congr fun v _ => ?_) fun _ _ => rfl
      constructor
      · rintro rfl; exact ⟨hw, rfl⟩
      · exact fun h => h.2
  rw [div_one, sum_fiberwise univ f ν, h1] at this
  exact this

theorem chif_le_colorable [Finite V] {G : SimpleGraph V} {n : ℕ} (h : G.Colorable n) :
    chif G ≤ n := fracChromaticNumber_le_of_colorable h

/-- `χ_f` is subadditive over vertex partitions, so one of `p` classes has at least the
fraction `1 / p` of it. -/
theorem exists_class [Finite V] {κ : Type w} [Fintype κ] [Nonempty κ] (G : SimpleGraph V)
    (f : V → κ) : ∃ a, chif G ≤ Fintype.card κ * chif (G.induce {v | f v = a}) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨ν, h0, h1, h2⟩ := exists_dual G
  obtain ⟨a, -, ha⟩ := exists_max_image univ (fun a => chif (G.induce {v | f v = a}))
    univ_nonempty
  refine ⟨a, ?_⟩
  rw [← h1, ← sum_fiberwise (s := univ) (g := f)]
  calc ∑ b, ∑ v with f v = b, ν v ≤ ∑ _b : κ, chif (G.induce {v | f v = a}) :=
        sum_le_sum fun b hb => (dual_le h0 h2 {v | f v = b}).trans (ha b hb)
    _ = _ := by simp

end MultiWordRepresentability
