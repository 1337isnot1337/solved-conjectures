import Conjectures.WiredMinimalSpanningForestEnds.Amenability
import Conjectures.WiredMinimalSpanningForestEnds.Behind
import Conjectures.WiredMinimalSpanningForestEnds.OneEnd

/-!
# One end in the wired minimal spanning forest without unimodularity

Give the edges of an infinite connected locally finite graph independent uniform labels in `[0, 1]`.
The wired minimal spanning forest consists of the edges `e` such that every extended path between
the endpoints of `e` that does not contain `e` has an edge with a larger label.

* `WiredMinimalSpanningForestEnds.ae_oneEnd_of_exponentialTails` is Theorem 2 of the written proof.
  For an infinite connected graph with bounded degrees and positive Cheeger constant, if `G[p_c]`
  almost surely has no infinite component (A) and the finite components have exponential tails for
  every `p ∈ (p_c, 1)` (B), then almost surely every tree of the forest has one end. This is proved
  without further hypotheses.
* `WiredMinimalSpanningForestEnds.ae_oneEnd_of_cover` is the general condition of Remark 2.
* `WiredMinimalSpanningForestEnds.ae_finite_behind` is the last statement of Remark 3: if almost
  surely every tree has one end, then almost surely every vertex has finitely many vertices behind
  it.
* `ae_oneEnd_of_nonamenable` and `ae_oneEnd_of_not_unimodular`, in this file, are the two statements
  of Theorem 1 about quasi-transitive graphs. They assume two published theorems, which are stated
  here as `HutchcroftTheorem` and `HermonHutchcroftTheorem` for all graphs in the class of the
  source.

Theorem 1 also uses that quasi-transitive graphs with a nonunimodular automorphism group are
nonamenable, and that nonamenable graphs have exponential growth. Both facts are proved in
`WiredMinimalSpanningForestEnds.Amenability`.

Statements that hold almost surely are stated with `∀ᵐ`: the exceptional set is contained in a
measurable set of measure zero. No measurability of the event itself is claimed.
-/

open MeasureTheory Set Filter

namespace WiredMinimalSpanningForestEnds

universe u

/-- The edges that have at least one endpoint in `K_p(x)`. -/
def clusterEdges {V : Type*} {G : SimpleGraph V} (U : Labels G) (p : ℝ) (x : V) : Set (Sym2 V) :=
  {e | e ∈ G.edgeSet ∧ ∃ v ∈ cluster U p x, v ∈ e}

/-- **Hutchcroft (2016), Theorem 1**, as a statement: for every connected locally finite
quasi-transitive graph of exponential growth, critical percolation almost surely has no infinite
component. -/
def HutchcroftTheorem : Prop :=
  ∀ (V : Type u) (G : SimpleGraph V), G.Connected → LocallyFinite G → QuasiTransitive G →
    ExponentialGrowth G → NoInfiniteClusterAtCriticality G

/-- **Hermon and Hutchcroft (2021), Theorem 4.1**, as a statement: for every connected locally
finite nonamenable quasi-transitive graph, every `p ∈ (p_c, 1)` and every vertex `x`,
`limsup (1 / n) log P(n ≤ |E(K_p(x))| < ∞) < 0`. That is, for some `c > 0` the probability is at
most `e^{-cn}` for all large `n`. Here `E(K_p(x))` is the set of edges that have an endpoint in
`K_p(x)`. The source also includes `p = 1`. -/
def HermonHutchcroftTheorem : Prop :=
  ∀ (V : Type u) (G : SimpleGraph V), G.Connected → LocallyFinite G → QuasiTransitive G →
    0 < cheeger G → ∀ p, criticalValue G < p → p < 1 → ∀ x : V, ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in atTop, law G {U | (clusterEdges U p x).Finite ∧ n ≤ (clusterEdges U p x).ncard} ≤
        ENNReal.ofReal (Real.exp (-c * n))

variable {V : Type u} {G : SimpleGraph V}

/-- A graph with positive Cheeger constant is infinite. -/
lemma infinite_of_cheeger_pos (hc : G.Connected) (hh : 0 < cheeger G) : Infinite V := by
  by_contra hV
  have : Finite V := not_infinite_iff_finite.1 hV
  have := Fintype.ofFinite V
  have := hc.nonempty
  have h := cheeger_mul_card_le (G := G) Finset.univ
  have h0 : edgeBoundary G ((Finset.univ : Finset V) : Set V) = ∅ :=
    eq_empty_of_forall_notMem fun e ⟨_, _, y, hy, _⟩ ↦ hy (Finset.mem_coe.2 (Finset.mem_univ y))
  rw [h0, ncard_empty, Nat.cast_zero] at h
  have : (0 : ℝ) < (Finset.univ : Finset V).card := by exact_mod_cast Finset.univ_nonempty.card_pos
  exact (mul_pos hh this).not_ge h

/-! ## Uniform constants -/

/-- If a finite component has `k` vertices, then at least `k / 2` edges touch it. -/
private lemma ncard_cluster_le [Infinite V] (hc : G.Connected) (hG : LocallyFinite G)
    {U : Labels G} {p : ℝ} {x : V} (hf : (cluster U p x).Finite) :
    (clusterEdges U p x).Finite ∧ (cluster U p x).ncard ≤ 2 * (clusterEdges U p x).ncard := by
  classical
  have hfE : (clusterEdges U p x).Finite := by
    refine ((hf.biUnion fun v _ ↦ finite_incident hG v).image Subtype.val).subset ?_
    rintro e ⟨he, v, hv, hve⟩
    exact ⟨⟨e, he⟩, mem_biUnion hv hve, rfl⟩
  refine ⟨hfE, ?_⟩
  have hsub : hf.toFinset ⊆ hfE.toFinset.biUnion fun e ↦ e.toFinset := by
    intro v hv
    obtain ⟨w, hvw⟩ := exists_ne v
    obtain ⟨q⟩ := hc.preconnected v w
    cases q with
    | nil => exact (hvw rfl).elim
    | @cons _ y _ h _ =>
      refine Finset.mem_biUnion.2 ⟨s(v, y), hfE.mem_toFinset.2 ⟨h, v, hf.mem_toFinset.1 hv, ?_⟩, ?_⟩
      · exact Sym2.mem_mk_left _ _
      · simp
  rw [ncard_eq_toFinset_card _ hf, ncard_eq_toFinset_card _ hfE, mul_comm]
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _ _ fun e _ ↦ ?_)
  induction e with
  | _ a b => rw [Sym2.toFinset_mk_eq]; exact Finset.card_le_two

/-- The law of the size of `K_p(x)` depends only on the orbit of `x`. -/
private lemma law_size_map (g : G ≃g G) (p : ℝ) (x : V) (n : ℕ) :
    law G {U | (cluster U p (g x)).Finite ∧ n ≤ (cluster U p (g x)).ncard} =
      law G {U | (cluster U p x).Finite ∧ n ≤ (cluster U p x).ncard} := by
  let σ : G.edgeSet ≃ G.edgeSet := g.mapEdgeSet
  let T : Labels G ≃ᵐ Labels G := MeasurableEquiv.piCongrLeft (fun _ ↦ unitInterval) σ.symm
  have hT : ∀ (U : Labels G) e, T U e = U (σ e) := fun U e ↦ by
    have := Equiv.piCongrLeft_apply_apply (fun _ : G.edgeSet ↦ unitInterval) σ.symm U (σ e)
    rwa [Equiv.symm_apply_apply] at this
  have hmp : MeasurePreserving T (law G) (law G) :=
    ⟨T.measurable, Measure.infinitePi_map_piCongrLeft
      (fun _ : G.edgeSet ↦ (volume : Measure unitInterval)) σ.symm⟩
  have hcl : ∀ U : Labels G, cluster U p (g x) = g '' cluster (T U) p x := fun U ↦ by
    have hadj : ∀ a b, (openGraph (T U) p).Adj a b ↔ (openGraph U p).Adj (g a) (g b) := by
      intro a b
      constructor
      · rintro ⟨h, hU⟩
        refine ⟨g.map_adj_iff.2 h, ?_⟩
        have hU : (T U ⟨s(a, b), h⟩ : ℝ) ≤ p := hU
        rwa [hT] at hU
      · rintro ⟨h, hU⟩
        refine ⟨g.map_adj_iff.1 h, ?_⟩
        change (T U ⟨s(a, b), g.map_adj_iff.1 h⟩ : ℝ) ≤ p
        rwa [hT]
    let e : openGraph (T U) p ≃g openGraph U p := ⟨g.toEquiv, fun {a b} ↦ (hadj a b).symm⟩
    ext y
    constructor
    · intro hy
      refine ⟨g.symm y, ?_, g.apply_symm_apply y⟩
      refine (SimpleGraph.Iso.reachable_iff (φ := e)).1 ?_
      change (openGraph U p).Reachable (g x) (g (g.symm y))
      rwa [g.apply_symm_apply]
    · rintro ⟨z, hz, rfl⟩
      exact (SimpleGraph.Iso.reachable_iff (φ := e)).2 hz
  rw [← hmp.measure_preimage_equiv {U | (cluster U p x).Finite ∧ n ≤ (cluster U p x).ncard}]
  congr 1
  ext U
  change (cluster U p (g x)).Finite ∧ n ≤ (cluster U p (g x)).ncard ↔
    (cluster (T U) p x).Finite ∧ n ≤ (cluster (T U) p x).ncard
  rw [hcl, ncard_image_of_injective _ g.injective,
    finite_image_iff g.injective.injOn]

/-- The theorem of Hermon and Hutchcroft gives assumption (B). -/
theorem exponentialTails_of_hermonHutchcroft (hHH : HermonHutchcroftTheorem.{u})
    (hc : G.Connected) (hG : LocallyFinite G) (hQ : QuasiTransitive G) (hh : 0 < cheeger G) :
    ExponentialTails G := by
  classical
  have := infinite_of_cheeger_pos hc hh
  intro p hp hp1
  obtain ⟨F, hF⟩ := hQ
  let good : V → ℝ → ℝ → Prop := fun x c C ↦ ∀ n : ℕ,
    law G {U | (cluster U p x).Finite ∧ n ≤ (cluster U p x).ncard} ≤
      ENNReal.ofReal (C * Real.exp (-c * n))
  have hone : ∀ x, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ good x c C := fun x ↦ by
    obtain ⟨c, hc0, hev⟩ := hHH V G hc hG ⟨F, hF⟩ hh p hp hp1 x
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨c / 2, Real.exp (c * (N + 1)), by positivity, Real.exp_pos _, fun n ↦ ?_⟩
    rw [← Real.exp_add]
    have hn : (n : ℝ) < 2 * ((n / 2 : ℕ) : ℝ) + 2 := by
      have : n < 2 * (n / 2) + 2 := by omega
      exact_mod_cast this
    rcases le_or_gt N (n / 2) with h | h
    · refine ((measure_mono fun U hU ↦ ?_).trans (hN (n / 2) h)).trans
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      · obtain ⟨hf, hle⟩ := hU
        obtain ⟨h1, h2⟩ := ncard_cluster_le hc hG hf
        exact ⟨h1, by omega⟩
      · have h0 : (0 : ℝ) ≤ c * N := by positivity
        nlinarith
    · refine prob_le_one.trans ?_
      rw [ENNReal.one_le_ofReal]
      refine Real.one_le_exp ?_
      have h' : ((n / 2 : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast h
      nlinarith
  have hall : ∀ S : Finset V, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x ∈ S, good x c C := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, 1, one_pos, one_pos, by simp⟩
    | insert a S _ ih =>
      obtain ⟨c₁, C₁, hc₁, hC₁, h₁⟩ := ih
      obtain ⟨c₂, C₂, hc₂, hC₂, h₂⟩ := hone a
      have hmono : ∀ {x c C}, min c₁ c₂ ≤ c → C ≤ max C₁ C₂ → 0 < C → good x c C →
          good x (min c₁ c₂) (max C₁ C₂) := fun {x c C} h1 h2 h3 h n ↦ by
        refine (h n).trans (ENNReal.ofReal_le_ofReal ?_)
        have h4 : -c * n ≤ -min c₁ c₂ * n :=
          mul_le_mul_of_nonneg_right (neg_le_neg h1) n.cast_nonneg
        exact mul_le_mul h2 (Real.exp_le_exp.2 h4) (Real.exp_pos _).le (h3.le.trans h2)
      refine ⟨min c₁ c₂, max C₁ C₂, lt_min hc₁ hc₂, lt_max_of_lt_left hC₁, fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hmono (min_le_right _ _) (le_max_right _ _) hC₂ h₂
      · exact hmono (min_le_left _ _) (le_max_left _ _) hC₁ (h₁ x hx)
  obtain ⟨c, C, hc0, hC0, h⟩ := hall F
  refine ⟨c, C, hc0, hC0, fun x n _ ↦ ?_⟩
  obtain ⟨g, hg⟩ := hF x
  rw [← law_size_map g]
  exact h (g x) hg n

/-! ## Theorem 1 -/

/-- **Theorem 1**, conditional on the theorems of Hutchcroft and of Hermon and Hutchcroft. Let `G`
be a connected locally finite quasi-transitive graph that is nonamenable. Then almost surely every
tree of the wired minimal spanning forest on `G` has one end. -/
theorem ae_oneEnd_of_nonamenable (hH : HutchcroftTheorem.{u}) (hHH : HermonHutchcroftTheorem.{u})
    (hc : G.Connected) (hG : LocallyFinite G) (hQ : QuasiTransitive G) (hh : 0 < cheeger G) :
    ∀ᵐ U ∂law G, ∀ c : (wmsf G U).ConnectedComponent, OneEnd c := by
  have := infinite_of_cheeger_pos hc hh
  obtain ⟨d, hd⟩ := hQ.exists_degreeLE hG
  exact ae_oneEnd_of_exponentialTails hc hd hh
    (hH V G hc hG hQ (exponentialGrowth_of_cheeger_pos hc hd hh))
    (exponentialTails_of_hermonHutchcroft hHH hc hG hQ hh)

/-- **Theorem 1, nonunimodular graphs**, conditional on the same two theorems. Let `G` be a
connected locally finite quasi-transitive graph whose automorphism group is not unimodular. Then
almost surely every tree of the wired minimal spanning forest on `G` has one end. -/
theorem ae_oneEnd_of_not_unimodular (hH : HutchcroftTheorem.{u})
    (hHH : HermonHutchcroftTheorem.{u}) (hc : G.Connected) (hG : LocallyFinite G)
    (hQ : QuasiTransitive G) (hU : ¬ Unimodular G) :
    ∀ᵐ U ∂law G, ∀ c : (wmsf G U).ConnectedComponent, OneEnd c :=
  ae_oneEnd_of_nonamenable hH hHH hc hG hQ (cheeger_pos_of_not_unimodular hc hG hQ hU)

/-! ## The Cheeger constant of Hermon and Hutchcroft -/

/-- The Cheeger constant of Hermon and Hutchcroft: the infimum of `|∂W| / ∑_{v ∈ W} deg v` over the
finite nonempty sets `W`. -/
noncomputable def volumeCheeger {V : Type*} (G : SimpleGraph V) : ℝ :=
  ⨅ W : {W : Finset V // W.Nonempty},
    ((edgeBoundary G W).ncard : ℝ) / ∑ v ∈ (W : Finset V), ((G.neighborSet v).ncard : ℝ)

/-- For a connected graph with at least two vertices and bounded degrees, the two Cheeger constants
are positive together. -/
theorem cheeger_pos_iff_volumeCheeger_pos {V : Type*} {G : SimpleGraph V} [Nontrivial V] {d : ℕ}
    (hc : G.Connected) (hd : DegreeLE G d) : 0 < cheeger G ↔ 0 < volumeCheeger G := by
  have : Nonempty {W : Finset V // W.Nonempty} :=
    ⟨⟨{hc.nonempty.some}, Finset.singleton_nonempty _⟩⟩
  have hdeg : ∀ v, 1 ≤ (G.neighborSet v).ncard := fun v ↦ by
    obtain ⟨w, hw⟩ := exists_ne v
    obtain ⟨p⟩ := hc.preconnected v w
    cases p with
    | nil => exact (hw rfl).elim
    | cons h _ => exact (ncard_pos (hd v).1).2 ⟨_, h⟩
  have hlow : ∀ W : Finset V, (W.card : ℝ) ≤ ∑ v ∈ W, ((G.neighborSet v).ncard : ℝ) := fun W ↦ by
    rw [Finset.cast_card]
    exact Finset.sum_le_sum fun v _ ↦ by exact_mod_cast hdeg v
  have hup : ∀ W : Finset V, ∑ v ∈ W, ((G.neighborSet v).ncard : ℝ) ≤ d * W.card := fun W ↦ by
    rw [mul_comm, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun v _ ↦ by exact_mod_cast (hd v).2
  have hd0 : (0 : ℝ) < d := by
    exact_mod_cast (hdeg hc.nonempty.some).trans (hd _).2
  have hW0 : ∀ W : {W : Finset V // W.Nonempty}, (0 : ℝ) < (W : Finset V).card := fun W ↦ by
    exact_mod_cast W.2.card_pos
  constructor
  · intro h
    refine (div_pos h hd0).trans_le (le_ciInf fun W ↦ ?_)
    rw [div_le_div_iff₀ hd0 ((hW0 W).trans_le (hlow W))]
    calc cheeger G * _ ≤ cheeger G * (d * (W : Finset V).card) :=
          mul_le_mul_of_nonneg_left (hup W) h.le
      _ = cheeger G * (W : Finset V).card * d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (cheeger_mul_card_le _) hd0.le
  · intro h
    refine h.trans_le (le_ciInf fun W ↦ ?_)
    refine (ciInf_le ⟨0, ?_⟩ W).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (hW0 W) (hlow W))
    rintro _ ⟨W, rfl⟩
    positivity

/-- **Hermon and Hutchcroft (2021), Theorem 4.1**, for `p < 1`, with the Cheeger constant of the
source implies the form `HermonHutchcroftTheorem` that is assumed above. -/
theorem hermonHutchcroftTheorem_of_volumeCheeger
    (h : ∀ (V : Type u) (G : SimpleGraph V), G.Connected → LocallyFinite G → QuasiTransitive G →
      0 < volumeCheeger G → ∀ p, criticalValue G < p → p < 1 → ∀ x : V, ∃ c : ℝ, 0 < c ∧
        ∀ᶠ n : ℕ in atTop, law G {U | (clusterEdges U p x).Finite ∧
          n ≤ (clusterEdges U p x).ncard} ≤ ENNReal.ofReal (Real.exp (-c * n))) :
    HermonHutchcroftTheorem.{u} := by
  intro V G hc hG hQ hh
  have := infinite_of_cheeger_pos hc hh
  obtain ⟨d, hd⟩ := hQ.exists_degreeLE hG
  exact h V G hc hG hQ ((cheeger_pos_iff_volumeCheeger_pos hc hd).1 hh)

end WiredMinimalSpanningForestEnds
