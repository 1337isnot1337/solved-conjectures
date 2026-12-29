import Conjectures.PolynomialRemovalThresholdsDense.Examples
import Conjectures.PolynomialRemovalThresholdsDense.Structure
import Conjectures.PolynomialRemovalThresholdsDense.UpperBound

/-!
# Polynomial removal thresholds of 3-chromatic graphs are dense in `[0, 1/3]`

The polynomial removal threshold `δ_poly(H)` of a graph is defined in `Defs`. The main results are

* `theorem_1` (in `LowerBound`): `δ_poly(H) ≥ 1 - 2/χ_c(H)` for every non-bipartite graph `H`;
* `theorem_2` (in `Structure`): graphs with minimum degree at least `(1 - 2q/p + c) n` whose small
  subgraphs are homomorphic to `K_{p/q}` are homomorphic to `K_{p/q}`;
* `theorem_3`: there is a 3-chromatic graph `H` with `1 - 2q/p < δ_poly(H) ≤ 1 - 2q/p + c`;
* `corollary_4a`, `corollary_4a_infinite`, `corollary_4b`: density in `[0, 1/3]`, infinitely many
  values between `1/5` and `1/3`, and `δ_poly(H) > 1/(2k+1)` if `H` has no homomorphism to
  `C_{2k+1}`;
* `exists_between_fifth_third`: some 3-chromatic graph has a value strictly between `1/5` and `1/3`.

The two theorems that the written proof cites are proved as well: `polyRemovalThreshold_le_homThreshold`
is Theorem 1.4 of Gishboliner, Jin and Sudakov, and `multiplicative` (in `Multiplicative`) contains
the theorems of Häggkvist, Hell, Miller and Neumann Lara and of Tardif that the graphs `K_{p/q}` with
`2 ≤ p/q < 4` are multiplicative.
-/

namespace PolynomialRemovalThresholdsDense

open SimpleGraph Finset HomomorphismThresholdPositivity

/-! ## The threshold of the family `𝓘_H` -/

/-- A finite graph is `𝓘_H`-free if and only if it receives no homomorphism from `H`. -/
theorem freeOf_minimalImages_iff {W V : Type} [Finite V] {H : SimpleGraph W} {G : SimpleGraph V} :
    FreeOf (minimalImages H) G ↔ ¬ Nonempty (H →g G) := by
  constructor
  · rintro h ⟨f⟩
    let 𝒮 : Set G.Subgraph := {S | Nonempty (H →g S.coe)}
    have h𝒮 : 𝒮.Nonempty :=
      ⟨⊤, ⟨⟨fun w => ⟨f w, trivial⟩, fun {u v} huv => f.map_adj huv⟩⟩⟩
    obtain ⟨S, hS⟩ := (Set.toFinite 𝒮).exists_minimal h𝒮
    refine h ⟨S.verts, S.coe⟩ ⟨inferInstanceAs (Finite S.verts), hS.1, fun T hT => ?_⟩
      ⟨⟨S.hom, S.hom_injective⟩⟩
    obtain ⟨g⟩ := hT
    have h1 : S.coeSubgraph T ∈ 𝒮 :=
      ⟨⟨fun w => ⟨(g w).1.1, ⟨(g w).1, (g w).2, rfl⟩⟩, fun {u v} huv =>
        (Subgraph.coeSubgraph_adj _ _ _).2 ⟨(g u).1.2, (g v).1.2, g.map_adj huv⟩⟩⟩
    have h2 : S ≤ S.coeSubgraph T := hS.2 h1 (Subgraph.coeSubgraph_le T)
    refine top_le_iff.1 ⟨fun x _ => ?_, fun x y hxy => ?_⟩
    · obtain ⟨z, hz, hzx⟩ := h2.1 x.2
      rwa [← Subtype.ext hzx]
    · obtain ⟨_, _, h3⟩ := (Subgraph.coeSubgraph_adj _ _ _).1 (h2.2 hxy)
      exact h3
  · rintro h ⟨K, F⟩ ⟨-, ⟨f⟩, -⟩ ⟨g⟩
    exact h ⟨g.toHom.comp f⟩

/-- **Theorem 1.4 of Gishboliner, Jin and Sudakov**: `δ_poly(H) ≤ δ_hom(𝓘_H)`. -/
theorem polyRemovalThreshold_le_homThreshold {W : Type} [Fintype W] [Nonempty W]
    (H : SimpleGraph W) :
    polyRemovalThreshold H ≤ famHomThreshold (minimalImages H) (minimalImages H) := by
  refine le_csInf ⟨1, zero_le_one, Empty, inferInstance, ⊥, ?_, fun V _ G _ _ hd => ?_⟩ ?_
  · rw [freeOf_minimalImages_iff]
    rintro ⟨f⟩
    exact (f (Classical.arbitrary W)).elim
  · rcases isEmpty_or_nonempty V with hV | hV
    · exact ⟨⟨fun v => isEmptyElim v, fun {u} => isEmptyElim u⟩⟩
    · rw [one_mul] at hd
      have h1 : Fintype.card V ≤ G.minDegree := by exact_mod_cast hd
      have h2 := G.minDegree_le_degree (Classical.arbitrary V)
      have h3 := G.degree_lt_card_verts (Classical.arbitrary V)
      omega
  · rintro γ ⟨hγ, X, _, F, hF, h⟩
    refine polyRemovalThreshold_le_of_forcesHom (freeOf_minimalImages_iff.1 hF) hγ
      fun m G _ hd hG => h (Fin m) G (freeOf_minimalImages_iff.2 hG) ?_
    rwa [Fintype.card_fin]

/-! ## Theorem 3 -/

/-- Finitely many graphs that are not `r`-circular colourable have a common lower bound in the
homomorphism order that maps to `K₃` and is not `r`-circular colourable. -/
theorem exists_common_source {r : ℝ} (hr : 2 ≤ r) (hr3 : r < 3) {ι : Type*} (s : Finset ι)
    (n : ι → ℕ) (L : ∀ i, SimpleGraph (Fin (n i))) (hL : ∀ i ∈ s, ¬ CircularColourable (L i) r) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W), H.Colorable 3 ∧ ¬ CircularColourable H r ∧
      ∀ i ∈ s, Nonempty (H →g L i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Fin 3, inferInstance, completeGraph (Fin 3),
      by simpa using (completeGraph (Fin 3)).colorable_of_fintype, fun h => ?_, by simp⟩
    have h1 := circularChromaticNumber_completeGraph (n := 3) (by norm_num)
    have h2 := (circularChromaticNumber_le_iff hr).2 h
    rw [h1] at h2
    norm_num at h2
    linarith
  | insert i s _ ih =>
    obtain ⟨W, _, H, h1, h2, h3⟩ := ih fun j hj => hL j (mem_insert_of_mem hj)
    let p₁ : catProd H (L i) →g H := ⟨Prod.fst, fun h => h.1⟩
    let p₂ : catProd H (L i) →g L i := ⟨Prod.snd, fun h => h.2⟩
    refine ⟨W × Fin (n i), inferInstance, catProd H (L i), h1.of_hom p₁, fun h => ?_, fun j hj => ?_⟩
    · rcases multiplicative H (L i) hr (by linarith) h with h | h
      · exact h2 h
      · exact hL i (mem_insert_self _ _) h
    · rcases mem_insert.1 hj with rfl | hj
      · exact ⟨p₂⟩
      · exact (h3 j hj).map fun f => f.comp p₁

/-- **Theorem 3.** Let `p, q` be coprime with `2 < p/q < 3` and let `c > 0`. There is a graph `H` with
`χ(H) = 3` and `1 - 2q/p < δ_poly(H) ≤ 1 - 2q/p + c`. -/
theorem theorem_3 (p q : ℕ) (hco : p.Coprime q) (hpq : 2 * q < p) (hpq' : p < 3 * q)
    {c : ℝ} (hc : 0 < c) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W), H.chromaticNumber = 3 ∧
      1 - 2 * q / p < polyRemovalThreshold H ∧ polyRemovalThreshold H ≤ 1 - 2 * q / p + c := by
  classical
  have : NeZero p := ⟨by omega⟩
  have hq : 0 < q := by omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hpq2 : (2 : ℝ) * q < p := by exact_mod_cast hpq
  have hpq3 : (p : ℝ) < 3 * q := by exact_mod_cast hpq'
  have hr : (2 : ℝ) < p / q := by rwa [lt_div_iff₀ hq0]
  have hr3 : (p : ℝ) / q < 3 := by rwa [div_lt_iff₀ hq0]
  obtain ⟨K, hK⟩ := theorem_2.{0} p q hco hpq hpq' hc
  -- the product of all small graphs that are not homomorphic to `K_{p/q}`
  obtain ⟨W, hW, H, h1, h2, h3⟩ := exists_common_source hr.le hr3
    (univ.filter fun i : Σ k : Fin (K + 1), SimpleGraph (Fin k) =>
      ¬ CircularColourable i.2 ((p : ℝ) / q)) (fun i => i.1) (fun i => i.2)
      fun i hi => (mem_filter.1 hi).2
  have hχ : (p : ℝ) / q < circularChromaticNumber H := by
    rw [← not_le, circularChromaticNumber_le_iff hr.le]
    exact h2
  have hχ0 : 0 < circularChromaticNumber H := by linarith
  have hbip : ¬ H.IsBipartite := two_lt_circularChromaticNumber_iff.1 (hr.trans hχ)
  refine ⟨W, hW, H, ?_, ?_, ?_⟩
  · exact chromaticNumber_eq_iff_colorable_not_colorable.2 ⟨h1, hbip⟩
  · refine lt_of_lt_of_le ?_ (theorem_1 H hbip)
    have : 2 / circularChromaticNumber H < 2 * q / p := by
      rw [div_lt_iff₀ hq0] at hχ
      rw [div_lt_div_iff₀ hχ0 hp0]
      linarith
    linarith
  · refine polyRemovalThreshold_le_of_forcesHom (F := circularClique p q)
      (fun h => h2 ((hom_circularClique_iff_colourable hq).1 h)) ?_ fun m G _ hd hG => ?_
    · have : 2 * (q : ℝ) / p ≤ 1 := (div_le_one hp0).2 hpq2.le
      linarith
    · refine hK (Fin m) G (by rwa [Fintype.card_fin]) fun S hS => ?_
      rw [hom_circularClique_iff_colourable hq]
      by_contra hne
      -- `S` is isomorphic to one of the factors
      have e : S.verts ≃ Fin S.verts.ncard := (Finite.equivFinOfCardEq rfl)
      let φ : S.coe ≃g S.coe.map e.toEmbedding := Iso.map e S.coe
      obtain ⟨f⟩ := h3 ⟨⟨S.verts.ncard, by omega⟩, S.coe.map e.toEmbedding⟩
        (mem_filter.2 ⟨mem_univ _, fun h => hne (h.of_hom φ.toHom)⟩)
      exact hG ⟨S.hom.comp (φ.symm.toHom.comp f)⟩

/-! ## Corollary 4 -/

/-- The set of the values `δ_poly(H)` of finite graphs `H` with chromatic number `3`. -/
def thresholdValues : Set ℝ :=
  {x | ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W), H.chromaticNumber = 3 ∧
    polyRemovalThreshold H = x}

/-- Between two real numbers `x < y` with `0 ≤ x` and `y ≤ 1/3` there is a value of `δ_poly`. -/
theorem exists_value_between {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1 / 3) :
    ∃ z ∈ thresholdValues, x < z ∧ z < y := by
  obtain ⟨ρ, h1, h2⟩ := exists_rat_btwn hxy
  -- `p/q = 2/(1-ρ)`
  let r : ℚ := 2 / (1 - ρ)
  have hρ0 : 0 < ρ := by exact_mod_cast hx.trans_lt h1
  have hρ1 : ρ < 1 / 3 := by
    have : (ρ : ℝ) < ((1 / 3 : ℚ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have h1ρ : 0 < 1 - ρ := by linarith
  have hr2 : 2 < r := by rw [lt_div_iff₀ h1ρ]; linarith
  have hr3 : r < 3 := by rw [div_lt_iff₀ h1ρ]; linarith
  obtain ⟨p, q, hco, hq, hrq⟩ : ∃ p q : ℕ, p.Coprime q ∧ 0 < q ∧ r = p / q := by
    refine ⟨r.num.natAbs, r.den, r.reduced, r.den_pos, ?_⟩
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.2 (by linarith)), Rat.num_div_den]
  have hq0 : (0 : ℚ) < q := by exact_mod_cast hq
  have hr2' := hr2
  have hr3' := hr3
  rw [hrq, lt_div_iff₀ hq0] at hr2'
  rw [hrq, div_lt_iff₀ hq0] at hr3'
  obtain ⟨W, hW, H, h3, h4, h5⟩ := theorem_3 p q hco
    (by exact_mod_cast hr2') (by exact_mod_cast hr3') (c := (y - ρ) / 2) (by linarith)
  have hval : (1 : ℝ) - 2 * q / p = ρ := by
    have h6 : (0 : ℚ) < p := by nlinarith
    have h7 : 1 - 2 * (q : ℚ) / p = ρ := by
      have h8 : (p : ℚ) = 2 / (1 - ρ) * q := by
        rw [← div_eq_iff hq0.ne', ← hrq]
      rw [h8]
      field_simp
      ring
    rw [← h7]
    push_cast
    rfl
  rw [hval] at h4 h5
  exact ⟨_, ⟨W, hW, H, h3, rfl⟩, h1.trans h4, by linarith⟩

/-- **Corollary 4(a).** The values of `δ_poly` on 3-chromatic graphs that lie in `[0, 1/3]` are dense
in `[0, 1/3]`. -/
theorem corollary_4a :
    Set.Icc (0 : ℝ) (1 / 3) ⊆ closure (thresholdValues ∩ Set.Icc 0 (1 / 3)) := by
  rintro x ⟨hx0, hx1⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  have h1 : max 0 (x - ε) < min (1 / 3) (x + ε) := by
    refine max_lt (lt_min (by norm_num) (by linarith)) (lt_min (by linarith) (by linarith))
  obtain ⟨z, hz, h2, h3⟩ := exists_value_between (le_max_left _ _) h1 (min_le_left _ _)
  rw [max_lt_iff] at h2
  rw [lt_min_iff] at h3
  exact ⟨z, ⟨hz, h2.1.le, h3.1.le⟩, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩

/-- **Corollary 4(a)**, second part: infinitely many values of `δ_poly` on 3-chromatic graphs lie
strictly between `1/5` and `1/3`. -/
theorem corollary_4a_infinite : (thresholdValues ∩ Set.Ioo (1 / 5) (1 / 3)).Infinite := by
  intro hfin
  obtain ⟨z₀, hz₀, h1, h2⟩ := exists_value_between (x := 1 / 5) (y := 1 / 3) (by norm_num)
    (by norm_num) le_rfl
  obtain ⟨m, hm⟩ := hfin.exists_minimal ⟨z₀, hz₀, h1, h2⟩
  obtain ⟨z, hz, h3, h4⟩ := exists_value_between (x := 1 / 5) (y := m) (by norm_num) hm.1.2.1
    hm.1.2.2.le
  exact absurd (hm.2 ⟨hz, h3, h4.trans hm.1.2.2⟩ h4.le) (not_le.2 h4)

/-- **Corollary 4(b).** If `H` has no homomorphism to `C_{2k+1}`, `k ≥ 1`, then
`δ_poly(H) > 1/(2k+1)`. -/
theorem corollary_4b {W : Type*} [Fintype W] (H : SimpleGraph W) {k : ℕ} (hk : 1 ≤ k)
    (h : ¬ Nonempty (H →g cycleGraph (2 * k + 1))) :
    1 / (2 * k + 1) < polyRemovalThreshold H := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [hom_cycleGraph_iff hk, not_le] at h
  have h2 : (2 : ℝ) < (2 * k + 1) / k := by rw [lt_div_iff₀ hk0]; linarith
  have hχ : 0 < circularChromaticNumber H := by linarith
  refine lt_of_lt_of_le ?_ (theorem_1 H (not_isBipartite_of_lt (h2.trans h)))
  rw [div_lt_iff₀ hk0] at h
  have h3 : 2 / circularChromaticNumber H < 2 * k / (2 * k + 1) := by
    rw [div_lt_div_iff₀ hχ (by positivity)]
    linarith
  have h4 : 1 / (2 * (k : ℝ) + 1) = 1 - 2 * k / (2 * k + 1) := by field_simp; ring
  linarith

/-- The second question of Gishboliner, Jin and Sudakov: `δ_poly(H) > 1/5` if `H` has no homomorphism
to `C₅`. -/
theorem corollary_4b_five {W : Type*} [Fintype W] (H : SimpleGraph W)
    (h : ¬ Nonempty (H →g cycleGraph 5)) : 1 / 5 < polyRemovalThreshold H := by
  have := corollary_4b H (k := 2) (by norm_num) h
  norm_num at this ⊢
  exact this

/-! ## The source questions in their original form, and `K_{(2k+1)/k} = C_{2k+1}` -/

open SimpleGraph Finset

/-- The first question of Gishboliner, Jin and Sudakov: there is a graph `H` with
`1/5 < δ_poly(H) < 1/3`. It can be chosen with chromatic number `3`. -/
theorem exists_between_fifth_third :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W), H.chromaticNumber = 3 ∧
      1 / 5 < polyRemovalThreshold H ∧ polyRemovalThreshold H < 1 / 3 := by
  obtain ⟨_, ⟨W, hW, H, h3, rfl⟩, h1, h2⟩ :=
    exists_value_between (x := 1 / 5) (y := 1 / 3) (by norm_num) (by norm_num) le_rfl
  exact ⟨W, hW, H, h3, h1, h2⟩

/-- Problem 5.5 of Huang and Liu: some graph `H` with chromatic number `3` has a value `δ_poly(H)`
that is none of the numbers `1/(2k-1)`, `k ≥ 2`. -/
theorem exists_value_ne_odd_reciprocal :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W), H.chromaticNumber = 3 ∧
      ∀ k : ℕ, 2 ≤ k → polyRemovalThreshold H ≠ 1 / (2 * k - 1) := by
  obtain ⟨W, hW, H, h3, h1, h2⟩ := exists_between_fifth_third
  refine ⟨W, hW, H, h3, fun k hk he => ?_⟩
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 : (0 : ℝ) < 2 * k - 1 := by linarith
  rw [he] at h1 h2
  rw [div_lt_div_iff₀ (by norm_num) h0] at h1
  rw [div_lt_div_iff₀ h0 (by norm_num)] at h2
  have h4 : k < 3 := by exact_mod_cast (by linarith : (k : ℝ) < 3)
  have h5 : 2 < k := by exact_mod_cast (by linarith : (2 : ℝ) < k)
  omega

/-- `K_{(2k+1)/k}` is the odd cycle `C_{2k+1}`. The isomorphism is `x ↦ k x`, with inverse
`x ↦ -2 x`. -/
theorem nonempty_cycleGraph_iso_circularClique {k : ℕ} (hk : 1 ≤ k) :
    Nonempty (cycleGraph (2 * k + 1) ≃g circularClique (2 * k + 1) k) := by
  have h2 : (2 * k + 1 : ZMod (2 * k + 1)) = 0 := by
    exact_mod_cast ZMod.natCast_self (2 * k + 1)
  have hv : (1 : ZMod (2 * k + 1)).val = 1 := by
    have := ZMod.val_cast_of_lt (n := 2 * k + 1) (a := 1) (by omega)
    rwa [Nat.cast_one] at this
  let e : ZMod (2 * k + 1) ≃ ZMod (2 * k + 1) :=
    { toFun := fun x => k * x
      invFun := fun x => -2 * x
      left_inv := fun x => by linear_combination (-x) * h2
      right_inv := fun x => by linear_combination (-x) * h2 }
  have key : ∀ d : ZMod (2 * k + 1), k ≤ ((k : ZMod (2 * k + 1)) * d).val ∧
      ((k : ZMod (2 * k + 1)) * d).val ≤ 2 * k + 1 - k ↔
      (-d).val = 1 ∨ d.val = 1 := by
    intro d
    have hd : ∀ z : ZMod (2 * k + 1), z.val = 1 → z = 1 := fun z h => by
      rw [← val_eq_of_cast z, h, Nat.cast_one]
    constructor
    · intro h
      have h3 : ((k : ZMod (2 * k + 1)) * d).val = k ∨
          ((k : ZMod (2 * k + 1)) * d).val = k + 1 := by omega
      have h4 := val_eq_of_cast ((k : ZMod (2 * k + 1)) * d)
      rcases h3 with h3 | h3 <;> rw [h3] at h4
      · right
        have : d = 1 := by linear_combination (d - 1) * h2 + 2 * h4
        rw [this, hv]
      · left
        push_cast at h4
        have : -d = 1 := by linear_combination (1 - d) * h2 - 2 * h4
        rw [this, hv]
    · rintro (h | h)
      · have h3 : (k : ZMod (2 * k + 1)) * d = ((k + 1 : ℕ) : ZMod (2 * k + 1)) := by
          push_cast
          linear_combination (-(k : ZMod (2 * k + 1))) * hd _ h - h2
        rw [h3, ZMod.val_cast_of_lt (by omega)]
        omega
      · rw [hd _ h, mul_one, ZMod.val_cast_of_lt (by omega)]
        omega
  have h : ∀ x y : ZMod (2 * k + 1), (circularClique (2 * k + 1) k).Adj (e x) (e y) ↔
      (x - y).val = 1 ∨ (y - x).val = 1 := fun x y => by
    have h3 : e y - e x = k * (y - x) := (mul_sub (k : ZMod (2 * k + 1)) y x).symm
    rw [circularClique_adj (by omega), h3, key, neg_sub]
  exact ⟨⟨e, fun {x y} => (h x y).trans cycleGraph_adj'.symm⟩⟩

end PolynomialRemovalThresholdsDense
