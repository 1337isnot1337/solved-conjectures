import Conjectures.StrongColorability.Sampling
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Strong colorability at fixed partition width

Let `F k d` be the largest number of colors that is necessary for a strong coloring, over all finite
graphs of maximum degree at most `d` and all partitions into parts of at most `k` vertices. A strong
coloring is a proper coloring that uses distinct colors in each part. The main theorem is

`F k d = (1 + o(1)) max k (2 d)`, uniformly for `1 ≤ d ≤ k`, as `k` tends to infinity.

It is `F_asymptotic`, and `F_bounds` is the form with an explicit `ρ`. There is no condition on the
number of vertices, and none on the number of neighbors of a vertex in another part. The theorem does not
settle the strong colorability conjecture, which asks for `F (2 d) d = 2 d`.

* `local_sampling` gives random partial independent transversals with equal probabilities in each part,
  where every decision uses only nearby independent inputs.
* `packing` colors all but a small proportion of every part and of every neighborhood. `packing_extra`
  colors the rest with a few extra colors.
* `extra_palette` bounds the number of vertices with an extra color in every part and neighborhood.
* `lower_example` gives the graphs for the lower bound, and `F_isGreatest` shows that the maximum in the
  definition of `F` exists.

The proof of the local sampling theorem uses a local search for stars, in `Search` and `Stars`, which is
repeated for integer weights, in `Weights`, `Value` and `Arbitrary`, and for real weights, in
`Comparable`, `RealRule` and `Color`. A sample of each part, in `Sample`, and a fixed point, in `Brouwer`
and `CellSampling`, complete it. The packing theorem uses bounded differences and the local lemma, in
`Hits` and `Batch`, and repeated batches of colors, in `Packing` and `Iterate`.
-/

namespace StrongColorability

open Finset Filter Topology Asymptotics
open scoped Classical
noncomputable section

variable {V ι : Type}

/-! ### The packing theorem -/

/-- The graph `G` with the elements of `X` as additional isolated vertices. -/
def addIsolated (G : SimpleGraph V) (X : Type) : SimpleGraph (V ⊕ X) where
  Adj a b := ∃ u v, a = .inl u ∧ b = .inl v ∧ G.Adj u v
  symm.symm := fun _ _ ⟨u, v, h1, h2, h3⟩ => ⟨v, u, h2, h1, h3.symm⟩
  loopless.irrefl := fun _ ⟨_, _, h1, h2, h3⟩ => h3.ne (Sum.inl_injective (h1.symm.trans h2))

/-- Add isolated vertices to the short parts. -/
lemma pad [Fintype V] [Fintype ι] {k d : ℕ} {G : SimpleGraph V} {part : V → ι}
    (h : Fits k d G part) : ∃ (W : Type) (_ : Fintype W) (f : V → W) (H : SimpleGraph W)
      (p : W → ι), Function.Injective f ∧ (∀ u v, H.Adj (f u) (f v) ↔ G.Adj u v) ∧
      (∀ v, p (f v) = part v) ∧ (∀ w, (univ.filter (H.Adj w)).card ≤ d) ∧
      ∀ i, (piece p univ i).card = k := by
  let X := Σ i : ι, Fin (k - (univ.filter fun v => part v = i).card)
  refine ⟨V ⊕ X, inferInstance, Sum.inl, addIsolated G X, Sum.elim part Sigma.fst, Sum.inl_injective,
    fun u v => ⟨?_, fun e => ⟨u, v, rfl, rfl, e⟩⟩, fun _ => rfl, fun w => ?_, fun i => ?_⟩
  · rintro ⟨u', v', h1, h2, h3⟩
    rwa [Sum.inl_injective h1, Sum.inl_injective h2]
  · rcases w with v | x
    · refine (card_le_card (t := (univ.filter (G.Adj v)).image Sum.inl) fun w hw => ?_).trans
        (card_image_le.trans (h.deg v))
      obtain ⟨u', v', h1, h2, h3⟩ := (mem_filter.1 hw).2
      rw [h2]
      exact mem_image_of_mem _ (by rw [Sum.inl_injective h1]; simpa using h3)
    · rw [filter_false_of_mem, card_empty]
      · exact Nat.zero_le _
      · rintro w - ⟨u', v', h1, -⟩
        simp at h1
  · rw [piece, card_filter, Fintype.sum_sum_type, Fintype.sum_sigma]
    refine Eq.trans (congrArg₂ (· + ·) (x' := (univ.filter fun v => part v = i).card)
      (y' := k - (univ.filter fun v => part v = i).card) ?_ ?_) (Nat.add_sub_cancel' (h.size i))
    · rw [card_filter]
      exact sum_congr rfl fun v _ => by by_cases e : part v = i <;> simp [e]
    · rw [sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · simp

/-- **The packing theorem.** Let `0 < ε` and `0 < η < 1`, let `k` be sufficiently large, and let
`(2 + ε) d ≤ k`. Let `G` be a finite graph of maximum degree at most `d` with parts of at most `k`
vertices. Then there is a set `U` with at most `η k` vertices in every part and in every neighborhood,
and the graph outside `U` has a strong coloring with at most `(1 - η / 4) k` colors. -/
theorem packing {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (hη1 : η < 1) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ d : ℕ, (2 + ε) * d ≤ k → ∀ (V ι : Type) [Fintype V] [Fintype ι]
      (G : SimpleGraph V) (part : V → ι), Fits k d G part →
      ∃ U : Finset V, (∀ i, ((U.filter fun v => part v = i).card : ℝ) ≤ η * k) ∧
        (∀ v, ((U.filter (G.Adj v)).card : ℝ) ≤ η * k) ∧
        ∃ N : ℕ, (N : ℝ) ≤ (1 - η / 4) * k ∧
          ((joined G part).induce {v | v ∉ U}).Colorable N := by
  obtain ⟨k₀, H⟩ := packing_equal hε hη hη1
  refine ⟨k₀, fun k hk d hd V ι _ _ G part h => ?_⟩
  obtain ⟨W, _, f, K, p, inj, adj, hp, hdeg, hsize⟩ := pad h
  obtain ⟨N, U, c, hN, few, proper, test⟩ := H k hk d hd W ι K p hdeg hsize
  have bound : ∀ (S : Finset V) (x : ι ⊕ W), (∀ v ∈ S, f v ∈ tst K p U x) →
      (S.card : ℝ) ≤ η * k := fun S x hS => by
    refine le_trans ?_ (test x)
    rw [← card_image_of_injective S inj]
    exact Nat.cast_le.2 (card_le_card fun w hw => by
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
      exact hS v hv)
  have mem : ∀ v, v ∈ univ.filter (fun v => f v ∈ U) ↔ f v ∈ U := fun v => by simp
  refine ⟨univ.filter fun v => f v ∈ U, fun i => bound _ (.inl i) fun v hv => ?_,
    fun v => bound _ (.inr (f v)) fun w hw => ?_, N, hN, ?_⟩
  · obtain ⟨h1, h2⟩ := mem_filter.1 hv
    exact mem_piece.2 ⟨(mem v).1 h1, (hp v).trans h2⟩
  · obtain ⟨h1, h2⟩ := mem_filter.1 hw
    exact mem_filter.2 ⟨(mem w).1 h1, (adj v w).2 h2⟩
  · refine ⟨.mk (fun v => ⟨c (f v), few _ fun h => v.2 ((mem v).2 h)⟩) fun {v w} hvw e => ?_⟩
    have hvw : (joined G part).Adj v w := hvw
    refine proper (f v) (fun h => v.2 ((mem v).2 h)) (f w) (fun h => w.2 ((mem w).2 h))
      (inj.ne hvw.1) ?_ (congrArg Fin.val e)
    rw [adj, hp, hp]
    exact hvw.2

/-- Extra colors for the remaining set. If the graph outside `U` has a strong coloring with `N` colors
and `U` has at most `a` vertices in every part and in every neighborhood, then `G` has a strong coloring
with at most `2 a + 1` extra colors, and the extra colors occur only in `U`. -/
lemma extend_coloring [Fintype V] {G : SimpleGraph V} {part : V → ι} {U : Finset V} {N : ℕ} {a : ℝ}
    (h1 : ∀ i, ((U.filter fun v => part v = i).card : ℝ) ≤ a)
    (h2 : ∀ v, ((U.filter (G.Adj v)).card : ℝ) ≤ a)
    (h : ((joined G part).induce {v | v ∉ U}).Colorable N) (b : ℕ) (hb : N ≤ b) :
    ∃ c : (joined G part).Coloring ℕ, (∀ v, (c v : ℝ) + 1 ≤ b + (2 * a + 1)) ∧
      ∀ v, b ≤ c v → v ∈ U := by
  obtain ⟨c₀⟩ := h
  obtain ⟨c₁, c1, c2⟩ := greedy (joined G part) ⌊2 * a⌋₊ U fun v _ => by
    refine Nat.le_floor ?_
    have e1 := (joined_deg G part U v).trans (Nat.add_le_add_left (card_erase_le) _)
    have e2 : ((U.filter ((joined G part).Adj v)).card : ℝ) ≤ (U.filter (G.Adj v)).card +
      (U.filter fun w => part w = part v).card := by exact_mod_cast e1
    linarith [h1 (part v), h2 v]
  let c : V → ℕ := fun v => if hv : v ∈ U then b + c₁ v else c₀ ⟨v, hv⟩
  have cU : ∀ v ∈ U, c v = b + c₁ v := fun v hv => dite_eq_left hv
  have cN : ∀ v, ∀ hv : v ∉ U, c v = c₀ ⟨v, hv⟩ := fun v hv => dite_eq_right hv
  have lt : ∀ v, ∀ hv : v ∉ U, c v < b := fun v hv => by
    rw [cN v hv]; exact (c₀ ⟨v, hv⟩).2.trans_le hb
  refine ⟨.mk c fun {v w} hvw => ?_, fun v => ?_, fun v hv => ?_⟩
  · by_cases hv : v ∈ U <;> by_cases hw : w ∈ U
    · rw [cU v hv, cU w hw]
      exact fun e => c2 v hv w hw hvw (Nat.add_left_cancel e)
    · have := lt w hw
      rw [cU v hv]; omega
    · have := lt v hv
      rw [cU w hw]; omega
    · rw [cN v hv, cN w hw]
      exact fun e => c₀.valid (show ((joined G part).induce {v | v ∉ U}).Adj ⟨v, hv⟩ ⟨w, hw⟩ from hvw)
        (Fin.ext e)
  · have a0 : 0 ≤ a := (Nat.cast_nonneg _).trans (h2 v)
    show (c v : ℝ) + 1 ≤ _
    by_cases hv : v ∈ U
    · rw [cU v hv]
      have e1 := Nat.floor_le (show 0 ≤ 2 * a by linarith)
      have e2 : (c₁ v : ℝ) ≤ ⌊2 * a⌋₊ := Nat.cast_le.2 (c1 v hv)
      push_cast
      linarith
    · have : (c v : ℝ) + 1 ≤ b := by exact_mod_cast lt v hv
      linarith
  · by_contra hU
    exact absurd hv (not_le.2 (lt v hU))

/-- The form of the packing theorem with extra colors: a strong coloring in which at most `2 η k + 1`
extra colors are added to at most `(1 - η / 4) k` colors, for this partition into parts of at most `k`
vertices. -/
theorem packing_extra {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (hη1 : η < 1) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ d : ℕ, (2 + ε) * d ≤ k → ∀ (V ι : Type) [Fintype V] [Fintype ι]
      (G : SimpleGraph V) (part : V → ι), Fits k d G part →
      ∃ N : ℕ, (N : ℝ) ≤ (1 - η / 4) * k ∧ ∃ c : (joined G part).Coloring ℕ,
        ∀ v, (c v : ℝ) + 1 ≤ N + (2 * (η * k) + 1) := by
  obtain ⟨k₀, H⟩ := packing hε hη hη1
  refine ⟨k₀, fun k hk d hd V ι _ _ G part h => ?_⟩
  obtain ⟨U, h1, h2, N, hN, hc⟩ := H k hk d hd V ι G part h
  obtain ⟨c, hc, -⟩ := extend_coloring h1 h2 hc N le_rfl
  exact ⟨N, hN, c, hc⟩

/-! ### The separate palette -/

/-- **The extra palette.** Let `0 < ρ < 1`, and let `b = max k (2 d)` be sufficiently large. Every finite
graph of maximum degree at most `d` with parts of at most `k` vertices has a strong coloring with at
most `(1 + ρ) b` colors `0, 1, …` in which fewer than `ρ b / 3` vertices of every part and of every
neighborhood have an extra color, that is, a color that is not below `b`. -/
theorem extra_palette {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ b₀ : ℕ, ∀ k d : ℕ, b₀ ≤ max k (2 * d) → ∀ (V ι : Type) [Fintype V] [Fintype ι]
      (G : SimpleGraph V) (part : V → ι), Fits k d G part →
      ∃ c : (joined G part).Coloring ℕ, (∀ v, (c v : ℝ) + 1 ≤ (1 + ρ) * (max k (2 * d) : ℕ)) ∧
        (∀ i, ((univ.filter fun v => part v = i ∧ max k (2 * d) ≤ c v).card : ℝ) <
          ρ * (max k (2 * d) : ℕ) / 3) ∧
        ∀ v, ((univ.filter fun w => G.Adj v w ∧ max k (2 * d) ≤ c w).card : ℝ) <
          ρ * (max k (2 * d) : ℕ) / 3 := by
  obtain ⟨k₀, H⟩ := packing (ε := ρ / 64) (η := ρ / 4) (by positivity) (by positivity) (by linarith)
  obtain ⟨b₁, hb₁⟩ := exists_nat_ge (128 / ρ)
  refine ⟨max k₀ b₁, fun k d hb V ι _ _ G part h => ?_⟩
  set b := max k (2 * d) with hbdef
  have b0 : 128 / ρ ≤ b := hb₁.trans (Nat.cast_le.2 ((le_max_right _ _).trans hb))
  rw [div_le_iff₀ hρ] at b0
  have b0' : (0 : ℝ) < b := by
    by_contra hc
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hρ.le
    linarith
  set K := ⌈(1 + ρ / 128) * b⌉₊ with hK
  have K1 : (1 + ρ / 128) * b ≤ K := Nat.le_ceil _
  have K2 : (K : ℝ) ≤ (1 + ρ / 64) * b := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ (1 + ρ / 128) * (b : ℝ) by positivity)).le
    rw [← hK] at this
    linarith
  have bK : b ≤ K := by
    have : (b : ℝ) ≤ K := by nlinarith
    exact_mod_cast this
  have db : 2 * (d : ℝ) ≤ b := by exact_mod_cast le_max_right k (2 * d)
  have dK : (2 + ρ / 64) * (d : ℝ) ≤ K := by nlinarith
  have ρb : 0 < ρ * b := by positivity
  have ρρ : ρ * (ρ * b) ≤ ρ * b := mul_le_of_le_one_left ρb.le hρ1.le
  obtain ⟨U, h1, h2, N, hN, hc⟩ := H K (((le_max_left _ _).trans hb).trans bK) d dK V ι G part
    ⟨h.deg, fun i => (h.size i).trans ((le_max_left _ _).trans bK)⟩
  have aK : ρ / 4 * K < ρ * b / 3 := by nlinarith
  have Nb : N ≤ b := by
    have : (N : ℝ) ≤ b := by nlinarith
    exact_mod_cast this
  obtain ⟨c, c1, c2⟩ := extend_coloring h1 h2 hc b Nb
  refine ⟨c, fun v => (c1 v).trans ?_, fun i => lt_of_le_of_lt ?_ aK,
    fun v => lt_of_le_of_lt ?_ aK⟩
  · linarith
  · refine le_trans (Nat.cast_le.2 (card_le_card fun v hv => ?_)) (h1 i)
    obtain ⟨-, e1, e2⟩ := mem_filter.1 hv
    exact mem_filter.2 ⟨c2 v e2, e1⟩
  · refine le_trans (Nat.cast_le.2 (card_le_card fun w hw => ?_)) (h2 v)
    obtain ⟨-, e1, e2⟩ := mem_filter.1 hw
    exact mem_filter.2 ⟨c2 w e2, e1⟩

/-! ### The asymptotic value of `F` -/

/-- The upper bound for `F`. -/
theorem F_le {ρ : ℝ} (hρ : 0 < ρ) : ∃ b₀ : ℕ, ∀ k d : ℕ, b₀ ≤ max k (2 * d) →
    (F k d : ℝ) ≤ (1 + ρ) * (max k (2 * d) : ℕ) := by
  have r0 : 0 < min ρ (1 / 2) := by positivity
  obtain ⟨b₀, H⟩ := extra_palette r0 ((min_le_right _ _).trans_lt (by norm_num))
  refine ⟨b₀, fun k d hb => ?_⟩
  have pos : (0 : ℝ) ≤ (1 + min ρ (1 / 2)) * (max k (2 * d) : ℕ) := by positivity
  have h : F k d ≤ ⌊(1 + min ρ (1 / 2)) * (max k (2 * d) : ℕ)⌋₊ := by
    refine F_le_iff.2 fun V ι _ _ G part h => ?_
    obtain ⟨c, hc, -⟩ := H k d hb V ι G part h
    exact ⟨.mk (fun v => ⟨c v, Nat.le_floor (by rw [Nat.cast_add_one]; exact hc v)⟩) fun {v w} hvw e =>
      c.valid hvw (congrArg Fin.val e)⟩
  refine ((Nat.cast_le.2 h).trans (Nat.floor_le pos)).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith [min_le_left ρ (1 / 2)]) (Nat.cast_nonneg _)

/-- **The asymptotic value of `F`.** For every `ρ > 0` and all sufficiently large `k`, the value `F k d`
lies between `max k (2 d)` and `(1 + ρ) max k (2 d)`, for every `d` with `1 ≤ d ≤ k`. -/
theorem F_bounds {ρ : ℝ} (hρ : 0 < ρ) : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ d : ℕ, 1 ≤ d → d ≤ k →
    max k (2 * d) ≤ F k d ∧ (F k d : ℝ) ≤ (1 + ρ) * (max k (2 * d) : ℕ) := by
  obtain ⟨k₀, H⟩ := F_le hρ
  exact ⟨k₀, fun k hk d _ hdk => ⟨le_F hdk, H k d (hk.trans (le_max_left _ _))⟩⟩

/-- **The main theorem**, `F k d = (1 + o(1)) max k (2 d)` uniformly for `1 ≤ d ≤ k`. There is a function
`o` of `k` alone that tends to `0`, and `F k d / max k (2 d)` lies between `1` and `1 + o k`. -/
theorem F_asymptotic : ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧ ∀ k d : ℕ, 1 ≤ d → d ≤ k →
    (max k (2 * d) : ℕ) ≤ (F k d : ℝ) ∧ (F k d : ℝ) ≤ (1 + o k) * (max k (2 * d) : ℕ) := by
  let q : ℕ → ℕ → NNReal := fun k d => Real.toNNReal (F k d / (max k (2 * d) : ℕ) - 1)
  refine ⟨fun k => ((Icc 1 k).sup (q k) : NNReal), ?_, fun k d hd hdk =>
    ⟨Nat.cast_le.2 (le_F hdk), ?_⟩⟩
  · rw [Metric.tendsto_atTop]
    intro r hr
    obtain ⟨k₀, H⟩ := F_bounds (half_pos hr)
    refine ⟨k₀, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero, NNReal.abs_eq]
    have h : (Icc 1 k).sup (q k) ≤ Real.toNNReal (r / 2) := by
      refine Finset.sup_le fun d hd => Real.toNNReal_le_toNNReal ?_
      obtain ⟨h1, h2⟩ := mem_Icc.1 hd
      have pos : (0 : ℝ) < (max k (2 * d) : ℕ) := Nat.cast_pos.2 (by omega)
      rw [sub_le_iff_le_add, div_le_iff₀ pos, add_comm]
      exact (H k hk d h1 h2).2
    have h' : (((Icc 1 k).sup (q k) : NNReal) : ℝ) ≤ (Real.toNNReal (r / 2) : ℝ) := by exact_mod_cast h
    rw [Real.coe_toNNReal _ (half_pos hr).le] at h'
    linarith
  · have pos : (0 : ℝ) < (max k (2 * d) : ℕ) := Nat.cast_pos.2 (by omega)
    have h : q k d ≤ (Icc 1 k).sup (q k) := Finset.le_sup (mem_Icc.2 ⟨hd, hdk⟩)
    have h' : (F k d / (max k (2 * d) : ℕ) - 1 : ℝ) ≤ ((Icc 1 k).sup (q k) : NNReal) :=
      (Real.le_coe_toNNReal _).trans (by exact_mod_cast h)
    rw [sub_le_iff_le_add, div_le_iff₀ pos, add_comm] at h'
    exact h'

/-- **Width `2 d`.** Here `F (2 d) d = 2 d + o(d)`, and at least `2 d` colors are necessary. -/
theorem F_two_mul : (∀ d, 2 * d ≤ F (2 * d) d) ∧
    (fun d : ℕ => (F (2 * d) d : ℝ) - 2 * d) =o[atTop] fun d : ℕ => (d : ℝ) := by
  have low : ∀ d, 2 * d ≤ F (2 * d) d := fun d =>
    (le_max_left _ _).trans (le_F (k := 2 * d) (d := d) (by omega))
  refine ⟨low, isLittleO_iff.2 fun r hr => ?_⟩
  obtain ⟨k₀, H⟩ := F_le (half_pos hr)
  filter_upwards [eventually_ge_atTop k₀] with d hd
  have h1 := H (2 * d) d ((show k₀ ≤ 2 * d by omega).trans (le_max_left _ _))
  have h2 : ((2 * d : ℕ) : ℝ) ≤ F (2 * d) d := Nat.cast_le.2 (low d)
  rw [max_self] at h1
  push_cast at h1 h2
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (Nat.cast_nonneg d)]
  linarith

end
end StrongColorability

namespace StrongColorability

open Finset PropertyB
open scoped Classical
noncomputable section

/-! ### Additions -/

/-- The greedy bound for `F`. -/
theorem F_le_add (k d : ℕ) : F k d ≤ k + d :=
  F_le_iff.2 fun _ _ _ _ _ _ h => h.colorable

/-- Without edges, exactly `k` colors are necessary. -/
theorem F_zero (k : ℕ) : F k 0 = k :=
  le_antisymm (F_le_add k 0) ((le_max_left k (2 * 0)).trans (le_F (Nat.zero_le k)))

/-- The value `F 1 1 = 2`. Here both bounds are exact. -/
theorem F_one_one : F 1 1 = 2 := le_antisymm (F_le_add 1 1) (le_F (k := 1) (d := 1) le_rfl)

/-- The strong colorability conjecture for the degree `d`, in terms of `F`: equality `F (2 d) d = 2 d`
holds exactly when `2 d` colors always suffice at width `2 d`. -/
theorem F_two_mul_eq_iff (d : ℕ) : F (2 * d) d = 2 * d ↔
    ∀ (V ι : Type) [Fintype V] [Fintype ι] (G : SimpleGraph V) (part : V → ι),
      Fits (2 * d) d G part → (joined G part).Colorable (2 * d) :=
  ⟨fun h => F_le_iff.1 h.le, fun h => le_antisymm (F_le_iff.2 h) (F_two_mul.1 d)⟩

/-- `F k d` colors suffice for graphs and index types in every universe, and the index type can be
infinite. -/
theorem colorable_F.{u, v} {V : Type u} {ι : Type v} [Fintype V] {k d : ℕ} (G : SimpleGraph V)
    (part : V → ι) (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ d)
    (hsize : ∀ i, (univ.filter fun v => part v = i).card ≤ k) :
    ∃ c : V → Fin (F k d), ∀ v w, v ≠ w → (G.Adj v w ∨ part v = part w) → c v ≠ c w := by
  let e := Fintype.equivFin V
  let H : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  let p : Fin (Fintype.card V) → Fin (Fintype.card V) := fun i =>
    e (⟨e.symm i, rfl⟩ : ∃ v, part v = part (e.symm i)).choose
  have hp : ∀ i j, p i = p j ↔ part (e.symm i) = part (e.symm j) := fun i j => by
    have h1 := (⟨e.symm i, rfl⟩ : ∃ v, part v = part (e.symm i)).choose_spec
    have h2 := (⟨e.symm j, rfl⟩ : ∃ v, part v = part (e.symm j)).choose_spec
    constructor
    · intro h
      rw [← h1, ← h2, e.injective h]
    · intro h
      simp only [p, h]
  have fits : Fits k d H p := by
    refine ⟨fun v => ?_, fun i => ?_⟩
    · refine (card_le_card_of_injOn e.symm (fun w hw => ?_) e.symm.injective.injOn).trans
        (hdeg (e.symm v))
      simpa [H] using hw
    · by_cases h : ∃ j, p j = i
      swap
      · refine (card_le_card (t := ∅) fun v hv => ?_).trans (Nat.zero_le _)
        exact absurd ⟨v, by simpa using hv⟩ h
      · obtain ⟨j, h2⟩ := h
        refine (card_le_card_of_injOn e.symm (fun w hw => ?_) e.symm.injective.injOn).trans
          (hsize (part (e.symm j)))
        have h1 : p w = i := by simpa using hw
        simpa using (hp w j).1 (h1.trans h2.symm)
  obtain ⟨c⟩ := F_le_iff.1 le_rfl _ _ H p fits
  refine ⟨fun v => c (e v), fun v w hne h => c.valid ⟨e.injective.ne hne, ?_⟩⟩
  rw [hp, e.symm_apply_apply, e.symm_apply_apply]
  exact h.imp (fun h => by simpa [H] using h) id

/-- **The sampled graph**, display (4) of the local sampling note, without a hypothesis on the rule. For
`0 < ε` and `0 < α < 1` there are constants and a local rule such that the expected weight of the picked
set is at least `(1 - α) ^ 2` times the sum over the cells of the average weights. -/
theorem sampled_rule {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) (hα1 : α < 1) :
    ∃ (s C R : ℕ) (Sh : Type) (_ : Fintype Sh) (_ : Nonempty Sh), 0 < s ∧ 0 < C ∧
      ∀ (ι : Type) [Fintype ι],
      ∃ f : Sh → SimpleGraph (ι × Fin s) → (ι × Fin s → ℝ) → (ι → Fin C) → ι → Option (Fin s),
        LocalRule R f ∧ (∀ G w, Parted G → (∀ a, 0 ≤ w a) → ∀ c col, Pit G w (f c G w col)) ∧
        ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (cell : ι → Finset V) (b d : ℕ),
          (∀ i j v, v ∈ cell i → v ∈ cell j → i = j) → 0 < b → (∀ i, b ≤ (cell i).card) →
          (2 + ε) * d ≤ b →
          (∀ i, ∀ u ∈ cell i, (univ.filter fun v => G.Adj u v ∧ ∃ j, v ∈ cell j).card ≤ d) →
          ∀ w : V → ℝ, (∀ v, 0 ≤ w v) →
            (1 - α) ^ 2 * ∑ i, (∑ v ∈ cell i, w v) / (cell i).card ≤
              av fun c => Ex (slotP (s := s) cell) fun X => Ex (unifW ι C) fun col =>
                ∑ v, w v * if v ∈ picked X (f c (slotG G cell X) (slotW cell w X) col)
                  then (1 : ℝ) else 0 := by
  obtain ⟨D₀, hD₀⟩ := exists_nat_ge (2 * (2 + ε) / (α * ε ^ 2))
  have hD : 2 * (2 + ε) / (α * ε ^ 2) ≤ (D₀ + 1 : ℕ) := hD₀.trans (by push_cast; linarith)
  have hs : 0 < 2 * (D₀ + 1) := by omega
  obtain ⟨C, R, Sh, i1, i2, hC, H⟩ := color_rule (2 * (D₀ + 1)) (D₀ + 1) hs le_rfl hα hα1
  refine ⟨2 * (D₀ + 1), C, R, Sh, i1, i2, hs, hC, fun ι _ => ?_⟩
  obtain ⟨f, loc, hf⟩ := H ι
  refine ⟨f, loc, fun G w h h' => (hf G w h h').1, fun V _ G cell b d hdis hb hbc hd deg w hw => ?_⟩
  rw [sq]
  exact picked_expectation hdis hs hC hα1 hf hb hbc hε hα hd rfl hD deg hw

end
end StrongColorability
