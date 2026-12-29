module

public import Conjectures.DisjointConvexTilings.Main
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Logic.Encodable.Pi

/-!
# Proof of Theorem 1
-/

@[expose] public section

namespace DisjointConvexTilings

open Set Metric Topology Pointwise Filter

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A stage of the construction: a tile, a smooth boundary point, its outer normal and a radius. -/
structure Stage (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  /-- the tile `C_j` -/
  tile : Set X
  /-- the boundary point `k_j` -/
  pt : X
  /-- the outer normal `ν_j` -/
  normal : X →L[ℝ] ℝ
  /-- the radius `s_j` -/
  rad : ℝ

instance : Inhabited (Stage X) := ⟨⟨∅, 0, 0, 0⟩⟩

/-- The property `(2)` of the construction, in the form used for the limit point: a direction
`u ∈ H n` with `ν u < 1 / (2 (n + 1))` leads from every point near `k` into the interior of `C`. -/
def Pushes (H : ℕ → Set X) (j : ℕ) (a : Stage X) : Prop :=
  ∃ e : X, ‖e‖ ≤ 1 ∧ ∀ n ≤ j, ∀ u ∈ H n, a.normal u < 1 / (2 * ((n : ℝ) + 1)) →
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      closedBall (a.pt + t • (u + (1 / ((n : ℝ) + 1)) • e)) a.rad ⊆ interior a.tile

/-- Step (a) of the construction. -/
lemma exists_pushing_radius {H : ℕ → Set X} (hH : Directions H) {C : Set X} {k : X}
    {ν : X →L[ℝ] ℝ} (hk : SmoothPair H C k ν) (j : ℕ) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    ∃ s : ℝ, 0 < s ∧ s ≤ s₀ ∧ Pushes H j ⟨C, k, ν, s⟩ := by
  obtain ⟨e, he, heν, p, hp⟩ : ∃ e : X, ‖e‖ ≤ 1 ∧ ν e < -(3 / 4) ∧ ∃ p, e ∈ H p := by
    obtain ⟨x, hx1, hx2⟩ := ν.exists_lt_apply_of_lt_opNorm (r := 3 / 4)
      (by rw [hk.norm_eq]; norm_num)
    obtain ⟨x, hx1, hx2⟩ : ∃ x : X, ‖x‖ < 1 ∧ ν x < -(3 / 4) := by
      rw [Real.norm_eq_abs] at hx2
      rcases abs_cases (ν x) with ⟨h, _⟩ | ⟨h, _⟩
      · exact ⟨-x, by simpa using hx1, by rw [map_neg]; linarith⟩
      · exact ⟨x, hx1, by linarith⟩
    have hopen : IsOpen {x : X | ‖x‖ < 1 ∧ ν x < -(3 / 4)} :=
      (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt ν.continuous continuous_const)
    obtain ⟨e, he, he'⟩ := hH.dense.inter_open_nonempty _ hopen ⟨x, hx1, hx2⟩
    exact ⟨e, he.1.le, he.2, mem_iUnion.1 he'⟩
  -- one set of directions contains all the perturbed directions
  have hm : ∀ N : ℕ, ∃ m, ∀ n < N, ∀ u ∈ H n, u + (1 / ((n : ℝ) + 1)) • e ∈ H m := by
    intro N
    induction N with
    | zero => exact ⟨0, by simp⟩
    | succ N ih =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨p', hp'⟩ := hH.smul (1 / ((N : ℝ) + 1)) p e hp
      obtain ⟨m', hm'⟩ := hH.add N p'
      refine ⟨max m m', fun n hn u hu => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h | rfl
      · exact hH.mono (le_max_left _ _) (hm n h u hu)
      · exact hH.mono (le_max_right _ _) (hm' u hu _ hp')
  obtain ⟨m, hm⟩ := hm (j + 1)
  obtain ⟨τ, hτ, hτ1, h⟩ := hk.smooth m (1 / (4 * ((j : ℝ) + 1))) (by positivity)
  obtain ⟨r, hr, hball⟩ := h τ hτ le_rfl
  refine ⟨min s₀ (r / 2), by positivity, min_le_left _ _, e, he, fun n hn u hu hνu =>
    ⟨τ, hτ, hτ1, ?_⟩⟩
  have hsub := hball _ (hm n (by omega) u hu) (by
    have h1 : 1 / (4 * ((j : ℝ) + 1)) ≤ 1 / (4 * ((n : ℝ) + 1)) := by gcongr
    have h2 : 1 / ((n : ℝ) + 1) * ν e ≤ 1 / ((n : ℝ) + 1) * -(3 / 4) := by gcongr
    have h3 : 1 / (2 * ((n : ℝ) + 1)) + 1 / ((n : ℝ) + 1) * -(3 / 4) =
        -(1 / (4 * ((n : ℝ) + 1))) := by field_simp; norm_num
    rw [map_add, map_smul, smul_eq_mul]
    dsimp only at hνu
    linarith)
  refine (closedBall_subset_ball ?_).trans
    (interior_maximal (ball_subset_closedBall.trans hsub) isOpen_ball)
  exact (min_le_right _ _).trans_lt (half_lt_self hr)

/-- A sequence of codes that takes every value infinitely often. -/
lemma exists_repeating_seq (β : Type*) [Encodable β] [Inhabited β] :
    ∃ g : ℕ → β, ∀ b : β, ∀ N, ∃ j ≥ N, g j = b := by
  refine ⟨fun j => (Encodable.decode (Nat.unpair j).1).getD default, fun b N => ?_⟩
  exact ⟨Nat.pair (Encodable.encode b) N, Nat.right_le_pair _ _, by simp⟩

/-- The property that the construction maintains. -/
structure StageOK (T : Set (Set X)) {H : ℕ → Set X} (hH : Directions H) (V : Set X)
    (g : ℕ → List (ℚ × ℕ × ℕ × ℕ)) (j : ℕ) (h : ℕ → Stage X) (a : Stage X) : Prop where
  mem : a.tile ∈ T
  new : ∀ i < j, (h i).tile ≠ a.tile
  smooth : SmoothPair H a.tile a.pt a.normal
  rad_pos : 0 < a.rad
  rad_le : a.rad ≤ (1 / 2) ^ j
  pushes : Pushes H j a
  ball_subset : closedBall a.pt a.rad ⊆ V
  nested : ∀ i, j = i + 1 → closedBall a.pt a.rad ⊆ closedBall (h i).pt (h i).rad
  steer : ∀ i, j = i + 1 → (h i).normal (codeVal hH (fun l => (h l).normal) (g i)) ≤ 0 ∨
    a.normal (codeVal hH (fun l => (h l).normal) (g i)) < 0

lemma IsTiling.exists_stages [CompleteSpace X] {T : Set (Set X)} (hT : IsTiling T)
    {H : ℕ → Set X} (hH : Directions H) {V : Set X} (hV : IsOpen V)
    (hVne : (boundarySet T ∩ V).Nonempty)
    (hsing : ∀ x ∈ boundarySet T ∩ V, ∀ W ∈ 𝓝 x, {C ∈ T | (C ∩ W).Nonempty}.Infinite)
    (g : ℕ → List (ℚ × ℕ × ℕ × ℕ)) :
    ∃ f : ℕ → Stage X, ∀ j, StageOK T hH V g j (trunc j f) (f j) := by
  have finish : ∀ (j : ℕ) (C : Set X) (k : X) (ν : X →L[ℝ] ℝ) (O : Set X), SmoothPair H C k ν →
      IsOpen O → k ∈ O → ∃ s : ℝ, 0 < s ∧ s ≤ (1 / 2) ^ j ∧ closedBall k s ⊆ O ∧
        Pushes H j ⟨C, k, ν, s⟩ := by
    intro j C k ν O hk hO hkO
    obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO k hkO
    obtain ⟨s, hs, hs', hp⟩ := exists_pushing_radius hH hk j
      (show 0 < min (r / 2) ((1 / 2) ^ j) by positivity)
    exact ⟨s, hs, hs'.trans (min_le_right _ _), (closedBall_subset_ball
      ((hs'.trans (min_le_left _ _)).trans_lt (half_lt_self hr))).trans hrO, hp⟩
  refine exists_historySeq (StageOK T hH V g) fun j h ih => ?_
  rcases j with _ | j
  · obtain ⟨x, hxS, hxV⟩ := hVne
    obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.1 hxS
    obtain ⟨k, hkV, ν, hk⟩ := exists_smoothPair hH.compact (hT.body C hC) hV ⟨x, hxC, hxV⟩
    obtain ⟨s, hs, hs1, hsV, hp⟩ := finish 0 C k ν V hk hV hkV
    exact ⟨⟨C, k, ν, s⟩, hC, by simp, hk, hs, hs1, hp, hsV, by simp, by simp⟩
  · have hj := ih j (Nat.lt_succ_self j)
    set w := codeVal hH (fun l => (trunc (j + 1) h l).normal) (g j) with hw
    have hF : (range fun i : Fin (j + 1) => (h i).tile).Finite := finite_range _
    have hkS : (h j).pt ∈ boundarySet T ∩ V :=
      ⟨mem_iUnion₂.2 ⟨_, hj.mem, hj.smooth.mem_frontier⟩,
        hj.ball_subset (mem_closedBall_self hj.rad_pos.le)⟩
    obtain ⟨C, hC, hCF, k, hkb, ν, hk, hst⟩ := hT.exists_next hH hj.mem hj.smooth
      (hsing _ hkS) hF ⟨⟨j, Nat.lt_succ_self j⟩, rfl⟩ hj.rad_pos (codeVal_mem hH _ _ : w ∈ _)
    obtain ⟨s, hs, hs1, hsV, hp⟩ := finish (j + 1) C k ν _ hk isOpen_ball hkb
    refine ⟨⟨C, k, ν, s⟩, hC, fun i hi heq => hCF ⟨⟨i, hi⟩, ?_⟩, hk, hs, hs1, hp,
      hsV.trans (ball_subset_closedBall.trans hj.ball_subset), ?_, ?_⟩
    · rw [trunc_of_lt hi] at heq; exact heq
    · intro i hi
      obtain rfl : j = i := by omega
      rw [trunc_of_lt (Nat.lt_succ_self _)]
      exact hsV.trans ball_subset_closedBall
    · intro i hi
      obtain rfl : j = i := by omega
      rw [trunc_of_lt (Nat.lt_succ_self _)]
      exact hst

/-- **Theorem 1.** For every tiling of a weakly compactly generated Banach space the regular points
are dense in the union of the boundaries. -/
theorem regularPoints_dense [CompleteSpace X] (hX : IsWCG X) {T : Set (Set X)} (hT : IsTiling T) :
    boundarySet T ⊆ closure {x | IsRegularPoint T x} := by
  obtain ⟨K, hK, hKd⟩ := hX
  have hH := directions_dirs hK hKd
  set H := dirs K
  intro x₀ hx₀
  by_contra hx₀'
  set V := (closure {x | IsRegularPoint T x})ᶜ with hVdef
  have hV : IsOpen V := isClosed_closure.isOpen_compl
  have hsing : ∀ x ∈ boundarySet T ∩ V, ∀ W ∈ 𝓝 x, {C ∈ T | (C ∩ W).Nonempty}.Infinite :=
    fun x hx W hW hfin => hx.2 (subset_closure ⟨hx.1, W, hW, hfin⟩)
  obtain ⟨g, hg⟩ := exists_repeating_seq (List (ℚ × ℕ × ℕ × ℕ))
  obtain ⟨f, hf⟩ := hT.exists_stages hH hV ⟨x₀, hx₀, hx₀'⟩ hsing g
  -- the limit point
  have hnest : ∀ j, closedBall (f (j + 1)).pt (f (j + 1)).rad ⊆ closedBall (f j).pt (f j).rad :=
    fun j => by
      have := (hf (j + 1)).nested j rfl
      rwa [trunc_of_lt (Nat.lt_succ_self j)] at this
  have hanti : Antitone fun j => closedBall (f j).pt (f j).rad := antitone_nat_of_succ_le hnest
  have hptmem : ∀ i j, i ≤ j → (f j).pt ∈ closedBall (f i).pt (f i).rad := fun i j hij =>
    hanti hij (mem_closedBall_self (hf j).rad_pos.le)
  have hcauchy : CauchySeq fun j => (f j).pt :=
    cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) fun j => by
      rw [one_mul, dist_comm]
      exact (mem_closedBall.1 (hptmem j (j + 1) (Nat.le_succ j))).trans (hf j).rad_le
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hzj : ∀ j, z ∈ closedBall (f j).pt (f j).rad := fun j =>
    isClosed_closedBall.mem_of_tendsto hz ((eventually_ge_atTop j).mono fun i hi => hptmem j i hi)
  obtain ⟨C, hC, hzC⟩ := hT.exists_mem z
  -- an interior point `z + u` of the limit tile
  obtain ⟨u, σ, hσ, hball, p, hup⟩ : ∃ u : X, ∃ σ > 0, ball (z + u) σ ⊆ C ∧ ∃ p, u ∈ H p := by
    have hO : IsOpen ((fun u => z + u) ⁻¹' interior C) :=
      isOpen_interior.preimage (by fun_prop)
    obtain ⟨c, hc⟩ := (hT.body C hC).nonempty_interior
    obtain ⟨u, hu, hu'⟩ := hH.dense.inter_open_nonempty _ hO ⟨c - z, by simpa using hc⟩
    obtain ⟨σ, hσ, h⟩ := Metric.isOpen_iff.1 isOpen_interior _ hu
    exact ⟨u, σ, hσ, h.trans interior_subset, mem_iUnion.1 hu'⟩
  obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hσ
  set n := max p n₀ with hn
  have hun : u ∈ H n := hH.mono (le_max_left _ _) hup
  have hnσ : 1 / ((n : ℝ) + 1) < σ := by
    refine lt_of_le_of_lt ?_ hn₀
    have : (n₀ : ℝ) ≤ n := by exact_mod_cast le_max_right p n₀
    gcongr
  -- claim (4)
  have hlow : ∀ j ≥ n, (f j).tile ≠ C → 1 / (2 * ((n : ℝ) + 1)) ≤ (f j).normal u := by
    intro j hj hne
    by_contra! hlt
    obtain ⟨e, he, hpush⟩ := (hf j).pushes
    obtain ⟨t, ht, ht1, hsub⟩ := hpush n hj u hun hlt
    set v := u + (1 / ((n : ℝ) + 1)) • e
    have hvC : z + v ∈ C := hball (by
      rw [mem_ball, dist_eq_norm]
      have : z + v - (z + u) = (1 / ((n : ℝ) + 1)) • e := by simp only [v]; abel
      rw [this, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_right (by positivity) he).trans_lt hnσ)
    have h1 : z + t • v ∈ C := by
      have := (hT.body C hC).convex hzC hvC (sub_nonneg.2 ht1) ht.le (by ring)
      rwa [show (1 - t) • z + t • (z + v) = z + t • v by module] at this
    have h2 : z + t • v ∈ interior (f j).tile := hsub (by
      rw [mem_closedBall, dist_add_right]; exact hzj j)
    exact (hT.disjoint_interior hC (hf j).mem hne.symm).le_bot ⟨h1, h2⟩
  -- the tiles are pairwise different, so the limit tile occurs at most once
  obtain ⟨J, hJ⟩ : ∃ J, ∀ j ≥ J, (f j).tile ≠ C := by
    by_cases hex : ∃ j, (f j).tile = C
    · obtain ⟨j₀, hj₀⟩ := hex
      refine ⟨j₀ + 1, fun j hj => ?_⟩
      have := (hf j).new j₀ hj
      rw [trunc_of_lt hj, hj₀] at this
      exact this.symm
    · exact ⟨0, fun j _ h => hex ⟨j, h⟩⟩
  -- steering contradicts the lower bound
  let ν : ℕ → X →L[ℝ] ℝ := fun j => (f j).normal
  obtain ⟨y, hy, hyu⟩ := exists_mem_codeSpan hH ν hun
  obtain ⟨_, ⟨c, rfl⟩, hcy⟩ := Metric.mem_closure_iff.1 hy (1 / (2 * ((n : ℝ) + 1)))
    (by positivity)
  obtain ⟨A, hA⟩ := codeVal_trunc hH ν c
  obtain ⟨j, hj, hgj⟩ := hg c (max A (max n J))
  have hjA : A ≤ j := (le_max_left _ _).trans hj
  have hjn : n ≤ j := (le_max_left n J).trans ((le_max_right _ _).trans hj)
  have hjJ : J ≤ j := (le_max_right n J).trans ((le_max_right _ _).trans hj)
  have hpos : ∀ i ≥ j, 0 < ν i (codeVal hH ν c) := by
    intro i hi
    have h1 := hlow i (hjn.trans hi) (hJ i (hjJ.trans hi))
    have h2 : ν i (y - codeVal hH ν c) ≤ ‖y - codeVal hH ν c‖ := by
      refine (le_abs_self _).trans (((ν i).le_opNorm _).trans ?_)
      rw [(hf i).smooth.norm_eq, one_mul]
    rw [dist_eq_norm] at hcy
    rw [map_sub, hyu i] at h2
    change _ ≤ ν i u at h1
    linarith
  have hst := (hf (j + 1)).steer j rfl
  have hνtr : (fun l => (trunc (j + 1) f l).normal) = trunc (j + 1) ν := by
    funext l
    unfold trunc
    split_ifs <;> rfl
  rw [hνtr, hgj, hA (j + 1) (by omega), trunc_of_lt (Nat.lt_succ_self j)] at hst
  rcases hst with h | h
  · exact absurd (hpos j le_rfl) (not_lt.2 h)
  · exact absurd (hpos (j + 1) (Nat.le_succ j)) (not_lt.2 h.le)

end DisjointConvexTilings
