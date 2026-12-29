import Conjectures.PathwidthFourBlowups.Separator

/-!
# Padded partitions

`exists_padded` is the theorem of Klein, Plotkin and Rao for graphs without a `K_h` minor: the
vertices are partitioned into clusters of bounded diameter such that most vertices are far from the
other clusters.

There are `h` rounds.  In each round every cluster `C` gets a centre `x`, and `C` is cut into the
components of the parts of `C` in which the distance from `x` in `G[C]` lies in one interval of a
partition of the line.  The widths of these intervals increase from round to round.  If a cluster is
in the first interval of some round, then its diameter is bounded.  Otherwise the balls around the
centres that end where the clusters begin are disjoint, connected, and touch pairwise.
-/

namespace PathwidthFourBlowups

open Finset
open scoped Classical

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {ω : V → ℝ}

section Round

variable [Nonempty V]

/-- A centre of the cluster `C` in the set `P`, if there is one. -/
noncomputable def center (C : Set V) (P : Finset V) : V := Classical.epsilon fun x => x ∈ C ∧ x ∈ P

omit [Fintype V] in
lemma center_spec {C : Set V} {P : Finset V} (h : ∃ x, x ∈ C ∧ x ∈ P) :
    center C P ∈ C ∧ center C P ∈ P := Classical.epsilon_spec h

/-- The distance of `y` from the centre of its cluster. -/
noncomputable def lev (G : SimpleGraph V) (ω : V → ℝ) (cl : V → Set V) (P : Finset V) (y : V) : ℝ :=
  level G ω (cl y) (center (cl y) P) y

/-- One round: the clusters `cl` are cut at the distances `o + z w`, and the vertices of `P'` have
distance at least `M` from the cuts. -/
structure Round (G : SimpleGraph V) (ω : V → ℝ) (M w : ℝ) (cl : V → Set V) (P : Finset V) (o : ℝ)
    (cl' : V → Set V) (P' : Finset V) : Prop where
  sub : P' ⊆ P
  le_o : w ≤ o
  o_le : o ≤ 2 * w
  cl_eq : ∀ v, cl' v = comp G {y | y ∈ cl v ∧ ⌊(lev G ω cl P y - o) / w⌋ = ⌊(lev G ω cl P v - o) / w⌋} v
  margin : ∀ v ∈ P', o + ⌊(lev G ω cl P v - o) / w⌋ * w + M ≤ lev G ω cl P v ∧
    lev G ω cl P v < o + ⌊(lev G ω cl P v - o) / w⌋ * w + w - M

omit [Fintype V] in
/-- An offset for the cuts can be chosen such that few vertices are close to a cut. -/
lemma exists_round {M : ℝ} (hM : 0 < M) {K : ℕ} (hK : 1 ≤ K) (cl : V → Set V) (P : Finset V) :
    ∃ o cl' P', Round G ω M (2 * K * M) cl P o cl' P' ∧ K * (P \ P').card ≤ P.card := by
  have hK0 : (0 : ℤ) < K := by exact_mod_cast hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set w : ℝ := 2 * K * M with hw
  have hw0 : 0 < w := by positivity
  let q : V → ℤ := fun v => ⌊(lev G ω cl P v - w + M) / (2 * M)⌋
  have hmaps : ∀ v ∈ P, (q v % K).toNat ∈ range K := fun v _ => by
    have h1 := Int.emod_nonneg (q v) hK0.ne'
    have h2 := Int.emod_lt_of_pos (q v) hK0
    rw [mem_range]; omega
  obtain ⟨k, hk, hkP⟩ : ∃ k ∈ range K, K * (P.filter fun v => (q v % K).toNat = k).card ≤ P.card := by
    by_contra! H
    have h1 := sum_lt_sum_of_nonempty (nonempty_range_iff.2 (by omega : K ≠ 0)) H
    rw [← mul_sum, ← card_eq_sum_card_fiberwise hmaps] at h1
    simp at h1
  rw [mem_range] at hk
  have hk1 : (k : ℝ) + 1 ≤ K := by exact_mod_cast hk
  refine ⟨w + 2 * M * k, _, P.filter fun v => ¬ (q v % K).toNat = k, ⟨filter_subset _ _, ?_, ?_,
    fun v => rfl, ?_⟩, ?_⟩
  · have : 0 ≤ 2 * M * k := by positivity
    linarith
  · nlinarith
  · intro v hv
    have hvk := (mem_filter.1 hv).2
    set l := lev G ω cl P v
    set z := ⌊(l - (w + 2 * M * k)) / w⌋
    have h1 : (z : ℝ) * w ≤ l - (w + 2 * M * k) := (le_div_iff₀ hw0).1 (Int.floor_le _)
    have h2 : l - (w + 2 * M * k) < (z + 1) * w := (div_lt_iff₀ hw0).1 (Int.lt_floor_add_one _)
    constructor
    · by_contra! h3
      have hq : q v = k + z * K := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor
        · rw [le_div_iff₀ (by positivity)]; nlinarith
        · rw [div_lt_iff₀ (by positivity)]; nlinarith
      refine hvk ?_
      rw [hq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
      simp
    · by_contra! h3
      have hq : q v = k + (z + 1) * K := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor
        · rw [le_div_iff₀ (by positivity)]; nlinarith
        · rw [div_lt_iff₀ (by positivity)]; nlinarith
      refine hvk ?_
      rw [hq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
      simp
  · convert hkP using 3
    ext v
    simp only [mem_sdiff, mem_filter, not_and, not_not]
    tauto

end Round

omit [Fintype V] in
/-- A walk that is shorter than `a` stays in the ball of radius `a`. -/
lemma WPath.in_ball (hω : ∀ v, 0 ≤ ω v) {S : Set V} {x y : V} {r a : ℝ} (h : WPath G ω S x y r)
    (hr : r < a) : WPath G ω {y | y ∈ S ∧ level G ω S x y < a} x y r := by
  induction h with
  | refl h => exact .refl ⟨h, by rwa [level_self hω h]⟩
  | @step u v r h h1 h2 ih =>
    have := hω u
    have := hω v
    exact .step (ih (by linarith)) h1 ⟨h2, (level_le hω (h.step h1 h2)).trans_lt hr⟩

/-- **Padded partitions** (Klein, Plotkin and Rao).  `cl v` is the cluster of `v`.  All vertices of
`U` except for a proportion of `h / K` are at distance more than `δ` from the other clusters and lie
in clusters of bounded diameter. -/
theorem exists_padded {h : ℕ} (hG : NoMinor h G) (hω : ∀ v, 0 ≤ ω v) (U : Finset V) {K : ℕ}
    (hK : 1 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (cl : V → Set V) (P : Finset V), P ⊆ U ∧ K * (U \ P).card ≤ h * U.card ∧
      (∀ v ∈ U, v ∈ cl v) ∧ (∀ v, cl v ⊆ U) ∧ (∀ v, ∀ y ∈ cl v, cl y = cl v) ∧
      (∀ v ∈ P, ∀ y r, WPath G ω (U : Set V) v y r → r ≤ δ → y ∈ cl v) ∧
      ∀ v ∈ P, ∀ y ∈ cl v, ∃ r ≤ 4 * (2 * K * ((2 * K + 1) ^ h * δ)), WPath G ω (U : Set V) v y r := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨fun _ => ∅, ∅, by simp, by simp [Finset.eq_empty_of_isEmpty U],
      fun v => isEmptyElim v, by simp, by simp, by simp, by simp⟩
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  let M : ℕ → ℝ := fun j => (2 * K + 1) ^ j * δ
  let w : ℕ → ℝ := fun j => 2 * K * M j
  have hM : ∀ j, 0 < M j := fun j => by positivity
  have hMs : ∀ j, M (j + 1) = w j + M j := fun j => by simp only [M, w, pow_succ]; ring
  have hMw : ∀ j, M j ≤ w j := fun j => by have := hM j; simp only [w]; nlinarith
  have hw : ∀ j, 0 < w j := fun j => (hM j).trans_le (hMw j)
  have hMm : Monotone M := monotone_nat_of_le_succ fun j => by rw [hMs]; linarith [hw j]
  have hwm : Monotone w := fun i j hij => mul_le_mul_of_nonneg_left (hMm hij) (by positivity)
  -- the sequence of partitions
  choose o cl' P' hround hcard using fun (j : ℕ) (cl : V → Set V) (P : Finset V) =>
    exists_round (G := G) (ω := ω) (hM j) hK cl P
  let σ : ℕ → (V → Set V) × Finset V := fun n => Nat.rec (fun v => comp G (U : Set V) v, U)
    (fun j s => (cl' j s.1 s.2, P' j s.1 s.2)) n
  let cl : ℕ → V → Set V := fun j => (σ j).1
  let P : ℕ → Finset V := fun j => (σ j).2
  let O : ℕ → ℝ := fun j => o j (cl j) (P j)
  have hR : ∀ j, Round G ω (M j) (w j) (cl j) (P j) (O j) (cl (j + 1)) (P (j + 1)) :=
    fun j => hround j _ _
  have hC : ∀ j, K * (P j \ P (j + 1)).card ≤ (P j).card := fun j => hcard j _ _
  have hcl0 : ∀ v, cl 0 v = comp G (U : Set V) v := fun _ => rfl
  have hP0 : P 0 = U := rfl
  clear_value O
  clear_value cl P
  clear hround hcard σ o cl' P'
  have hPanti : Antitone P := antitone_nat_of_succ_le fun j => (hR j).sub
  have hPU : ∀ j, P j ⊆ U := fun j => hP0 ▸ hPanti (Nat.zero_le j)
  have hstep : ∀ j v, cl (j + 1) v ⊆ cl j v := fun j v y hy => by
    rw [(hR j).cl_eq] at hy; exact (comp_subset hy).1
  have hanti : ∀ v, Antitone fun j => cl j v := fun v => antitone_nat_of_succ_le fun j => hstep j v
  have hclU : ∀ j v, cl j v ⊆ U := fun j v => (hanti v (Nat.zero_le j)).trans (by
    simp only [hcl0]; exact comp_subset)
  have hself : ∀ j, ∀ v ∈ U, v ∈ cl j v := by
    intro j v hv
    induction j with
    | zero => rw [hcl0]; exact self_mem_comp hv
    | succ j ih => rw [(hR j).cl_eq]; exact self_mem_comp ⟨ih, rfl⟩
  have hpart : ∀ j v, ∀ y ∈ cl j v, cl j y = cl j v := by
    intro j
    induction j with
    | zero => intro v y hy; rw [hcl0] at hy ⊢; rw [hcl0]; exact comp_eq hy
    | succ j ih =>
      intro v y hy
      rw [(hR j).cl_eq] at hy ⊢
      rw [(hR j).cl_eq]
      obtain ⟨h1, h2⟩ := comp_subset hy
      rw [ih v y h1, h2]
      exact comp_eq hy
  have hloss : ∀ j, K * (U \ P j).card ≤ j * U.card := by
    intro j
    induction j with
    | zero => simp [hP0]
    | succ j ih =>
      have h1 : U \ P (j + 1) ⊆ (U \ P j) ∪ (P j \ P (j + 1)) := fun v hv => by
        simp only [mem_union, mem_sdiff] at hv ⊢; tauto
      have h2 := (card_le_card h1).trans (card_union_le _ _)
      have h3 := (hC j).trans (card_le_card (hPU j))
      calc _ ≤ K * ((U \ P j).card + (P j \ P (j + 1)).card) := Nat.mul_le_mul_left _ h2
        _ ≤ _ := by rw [mul_add, add_mul, one_mul]; exact add_le_add ih h3
  -- the clusters of one vertex `v`
  have hchain : ∀ n, ∀ v ∈ P n, ∃ (x : ℕ → V) (a : ℕ → ℝ) (z : ℕ → ℤ),
      (∀ j ≤ n, x j ∈ cl j v ∧ x j ∈ P j) ∧ (∀ j, a j = O j + z j * w j) ∧
      (∀ j < n, ∀ y ∈ cl (j + 1) v, a j ≤ level G ω (cl j v) (x j) y ∧
        level G ω (cl j v) (x j) y < a j + w j) ∧
      (∀ j < n, ∀ u ∈ cl (j + 1) v, ∀ y ∈ cl j v, G.Adj u y → a j ≤ level G ω (cl j v) (x j) y →
        level G ω (cl j v) (x j) y < a j + w j → y ∈ cl (j + 1) v) ∧
      ∀ j < n, ∀ y ∈ cl (j + 1) v, y ∈ P (j + 1) → a j + M j ≤ level G ω (cl j v) (x j) y ∧
        level G ω (cl j v) (x j) y < a j + w j - M j := by
    intro n v hv
    have hlev : ∀ j, ∀ y ∈ cl j v, lev G ω (cl j) (P j) y =
        level G ω (cl j v) (center (cl j v) (P j)) y := fun j y hy => by
      rw [lev, hpart j v y hy]
    let z : ℕ → ℤ := fun j => ⌊(lev G ω (cl j) (P j) v - O j) / w j⌋
    have hz : ∀ j, ∀ y ∈ cl (j + 1) v, ⌊(lev G ω (cl j) (P j) y - O j) / w j⌋ = z j :=
      fun j y hy => by rw [(hR j).cl_eq] at hy; exact (comp_subset hy).2
    refine ⟨fun j => center (cl j v) (P j), fun j => O j + z j * w j, z, fun j hj => ?_,
      fun j => rfl, fun j _ y hy => ?_, fun j _ u hu y hy huy h1 h2 => ?_, fun j _ y hy hyP => ?_⟩
    · exact center_spec ⟨v, hself j v (hPU n hv), hPanti hj hv⟩
    · rw [← hlev j y (hstep j v hy)]
      have h1 := Int.floor_eq_iff.1 (hz j y hy)
      rw [le_div_iff₀ (hw j), div_lt_iff₀ (hw j)] at h1
      constructor <;> linarith [h1.1, h1.2]
    · rw [← hlev j y hy] at h1 h2
      rw [(hR j).cl_eq] at hu ⊢
      refine comp_closed hu huy ⟨hy, ?_⟩
      change _ = z j
      rw [Int.floor_eq_iff, le_div_iff₀ (hw j), div_lt_iff₀ (hw j)]
      constructor <;> linarith
    · rw [← hlev j y (hstep j v hy)]
      have h1 := (hR j).margin y hyP
      rw [hz j y hy] at h1
      exact h1
  -- short walks from a vertex with margins stay in the cluster
  have hext : ∀ n, ∀ v ∈ P n, ∀ i ≤ n, ∀ t ≤ n, i ≤ t → ∀ x ∈ cl t v, x ∈ P t → ∀ y r,
      WPath G ω (cl t v) x y r → ∀ y' ∈ cl i v, G.Adj y y' → r + (ω y + ω y') / 2 ≤ M i →
      y' ∈ cl t v := by
    intro n v hv i hi t ht hit x hx hxP y r hr y' hy' hyy' hrM
    obtain ⟨c, a, z, h1, h2, h3, h4, h5⟩ := hchain n v hv
    have key : ∀ j, i ≤ j → j ≤ t → y' ∈ cl j v := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => hy'
      | succ j hj ih =>
        intro hjt
        have hy'j := ih (by omega)
        have hsub : cl t v ⊆ cl j v := hanti v (by omega)
        have hsub' : cl t v ⊆ cl (j + 1) v := hanti v hjt
        have h6 := h5 j (by omega) x (hsub' hx) (hPanti hjt hxP)
        have h7 : ∃ r, WPath G ω (cl j v) (c j) x r := by
          have hcj := (h1 j (by omega)).1
          have hconn : Conn G (cl j v) := by
            cases j with
            | zero => rw [hcl0]; exact conn_comp (hPU n hv)
            | succ j => rw [(hR j).cl_eq]; exact conn_comp ⟨hself j v (hPU n hv), rfl⟩
          exact hconn.reach ω hcj (hsub hx)
        have h8 := abs_level_sub_le hω h7 ((hr.mono hsub).step hyy' hy'j)
        have h9 := hMm hj
        rw [abs_le] at h8
        exact h4 j (by omega) y (hsub' hr.right_mem) y' hy'j hyy' (by linarith) (by linarith)
    exact key t hit le_rfl
  refine ⟨cl h, P h, hPU h, hloss h, hself h, hclU h, hpart h, fun v hv y r hr => ?_,
    fun v hv y hy => ?_⟩
  · -- padding
    have key : r ≤ δ → WPath G ω (cl h v) v y r := by
      induction hr with
      | refl hvU => exact fun _ => .refl (hself h v hvU)
      | @step u y r hr h1 h2 ih =>
        intro hrδ
        have h3 := hω u
        have h4 := hω y
        have h5 := ih (by linarith)
        refine h5.step h1 (hext h v hv 0 (Nat.zero_le _) h le_rfl (Nat.zero_le _) v
          (hself h v (hPU h hv)) hv u r h5 y ?_ h1 (by simpa [M] using hrδ))
        rw [hcl0]
        have := hclU h v h5.right_mem
        refine comp_closed ?_ h1 h2
        rw [← hcl0]; exact hanti v (Nat.zero_le h) h5.right_mem
    exact fun h => (key h).right_mem
  -- bounded diameter
  obtain ⟨x, a, z, h1, h2, h3, h4, h5⟩ := hchain h v hv
  have hconn : ∀ j, Conn G (cl j v) := fun j => by
    cases j with
    | zero => rw [hcl0]; exact conn_comp (hPU h hv)
    | succ j => rw [(hR j).cl_eq]; exact conn_comp ⟨hself j v (hPU h hv), rfl⟩
  by_cases hsmall : ∃ j < h, z j < 0
  · obtain ⟨j, hj, hz⟩ := hsmall
    have hball : ∀ y ∈ cl h v, ∃ r < 2 * w j, WPath G ω (U : Set V) (x j) y r := by
      intro y hy
      have hy1 : y ∈ cl (j + 1) v := hanti v hj hy
      have h6 := (h3 j hj y hy1).2
      have h7 : (z j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hz
      have h8 : a j + w j ≤ 2 * w j := by
        rw [h2]; have := (hR j).o_le; have := hw j; nlinarith
      obtain ⟨r, hr, hr'⟩ := exists_wpath_lt (ε := 2 * w j - level G ω (cl j v) (x j) y)
        ((hconn j).reach ω (h1 j hj.le).1 (hstep j v hy1)) (by linarith)
      exact ⟨r, by linarith, hr.mono (hclU j v)⟩
    obtain ⟨r, hr, hr'⟩ := hball v (hself h v (hPU h hv))
    obtain ⟨s, hs, hs'⟩ := hball y hy
    have h9 : w j ≤ 2 * K * ((2 * K + 1) ^ h * δ) := hwm hj.le
    exact ⟨r + s, by linarith, hr'.symm.trans hs'⟩
  -- the balls around the centres give a complete minor
  push Not at hsmall
  exfalso
  have ha : ∀ j < h, w j ≤ a j := fun j hj => by
    have h6 : (0 : ℝ) ≤ z j := by exact_mod_cast hsmall j hj
    rw [h2]
    have := (hR j).le_o
    have := mul_nonneg h6 (hw j).le
    linarith
  have hadj : ∀ i t, i < t → t < h →
      ∃ p, (p ∈ cl t v ∧ level G ω (cl t v) (x t) p < a t) ∧
        ∃ q, (q ∈ cl i v ∧ level G ω (cl i v) (x i) q < a i) ∧ G.Adj p q := by
    intro i t hit hth
    have hih : i < h := hit.trans hth
    have hsub : cl t v ⊆ cl (i + 1) v := hanti v hit
    have key : ∀ u s, WPath G ω (cl i v) (x i) u s → ∀ r, WPath G ω (cl t v) (x t) u r →
        r + s < a i + w i → a i ≤ level G ω (cl i v) (x i) u →
        ∃ p, (p ∈ cl t v ∧ level G ω (cl t v) (x t) p < a t) ∧
          ∃ q, (q ∈ cl i v ∧ level G ω (cl i v) (x i) q < a i) ∧ G.Adj p q := by
      intro u s hs
      induction hs with
      | refl hx =>
        intro r _ _ h6
        rw [level_self hω hx] at h6
        exact absurd (h6.trans_lt' ((hw i).trans_le (ha i hih))) (lt_irrefl _)
      | @step u y s hs huy hy ih =>
        intro r hr hrs hly
        have h6 := level_le hω (hs.step huy hy)
        have h7 := level_le hω hr
        have h8 : w i + M i ≤ M t := hMs i ▸ hMm hit
        have h9 := ha t hth
        have h10 := hMw t
        have h11 := hM i
        by_cases hu : level G ω (cl i v) (x i) u < a i
        · exact ⟨y, ⟨hr.right_mem, by linarith⟩, u, ⟨hs.right_mem, hu⟩, huy.symm⟩
        push Not at hu
        have h12 := level_le hω hs
        have h13 := hω u
        have h14 := hω y
        have h15 := hr.nonneg hω
        have hu1 : u ∈ cl (i + 1) v := h4 i hih y (hsub hr.right_mem) u hs.right_mem huy.symm hu
          (by linarith)
        have hut : u ∈ cl t v := hext h v hv (i + 1) hih t hth.le hit (x t) (h1 t hth.le).1
          (h1 t hth.le).2 y r hr u hu1 huy.symm (by rw [hMs]; linarith)
        exact ih _ (hr.step huy.symm hut) (by linarith) hu
    have hxt := (h1 t hth.le).1
    have h6 := h5 i hih (x t) (hsub hxt) (hPanti (show i + 1 ≤ t from hit) (h1 t hth.le).2)
    obtain ⟨s, hs, hs'⟩ := exists_wpath_lt ((hconn i).reach ω (h1 i hih.le).1
      (hanti v hit.le hxt)) (hM i)
    exact key _ s hs 0 (.refl hxt) (by linarith) (by linarith [h6.1, hM i])
  refine hG ⟨fun j => {y | y ∈ cl j v ∧ level G ω (cl j v) (x j) y < a j}, fun j => ?_, ?_, ?_⟩
  · have hj := j.2
    have hpos : 0 < a j := (hw j).trans_le (ha j hj)
    have hxj := (h1 j hj.le).1
    refine conn_of_reach (ω := ω) (x := x j) ⟨hxj, by rwa [level_self hω hxj]⟩ ?_
    rintro y ⟨hy, hya⟩
    obtain ⟨r, hr, hr'⟩ := exists_wpath_lt (ε := a j - level G ω (cl j v) (x j) y)
      ((hconn j).reach ω hxj hy) (by linarith)
    exact ⟨r, hr.in_ball hω (by linarith)⟩
  · have hdis : ∀ i t : Fin h, i < t → Disjoint
        {y | y ∈ cl i v ∧ level G ω (cl i v) (x i) y < a i}
        {y | y ∈ cl t v ∧ level G ω (cl t v) (x t) y < a t} := by
      intro i t hit
      rw [Set.disjoint_left]
      rintro y ⟨-, h6⟩ ⟨h7, -⟩
      exact absurd (h3 i i.2 y (hanti v (show (i : ℕ) + 1 ≤ t from hit) h7)).1 (not_le.2 h6)
    intro i t hit
    rcases lt_or_gt_of_ne hit with h | h
    exacts [hdis i t h, (hdis t i h).symm]
  · intro i t hit
    rcases lt_or_gt_of_ne hit.ne with h | h
    · obtain ⟨p, hp, q, hq, hpq⟩ := hadj i t h t.2
      exact ⟨q, hq, p, hp, hpq.symm⟩
    · obtain ⟨p, hp, q, hq, hpq⟩ := hadj t i h i.2
      exact ⟨p, hp, q, hq, hpq⟩

end PathwidthFourBlowups
