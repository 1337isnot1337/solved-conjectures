import Conjectures.MetricCompletionsInd.Cuts
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.InductiveDimension.Functions

/-!
# The space `Y`

Sections 3, 4 and 5 of `results/metric-completions-ind/PROOF.md`, for a space `X` with
`m` sequences of cuts in place of the cube with the `2n` sequences of Lemma 1. Lemmas 4 and 5 assume
that `X` is compact.

The hedgehog `H(C)` is realized inside the Hilbert space `ℓ²(C)`: the point `t · c` is the vector
`t e_c`. The ambient space `E` therefore has the factor `ℓ²(C)` in place of `H(C)`.
-/

open Set Topology WeakSelectionsMetrizable

namespace MetricCompletionsInd

universe u

/-- `m` sequences of open sets as in Lemma 1, with functions `d k i ≥ 0` positive exactly on
`U k i`. -/
structure CutSystem (X : Type u) [TopologicalSpace X] (m : ℕ) where
  /-- the open sets -/
  U : Fin m → ℕ → Set X
  /-- the functions -/
  d : Fin m → ℕ → X → ℝ
  isOpen_U : ∀ k i, IsOpen (U k i)
  cut : ∀ k j i, j < i → closure (U k i) ∩ frontier (U k j) = ∅
  sep : ∀ x y, x ≠ y → ∃ k i, ∃ W ⊆ U k i, IsOpen W ∧ closure W ∩ U k i ⊆ W ∧ x ∈ W ∧ y ∉ closure W
  continuous_d : ∀ k i, Continuous (d k i)
  d_nonneg : ∀ k i x, 0 ≤ d k i x
  d_pos : ∀ k i x, 0 < d k i x ↔ x ∈ U k i

/-- The cube carries `2n` sequences of cuts. -/
theorem nonempty_cutSystem (n : ℕ) : Nonempty (CutSystem (Cube n) (2 * n)) := by
  classical
  obtain ⟨U, hU, h1, h2⟩ := lemma_1 n
  have : ∀ k i, ∃ d : Cube n → ℝ, Continuous d ∧ (∀ x, 0 ≤ d x) ∧ ∀ x, 0 < d x ↔ x ∈ U k i := by
    intro k i
    by_cases h : (U k i)ᶜ.Nonempty
    · exact ⟨fun x => Metric.infDist x (U k i)ᶜ, Metric.continuous_infDist_pt _,
        fun x => Metric.infDist_nonneg, fun x => by
          rw [← (hU k i).isClosed_compl.notMem_iff_infDist_pos h, notMem_compl_iff]⟩
    · refine ⟨fun _ => 1, continuous_const, fun _ => zero_le_one, fun x => ?_⟩
      have : U k i = univ := by
        rwa [not_nonempty_iff_eq_empty, compl_empty_iff] at h
      simp [this]
  choose d d1 d2 d3 using this
  exact ⟨⟨U, d, hU, h1, h2, d1, d2, d3⟩⟩

section Labels

/-- The discrete space of Lemma 2 for the index set `P` with one more point. -/
def LabelD (P : Type u) : Type u := (lemma_2 (Option P)).choose

noncomputable instance (P : Type u) : TopologicalSpace (LabelD P) :=
  (lemma_2 (Option P)).choose_spec.choose

instance (P : Type u) : DiscreteTopology (LabelD P) :=
  (lemma_2 (Option P)).choose_spec.choose_spec.choose

/-- The set `B` of Lemma 2. -/
def LabelB (P : Type u) : Set (ℕ → LabelD P) :=
  (lemma_2 (Option P)).choose_spec.choose_spec.choose_spec.choose

theorem labelB_nonempty (P : Type u) : (LabelB P).Nonempty :=
  (lemma_2 (Option P)).choose_spec.choose_spec.choose_spec.choose_spec.1

theorem labelB_ne_univ (P : Type u) : LabelB P ≠ univ :=
  (lemma_2 (Option P)).choose_spec.choose_spec.choose_spec.choose_spec.2.1

/-- A reformulation of Lemma 2 for the label with index `i`. -/
theorem spec_at {P D : Type u} [TopologicalSpace D] {B : Set (ℕ → D)}
    (h : ∀ R : Option P → Set ((ℕ → D) × (ℕ → ℕ → D)), (∀ p, IsClosed (R p)) →
      (∀ p, ∀ q ∈ R p, q.1 ∉ B) → ∃ c, c ∉ B ∧ ∀ p t, (c, t) ∉ R p)
    (i : ℕ) (R : P → Set (ℕ → ℕ → D)) (hR : ∀ p, IsClosed (R p))
    (hB : ∀ p, ∀ b ∈ R p, b i ∉ B) : ∃ c, c ∉ B ∧ ∀ p, ∀ b ∈ R p, b i ≠ c := by
  let f : (ℕ → D) × (ℕ → ℕ → D) → ℕ → ℕ → D := fun q j => if j = i then q.1 else q.2 j
  have hf : Continuous f := continuous_pi fun j => by
    by_cases hj : j = i
    · simpa only [f, hj, ite_true] using continuous_fst
    · simp only [f, hj, ite_false]
      exact (continuous_apply j).comp continuous_snd
  obtain ⟨c, hc, h'⟩ := h (fun p => p.elim ∅ fun p => f ⁻¹' R p)
    (by rintro (_ | p); exacts [isClosed_empty, (hR p).preimage hf])
    (by
      rintro (_ | p) q hq
      · exact hq.elim
      · simpa [f] using hB p _ hq)
  refine ⟨c, hc, fun p b hb e => h' (some p) b ?_⟩
  have : f (c, b) = b := by
    funext j
    by_cases hj : j = i
    · subst hj; simp only [f, ite_true]; exact e.symm
    · simp only [f, hj, ite_false]
  change f (c, b) ∈ R p
  rwa [this]

/-- Lemma 2 for the label sets, in the form used for the choice of the label with index `i`. -/
theorem labelB_spec {P : Type u} (i : ℕ) (R : P → Set (ℕ → ℕ → LabelD P))
    (hR : ∀ p, IsClosed (R p)) (hB : ∀ p, ∀ b ∈ R p, b i ∉ LabelB P) :
    ∃ c, c ∉ LabelB P ∧ ∀ p, ∀ b ∈ R p, b i ≠ c :=
  spec_at (D := LabelD P) (B := LabelB P)
    (lemma_2 (Option P)).choose_spec.choose_spec.choose_spec.choose_spec.2.2
    i R hR hB

variable (X : Type u)

/-- `Pre X k` is the product of the spaces `C_l^ℕ` for `l < k`. The label space `C_k` is chosen
by Lemma 2 for the index set `X × Pre X k × ℕ`. -/
def Pre : ℕ → Type u
  | 0 => PUnit
  | k + 1 => Pre k × (ℕ → ℕ → LabelD (X × Pre k × ℕ))

/-- The discrete space `D_k`. -/
abbrev Dsc (k : ℕ) : Type u := LabelD (X × Pre X k × ℕ)

/-- The label space `C_k = D_k^ℕ`. -/
abbrev Lab (k : ℕ) : Type u := ℕ → Dsc X k

/-- The set `B_k ⊆ C_k`. -/
abbrev LB (k : ℕ) : Set (Lab X k) := LabelB (X × Pre X k × ℕ)

variable {X}

/-- The components of an element of `Pre X k`. -/
def unpre : ∀ k, Pre X k → ∀ l, l < k → ℕ → Lab X l
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, p, l, h => if e : l = k then e ▸ p.2 else unpre k p.1 l (by omega)

theorem exists_pre {m : ℕ} (b : ∀ l : Fin m, ℕ → Lab X l) : ∀ k ≤ m, ∃ p : Pre X k,
    ∀ (l : Fin m) (h : l.1 < k), unpre k p l h = b l := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨PUnit.unit, fun l h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk
    obtain ⟨p, hp⟩ := ih (by omega)
    refine ⟨(p, b ⟨k, hk⟩), fun l h => ?_⟩
    obtain ⟨l, hl⟩ := l
    by_cases e : l = k
    · subst e; simp [unpre]
    · simp only [unpre, e, dite_false]
      exact hp ⟨l, hl⟩ _

end Labels

section Sequence
variable {X : Type u} [TopologicalSpace X] {C : Type u} [TopologicalSpace C]

/-- The pair `(x, b)` is admissible. -/
def Adm (U : ℕ → Set X) (B : Set C) (x : X) (b : ℕ → C) : Prop :=
  ∀ i, (x ∈ U i → b i ∉ B) ∧ (x ∈ frontier (U i) → b i ∈ B)

/-- The choice of the labels `a_0, a_1, …` one after the other in the proof of Lemma 6. The sets
`F p` are the closed sets that have to be avoided over the point `ξ p`. -/
theorem exists_good_seq {P : Type u} {B : Set C}
    (hB : ∀ (i : ℕ) (R : P → Set (ℕ → C)), (∀ p, IsClosed (R p)) →
      (∀ p, ∀ b ∈ R p, b i ∉ B) → ∃ c, c ∉ B ∧ ∀ p, ∀ b ∈ R p, b i ≠ c)
    {U : ℕ → Set X} (hU : ∀ i, IsOpen (U i))
    (hcut : ∀ j i, j < i → closure (U i) ∩ frontier (U j) = ∅)
    (ξ : P → X) (F : P → Set (ℕ → C)) (h1 : ∀ p b, Adm U B (ξ p) b → b ∉ F p)
    (h2 : ∀ p i a, ξ p ∈ frontier (U i) → IsClosed {b | splice i a b ∈ F p}) :
    ∃ a : ℕ → C, (∀ i, a i ∉ B) ∧ ∀ p, a ∉ F p := by
  classical
  have step : ∀ (i : ℕ) (a : ℕ → C), ∃ c, (∀ j < i, a j ∉ B) → c ∉ B ∧
      ∀ p, ξ p ∈ frontier (U i) → ∀ b, b i = c → splice i a b ∉ F p := by
    intro i a
    by_cases ha : ∀ j < i, a j ∉ B
    · have r1 : ∀ p, IsClosed {b | ξ p ∈ frontier (U i) ∧ splice i a b ∈ F p} := by
        intro p
        by_cases hp : ξ p ∈ frontier (U i)
        · simpa [hp] using h2 p i a hp
        · simp [hp]
      have r2 : ∀ p, ∀ b ∈ {b | ξ p ∈ frontier (U i) ∧ splice i a b ∈ F p}, b i ∉ B := by
        rintro p b ⟨hp, hF⟩ hb
        refine h1 p _ (fun j => ?_) hF
        rcases lt_trichotomy j i with hj | rfl | hj
        · have e : splice i a b j = a j := ite_eq_left hj
          rw [e]
          exact ⟨fun _ => ha j hj, fun hf =>
            ((hcut j i hj).subset ⟨frontier_subset_closure hp, hf⟩).elim⟩
        · have e : splice j a b j = b j := ite_eq_right (lt_irrefl j)
          rw [e]
          exact ⟨fun hx => absurd hp (by rw [(hU j).frontier_eq]; exact fun h => h.2 hx),
            fun _ => hb⟩
        · have hx : ξ p ∉ closure (U j) := fun h => (hcut i j hj).subset ⟨h, hp⟩
          exact ⟨fun h => absurd (subset_closure h) hx,
            fun h => absurd (frontier_subset_closure h) hx⟩
      obtain ⟨c, hc, hc'⟩ := hB i _ r1 r2
      exact ⟨c, fun _ => ⟨hc, fun p hp b hb hF => hc' p b ⟨hp, hF⟩ hb⟩⟩
    · obtain ⟨c, -⟩ := hB i (fun _ => ∅) (fun _ => isClosed_empty) (by simp)
      exact ⟨c, fun h => absurd h ha⟩
  choose S hS using step
  -- `T i` contains the first `i` labels
  let T : ℕ → ℕ → C := fun i => Nat.rec (fun _ => S 0 fun _ => (hB 0 (fun _ => ∅)
    (fun _ => isClosed_empty) (by simp)).choose) (fun i t => splice i t fun _ => S i t) i
  have hT : ∀ i, T (i + 1) = splice i (T i) fun _ => S i (T i) := fun i => rfl
  have hstab : ∀ j i, j < i → T i j = T (j + 1) j := by
    intro j i hji
    induction i, Nat.succ_le_of_lt hji using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      have hj : j < i := hi
      rw [hT, ← ih hj]
      exact ite_eq_left hj
  let a : ℕ → C := fun i => T (i + 1) i
  have ha : ∀ i, a i = S i (T i) := by
    intro i
    change T (i + 1) i = _
    rw [hT]
    exact ite_eq_right (lt_irrefl i)
  have hTa : ∀ i j, j < i → T i j = a j := fun i j h => hstab j i h
  have haB : ∀ i, a i ∉ B := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      rw [ha]
      exact (hS i (T i) fun j hj => by rw [hTa i j hj]; exact ih j hj).1
  refine ⟨a, haB, fun p => ?_⟩
  by_cases hp : ∃ i, ξ p ∈ frontier (U i)
  · obtain ⟨i, hi⟩ := hp
    have := (hS i (T i) fun j hj => by rw [hTa i j hj]; exact haB j).2 p hi a (ha i)
    have e : splice i (T i) a = a := by
      funext j
      by_cases hj : j < i
      · exact (ite_eq_left hj).trans (hTa i j hj)
      · exact ite_eq_right hj
    rwa [e] at this
  · exact h1 p a fun i => ⟨fun _ => haB i, fun h => absurd ⟨i, h⟩ hp⟩

end Sequence

namespace CutSystem
variable {X : Type u} [TopologicalSpace X] {m : ℕ} (S : CutSystem X m)

theorem d_eq_zero {k : Fin m} {i : ℕ} {x : X} (h : x ∉ S.U k i) : S.d k i x = 0 :=
  le_antisymm (not_lt.1 fun h' => h ((S.d_pos k i x).1 h')) (S.d_nonneg k i x)

/-- The product `E` of `X` and the spaces `C_k^ℕ` and `ℓ²(C_k)^ℕ`. -/
abbrev Amb (_ : CutSystem X m) : Type u :=
  X × ∀ k : Fin m, (ℕ → Lab X k) × (ℕ → Hedge (Lab X k))

/-- The point `s(x, a)`. -/
noncomputable def s (x : X) (a : ∀ k : Fin m, ℕ → Lab X k) : S.Amb :=
  (x, fun k => (a k, fun i => spine (a k i) (S.d k i x)))

/-- For fixed `a` the map `x ↦ s(x, a)` embeds `X`. -/
theorem isEmbedding_s (a : ∀ k : Fin m, ℕ → Lab X k) : IsEmbedding fun x => S.s x a := by
  have hc : Continuous fun x => S.s x a := continuous_id.prodMk (continuous_pi fun k =>
    continuous_const.prodMk (continuous_pi fun i =>
      (continuous_spine _).comp (S.continuous_d k i)))
  exact IsEmbedding.of_leftInverse (f := Prod.fst) (fun x => rfl) continuous_fst hc

/-- The space `Y`: all points `s(x, a)` such that every pair `(x, a^k)` is admissible. -/
def Y : Set S.Amb := {z | ∃ x a, (∀ k, Adm (S.U k) (LB X k) x (a k)) ∧ z = S.s x a}

/-- There are points of `Y` over every `x`. -/
theorem exists_mem_Y (x : X) : ∃ a, S.s x a ∈ S.Y := by
  classical
  have h1 := fun k => labelB_nonempty (X × Pre X k × ℕ)
  have h2 := fun k => (ne_univ_iff_exists_notMem _).1 (labelB_ne_univ (X × Pre X k × ℕ))
  choose b hb using h1
  choose c hc using h2
  refine ⟨fun k i => if x ∈ S.U k i then c k else b k, x, _, fun k i => ⟨fun h => ?_, fun h => ?_⟩,
    rfl⟩
  · simpa only [h, ite_true] using hc k
  · have : x ∉ S.U k i := by rw [(S.isOpen_U k i).frontier_eq] at h; exact h.2
    simpa only [this, ite_false] using hb k

instance [Nonempty X] : Nonempty S.Y :=
  let ⟨x⟩ := ‹Nonempty X›
  let ⟨_, ha⟩ := S.exists_mem_Y x
  ⟨⟨_, ha⟩⟩

/-- The projection `p : Y → X`. -/
def p (y : S.Y) : X := y.1.1

/-- The labels of a point of `Y`. -/
def lab (y : S.Y) (k : Fin m) (i : ℕ) : Lab X k := (y.1.2 k).1 i

theorem continuous_p : Continuous S.p := continuous_fst.comp continuous_subtype_val

theorem continuous_lab (k : Fin m) (i : ℕ) : Continuous fun y => S.lab y k i :=
  (continuous_apply i).comp (continuous_fst.comp ((continuous_apply k).comp
    (continuous_snd.comp continuous_subtype_val)))

theorem adm (y : S.Y) (k : Fin m) : Adm (S.U k) (LB X k) (S.p y) (S.lab y k) := by
  obtain ⟨_, x, a, h, rfl⟩ := y
  exact h k

theorem coord (y : S.Y) (k : Fin m) (i : ℕ) :
    (y.1.2 k).2 i = spine (S.lab y k i) (S.d k i (S.p y)) := by
  obtain ⟨_, x, a, h, rfl⟩ := y
  rfl

/-- The set `T^k_i(c)`. -/
def T (k : Fin m) (i : ℕ) (c : Lab X k) : Set S.Y := {y | S.p y ∈ S.U k i ∧ S.lab y k i = c}

/-- **Lemma 3.** Let `c ∉ B_k` and let `W` be a relatively clopen subset of `U^k_i`. Then
`T^k_i(c) ∩ p⁻¹(W)` is clopen in `Y`. -/
theorem lemma_3 (k : Fin m) (i : ℕ) {c : Lab X k} (hc : c ∉ LB X k) {W : Set X}
    (hWU : W ⊆ S.U k i) (hW : IsOpen W) (hW' : closure W ∩ S.U k i ⊆ W) :
    IsClopen (S.T k i c ∩ S.p ⁻¹' W) := by
  constructor
  · have : S.T k i c ∩ S.p ⁻¹' W = S.p ⁻¹' closure W ∩ {y | S.lab y k i = c} := by
      ext y
      refine ⟨fun h => ⟨subset_closure h.2, h.1.2⟩, fun h => ?_⟩
      have hU : S.p y ∈ S.U k i := by
        by_contra hn
        have hf : S.p y ∈ frontier (S.U k i) := by
          rw [(S.isOpen_U k i).frontier_eq]; exact ⟨closure_mono hWU h.1, hn⟩
        have := ((S.adm y k) i).2 hf
        rw [h.2] at this
        exact hc this
      exact ⟨⟨hU, h.2⟩, hW' ⟨h.1, hU⟩⟩
    rw [this]
    exact (isClosed_closure.preimage S.continuous_p).inter
      (isClosed_eq (S.continuous_lab k i) continuous_const)
  · have : S.T k i c = {y : S.Y | 0 < (y.1.2 k).2 i c} := by
      ext y
      change _ ↔ 0 < (y.1.2 k).2 i c
      rw [S.coord, spine_pos_iff, S.d_pos]
      rfl
    rw [this]
    refine IsOpen.inter ?_ (hW.preimage S.continuous_p)
    have hc : Continuous fun y : S.Y => (y.1.2 k).2 i := (continuous_apply i).comp
      (continuous_snd.comp ((continuous_apply k).comp
        (continuous_snd.comp continuous_subtype_val)))
    exact (isOpen_spine c).preimage hc

/-- **Lemma 4.** Every point of `Y` over a point of an open set `V ⊆ X` has a clopen neighbourhood
in `Y` that lies over `V`. -/
theorem lemma_4 [CompactSpace X] : Fine S.p := by
  intro z V hV hz
  have : ∀ y : X, ∃ (Q : Set S.Y) (O : Set X), IsClopen Q ∧ z ∈ Q ∧ (y ∈ Vᶜ → y ∈ O) ∧ IsOpen O ∧
      Disjoint Q (S.p ⁻¹' O) := by
    intro y
    by_cases hy : y ∈ V
    · exact ⟨univ, ∅, isClopen_univ, mem_univ _, fun h => absurd hy h, isOpen_empty, by simp⟩
    obtain ⟨k, i, W, h1, h2, h3, h4, h5⟩ := S.sep (S.p z) y fun e => hy (e ▸ hz)
    refine ⟨S.T k i (S.lab z k i) ∩ S.p ⁻¹' W, (closure W)ᶜ,
      S.lemma_3 k i (((S.adm z k) i).1 (h1 h4)) h1 h2 h3, ⟨⟨h1 h4, rfl⟩, h4⟩, fun _ => h5,
      isClosed_closure.isOpen_compl, disjoint_left.2 fun w hw hw' => hw' (subset_closure hw.2)⟩
  choose Q O h1 h2 h3 h4 h5 using this
  obtain ⟨t, ht⟩ := (hV.isClosed_compl.isCompact).elim_finite_subcover O h4
    fun y hy => mem_iUnion.2 ⟨y, h3 y hy⟩
  refine ⟨⋂ y ∈ t, Q y, isClopen_biInter_finset fun y _ => h1 y, mem_iInter₂.2 fun y _ => h2 y,
    fun w hw => ?_⟩
  by_contra hn
  obtain ⟨y, hy, hy'⟩ := mem_iUnion₂.1 (ht hn)
  exact (h5 y).le_bot ⟨mem_iInter₂.1 hw y hy, hy'⟩

/-- The hedgehog coordinates in the proof of Lemma 5. -/
theorem fine_coord [CompactSpace X] (k : Fin m) (i : ℕ) :
    Fine fun y : S.Y => (y.1.2 k).2 i := by
  intro y O hO hy
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO _ hy
  obtain ⟨Q, q1, q2, q3⟩ := S.lemma_4 y (S.d k i ⁻¹' Metric.ball (S.d k i (S.p y)) ε)
    (Metric.isOpen_ball.preimage (S.continuous_d k i)) (Metric.mem_ball_self hε)
  by_cases hyU : S.p y ∈ S.U k i
  · refine ⟨Q ∩ (S.T k i (S.lab y k i) ∩ S.p ⁻¹' S.U k i), q1.inter (S.lemma_3 k i
      (((S.adm y k) i).1 hyU) Subset.rfl (S.isOpen_U k i) inter_subset_right),
      ⟨q2, ⟨hyU, rfl⟩, hyU⟩, ?_⟩
    rintro z ⟨hz, ⟨-, hzl⟩, -⟩
    refine hb ?_
    classical
    have hzQ : dist (S.d k i (S.p z)) (S.d k i (S.p y)) < ε := q3 hz
    rw [Metric.mem_ball]
    dsimp only
    rw [S.coord, S.coord, hzl]
    exact ((lp.isometry_single (E := fun _ : Lab X k => ℝ) (p := 2)
      (S.lab y k i)).dist_eq _ _).trans_lt hzQ
  · refine ⟨Q, q1, q2, fun z hz => hb ?_⟩
    have hzQ : dist (S.d k i (S.p z)) (S.d k i (S.p y)) < ε := q3 hz
    rw [Metric.mem_ball]
    dsimp only
    rw [S.coord, S.coord, S.d_eq_zero hyU, spine_zero, dist_zero_right, norm_spine]
    rwa [S.d_eq_zero hyU, Real.dist_eq, sub_zero] at hzQ

/-- `Y` has a base of clopen sets. -/
theorem zeroDim [CompactSpace X] : ZeroDim S.Y := by
  have h : ∀ k : Fin m, Fine fun y : S.Y => y.1.2 k := fun k => Fine.prodMk
    (Fine.pi fun i => Fine.pi fun j => Fine.of_discrete
      ((continuous_apply j).comp (S.continuous_lab k i)))
    (Fine.pi fun i => S.fine_coord k i)
  exact (S.lemma_4.prodMk (Fine.pi h)).zeroDim (f := Subtype.val) IsInducing.subtypeVal

/-- **Lemma 5.** `ind Y = 0`. -/
theorem lemma_5 [CompactSpace X] [Nonempty X] : smallInductiveDimension S.Y = 0 :=
  smallInductiveDimension_eq 0 (zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.2 S.zeroDim)
    (by simp)

/-- At a boundary point of `U^k_i` the point `s(x, a)` depends continuously on the labels of the
`k`-th sequence from the index `i` on. -/
theorem continuous_update (k : Fin m) (i : ℕ) {x : X} (hx : x ∈ frontier (S.U k i))
    (a : ∀ k : Fin m, ℕ → Lab X k) (c : ℕ → Lab X k) :
    Continuous fun b : ℕ → Lab X k => S.s x (Function.update a k (splice i c b)) := by
  refine continuous_const.prodMk (continuous_pi fun l => ?_)
  by_cases hl : l = k
  swap
  · simp only [Function.update_of_ne hl]; exact continuous_const
  subst hl
  simp only [Function.update_self]
  refine Continuous.prodMk (continuous_pi fun j => ?_) (continuous_pi fun j => ?_)
  · by_cases hj : j < i
    · simp only [splice, hj, ite_true]; exact continuous_const
    · simp only [splice, hj, ite_false]; exact continuous_apply j
  · by_cases hj : j < i
    · simp only [splice, hj, ite_true]; exact continuous_const
    · have h0 : S.d l j x = 0 := by
        refine S.d_eq_zero fun h => ?_
        rcases Nat.eq_or_lt_of_not_lt hj with rfl | hj
        · rw [(S.isOpen_U _ _).frontier_eq] at hx; exact hx.2 h
        · exact (S.cut l i j hj).subset ⟨subset_closure h, hx⟩
      simp only [h0, spine_zero]
      exact continuous_const

/-- **Lemma 6.** Every `G_δ` set of `E` that contains `Y` contains a section `s(X, a)`. -/
theorem lemma_6 {G : Set S.Amb} (hG : IsGδ G) (hYG : S.Y ⊆ G) : ∃ a, ∀ x, S.s x a ∈ G := by
  classical
  obtain ⟨F, hF, rfl⟩ := isGδ_iff_eq_iInter_nat.1 hG
  -- the statements `(A_k)`
  have key : ∀ r k, k + r = m → ∃ a : ∀ k : Fin m, ℕ → Lab X k, ∀ x (b : ∀ k : Fin m, ℕ → Lab X k),
      (∀ l : Fin m, l.1 < k → Adm (S.U l) (LB X l) x (b l)) →
        S.s x (fun l => if l.1 < k then b l else a l) ∈ ⋂ j, F j := by
    intro r
    induction r with
    | zero =>
      rintro k rfl
      have h2 := fun k => (ne_univ_iff_exists_notMem _).1 (labelB_ne_univ (X × Pre X k × ℕ))
      choose c hc using h2
      refine ⟨fun k _ => c k, fun x b hb => hYG ⟨x, _, fun l => ?_, rfl⟩⟩
      have hl : l.1 < k := l.2
      simpa only [hl, ite_true] using hb l hl
    | succ r ih =>
      intro k hk
      obtain ⟨a, ha⟩ := ih (k + 1) (by omega)
      let k' : Fin m := ⟨k, by omega⟩
      let base : Pre X k → ∀ l : Fin m, ℕ → Lab X l := fun p l =>
        if h : l.1 < k then unpre k p l h else a l
      obtain ⟨c, -, hc⟩ := exists_good_seq (P := X × Pre X k × ℕ) (B := LB X k)
        (fun i R h1 h2 => labelB_spec i R h1 h2) (S.isOpen_U k') (S.cut k') (fun p => p.1)
        (fun p => {t | (∀ (l : Fin m) (h : l.1 < k), Adm (S.U l) (LB X l) p.1 (unpre k p.2.1 l h)) ∧
          S.s p.1 (Function.update (base p.2.1) k' t) ∉ F p.2.2})
        (by
          rintro ⟨x, p, j⟩ t ht ⟨h1, h2⟩
          refine h2 (mem_iInter.1 (?_ : _ ∈ ⋂ j, F j) j)
          have := ha x (Function.update (base p) k' t) fun l hl => ?_
          · convert this using 2
            funext l
            by_cases hl : l.1 < k + 1
            · simp only [hl, ite_true]
            · have h3 : l ≠ k' := by rintro rfl; exact hl (Nat.lt_succ_self k)
              have h4 : ¬ l.1 < k := by omega
              simp only [hl, ite_false, Function.update_of_ne h3, base, h4, dite_false]
          · by_cases e : l = k'
            · subst e; simpa only [Function.update_self] using ht
            · have h4 : l.1 < k := by
                have : l.1 ≠ k := fun h => e (Fin.ext h)
                omega
              simpa only [Function.update_of_ne e, base, h4, dite_true] using h1 l h4)
        (by
          rintro ⟨x, p, j⟩ i t hx
          by_cases h : ∀ (l : Fin m) (h : l.1 < k), Adm (S.U l) (LB X l) x (unpre k p l h)
          · have := (hF j).isClosed_compl.preimage (S.continuous_update k' i hx (base p) t)
            convert this using 1
            ext b
            exact ⟨fun hb => hb.2, fun hb => ⟨h, hb⟩⟩
          · convert isClosed_empty
            exact eq_empty_of_forall_notMem fun b hb => h hb.1)
      refine ⟨Function.update a k' c, fun x b hb => mem_iInter.2 fun j => ?_⟩
      obtain ⟨p, hp⟩ := exists_pre b k (by omega)
      have h1 := hc (x, p, j)
      have h2 : ∀ (l : Fin m) (h : l.1 < k), Adm (S.U l) (LB X l) x (unpre k p l h) :=
        fun l h => by rw [hp l h]; exact hb l h
      have h3 : S.s x (Function.update (base p) k' c) ∈ F j := by
        by_contra hn
        exact h1 ⟨h2, hn⟩
      convert h3 using 2
      funext l
      by_cases hl : l.1 < k
      · have h4 : l ≠ k' := by rintro rfl; exact lt_irrefl _ hl
        simp only [hl, ite_true, Function.update_of_ne h4, base, dite_true, hp]
      · by_cases e : l = k'
        · subst e; simp only [hl, ite_false, Function.update_self]
        · simp only [hl, ite_false, Function.update_of_ne e, base, dite_false]
  obtain ⟨a, ha⟩ := key m 0 (by omega)
  refine ⟨a, fun x => ?_⟩
  simpa using ha x a fun l hl => absurd hl (Nat.not_lt_zero _)

/-- The ambient space `E` is completely metrizable. -/
theorem isCompletelyMetrizableSpace_amb [TopologicalSpace.IsCompletelyMetrizableSpace X] :
    TopologicalSpace.IsCompletelyMetrizableSpace S.Amb := inferInstance

end CutSystem

end MetricCompletionsInd
