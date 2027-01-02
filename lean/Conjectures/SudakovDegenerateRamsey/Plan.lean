import Conjectures.SudakovDegenerateRamsey.Engine
import Conjectures.SudakovDegenerateRamsey.Restrict
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Embedding the special vertices and the ordinary layers

A set `C` is already embedded. The vertices of `E` come next, in the order of `pos`, each in its
own pool. The remaining vertices are placed layer by layer, in decreasing order of their rank `r`,
the vertices of rank `j` in the prepared set `Bh j`.
-/

namespace SudakovDegenerateRamsey

open Finset SimpleGraph

open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false

variable {V W : Type*} [Fintype W]

/-- In a dense set few vertices have small degree into a large subset `Z`. -/
lemma Dense.few_low {K : SimpleGraph V} {ε p : ℝ} {S Z X : Finset V} (h : Dense K ε p S)
    (hp : 0 < p) (hε : 1 ≤ ε * #S) (hZS : Z ⊆ S) (hXS : X ⊆ S) (hZ : 4 * (ε * #S) ≤ #Z) :
    (#{x ∈ X | (#(nb K x Z) : ℝ) < p / 2 * #Z} : ℝ) ≤ 4 * (ε * #S) := by
  by_contra hcon
  push Not at hcon
  set L := {x ∈ X | (#(nb K x Z) : ℝ) < p / 2 * #Z}
  have hceil : (⌈ε * #S⌉₊ : ℝ) < ε * #S + 1 := Nat.ceil_lt_add_one (by linarith)
  have hle : ⌈ε * #S⌉₊ ≤ #L := by
    have : (⌈ε * #S⌉₊ : ℝ) ≤ #L := by linarith
    exact_mod_cast this
  obtain ⟨X₁, hX₁, hc⟩ := exists_subset_card_eq hle
  have hc1 : ε * #S ≤ #X₁ := by rw [hc]; exact Nat.le_ceil _
  have hc2 : (#X₁ : ℝ) ≤ 2 * (ε * #S) := by rw [hc]; linarith
  have hZ' : (#Z : ℝ) ≤ #(Z \ X₁) + #X₁ := by
    have := card_le_card (show Z ⊆ (Z \ X₁) ∪ X₁ by intro z hz; by_cases h : z ∈ X₁ <;> simp [h, hz])
    exact_mod_cast this.trans (card_union_le _ _)
  have h1 := h X₁ (hX₁.trans ((filter_subset _ _).trans hXS)) (Z \ X₁) (sdiff_subset.trans hZS)
    disjoint_sdiff hc1 (by linarith)
  have hne : X₁.Nonempty := card_pos.mp (by
    have : (0 : ℝ) < #X₁ := by linarith
    exact_mod_cast this)
  have h2 : ∑ x ∈ X₁, (#(nb K x (Z \ X₁)) : ℝ) < ∑ x ∈ X₁, p / 2 * (#Z : ℝ) :=
    sum_lt_sum_of_nonempty hne fun x hx => lt_of_le_of_lt
      (by exact_mod_cast card_le_card (nb_mono _ _ sdiff_subset)) (mem_filter.mp (hX₁ hx)).2
  rw [sum_const, nsmul_eq_mul] at h2
  have h3 : p * (#X₁ : ℝ) * #(Z \ X₁) ≥ p * #X₁ * (#Z / 2) := by
    have : 0 < (#X₁ : ℝ) := by linarith
    have h4 : (#Z : ℝ) / 2 ≤ #(Z \ X₁) := by linarith
    gcongr
  linarith

/-- The data for embedding the vertices outside `C`. -/
structure Plan (K : SimpleGraph V) (H : SimpleGraph W) where
  /-- the vertices that are already embedded -/
  C : Finset W
  /-- their images -/
  φ₀ : W → V
  /-- the special vertices, placed first -/
  E : Finset W
  /-- the order of the special vertices -/
  pos : W → ℕ
  /-- a degeneracy order -/
  ρ : W → ℕ
  /-- the layers -/
  r : W → ℕ
  /-- the number of prepared layers -/
  J : ℕ
  /-- the set receiving layer `j` -/
  Bh : ℕ → Finset V
  /-- the working set after the preparation of layer `j` -/
  Uh : ℕ → Finset V
  /-- the dense host of layer `j` -/
  Sh : ℕ → Finset V
  /-- the set over which the score of a vertex averages -/
  T : W → Finset V
  /-- the pool of a special vertex -/
  Q : W → Finset V
  /-- the score function of a special vertex -/
  g : W → (W → V) → ℝ
  /-- initial bound for the score -/
  a : W → ℝ
  /-- factor by which placing a vertex may raise a score -/
  γ : W → ℝ
  /-- guaranteed number of candidates of a special vertex -/
  τE : W → ℝ
  /-- density in the hosts -/
  p : ℝ
  /-- relative size in the density condition -/
  ε : ℝ
  /-- relative size of the common neighbourhoods -/
  t : ℝ
  /-- the degeneracy -/
  d : ℕ
  /-- bound for the degree inside a layer -/
  q : ℕ

namespace Plan

variable {K : SimpleGraph V} {H : SimpleGraph W} (P : Plan K H)

/-- The stage at which a vertex is placed. -/
def stage (v : W) : ℕ := if v ∈ P.C then 0 else if v ∈ P.E then 1 else 2 + (P.J - P.r v)

/-- The order inside a stage. -/
def sub (v : W) : ℕ := if v ∈ P.C then P.ρ v else if v ∈ P.E then P.pos v else P.ρ v

/-- The order in which the vertices are placed. -/
def rk (v : W) : ℕ := P.stage v * Fintype.card W + P.sub v

/-- The far neighbours. All earlier neighbours of a special vertex are far. -/
def far (v : W) : Finset W :=
  if v ∈ P.E then univ.filter fun w => H.Adj v w ∧ P.rk w < P.rk v
  else univ.filter fun w => H.Adj v w ∧ P.stage w < P.stage v

/-- The earlier neighbours in the same layer. -/
def near (v : W) : Finset W :=
  if v ∈ P.E then ∅
  else univ.filter fun w => H.Adj v w ∧ P.stage w = P.stage v ∧ P.ρ w < P.ρ v

/-- The pool of a vertex. -/
def pool (v : W) : Finset V := if v ∈ P.E then P.Q v else P.Bh (P.r v)

/-- The indicator of a small common neighbourhood in `Bh (r v)`. -/
def bad (v : W) (φ : W → V) : ℝ :=
  if (∀ w ∈ P.far v, φ w ∈ P.Uh (P.r v)) ∧
    (#(com K ((P.far v).image φ) (P.Bh (P.r v))) : ℝ) < P.t * #(P.Bh (P.r v)) then 1 else 0

/-- The function whose mean is the score. -/
def f (v : W) : (W → V) → ℝ := if v ∈ P.E then P.g v else P.bad v

/-- The conditions under which the embedding can be completed. -/
structure Good : Prop where
  CE : Disjoint P.C P.E
  φ₀_inj : Set.InjOn P.φ₀ P.C
  φ₀_adj : ∀ v ∈ P.C, ∀ w ∈ P.C, H.Adj v w → K.Adj (P.φ₀ v) (P.φ₀ w)
  pos_inj : Set.InjOn P.pos P.E
  pos_lt : ∀ v ∈ P.E, P.pos v < Fintype.card W
  ρ_inj : Function.Injective P.ρ
  ρ_lt : ∀ v, P.ρ v < Fintype.card W
  ρ_deg : ∀ v, #{w | H.Adj v w ∧ P.ρ w < P.ρ v} ≤ P.d
  r_lt : ∀ v, v ∉ P.C → v ∉ P.E → P.r v < P.J
  r_deg : ∀ v, #{w | H.Adj v w ∧ P.r v ≤ P.r w} ≤ P.q
  Bh_sub : ∀ j < P.J, P.Bh j ⊆ P.Sh j
  BU : ∀ j < P.J, Disjoint (P.Bh j) (P.Uh j)
  Bh_Uh : ∀ i j, i < j → j < P.J → P.Bh j ⊆ P.Uh i
  dense : ∀ j < P.J, Dense K P.ε P.p (P.Sh j)
  Sh_big : ∀ j < P.J, 1 ≤ P.ε * #(P.Sh j)
  φ₀_U : ∀ v ∈ P.C, ∀ j < P.J, P.φ₀ v ∈ P.Uh j
  φ₀_Q : ∀ v ∈ P.C, ∀ u ∈ P.E, P.φ₀ v ∉ P.Q u
  Q_U : ∀ v ∈ P.E, ∀ j < P.J, P.Q v ⊆ P.Uh j
  Q_T : ∀ v ∈ P.E, ∀ u ∈ P.E, P.Q u ⊆ P.T v
  U_T : ∀ v, v ∉ P.C → v ∉ P.E → P.Uh (P.r v) ⊆ P.T v
  T_ne : ∀ v, v ∉ P.C → (P.T v).Nonempty
  g_nonneg : ∀ v y, 0 ≤ P.g v y
  g_dep : ∀ v ∈ P.E, ∀ y z, (∀ w ∈ P.far v, y w = z w) → P.g v y = P.g v z
  γ_pos : ∀ v, 0 < P.γ v
  start : ∀ v, v ∉ P.C → score (fun _ => P.T v) (P.f v) P.C P.φ₀ ≤ P.a v
  finishE : ∀ v ∈ P.E, ∀ φ : W → V, (∀ w ∈ P.C, φ w = P.φ₀ w) →
    (∀ w ∈ P.far v, w ∉ P.C → φ w ∈ P.pool w) →
    P.g v φ ≤ P.a v * ∏ u ∈ P.far v \ P.C, P.γ u →
    P.τE v ≤ #(com K ((P.far v).image φ) (P.Q v))
  small : ∀ v, v ∉ P.C → v ∉ P.E → P.a v * ∏ u ∈ P.far v \ P.C, P.γ u < 1
  p_pos : 0 < P.p
  p_le : P.p ≤ 1
  t_nonneg : 0 ≤ P.t
  ε_pos : 0 < P.ε
  τE_nonneg : ∀ v, 0 ≤ P.τE v
  room : ∀ j < P.J, 4 * (P.ε * #(P.Sh j)) ≤ (P.p / 2) ^ P.d * (P.t * #(P.Bh j))
  budgetE : ∀ u ∈ P.E, (#{w ∈ P.E | P.pos w < P.pos u} : ℝ)
      + ∑ v with v ∉ P.C ∧ u ∈ P.far v, (#(P.T v) : ℝ) / P.γ u < P.τE u
  budget : ∀ u, u ∉ P.C → u ∉ P.E → (#{w | P.r u ≤ P.r w} : ℝ)
      + ∑ v with v ∉ P.C ∧ u ∈ P.far v, (#(P.T v) : ℝ) / P.γ u
      + P.q * (4 * (P.ε * #(P.Sh (P.r u)))) < (P.p / 2) ^ P.d * (P.t * #(P.Bh (P.r u)))

variable {P}

lemma Good.sub_lt (hP : P.Good) (v : W) : P.sub v < Fintype.card W := by
  unfold sub
  split_ifs with h1 h2
  exacts [hP.ρ_lt v, hP.pos_lt v h2, hP.ρ_lt v]

lemma Good.rk_lt (hP : P.Good) {v w : W} (h : P.stage v < P.stage w) : P.rk v < P.rk w := by
  have := hP.sub_lt v
  unfold rk
  nlinarith

lemma Good.stage_le (hP : P.Good) {v w : W} (h : P.rk v < P.rk w) : P.stage v ≤ P.stage w := by
  by_contra h'; have := hP.rk_lt (not_le.mp h'); omega

lemma stage_ord {v : W} (h1 : v ∉ P.C) (h2 : v ∉ P.E) : P.stage v = 2 + (P.J - P.r v) := by
  simp [stage, h1, h2]

lemma Good.stage_E (hP : P.Good) {v : W} (h : v ∈ P.E) : P.stage v = 1 := by
  simp [stage, h, disjoint_right.mp hP.CE h]

lemma stage_C {v : W} (h : v ∈ P.C) : P.stage v = 0 := by simp [stage, h]

lemma stage_eq_zero {v : W} : P.stage v = 0 ↔ v ∈ P.C := by
  unfold stage; split_ifs with h1 h2 <;> simp [h1]

lemma stage_eq_one {v : W} (h : P.stage v = 1) : v ∈ P.E := by
  unfold stage at h; split_ifs at h with h1 h2
  · exact h2
  · omega

lemma far_ord {v : W} (h : v ∉ P.E) :
    P.far v = ({w | H.Adj v w ∧ P.stage w < P.stage v} : Finset W) := by simp [far, h]
lemma far_E {v : W} (h : v ∈ P.E) :
    P.far v = ({w | H.Adj v w ∧ P.rk w < P.rk v} : Finset W) := by simp [far, h]

lemma Good.far_lt (hP : P.Good) {v w : W} (h : w ∈ P.far v) : H.Adj v w ∧ P.rk w < P.rk v := by
  by_cases hv : v ∈ P.E
  · rw [far_E hv] at h; simpa using h
  · rw [far_ord hv] at h; simp only [mem_filter, mem_univ, true_and] at h
    exact ⟨h.1, hP.rk_lt h.2⟩

lemma near_iff {v w : W} : w ∈ P.near v ↔ v ∉ P.E ∧ H.Adj v w ∧ P.stage w = P.stage v ∧
    P.ρ w < P.ρ v := by
  by_cases hv : v ∈ P.E <;> simp [near, hv]

lemma Good.rank_lt_of_far (hP : P.Good) {v w : W} (hv : v ∉ P.C) (hvE : v ∉ P.E) (hw : w ∉ P.C)
    (hwE : w ∉ P.E) (h : P.stage w < P.stage v) : P.r v < P.r w ∧ P.r w < P.J := by
  rw [stage_ord hv hvE, stage_ord hw hwE] at h
  exact ⟨by omega, hP.r_lt w hw hwE⟩

lemma Good.near_rank (hP : P.Good) {v w : W} (hv : v ∉ P.C) (h : w ∈ P.near v) :
    v ∉ P.E ∧ w ∉ P.C ∧ w ∉ P.E ∧ P.r w = P.r v := by
  obtain ⟨hvE, _, h2, _⟩ := near_iff.mp h
  have hwC : w ∉ P.C := fun hw => by rw [stage_C hw, stage_ord hv hvE] at h2; omega
  have hwE : w ∉ P.E := fun hw => by rw [hP.stage_E hw, stage_ord hv hvE] at h2; omega
  rw [stage_ord hv hvE, stage_ord hwC hwE] at h2
  have := hP.r_lt v hv hvE
  have := hP.r_lt w hwC hwE
  exact ⟨hvE, hwC, hwE, by omega⟩

/-- The pool of a far neighbour lies in the working set. -/
lemma Good.pool_U (hP : P.Good) {v w : W} (hv : v ∉ P.C) (hvE : v ∉ P.E) (hw : w ∈ P.far v)
    (hwC : w ∉ P.C) : P.pool w ⊆ P.Uh (P.r v) := by
  by_cases hwE : w ∈ P.E
  · simp only [pool, hwE, ite_true]; exact hP.Q_U w hwE _ (hP.r_lt v hv hvE)
  · simp only [pool, hwE, ite_false]
    rw [far_ord hvE] at hw; simp only [mem_filter, mem_univ, true_and] at hw
    obtain ⟨h1, h2⟩ := hP.rank_lt_of_far hv hvE hwC hwE hw.2
    exact hP.Bh_Uh _ _ h1 h2

lemma Good.f_dep (hP : P.Good) (v : W) (y z : W → V) (h : ∀ w ∈ P.far v, y w = z w) :
    P.f v y = P.f v z := by
  by_cases hv : v ∈ P.E
  · simp only [f, hv, ite_true]; exact hP.g_dep v hv y z h
  · simp only [f, hv, ite_false, bad]
    have h1 : (P.far v).image y = (P.far v).image z := image_congr fun w hw => h w hw
    have h2 : (∀ w ∈ P.far v, y w ∈ P.Uh (P.r v)) ↔ ∀ w ∈ P.far v, z w ∈ P.Uh (P.r v) :=
      forall₂_congr fun w hw => by rw [h w hw]
    rw [h1]; simp only [h2]

/-- The plan as an instance of the embedding step. -/
def Good.setup (hP : P.Good) : Setup K H where
  rk := P.rk
  C := P.C
  φ₀ := P.φ₀
  far := P.far
  near := P.near
  B := P.pool
  S := P.T
  f := P.f
  a := P.a
  γ := P.γ
  τ v := if v ∈ P.E then P.τE v else P.t * #(P.Bh (P.r v))
  p := P.p / 2
  d v := if v ∈ P.E then 0 else P.d
  β u := 4 * (P.ε * #(P.Sh (P.r u)))
  rk_inj v w h := by
    have h1 : P.stage v = P.stage w := by
      rcases lt_trichotomy (P.stage v) (P.stage w) with h' | h' | h'
      · have := hP.rk_lt h'; omega
      · exact h'
      · have := hP.rk_lt h'; omega
    have h2 : P.sub v = P.sub w := by unfold rk at h; rw [h1] at h; omega
    by_cases hv : v ∈ P.C
    · have hw : w ∈ P.C := by rw [← stage_eq_zero, ← h1, stage_eq_zero]; exact hv
      simp only [sub, hv, hw, ite_true] at h2; exact hP.ρ_inj h2
    · have hw : w ∉ P.C := by rw [← stage_eq_zero, ← h1, stage_eq_zero]; exact hv
      by_cases hvE : v ∈ P.E
      · have hwE : w ∈ P.E := stage_eq_one (by rw [← h1]; exact hP.stage_E hvE)
        simp only [sub, hv, hw, hvE, hwE, ite_true, ite_false] at h2
        exact hP.pos_inj hvE hwE h2
      · have hwE : w ∉ P.E := fun h => hvE (stage_eq_one (by rw [h1]; exact hP.stage_E h))
        simp only [sub, hv, hw, hvE, hwE, ite_false] at h2; exact hP.ρ_inj h2
  C_lower v hv w hw := by
    have := hP.stage_le hw
    rw [stage_C hv] at this
    exact stage_eq_zero.mp (by omega)
  φ₀_inj := hP.φ₀_inj
  φ₀_adj := hP.φ₀_adj
  nbrs v hv w hvw hlt := by
    rw [mem_union]
    by_cases hvE : v ∈ P.E
    · left; rw [far_E hvE]; simp [hvw, hlt]
    · rcases (hP.stage_le hlt).lt_or_eq with h | h
      · left; rw [far_ord hvE]; simp [hvw, h]
      · right
        refine near_iff.mpr ⟨hvE, hvw, h, ?_⟩
        have hw : w ∉ P.C := by rw [← stage_eq_zero, h, stage_eq_zero]; exact hv
        have hwE : w ∉ P.E := fun h' => hvE (stage_eq_one (by rw [← h]; exact hP.stage_E h'))
        unfold rk at hlt
        rw [h] at hlt
        simp only [sub, hv, hw, hvE, hwE, ite_false] at hlt; omega
  far_adj v _ w hw := hP.far_lt hw
  near_adj v hv w hw := by
    obtain ⟨hvE, h1, h2, h3⟩ := near_iff.mp hw
    obtain ⟨_, hwC, hwE, _⟩ := hP.near_rank hv hw
    refine ⟨h1, ?_, hwC⟩
    simp only [rk, h2, sub, hv, hwC, hvE, hwE, ite_false]; omega
  order v hv u hu w hw := by
    obtain ⟨hvE, h1, h2, h3⟩ := near_iff.mp hu
    rw [far_ord hvE] at hw; simp only [mem_filter, mem_univ, true_and] at hw
    exact hP.rk_lt (by rw [h2]; exact hw.2)
  φ₀_notMem v hv w hw := by
    by_cases hvE : v ∈ P.E
    · simp only [pool, hvE, ite_true]; exact hP.φ₀_Q w hw v hvE
    · simp only [pool, hvE, ite_false]
      have hj := hP.r_lt v hv hvE
      exact disjoint_right.mp (hP.BU _ hj) (hP.φ₀_U w hw _ hj)
  B_sub v hv u hu huC := by
    by_cases hvE : v ∈ P.E
    · have huE : u ∈ P.E := by
        have h1 := hP.stage_le (hP.far_lt hu).2
        rw [hP.stage_E hvE] at h1
        refine stage_eq_one (le_antisymm h1 (Nat.one_le_iff_ne_zero.mpr fun h => ?_))
        exact huC (stage_eq_zero.mp h)
      simp only [pool, huE, ite_true]; exact hP.Q_T v hvE u huE
    · exact (hP.pool_U hv hvE hu huC).trans (hP.U_T v hv hvE)
  S_ne := hP.T_ne
  f_nonneg v y := by
    unfold f; split_ifs with h
    · exact hP.g_nonneg v y
    · unfold bad; split_ifs <;> norm_num
  f_dep v _ y z h := hP.f_dep v y z h
  γ_pos := hP.γ_pos
  start := hP.start
  finish v hv φ h1 h2 h3 := by
    by_cases hvE : v ∈ P.E
    · simp only [hvE, ite_true, pool]
      simp only [f, hvE, ite_true] at h3
      exact hP.finishE v hvE φ h1 h2 h3
    · simp only [hvE, ite_false, pool]
      simp only [f, hvE, ite_false] at h3
      have h4 := h3.trans_lt (hP.small v hv hvE)
      by_contra hcon
      push Not at hcon
      have : P.bad v φ = 1 := by
        unfold bad
        refine ite_eq_left ⟨fun w hw => ?_, hcon⟩
        by_cases hwC : w ∈ P.C
        · rw [h1 w hwC]; exact hP.φ₀_U w hwC _ (hP.r_lt v hv hvE)
        · exact hP.pool_U hv hvE hw hwC (h2 w hw hwC)
      linarith
  p_pos := half_pos hP.p_pos
  p_le := by have := hP.p_le; have := hP.p_pos; linarith
  τ_nonneg v := by
    split_ifs
    · exact hP.τE_nonneg v
    · have := hP.t_nonneg; positivity
  near_card v _ := by
    by_cases hvE : v ∈ P.E
    · simp [near, hvE]
    · simp only [hvE, ite_false]
      refine (card_le_card fun w hw => ?_).trans (hP.ρ_deg v)
      have := near_iff.mp hw
      simp [this.2.1, this.2.2.2]
  internal v hv u hu Z hZ hZc := by
    obtain ⟨hvE, huC, huE, hr⟩ := hP.near_rank hv hu
    have hj := hP.r_lt v hv hvE
    simp only [pool, hvE, huE, ite_false, hr] at hZ hZc ⊢
    exact (hP.dense _ hj).few_low hP.p_pos (hP.Sh_big _ hj) (hZ.trans (hP.Bh_sub _ hj))
      (hP.Bh_sub _ hj) ((hP.room _ hj).trans hZc)
  budget u hu := by
    by_cases huE : u ∈ P.E
    · have h1 : ({v | v ∉ P.C ∧ u ∈ P.near v} : Finset W) = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro v hv
        simp only [mem_filter, mem_univ, true_and] at hv
        exact (hP.near_rank hv.1 hv.2).2.2.1 huE
      rw [h1]
      simp only [huE, ite_true, card_empty, Nat.cast_zero, zero_mul, add_zero, pow_zero, one_mul]
      refine lt_of_le_of_lt ?_ (hP.budgetE u huE)
      gcongr
      intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      have h2 := hP.stage_le hw.2.1
      rw [hP.stage_E huE] at h2
      have hwE : w ∈ P.E := stage_eq_one (le_antisymm h2 (Nat.one_le_iff_ne_zero.mpr fun h =>
        hw.1 (stage_eq_zero.mp h)))
      refine ⟨hwE, ?_⟩
      have h3 := hw.2.1
      simp only [rk, hP.stage_E huE, hP.stage_E hwE, sub, hu, hw.1, huE, hwE, ite_true,
        ite_false] at h3
      omega
    · simp only [huE, ite_false]
      refine lt_of_le_of_lt ?_ (hP.budget u hu huE)
      have hj := hP.r_lt u hu huE
      have h1 : ({w | w ∉ P.C ∧ P.rk w < P.rk u ∧ ¬ Disjoint (P.pool w) (P.pool u)} : Finset W) ⊆
          ({w | P.r u ≤ P.r w} : Finset W) := by
        intro w hw
        simp only [mem_filter, mem_univ, true_and] at hw ⊢
        obtain ⟨hwC, h2, h3⟩ := hw
        by_contra hlt
        push Not at hlt
        refine h3 ?_
        by_cases hwE : w ∈ P.E
        · simp only [pool, hwE, huE, ite_true, ite_false]
          exact disjoint_of_subset_left (hP.Q_U w hwE _ hj) (hP.BU _ hj).symm
        · have h4 := hP.stage_le h2
          rw [stage_ord hwC hwE, stage_ord hu huE] at h4
          have := hP.r_lt w hwC hwE
          omega
      have h2 : ({v | v ∉ P.C ∧ u ∈ P.near v} : Finset W) ⊆
          ({w | H.Adj u w ∧ P.r u ≤ P.r w} : Finset W) := by
        intro v hv
        simp only [mem_filter, mem_univ, true_and] at hv ⊢
        exact ⟨(near_iff.mp hv.2).2.1.symm, (hP.near_rank hv.1 hv.2).2.2.2.le⟩
      have h3 : (#({v | v ∉ P.C ∧ u ∈ P.near v} : Finset W) : ℝ) ≤ P.q := by
        exact_mod_cast (card_le_card h2).trans (hP.r_deg u)
      have h4 := hP.ε_pos
      gcongr

theorem Good.embeds (hP : P.Good) : ∃ φ : W → V, Function.Injective φ ∧
    ∀ v w, H.Adj v w → K.Adj (φ v) (φ w) := hP.setup.embeds

end Plan

end

end SudakovDegenerateRamsey
