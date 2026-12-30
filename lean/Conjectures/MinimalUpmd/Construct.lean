import Conjectures.MinimalUpmd.MarkerLink
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Preorder.Finite

/-!
# The construction

Section 4 of the written proof: the sequence of sets `Yₙ`, the set `X`, its minimality and the fact
that it has more than one point.
-/

namespace MinimalUpmd

open Set Topology Filter
open scoped Pointwise unitInterval

variable {Γ : Type*} [Group Γ]

/-- A set `Y` of level `n` together with its finite sets `W`, `M`, `N`. -/
structure Stage (Γ : Type*) [Group Γ] (n : ℕ) where
  /-- the set of configurations -/
  Y : Set (Config Γ)
  /-- the window of (W) -/
  W : Set Γ
  /-- the collar of (M) -/
  M : Set Γ
  /-- the collar of (N) -/
  N : Set Γ
  level : Level n Y W M N

/-- The set `Gₙ = FₙMₙNₙ`. -/
def Stage.G {n : ℕ} (s : Stage Γ n) (F : Set Γ) : Set Γ := F * s.M * s.N

/-- The set `Λₙ = GₙWₙ⁻¹`. -/
def Stage.L {n : ℕ} (s : Stage Γ n) (F : Set Γ) : Set Γ := s.G F * s.W⁻¹

/-- The set `Vₙ = Sₙ₊₁MₙWₙ⁻¹WₙGₙ⁻¹`. -/
def Stage.V {n : ℕ} (s : Stage Γ n) (F S : Set Γ) : Set Γ := S * s.M * s.W⁻¹ * s.W * (s.G F)⁻¹

/-- The parameters of one step: the conditions (2), (3), (5) and (6). -/
structure StepData {n : ℕ} (F F' : Set Γ) (s : Stage Γ n) (t : Stage Γ (n + 1)) (z : Config Γ)
    (S B₁ D E : Set Γ) : Prop where
  subW : s.W ⊆ t.W
  subM : s.M ⊆ t.M
  subN : s.N ⊆ t.N
  memz : z ∈ s.Y
  params : Params s.M s.N S B₁ D E
  eqY : t.Y = addMarkers n s.Y z S D E
  /-- condition (5) -/
  dense : ∀ x ∈ s.Y, ∃ g : Γ, (∀ f ∈ F', g * f ∈ S) ∧
    ∀ f ∈ F', dist (proj z (g * f)) (proj x f) ≤ (1 / 4 : ℝ) ^ (n + 1)
  /-- condition (6) with `qₙ = 1/|ΛₙΛₙ⁻¹|` -/
  large : 2 ^ (n + 2) * (s.V F S).ncard * (s.L F * (s.L F)⁻¹).ncard ≤ D.ncard

/-! ### The first set -/

instance : PathConnectedSpace I :=
  isPathConnected_iff_pathConnectedSpace.1 ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)

/-- The first set `Y₀ = K^Γ` has the three properties with one-point sets. -/
lemma level_zero : Level 0 {y : Config Γ | Blank 0 y} {1} {1} {1} where
  nonempty := ⟨fun _ => (0, fun _ => false), fun _ _ _ => rfl⟩
  blank := fun _ h => h
  finW := finite_singleton 1
  finM := finite_singleton 1
  finN := finite_singleton 1
  oneW := rfl
  oneM := rfl
  oneN := rfl
  symM := by simp
  propW := by
    refine ⟨{p | ∀ i, (p ⟨1, rfl⟩).2 i = false}, ?_, fun y => ?_⟩
    · simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_mark (continuous_apply _) i _
    · simp [Blank]
  propM := by
    classical
    intro y hy y' hy' R
    refine ⟨fun g => if g ∈ R then y g else y' g, fun g i hi => ?_, fun g hg => by simp [hg],
      fun g hg => by simp_all⟩
    by_cases h : g ∈ R
    · simpa [h] using hy g i hi
    · simpa [h] using hy' g i hi
  propN := by
    classical
    intro R y hy y' hy' h
    let η : I → Config Γ := fun t g => if g ∈ R then
      (PathConnectedSpace.somePath (y g).1 (y' g).1 t, fun _ => false) else y g
    have hη : Continuous η := continuous_pi fun g => by
      by_cases hg : g ∈ R
      · simp only [η, hg, ite_true]
        exact (Path.continuous _).prodMk continuous_const
      · simp only [η, hg, ite_false]
        exact continuous_const
    have h0 : η 0 = y := funext fun g => by
      by_cases hg : g ∈ R
      · simp only [η, hg, ite_true, Path.source]
        exact Prod.ext rfl (funext fun i => (hy g i (Nat.zero_le i)).symm)
      · simp [η, hg]
    have h1 : η 1 = y' := funext fun g => by
      by_cases hg : g ∈ R
      · simp only [η, hg, ite_true, Path.target]
        exact Prod.ext rfl (funext fun i => (hy' g i (Nat.zero_le i)).symm)
      · simpa [η, hg] using h g hg
    rw [← h0, ← h1]
    refine Linked.of_path η hη (fun t g i hi => ?_) fun t g hg => ?_
    · by_cases hg : g ∈ R
      · simp [η, hg]
      · simpa [η, hg] using hy g i hi
    · have : g ∉ R := by simpa using hg
      simp [η, this]

/-! ### One step -/

/-- Infinitely many places whose translates of a finite set are far from each other. -/
lemma exists_spread [Infinite Γ] {L : Set Γ} (hL : L.Finite) :
    ∃ g : ℕ → Γ, ∀ i j, i ≠ j → (g i)⁻¹ * g j ∉ L := by
  have : Std.Symm fun x y : Γ => x⁻¹ * y ∉ L ∧ y⁻¹ * x ∉ L := ⟨fun _ _ h => h.symm⟩
  obtain ⟨g, -, hg⟩ := exists_seq_of_forall_finset_exists' (fun _ : Γ => True)
    (fun x y => x⁻¹ * y ∉ L ∧ y⁻¹ * x ∉ L) (fun s _ => by
      have hf : ((s : Set Γ) * (L ∪ L⁻¹)).Finite := s.finite_toSet.mul (hL.union hL.inv)
      obtain ⟨y, hy⟩ := hf.exists_notMem
      refine ⟨y, trivial, fun x hx => ⟨fun h => hy ⟨x, hx, _, .inl h, by simp⟩, fun h =>
        hy ⟨x, hx, x⁻¹ * y, .inr (by simpa using h), by simp⟩⟩⟩)
  exact ⟨g, fun i j hij => (hg hij).1⟩

/-- Condition (5): one point of `Y` contains almost all patterns on `F'` of points of `Y`. -/
lemma Level.exists_dense [Infinite Γ] {n : ℕ} {Y : Set (Config Γ)} {W M N : Set Γ}
    (l : Level n Y W M N) {F' : Set Γ} (hF' : F'.Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ Y, ∃ S : Set Γ, S.Finite ∧ (1 : Γ) ∈ S ∧ ∀ x ∈ Y, ∃ g : Γ, (∀ f ∈ F', g * f ∈ S) ∧
      ∀ f ∈ F', dist (proj z (g * f)) (proj x f) ≤ ε := by
  have := hF'.fintype
  let res : Config Γ → F' → I := fun y f => proj y f
  have hres : Continuous res := continuous_pi fun f => (continuous_apply _).comp continuous_proj
  obtain ⟨t, htK, htf, ht⟩ := (l.propW.isClosed.isCompact.image hres).finite_cover_balls hε
  have := htf.to_subtype
  choose y hy hyt using fun p : t => htK p.2
  obtain ⟨a, ha⟩ := exists_spread ((hF'.mul l.finM).mul hF'.inv)
  obtain ⟨e, he⟩ := exists_injective_nat t
  obtain ⟨y₀, hy₀⟩ := l.nonempty
  obtain ⟨z, hz, hz1, -⟩ := exists_glue l.propW.isClosed l.propM (fun p : t => a (e p) • F')
    (fun p => shift (a (e p)) (y p)) (fun p => l.propW.shift_mem _ (hy p)) hy₀ (by
      intro p q hpq
      rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨f, hf, rfl⟩, m, hm, rfl⟩ ⟨f', hf', h⟩
      refine ha (e p) (e q) (he.ne hpq) ⟨f * m, mul_mem_mul hf hm, f'⁻¹, inv_mem_inv.2 hf', ?_⟩
      simp only [smul_eq_mul] at h ⊢
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← mul_assoc, ← h, mul_inv_cancel_right])
  refine ⟨z, hz, {1} ∪ ⋃ p : t, a (e p) • F', (finite_singleton 1).union
    (finite_iUnion fun p => hF'.image _), .inl rfl, fun x hx => ?_⟩
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (ht ⟨x, hx, rfl⟩)
  refine ⟨a (e ⟨p, hp⟩), fun f hf => .inr (mem_iUnion.2 ⟨⟨p, hp⟩, f, hf, rfl⟩), fun f hf => ?_⟩
  have h1 : proj z (a (e ⟨p, hp⟩) * f) = p ⟨f, hf⟩ := by
    have h2 := hz1 ⟨p, hp⟩ (a (e ⟨p, hp⟩) * f) ⟨f, hf, rfl⟩
    have h3 := congrFun (hyt ⟨p, hp⟩) ⟨f, hf⟩
    refine Eq.trans ?_ h3
    simp only [proj, h2, res]
    simp [shift]
  rw [h1, dist_comm]
  exact (dist_le_pi_dist (res x) p ⟨f, hf⟩).trans (Metric.mem_ball.1 hxp).le

omit [Group Γ] in
lemma exists_large_superset [Infinite Γ] {A : Set Γ} (hA : A.Finite) (k : ℕ) :
    ∃ B, A ⊆ B ∧ B.Finite ∧ k ≤ B.ncard := by
  obtain ⟨B, hAB, -, hk⟩ := (infinite_univ (α := Γ)).exists_superset_ncard_eq (subset_univ A) hA
    (Nat.le_add_right A.ncard (k + 1))
  exact ⟨B, hAB, finite_of_ncard_pos (by omega), by omega⟩

/-- One step of the construction. -/
lemma Stage.exists_next [Infinite Γ] {n : ℕ} (s : Stage Γ n) (F : Set Γ) {F' : Set Γ}
    (hF' : F'.Finite) : ∃ (t : Stage Γ (n + 1)) (z : Config Γ) (S B₁ D E : Set Γ),
      StepData F F' s t z S B₁ D E := by
  have l := s.level
  obtain ⟨z, hz, S, hS, h1S, hd⟩ := l.exists_dense hF' (ε := (1 / 4 : ℝ) ^ (n + 1)) (by positivity)
  obtain ⟨B₁, h1B, hB, hBc⟩ := exists_large_superset (finite_singleton (1 : Γ))
    (2 * (S * (S * s.N⁻¹ * s.M * s.N)⁻¹).ncard + 1)
  have hf := (hS.mul l.finN.inv).mul l.finM
  obtain ⟨D, hD, hDf, hDc⟩ := exists_large_superset
    (hf.union ((hS.mul (hf.mul l.finN).inv).mul hB.inv))
    (2 ^ (n + 2) * (s.V F S).ncard * (s.L F * (s.L F)⁻¹).ncard)
  have hD₁ := hB.mul hDf
  have p : Params s.M s.N S B₁ D (B₁ * D * (B₁ * D)⁻¹ * B₁) :=
    ⟨hS, hB, hDf, (hD₁.mul hD₁.inv).mul hB, h1S, h1B rfl, by omega, hD, subset_rfl⟩
  obtain ⟨W', M', N', hW, hM, hN, l'⟩ := addMarkers_level l hz p
  exact ⟨⟨_, W', M', N', l'⟩, z, S, B₁, D, _, ⟨hW, hM, hN, hz, p, rfl, hd, hDc⟩⟩

/-- The sequence `Yₙ` with all its parameters. -/
structure Tower (Γ : Type*) [Group Γ] where
  /-- the finite sets `Fₙ` -/
  F : ℕ → Set Γ
  finF : ∀ n, (F n).Finite
  oneF : ∀ n, (1 : Γ) ∈ F n
  monoF : Monotone F
  coverF : ∀ g, ∃ n, g ∈ F n
  /-- the stages -/
  s : ∀ n, Stage Γ n
  zero : (s 0).Y = {y | Blank 0 y}
  /-- the points `z*ₙ₊₁` -/
  z : ℕ → Config Γ
  /-- the sets `Sₙ₊₁` -/
  S : ℕ → Set Γ
  /-- the sets `B₁` -/
  B₁ : ℕ → Set Γ
  /-- the sets `Dₙ₊₁` -/
  D : ℕ → Set Γ
  /-- the sets `Eₙ₊₁` -/
  E : ℕ → Set Γ
  step : ∀ n, StepData (F n) (F (n + 1)) (s n) (s (n + 1)) (z n) (S n) (B₁ n) (D n) (E n)

variable (Γ) in
/-- The construction exists for every countably infinite group. -/
theorem nonempty_tower [Countable Γ] [Infinite Γ] : Nonempty (Tower Γ) := by
  obtain ⟨φ, hφ⟩ := exists_surjective_nat Γ
  let F : ℕ → Set Γ := fun n => {1} ∪ φ '' Iic n
  have hF : ∀ n, (F n).Finite := fun n => (finite_singleton 1).union ((finite_Iic n).image φ)
  choose nxt hnxt using fun (n : ℕ) (s : Stage Γ n) => s.exists_next (F n) (hF (n + 1))
  let s : ∀ n, Stage Γ n := fun n => Nat.rec ⟨_, _, _, _, level_zero⟩ (fun n s => nxt n s) n
  choose z S B₁ D E h using fun n => hnxt n (s n)
  exact ⟨⟨F, hF, fun _ => .inl rfl, fun m n hmn => union_subset_union_right _
    (image_mono (Iic_subset_Iic.2 hmn)), fun g => (hφ g).imp fun n hn => .inr ⟨n, mem_Iic.2 le_rfl, hn⟩, s, rfl,
    z, S, B₁, D, E, h⟩⟩

namespace Tower

variable (T : Tower Γ)

/-- The sets `Xₙ = π(Yₙ)`. -/
def Xn (n : ℕ) : Set (Γ → I) := proj '' (T.s n).Y

/-- The set `X = ⋂ Xₙ`. -/
def X : Set (Γ → I) := ⋂ n, T.Xn n

lemma isCompact_Xn (n : ℕ) : IsCompact (T.Xn n) :=
  (T.s n).level.propW.isClosed.isCompact.image continuous_proj

lemma Xn_antitone : Antitone T.Xn := by
  refine antitone_nat_of_succ_le fun n => ?_
  rintro _ ⟨v, hv, rfl⟩
  rw [(T.step n).eqY] at hv
  obtain ⟨y, hy, c, -, -, rfl⟩ := hv
  exact ⟨y, hy, rfl⟩

lemma isClosed_X : IsClosed T.X := isClosed_iInter fun n => (T.isCompact_Xn n).isClosed

lemma X_nonempty : T.X.Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T.Xn
    (fun n => T.Xn_antitone n.le_succ) (fun n => (T.s n).level.nonempty.image _) (T.isCompact_Xn 0)
    fun n => (T.isCompact_Xn n).isClosed

lemma shift_mem_X (g : Γ) {x : Γ → I} (hx : x ∈ T.X) : shift g x ∈ T.X := by
  refine mem_iInter.2 fun n => ?_
  obtain ⟨y, hy, rfl⟩ := mem_iInter.1 hx n
  exact ⟨shift g y, (T.s n).level.propW.shift_mem g hy, rfl⟩

/-- Every point of `X` contains almost all patterns on `Fₙ₊₁` of points of `Xₙ`. -/
lemma exists_near (n : ℕ) {x w : Γ → I} (hx : x ∈ T.X) (hw : w ∈ T.Xn n) :
    ∃ a : Γ, ∀ f ∈ T.F (n + 1), dist (x (a * f)) (w f) ≤ (1 / 4 : ℝ) ^ (n + 1) := by
  obtain ⟨v, hv, rfl⟩ := mem_iInter.1 hx (n + 1)
  rw [(T.step n).eqY] at hv
  obtain ⟨y, hy, c, hc, hyc, rfl⟩ := hv
  obtain ⟨h, hh⟩ : c.Nonempty := (hc.2 1).mono inter_subset_right
  obtain ⟨y', hy', rfl⟩ := hw
  obtain ⟨g, hg, hd⟩ := (T.step n).dense y' hy'
  refine ⟨h * g, fun f hf => ?_⟩
  have : proj (put n y c) (h * g * f) = proj (T.z n) (g * f) := by
    rw [proj_put, proj, proj, mul_assoc, hyc h hh _ (hg f hf)]
  rw [this]
  exact hd f hf

/-- **`X` is minimal**: every orbit is dense. -/
lemma X_minimal {x : Γ → I} (hx : x ∈ T.X) : T.X ⊆ closure (range fun g : Γ => shift g x) := by
  intro w hw
  choose a ha using fun n => T.exists_near n hx (mem_iInter.1 hw n)
  refine mem_closure_of_tendsto (f := fun n => shift (a n)⁻¹ x) (b := atTop) ?_
    (.of_forall fun n => mem_range_self _)
  refine tendsto_pi_nhds.2 fun f => ?_
  obtain ⟨m, hm⟩ := T.coverF f
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    ((tendsto_add_atTop_iff_nat 1).2 (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ))
      (by norm_num) (by norm_num))))
  filter_upwards [eventually_ge_atTop m] with n hn
  simpa [shift] using ha n f (T.monoF (hn.trans n.le_succ) hm)

/-- `X` has more than one point. -/
lemma X_nontrivial : T.X.Nontrivial := by
  obtain ⟨x, hx⟩ := T.X_nonempty
  have key : ∀ i : I, ∃ a, dist (x a) i ≤ 1 / 4 := by
    intro i
    obtain ⟨a, ha⟩ := T.exists_near 0 hx (w := fun _ => i)
      ⟨fun _ => (i, fun _ => false), by rw [T.zero]; exact fun _ _ _ => rfl, rfl⟩
    exact ⟨a, by simpa using ha 1 (T.oneF 1)⟩
  obtain ⟨a, ha⟩ := key 0
  obtain ⟨b, hb⟩ := key 1
  have hab : x a ≠ x b := by
    intro h
    rw [h] at ha
    have := (dist_triangle_left (0 : I) 1 (x b)).trans (add_le_add ha hb)
    rw [Subtype.dist_eq] at this
    norm_num [Real.dist_eq] at this
  refine ⟨x, hx, shift (a * b⁻¹) x, T.shift_mem_X _ hx, fun h => hab ?_⟩
  have := congrFun h a
  simpa [shift] using this

end Tower

end MinimalUpmd
