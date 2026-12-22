import Conjectures.CliqueFreePackingSharpRestored

/-! The restored line statistics concentrate about the means of the
provisional statistics. Conflict flags still use every proposal. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
open scoped Classical
noncomputable section

variable {B V S : Type} [Fintype B] [Fintype V] [DecidableEq B] [DecidableEq V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V} {f : Weights B k V}
    {F : Finset (Finset (Cell B k V))} {N : Cell B k V → Finset (Cell B k V)}
    {q d : Cell B k V → ℝ} {π : S → ℝ} {M mark : Cell B k V → (↥F → S) → ℝ}
    {a : Rates} {ε U μ p g : ℝ} {b : B} {z : Fin k ⊕ V}

def actualTests {A : Type} (G : SimpleGraph V) (D : B → Board k V)
    (f : Weights B k V) (q : Cell B k V → ℝ) (M mark : Cell B k V → (A → S) → ℝ)
    (a : Rates) (b : B) (z : Fin k ⊕ V) (u : Trial A (Cell B k V) S) :=
  retained (trimmed G D) q D f a b z (fun i => M i u.1) (fun i => mark i u.1)
    u.2 (kept G D u.2)

def ReadsGroups (N : Cell B k V → Finset (Cell B k V)) (f : Weights B k V)
    (U R : ℝ) (F : Finset (Finset (Cell B k V)))
    (M mark : Cell B k V → (↥F → S) → ℝ) : Prop :=
  ∀ i σ τ, (∀ j ∈ affectedBy N f.x U R F i, σ j = τ j) →
    M i σ = M i τ ∧ mark i σ = mark i τ

namespace LocalData
variable [Fintype S] (h : LocalData N D f q d (covered F) π M mark a ε U)
    (safe : Safety D f q a U μ)
include h safe

private theorem valid_probe (σ : ↥F → S) (ω v : Cell B k V → Bool)
    (i : Cell B k V) (hi : i ∈ support D i.1) (z : Fin k ⊕ V) :
    Gap.Valid (Gap.make f (fun i => M i σ) (fun i => mark i σ)
      (fun i => testRetained N q D z i ω v) (fun i => cellRetained N q D i ω v)) a U i :=
  Gap.valid_make safe.tails.large (h.moments.bounds i σ) (h.moments.marks i σ)
    (h.count i hi) (h.rare.test_retained_bound z i ω v) (h.rare.cell_retained_bound i ω v)

theorem flag_change (hz : z ∈ sites D b) (m : Stat) (σ : ↥F → S)
    (j : Cell B k V) (ω ω' v v' : Cell B k V → Bool)
    (same : ∀ i, i ≠ j → ω i = ω' i ∧ v i = v' i) :
    |get m (retained N q D f a b z (fun i => M i σ) (fun i => mark i σ) ω v) -
      get m (retained N q D f a b z (fun i => M i σ) (fun i => mark i σ) ω' v')| ≤
      flagCharge N D f U b z j := by
  rw [retained,retained,Gap.get_scores,Gap.get_scores]
  refine Gap.score_gap h.pos safe.tails.large safe.count safe.base
    (fun i => (h.cap i).trans safe.load) (safe.positive hz).le m (line D b z)
    (firstFlags N D z) (secondFlags N D) j
    (fun i hi => ⟨h.valid_probe safe σ ω v i (line_active hi) z,
      fun l hl => h.valid_probe safe σ ω v l (h.graph.mem i l hl) z⟩)
    (fun i hi => ⟨h.valid_probe safe σ ω' v' i (line_active hi) z,
      fun l hl => h.valid_probe safe σ ω' v' l (h.graph.mem i l hl) z⟩) ?_ ?_
  · exact fun i hi => ⟨congrArg (M i σ * ·)
      (test_reads q fun l hl => same l (by rintro rfl; exact hi hl)),rfl⟩
  exact fun i hi => ⟨congrArg (M i σ * ·)
    (cell_reads q fun l hl => same l (by rintro rfl; exact hi hl)),rfl⟩

theorem smooth (hz : z ∈ sites D b) (read : ReadsGroups N f U a.R F M mark) (m : Stat) :
    Smooth (groupCharge N D f a U F b z) (flagCharge N D f U b z)
      (fun u => get m (tests N D f q M mark a b z u)) := by
  constructor
  · intro ω j σ τ same
    simp only [tests,provisional,retained,Gap.get_scores]
    let J := affectedBy N f.x U a.R F
    have eq (i) (hi : j ∉ J i) : M i σ = M i τ ∧ mark i σ = mark i τ :=
      read i σ τ fun l hl => same l (by rintro rfl; exact hi hl)
    refine Gap.score_gap h.pos safe.tails.large safe.count safe.base
      (fun i => (h.cap i).trans safe.load) (safe.positive hz).le m (line D b z) J J j
      (fun i hi => ⟨h.valid_probe safe σ ω ω i (line_active hi) z,
        fun l hl => h.valid_probe safe σ ω ω l (h.graph.mem i l hl) z⟩)
      (fun i hi => ⟨h.valid_probe safe τ ω ω i (line_active hi) z,
        fun l hl => h.valid_probe safe τ ω ω l (h.graph.mem i l hl) z⟩) ?_ ?_
    all_goals
      intro i hi
      obtain ⟨u,v⟩ := eq i hi
      simp [Gap.make,u,v]
  exact fun σ j ω ω' same => h.flag_change safe hz m σ j ω ω' ω ω'
    fun i hi => ⟨same i hi,same i hi⟩

omit h in
theorem line_tail [Nonempty S]
    (ld : LocalData (trimmed G D) D f q d (covered F) π M mark a ε U)
    (hp : ∀ s, 0 ≤ π s) (hs : ∑ s, π s = 1)
    (hg : Groups (trimmed G D) f.x p g F)
    (read : ReadsGroups (trimmed G D) f U a.R F M mark)
    (hz : z ∈ sites D b) (m : Stat) :
    prob (trialLaw π q) (univ.filter fun u => a.E/10 <
      |get m (actualTests G D f q M mark a b z u) -
        mean (trialLaw π q) (fun v => get m (tests (trimmed G D) D f q M mark a b z v))|) ≤
      miss U μ a.E := by
  refine restored_tail safe.tails hp hs ld.rare.nonneg (fun i => (ld.rare.lt_one i).le)
    (rivals_bound ld.rare safe.dom ld.cap)
    (safe.charges hz ld.graph ld.rare ld.pos ld.cap ld.rates.load hg)
    (ld.smooth safe hz read m) ?_
  intro u
  rw [actualTests,← retained_kept,tests,provisional]
  exact removal (f:=fun v => get m (retained (trimmed G D) q D f a b z
    (fun i => M i u.1) (fun i => mark i u.1) u.2 v))
    (fun j v v' eq => ld.flag_change safe hz m u.1 j u.2 u.2 v v'
      fun i hi => ⟨rfl,eq i hi⟩) _ _

end LocalData
end
end CliqueFreePacking.Sharp
