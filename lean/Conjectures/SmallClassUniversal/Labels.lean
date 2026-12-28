import Conjectures.SmallClassUniversal.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Instances.Nat

/-!
# Coherent labels for balls

Every type `x` of rooted balls of radius `r` gets a labelling `lab r x` of a representative by
natural numbers.  The labels are chosen level by level along the tree of ball types.  They are
injective on every sphere, and the edges at the outer sphere can be read off from `x` and the
labels.  By compactness every vertex of a member of the class has a single labelling that is
correct at all radii (`exists_layerOK`).
-/

namespace SmallClassUniversal

open Set

variable {V W : Type} {G : SimpleGraph V} {G' : SimpleGraph W}

/-- The vertices at distance exactly `r` from `v`. -/
def sphere (G : SimpleGraph V) (v : V) (r : ℕ) : Set V :=
  {w | w ∈ ball G v r ∧ ∀ j < r, w ∉ ball G v j}

theorem BallMap.mem_sphere {v : V} {v' : W} {r k : ℕ} {φ : V → W} (h : BallMap G v G' v' r φ)
    (hk : k ≤ r) {a : V} (ha : a ∈ sphere G v k) : φ a ∈ sphere G' v' k :=
  ⟨h.maps_le hk a ha.1, fun j hj hm =>
    ha.2 j hj ((h.mem_iff (by omega) (ball_mono hk ha.1)).1 hm)⟩

variable {𝒢 : Set Gph}

/-- The type of the ball of radius `r` around a vertex. -/
def ty (r : ℕ) (p : Point 𝒢) : BallType 𝒢 r := Quotient.mk (ballSetoid 𝒢 r) p

theorem ty_eq {r : ℕ} {p q : Point 𝒢} :
    ty r p = ty r q ↔ RootedBallIso p.1.1.graph p.2 q.1.1.graph q.2 r := Quotient.eq

/-- The parent of a ball type in the tree of ball types. -/
def par (r : ℕ) (x : BallType 𝒢 (r + 1)) : BallType 𝒢 r :=
  Quotient.map' (s₁ := ballSetoid 𝒢 (r + 1)) (s₂ := ballSetoid 𝒢 r) id
    (fun _ _ h => RootedBallIso.mono h r.le_succ) x

theorem par_ty (r : ℕ) (p : Point 𝒢) : par r (ty (r + 1) p) = ty r p := rfl

/-- A chosen vertex with a given ball type. -/
noncomputable def rep {r : ℕ} (x : BallType 𝒢 r) : Point 𝒢 := Quotient.out x

theorem ty_rep {r : ℕ} (x : BallType 𝒢 r) : ty r (rep x) = x := Quotient.out_eq x

theorem exists_ballMap (r : ℕ) (x : BallType 𝒢 (r + 1)) :
    ∃ φ, BallMap (rep x).1.1.graph (rep x).2 (rep (par r x)).1.1.graph (rep (par r x)).2 r φ := by
  apply rootedBallIso_iff.1
  apply ty_eq.1
  rw [ty_rep, ← par_ty, ty_rep]

/-- The identification of the representative of `x` with the representative of its parent. -/
noncomputable def link (r : ℕ) (x : BallType 𝒢 (r + 1)) :
    (rep x).1.1.V → (rep (par r x)).1.1.V := (exists_ballMap r x).choose

theorem link_spec (r : ℕ) (x : BallType 𝒢 (r + 1)) :
    BallMap (rep x).1.1.graph (rep x).2 (rep (par r x)).1.1.graph (rep (par r x)).2 r (link r x) :=
  (exists_ballMap r x).choose_spec

open Classical in
/-- The labels of the representative of a ball type. -/
noncomputable def lab : (r : ℕ) → (x : BallType 𝒢 r) → (rep x).1.1.V → ℕ
  | 0, _, _ => 0
  | r + 1, x, w =>
    if w ∈ ball (rep x).1.1.graph (rep x).2 r then lab r (par r x) (link r x w)
    else (exists_injective_nat (rep x).1.1.V).choose w

/-- The edges inside the outer sphere of a ball type, in terms of labels. -/
def SameAdj (r : ℕ) (x : BallType 𝒢 r) (n n' : ℕ) : Prop :=
  ∃ u ∈ sphere (rep x).1.1.graph (rep x).2 r, ∃ w ∈ sphere (rep x).1.1.graph (rep x).2 r,
    lab r x u = n ∧ lab r x w = n' ∧ (rep x).1.1.graph.Adj u w

/-- The edges between the outer sphere of a ball type and the previous one, in terms of labels. -/
def DownAdj (r : ℕ) (x : BallType 𝒢 (r + 1)) (n n' : ℕ) : Prop :=
  ∃ u ∈ sphere (rep x).1.1.graph (rep x).2 (r + 1), ∃ w ∈ sphere (rep x).1.1.graph (rep x).2 r,
    lab (r + 1) x u = n ∧ lab (r + 1) x w = n' ∧ (rep x).1.1.graph.Adj u w

/-- The labelling `θ` of the graph of `p` is correct on the sphere of radius `k` around `p`. -/
structure LayerOK (p : Point 𝒢) (k : ℕ) (θ : p.1.1.V → ℕ) : Prop where
  mem : ∀ u ∈ sphere p.1.1.graph p.2 k,
    θ u ∈ lab k (ty k p) '' sphere (rep (ty k p)).1.1.graph (rep (ty k p)).2 k
  inj : ∀ u ∈ sphere p.1.1.graph p.2 k, ∀ w ∈ sphere p.1.1.graph p.2 k, θ u = θ w → u = w
  same : ∀ u ∈ sphere p.1.1.graph p.2 k, ∀ w ∈ sphere p.1.1.graph p.2 k,
    (p.1.1.graph.Adj u w ↔ SameAdj k (ty k p) (θ u) (θ w))
  down : ∀ j, k = j + 1 → ∀ u ∈ sphere p.1.1.graph p.2 (j + 1), ∀ w ∈ sphere p.1.1.graph p.2 j,
    (p.1.1.graph.Adj u w ↔ DownAdj j (ty (j + 1) p) (θ u) (θ w))

theorem LayerOK.congr {p : Point 𝒢} {k : ℕ} {θ θ' : p.1.1.V → ℕ} (h : LayerOK p k θ)
    (hθ : ∀ u ∈ ball p.1.1.graph p.2 k, θ' u = θ u) : LayerOK p k θ' where
  mem u hu := by rw [hθ u hu.1]; exact h.mem u hu
  inj u hu w hw := by rw [hθ u hu.1, hθ w hw.1]; exact h.inj u hu w hw
  same u hu w hw := by rw [hθ u hu.1, hθ w hw.1]; exact h.same u hu w hw
  down j hj u hu w hw := by
    subst hj
    rw [hθ u hu.1, hθ w (ball_mono j.le_succ hw.1)]; exact h.down j rfl u hu w hw

theorem LayerOK.pull {p q : Point 𝒢} {k : ℕ} {φ : p.1.1.V → q.1.1.V} {θ : q.1.1.V → ℕ}
    (h : LayerOK q k θ) (hφ : BallMap p.1.1.graph p.2 q.1.1.graph q.2 k φ) :
    LayerOK p k (θ ∘ φ) := by
  have ht : ty k p = ty k q := ty_eq.2 (rootedBallIso_iff.2 ⟨φ, hφ⟩)
  have hs : ∀ u ∈ sphere p.1.1.graph p.2 k, φ u ∈ sphere q.1.1.graph q.2 k :=
    fun u hu => hφ.mem_sphere le_rfl hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu; rw [ht]; exact h.mem _ (hs u hu)
  · intro u hu w hw hh
    exact hφ.inj u hu.1 w hw.1 (h.inj _ (hs u hu) _ (hs w hw) hh)
  · intro u hu w hw
    rw [ht, ← hφ.adj u hu.1 w hw.1]; exact h.same _ (hs u hu) _ (hs w hw)
  · rintro j rfl u hu w hw
    rw [ht, ← hφ.adj u hu.1 w (ball_mono j.le_succ hw.1)]
    exact h.down j rfl _ (hs u hu) _ (hφ.mem_sphere j.le_succ hw)

theorem lab_ok : ∀ (r : ℕ) (x : BallType 𝒢 r), ∀ k ≤ r, LayerOK (rep x) k (lab r x) := by
  intro r
  induction r with
  | zero =>
    intro x k hk
    obtain rfl : k = 0 := by omega
    have h0 : ∀ u ∈ sphere (rep x).1.1.graph (rep x).2 0, u = (rep x).2 :=
      fun u hu => mem_ball_zero.1 hu.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u hu; rw [ty_rep]; exact mem_image_of_mem _ hu
    · intro u hu w hw _; rw [h0 u hu, h0 w hw]
    · intro u hu w hw
      rw [ty_rep]
      refine ⟨fun h => ⟨u, hu, w, hw, rfl, rfl, h⟩, ?_⟩
      rintro ⟨u', hu', w', hw', _, _, h⟩
      rwa [(h0 u hu).trans (h0 u' hu').symm, (h0 w hw).trans (h0 w' hw').symm]
    · intro j hj; omega
  | succ r ih =>
    intro x
    have hold : ∀ k ≤ r, LayerOK (rep x) k (lab (r + 1) x) := by
      intro k hk
      refine ((ih (par r x) k hk).pull ((link_spec r x).mono hk)).congr fun u hu => ?_
      simp [lab, ball_mono hk hu]
    have hinj : ∀ u ∈ sphere (rep x).1.1.graph (rep x).2 (r + 1),
        ∀ w ∈ sphere (rep x).1.1.graph (rep x).2 (r + 1),
        lab (r + 1) x u = lab (r + 1) x w → u = w := by
      intro u hu w hw h
      simp only [lab, hu.2 r r.lt_succ_self, hw.2 r r.lt_succ_self, ite_false] at h
      exact (exists_injective_nat (rep x).1.1.V).choose_spec h
    intro k hk
    rcases Nat.lt_or_ge r k with h | h
    swap
    · exact hold k h
    obtain rfl : k = r + 1 := by omega
    refine ⟨?_, hinj, ?_, ?_⟩
    · intro u hu; rw [ty_rep]; exact mem_image_of_mem _ hu
    · intro u hu w hw
      rw [ty_rep]
      refine ⟨fun h => ⟨u, hu, w, hw, rfl, rfl, h⟩, ?_⟩
      rintro ⟨u', hu', w', hw', h1, h2, h⟩
      rwa [← hinj u' hu' u hu h1, ← hinj w' hw' w hw h2]
    · intro j hj u hu w hw
      obtain rfl : j = r := by omega
      rw [ty_rep]
      refine ⟨fun h => ⟨u, hu, w, hw, rfl, rfl, h⟩, ?_⟩
      rintro ⟨u', hu', w', hw', h1, h2, h⟩
      rwa [← hinj u' hu' u hu h1, ← (hold j le_rfl).inj w' hw' w hw h2]

theorem exists_layerOK_le (p : Point 𝒢) (r : ℕ) : ∃ θ, ∀ k ≤ r, LayerOK p k θ := by
  obtain ⟨φ, hφ⟩ := rootedBallIso_iff.1 (ty_eq.1 (ty_rep (ty r p)).symm)
  exact ⟨_, fun k hk => (lab_ok r (ty r p) k hk).pull (hφ.mono hk)⟩

theorem LayerOK.isClosed (p : Point 𝒢) (k : ℕ) : IsClosed {θ | LayerOK p k θ} := by
  have key : ∀ (u w : p.1.1.V) (P : ℕ → ℕ → Prop), IsClosed {θ : p.1.1.V → ℕ | P (θ u) (θ w)} := by
    intro u w P
    have hc : Continuous fun θ : p.1.1.V → ℕ => (θ u, θ w) :=
      (continuous_apply u).prodMk (continuous_apply w)
    exact (isClosed_discrete {x : ℕ × ℕ | P x.1 x.2}).preimage hc
  have : {θ | LayerOK p k θ} =
      (⋂ u ∈ sphere p.1.1.graph p.2 k, {θ : p.1.1.V → ℕ |
        θ u ∈ lab k (ty k p) '' sphere (rep (ty k p)).1.1.graph (rep (ty k p)).2 k}) ∩
      (⋂ u ∈ sphere p.1.1.graph p.2 k, ⋂ w ∈ sphere p.1.1.graph p.2 k,
        {θ : p.1.1.V → ℕ | θ u = θ w → u = w}) ∩
      (⋂ u ∈ sphere p.1.1.graph p.2 k, ⋂ w ∈ sphere p.1.1.graph p.2 k, {θ : p.1.1.V → ℕ |
        p.1.1.graph.Adj u w ↔ SameAdj k (ty k p) (θ u) (θ w)}) ∩
      (⋂ j, ⋂ (_ : k = j + 1), ⋂ u ∈ sphere p.1.1.graph p.2 (j + 1),
        ⋂ w ∈ sphere p.1.1.graph p.2 j, {θ : p.1.1.V → ℕ |
        p.1.1.graph.Adj u w ↔ DownAdj j (ty (j + 1) p) (θ u) (θ w)}) := by
    ext θ
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h => ⟨⟨⟨h.mem, h.inj⟩, h.same⟩, h.down⟩, fun h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩⟩
  rw [this]
  refine IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_
  · exact isClosed_biInter fun u _ => key u u fun a _ => a ∈ _
  · exact isClosed_biInter fun u _ => isClosed_biInter fun w _ => key u w fun a b => a = b → u = w
  · exact isClosed_biInter fun u _ => isClosed_biInter fun w _ => key u w fun a b => _ ↔ SameAdj _ _ a b
  · exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_biInter fun u _ =>
      isClosed_biInter fun w _ => key u w fun a b => _ ↔ DownAdj _ _ a b

theorem mem_sphere_of_mem_ball {v w : V} {r : ℕ} (h : w ∈ ball G v r) :
    ∃ k ≤ r, w ∈ sphere G v k := by
  classical
  have hex : ∃ k, w ∈ ball G v k := ⟨r, h⟩
  exact ⟨Nat.find hex, Nat.find_min' hex h, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩

/-- Every vertex of a member of a class of locally finite graphs has a labelling that is correct at
all radii. -/
theorem exists_layerOK (hlf : ∀ g ∈ 𝒢, ∀ v, (g.graph.neighborSet v).Finite) (p : Point 𝒢) :
    ∃ θ, ∀ k, LayerOK p k θ := by
  classical
  let F : p.1.1.V → Set ℕ := fun u => {0} ∪ ⋃ (k) (_ : u ∈ sphere p.1.1.graph p.2 k),
    lab k (ty k p) '' sphere (rep (ty k p)).1.1.graph (rep (ty k p)).2 k
  have huniq : ∀ u k k', u ∈ sphere p.1.1.graph p.2 k → u ∈ sphere p.1.1.graph p.2 k' →
      k = k' := by
    intro u k k' h h'
    rcases lt_trichotomy k k' with hlt | h | hlt
    · exact absurd h.1 (h'.2 k hlt)
    · exact h
    · exact absurd h'.1 (h.2 k' hlt)
  have hF : ∀ u, (F u).Finite := by
    intro u
    refine (finite_singleton 0).union ?_
    by_cases hu : ∃ k, u ∈ sphere p.1.1.graph p.2 k
    · obtain ⟨k, hk⟩ := hu
      refine (((ball_finite (hlf _ (rep (ty k p)).1.2) (rep (ty k p)).2 k).subset
        (fun w hw => hw.1 : sphere (rep (ty k p)).1.1.graph (rep (ty k p)).2 k ⊆ _)).image (lab k (ty k p))).subset ?_
      intro n hn
      simp only [mem_iUnion] at hn
      obtain ⟨k', hk', hn⟩ := hn
      obtain rfl := huniq u k k' hk hk'
      exact hn
    · push Not at hu
      simp [hu]
  let C : ℕ → Set (p.1.1.V → ℕ) := fun r => {θ | ∀ k ≤ r, LayerOK p k θ} ∩ univ.pi F
  have hcl : ∀ r, IsClosed {θ | ∀ k ≤ r, LayerOK p k θ} := by
    intro r
    have : {θ | ∀ k ≤ r, LayerOK p k θ} = ⋂ k, ⋂ (_ : k ≤ r), {θ | LayerOK p k θ} := by
      ext; simp
    rw [this]
    exact isClosed_iInter fun k => isClosed_iInter fun _ => LayerOK.isClosed p k
  have hK : IsCompact (univ.pi F) := isCompact_univ_pi fun u => (hF u).isCompact
  have hne := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun r θ h => ⟨fun k hk => h.1 k (hk.trans r.le_succ), h.2⟩)
    (fun r => by
      obtain ⟨θ, hθ⟩ := exists_layerOK_le p r
      refine ⟨fun u => if u ∈ ball p.1.1.graph p.2 r then θ u else 0, fun k hk =>
        (hθ k hk).congr fun u hu => ite_eq_left (ball_mono hk hu), fun u _ => ?_⟩
      by_cases hu : u ∈ ball p.1.1.graph p.2 r
      · obtain ⟨k, hk, hs⟩ := mem_sphere_of_mem_ball hu
        simp only [hu, ite_true]
        exact Or.inr (mem_iUnion₂.2 ⟨k, hs, (hθ k hk).mem u hs⟩)
      · simp only [hu, ite_false]
        exact Or.inl rfl)
    (hK.inter_left (hcl 0))
    (fun r => (hcl r).inter hK.isClosed)
  obtain ⟨θ, hθ⟩ := hne
  exact ⟨θ, fun k => (mem_iInter.1 hθ k).1 k le_rfl⟩

end SmallClassUniversal
