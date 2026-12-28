import Conjectures.SmallClassUniversal.Labels
import Conjectures.SmallClassUniversal.Codes

/-!
# A host for a class with exponentially many balls

This file proves Theorem 1 (`exists_host`).  A vertex of the host consists of a component number, a
radius `r`, a string of length `r` that codes a ball type of radius `r`, and a label.
-/

namespace SmallClassUniversal

open Set

variable {𝒢 : Set Gph} {m : ℕ}

/-- The vertices of one component family of the host. -/
abbrev HostVertex (m : ℕ) : Type := Σ r, Str m r × ℕ

/-- Edges of the host between vertices with the same string. -/
def HostSame (φ : ∀ r, Str m r → BallType 𝒢 r) (a b : HostVertex m) : Prop :=
  ∃ r s n n', a = ⟨r, s, n⟩ ∧ b = ⟨r, s, n'⟩ ∧ SameAdj r (φ r s) n n'

/-- Edges of the host from a string to its parent. -/
def HostDown (φ : ∀ r, Str m r → BallType 𝒢 r) (a b : HostVertex m) : Prop :=
  ∃ (r : ℕ) (s : Str m (r + 1)) (n n' : ℕ),
    a = ⟨r + 1, s, n⟩ ∧ b = ⟨r, s.1, n'⟩ ∧ DownAdj r (φ (r + 1) s) n n'

theorem lab_injOn {r : ℕ} (x : BallType 𝒢 r) {k : ℕ} (hk : k ≤ r) {u w : (rep x).1.1.V}
    (hu : u ∈ sphere (rep x).1.1.graph (rep x).2 k) (hw : w ∈ sphere (rep x).1.1.graph (rep x).2 k)
    (h : lab r x u = lab r x w) : u = w := (lab_ok r x k hk).inj u hu w hw h

theorem HostSame.symm {φ : ∀ r, Str m r → BallType 𝒢 r} {a b : HostVertex m}
    (h : HostSame φ a b) : HostSame φ b a := by
  obtain ⟨r, s, n, n', h1, h2, u, hu, w, hw, h3, h4, h⟩ := h
  exact ⟨r, s, n', n, h2, h1, w, hw, u, hu, h4, h3, h.symm⟩

theorem not_hostSame_self {φ : ∀ r, Str m r → BallType 𝒢 r} (a : HostVertex m) :
    ¬ HostSame φ a a := by
  rintro ⟨r, s, n, n', rfl, h2, u, hu, w, hw, h3, h4, h⟩
  simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at h2
  exact h.ne (lab_injOn _ le_rfl hu hw (by rw [h3, h4, h2]))

theorem not_hostDown_self {φ : ∀ r, Str m r → BallType 𝒢 r} (a : HostVertex m) :
    ¬ HostDown φ a a := by
  rintro ⟨r, s, n, n', rfl, h2, _⟩
  have := congrArg Sigma.fst h2
  simp at this

/-- Countably many copies of the graph on `HostVertex m`. -/
def hostGraph (φ : ∀ r, Str m r → BallType 𝒢 r) : SimpleGraph (ℕ × HostVertex m) where
  Adj a b := a.1 = b.1 ∧ (HostSame φ a.2 b.2 ∨ HostDown φ a.2 b.2 ∨ HostDown φ b.2 a.2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim (fun h => Or.inl h.symm) fun h => Or.inr h.symm⟩⟩
  loopless := ⟨fun _ h => h.2.elim (not_hostSame_self _) fun h =>
    h.elim (not_hostDown_self _) (not_hostDown_self _)⟩

theorem same_or_down_encard_le {d : ℕ} (hd : ∀ g ∈ 𝒢, MaxDegLE g.graph d)
    (φ : ∀ r, Str m r → BallType 𝒢 r) (a : HostVertex m) :
    {b | HostSame φ a b ∨ HostDown φ a b}.encard ≤ d := by
  classical
  rcases eq_empty_or_nonempty {b | HostSame φ a b ∨ HostDown φ a b} with h0 | ⟨b, hb⟩
  · rw [h0]; simp
  obtain ⟨r, s, n⟩ := a
  have hex : ∃ u ∈ sphere (rep (φ r s)).1.1.graph (rep (φ r s)).2 r, lab r (φ r s) u = n := by
    rcases hb with ⟨r', s', n', _, h1, -, u, hu, _, _, h3, _⟩ | ⟨r', s', n', _, h1, -, u, hu, _, _, h3, _⟩
    · cases h1; exact ⟨u, hu, h3⟩
    · cases h1; exact ⟨u, hu, h3⟩
  obtain ⟨u, hu, hun⟩ := hex
  refine le_trans ?_ (hd _ (rep (φ r s)).1.2 u)
  cases r with
  | zero =>
    refine le_trans (encard_le_encard (t := (fun w => (⟨0, s, lab 0 (φ 0 s) w⟩ : HostVertex m)) ''
      (rep (φ 0 s)).1.1.graph.neighborSet u) ?_) (encard_image_le _ _)
    rintro b (⟨r', s', n', n'', h1, rfl, u', hu', w, hw, h3, h4, h⟩ | ⟨r', s', n', n'', h1, _⟩)
    · cases h1
      obtain rfl := lab_injOn _ le_rfl hu' hu (h3.trans hun.symm)
      exact ⟨w, h, by simp only [h4]⟩
    · exact absurd (congrArg Sigma.fst h1) (Nat.succ_ne_zero _).symm
  | succ r =>
    refine le_trans (encard_le_encard (t := (fun w =>
      if w ∈ sphere (rep (φ (r + 1) s)).1.1.graph (rep (φ (r + 1) s)).2 (r + 1)
      then (⟨r + 1, s, lab (r + 1) (φ (r + 1) s) w⟩ : HostVertex m)
      else ⟨r, s.1, lab (r + 1) (φ (r + 1) s) w⟩) ''
      (rep (φ (r + 1) s)).1.1.graph.neighborSet u) ?_) (encard_image_le _ _)
    rintro b (⟨r', s', n', n'', h1, rfl, u', hu', w, hw, h3, h4, h⟩ |
      ⟨r', s', n', n'', h1, rfl, u', hu', w, hw, h3, h4, h⟩)
    · cases h1
      obtain rfl := lab_injOn _ le_rfl hu' hu (h3.trans hun.symm)
      exact ⟨w, h, by simp only [hw, ite_true, h4]⟩
    · cases h1
      obtain rfl := lab_injOn _ le_rfl hu' hu (h3.trans hun.symm)
      have hw' : w ∉ sphere (rep (φ (r + 1) s)).1.1.graph (rep (φ (r + 1) s)).2 (r + 1) :=
        fun h => h.2 r r.lt_succ_self hw.1
      exact ⟨w, h, by simp only [hw', ite_false, h4]⟩

theorem up_encard_le {d : ℕ} (hd : ∀ g ∈ 𝒢, MaxDegLE g.graph d)
    (φ : ∀ r, Str m r → BallType 𝒢 r) (r : ℕ) (s : Str m r) (n : ℕ) (j : Fin m) :
    {b : HostVertex m | ∃ n', b = ⟨r + 1, (s, j), n'⟩ ∧ DownAdj r (φ (r + 1) (s, j)) n' n}.encard
      ≤ d := by
  rcases eq_empty_or_nonempty {b : HostVertex m |
    ∃ n', b = ⟨r + 1, (s, j), n'⟩ ∧ DownAdj r (φ (r + 1) (s, j)) n' n} with h0 | ⟨b, hb⟩
  · rw [h0]; simp
  obtain ⟨_, -, _, _, w, hw, -, hwn, -⟩ := hb
  refine le_trans ?_ (hd _ (rep (φ (r + 1) (s, j))).1.2 w)
  refine le_trans (encard_le_encard (t := (fun u =>
    (⟨r + 1, (s, j), lab (r + 1) (φ (r + 1) (s, j)) u⟩ : HostVertex m)) ''
      (rep (φ (r + 1) (s, j))).1.1.graph.neighborSet w) ?_) (encard_image_le _ _)
  rintro b ⟨n', rfl, u, hu, w', hw', h3, h4, h⟩
  obtain rfl := lab_injOn _ r.le_succ hw' hw (h4.trans hwn.symm)
  exact ⟨u, h.symm, by simp only [h3]⟩

theorem hostGraph_maxDeg {d : ℕ} (hd : ∀ g ∈ 𝒢, MaxDegLE g.graph d)
    (φ : ∀ r, Str m r → BallType 𝒢 r) : MaxDegLE (hostGraph φ) (d * (1 + m)) := by
  rintro ⟨i, a⟩
  have hsub : (hostGraph φ).neighborSet (i, a) ⊆ (fun b => (i, b)) ''
      ({b | HostSame φ a b ∨ HostDown φ a b} ∪ ⋃ j : Fin m, {b : HostVertex m | ∃ n',
        b = ⟨a.1 + 1, (a.2.1, j), n'⟩ ∧ DownAdj a.1 (φ (a.1 + 1) (a.2.1, j)) n' a.2.2}) := by
    rintro ⟨i', b⟩ ⟨h1, h⟩
    refine ⟨b, ?_, by simpa using h1⟩
    rcases h with h | h | ⟨r, s, n, n', hb, ha, h⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · refine Or.inr (mem_iUnion.2 ⟨s.2, n, ?_⟩)
      simp only at ha hb
      subst ha hb
      exact ⟨rfl, h⟩
  refine (encard_le_encard hsub).trans ((encard_image_le _ _).trans ((encard_union_le _ _).trans ?_))
  have hU : ∀ t : Finset (Fin m), (⋃ j ∈ t, {b : HostVertex m | ∃ n',
        b = ⟨a.1 + 1, (a.2.1, j), n'⟩ ∧ DownAdj a.1 (φ (a.1 + 1) (a.2.1, j)) n' a.2.2}).encard
        ≤ ((t.card * d : ℕ) : ℕ∞) := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih =>
      rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hj]
      refine (encard_union_le _ _).trans
        ((add_le_add (up_encard_le hd φ a.1 a.2.1 a.2.2 j) ih).trans ?_)
      norm_cast
      rw [add_mul, one_mul, add_comm]
  have := hU Finset.univ
  simp only [Finset.mem_univ, iUnion_true, Finset.card_univ, Fintype.card_fin] at this
  refine (add_le_add (same_or_down_encard_le hd φ a) this).trans ?_
  norm_cast
  rw [mul_add, mul_one, mul_comm m]

/-- A branch of the tree of ball types is coded by an infinite string. -/
theorem exists_string {φ : ∀ r, Str m r → BallType 𝒢 r} (hφ : ∀ r s, par r (φ (r + 1) s) = φ r s.1)
    (hs : ∀ r, Function.Surjective (φ r)) (p : Point 𝒢) :
    ∃ s : ∀ r, Str m r, (∀ r, (s (r + 1)).1 = s r) ∧ ∀ r, φ r (s r) = ty r p := by
  classical
  have hne : ∀ k, Nonempty (Str m k) := fun k => ⟨(hs k (ty k p)).choose⟩
  have hr : ∀ r (t : Str m r), φ r t = ty r p → ∃ s : ∀ k, Str m k,
      (∀ k < r, (s (k + 1)).1 = s k) ∧ (∀ k ≤ r, φ k (s k) = ty k p) ∧ s r = t := by
    intro r
    induction r with
    | zero =>
      intro t ht
      refine ⟨Function.update (fun k => (hne k).some) 0 t, fun k hk => by omega, ?_, by simp⟩
      intro k hk
      obtain rfl : k = 0 := by omega
      simpa using ht
    | succ r ih =>
      intro t ht
      obtain ⟨s, h1, h2, h3⟩ := ih t.1 (by rw [← hφ, ht, par_ty])
      have hold : ∀ k ≤ r, Function.update s (r + 1) t k = s k := fun k hk =>
        Function.update_of_ne (by omega) _ _
      refine ⟨Function.update s (r + 1) t, fun k hk => ?_, fun k hk => ?_, by simp⟩
      · rcases Nat.lt_or_ge k r with h | h
        · rw [hold k h.le, hold (k + 1) h, h1 k h]
        · obtain rfl : k = r := by omega
          rw [hold k le_rfl, Function.update_self, h3]
      · rcases Nat.lt_or_ge r k with h | h
        · obtain rfl : k = r + 1 := by omega
          rw [Function.update_self, ht]
        · rw [hold k h, h2 k h]
  let _ : ∀ k, TopologicalSpace (Str m k) := fun _ => ⊥
  have _ : ∀ k, DiscreteTopology (Str m k) := fun _ => ⟨rfl⟩
  let C : ℕ → Set (∀ k, Str m k) := fun r =>
    {s | (∀ k < r, (s (k + 1)).1 = s k) ∧ ∀ k ≤ r, φ k (s k) = ty k p}
  have hcl : ∀ r, IsClosed (C r) := by
    intro r
    have : C r = (⋂ k, ⋂ (_ : k < r), {s | (s (k + 1)).1 = s k}) ∩
        ⋂ k, ⋂ (_ : k ≤ r), {s | φ k (s k) = ty k p} := by
      ext; simp [C]
    rw [this]
    refine IsClosed.inter (isClosed_iInter fun k => isClosed_iInter fun _ => ?_)
      (isClosed_iInter fun k => isClosed_iInter fun _ => ?_)
    · have hc : Continuous fun s : ∀ k, Str m k => (s (k + 1), s k) :=
        (continuous_apply _).prodMk (continuous_apply _)
      exact (isClosed_discrete {x : Str m (k + 1) × Str m k | x.1.1 = x.2}).preimage hc
    · exact (isClosed_discrete {x : Str m k | φ k x = ty k p}).preimage (continuous_apply k)
  obtain ⟨s, hs'⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun r s h => ⟨fun k hk => h.1 k (by omega), fun k hk => h.2 k (by omega)⟩)
    (fun r => by
      obtain ⟨t, ht⟩ := hs r (ty r p)
      obtain ⟨s, h1, h2, -⟩ := hr r t ht
      exact ⟨s, h1, h2⟩)
    (hcl 0).isCompact hcl
  rw [mem_iInter] at hs'
  exact ⟨s, fun r => (hs' (r + 1)).1 r (by omega), fun r => (hs' r).2 r le_rfl⟩

/-- Along a branch, adjacency in the host is adjacency in the graph. -/
theorem host_adj_iff {φ : ∀ r, Str m r → BallType 𝒢 r} {p : Point 𝒢} {θ : p.1.1.V → ℕ}
    (hθ : ∀ k, LayerOK p k θ) {s : ∀ r, Str m r} (h1 : ∀ r, (s (r + 1)).1 = s r)
    (h2 : ∀ r, φ r (s r) = ty r p) (i : ℕ) {u w : p.1.1.V} {k l : ℕ}
    (hu : u ∈ sphere p.1.1.graph p.2 k) (hw : w ∈ sphere p.1.1.graph p.2 l) :
    (hostGraph φ).Adj (i, ⟨k, s k, θ u⟩) (i, ⟨l, s l, θ w⟩) ↔ p.1.1.graph.Adj u w := by
  have hsame : ∀ {u w : p.1.1.V} {k l : ℕ}, u ∈ sphere p.1.1.graph p.2 k →
      w ∈ sphere p.1.1.graph p.2 l →
      HostSame φ ⟨k, s k, θ u⟩ ⟨l, s l, θ w⟩ → p.1.1.graph.Adj u w := by
    rintro u w k l hu hw ⟨r, t, n, n', h3, h4, h⟩
    cases h3
    obtain rfl : l = k := congrArg Sigma.fst h4
    cases h4
    rw [h2] at h
    exact ((hθ l).same u hu w hw).2 h
  have hdown : ∀ {u w : p.1.1.V} {k l : ℕ}, u ∈ sphere p.1.1.graph p.2 k →
      w ∈ sphere p.1.1.graph p.2 l →
      HostDown φ ⟨k, s k, θ u⟩ ⟨l, s l, θ w⟩ → p.1.1.graph.Adj u w := by
    rintro u w k l hu hw ⟨r, t, n, n', h3, h4, h⟩
    cases h3
    obtain rfl : l = r := congrArg Sigma.fst h4
    have h5 : n' = θ w := by
      have := (Sigma.mk.injEq _ _ _ _ ▸ h4).2
      exact (congrArg Prod.snd (eq_of_heq this)).symm
    rw [h2, h5] at h
    exact ((hθ (l + 1)).down l rfl u hu w hw).2 h
  constructor
  · rintro ⟨-, h | h | h⟩
    · exact hsame hu hw h
    · exact hdown hu hw h
    · exact (hdown hw hu h).symm
  · intro h
    refine ⟨rfl, ?_⟩
    have hle : ∀ {u w : p.1.1.V} {k l : ℕ}, u ∈ sphere p.1.1.graph p.2 k →
      w ∈ sphere p.1.1.graph p.2 l → p.1.1.graph.Adj u w → l ≤ k + 1 := by
      intro u w k l hu hw h
      by_contra hc
      exact hw.2 (k + 1) (by omega) (mem_ball_succ_of_adj hu.1 h)
    have hdown' : ∀ {u w : p.1.1.V} {l : ℕ}, u ∈ sphere p.1.1.graph p.2 (l + 1) →
        w ∈ sphere p.1.1.graph p.2 l → p.1.1.graph.Adj u w →
        HostDown φ ⟨l + 1, s (l + 1), θ u⟩ ⟨l, s l, θ w⟩ := by
      intro u w l hu hw h
      refine ⟨l, s (l + 1), θ u, θ w, rfl, by rw [h1], ?_⟩
      rw [h2]
      exact ((hθ (l + 1)).down l rfl u hu w hw).1 h
    have h3 := hle hu hw h
    have h4 := hle hw hu h.symm
    obtain rfl | rfl | rfl : k = l ∨ k = l + 1 ∨ l = k + 1 := by omega
    · refine Or.inl ⟨k, s k, θ u, θ w, rfl, rfl, ?_⟩
      rw [h2]
      exact ((hθ k).same u hu w hw).1 h
    · exact Or.inr (Or.inl (hdown' hu hw h))
    · exact Or.inr (Or.inr (hdown' hw hu h.symm))

/-- Every member of the class is an induced subgraph of the host. -/
theorem isIndContained_hostGraph (hlf : ∀ g ∈ 𝒢, ∀ v, (g.graph.neighborSet v).Finite)
    {φ : ∀ r, Str m r → BallType 𝒢 r} (hφ : ∀ r s, par r (φ (r + 1) s) = φ r s.1)
    (hs : ∀ r, Function.Surjective (φ r)) {g : Gph} (hg : g ∈ 𝒢) :
    g.graph.IsIndContained (hostGraph φ) := by
  classical
  have hcount : Countable g.graph.ConnectedComponent := Quot.mk_surjective.countable
  obtain ⟨κ, hκ⟩ := exists_injective_nat g.graph.ConnectedComponent
  let P : g.graph.ConnectedComponent → Point 𝒢 := fun c => ⟨⟨g, hg⟩, c.out⟩
  choose θ hθ using fun c => exists_layerOK hlf (P c)
  choose s hs1 hs2 using fun c => exists_string hφ hs (P c)
  have hsph : ∀ u, ∃ k, u ∈ sphere g.graph (g.graph.connectedComponentMk u).out k := by
    intro u
    have hr : g.graph.Reachable (g.graph.connectedComponentMk u).out u :=
      SimpleGraph.ConnectedComponent.exact (Quot.out_eq _)
    obtain ⟨q⟩ := hr
    obtain ⟨k, -, hk⟩ := mem_sphere_of_mem_ball (mem_ball_iff.2 ⟨q, le_rfl⟩)
    exact ⟨k, hk⟩
  choose k hk using hsph
  let f : g.V → ℕ × HostVertex m := fun u =>
    (κ (g.graph.connectedComponentMk u), ⟨k u, s (g.graph.connectedComponentMk u) (k u),
      θ (g.graph.connectedComponentMk u) u⟩)
  have hadj : ∀ u w, (hostGraph φ).Adj (f u) (f w) ↔ g.graph.Adj u w := by
    intro u w
    by_cases hc : g.graph.connectedComponentMk u = g.graph.connectedComponentMk w
    · have hu := hk u
      have hw := hk w
      simp only [f]
      rw [hc] at hu ⊢
      exact host_adj_iff (p := P _) (hθ _) (hs1 _) (hs2 _) _ hu hw
    · refine ⟨fun h => absurd (hκ h.1) hc, fun h => absurd ?_ hc⟩
      exact SimpleGraph.ConnectedComponent.sound h.reachable
  have hinj : Function.Injective f := by
    intro u w h
    have hc : g.graph.connectedComponentMk u = g.graph.connectedComponentMk w :=
      hκ (congrArg Prod.fst h)
    have hu := hk u
    have hw := hk w
    have h' := congrArg Prod.snd h
    simp only [f] at h'
    rw [hc] at hu h'
    have h3 : k u = k w := congrArg Sigma.fst h'
    rw [h3] at hu h'
    have h4 : θ (g.graph.connectedComponentMk w) u = θ (g.graph.connectedComponentMk w) w := by
      simpa using h'
    exact (hθ (g.graph.connectedComponentMk w) (k w)).inj u hu w hw h4
  exact ⟨⟨⟨f, hinj⟩, fun {u w} => hadj u w⟩⟩

/-- Finitely many ball types of radius `1` bound the degrees in a class of locally finite graphs. -/
theorem exists_maxDeg (hlf : ∀ g ∈ 𝒢, ∀ v, (g.graph.neighborSet v).Finite)
    (h1 : Finite (BallType 𝒢 1)) : ∃ d, ∀ g ∈ 𝒢, MaxDegLE g.graph d := by
  have := Fintype.ofFinite (BallType 𝒢 1)
  let D : BallType 𝒢 1 → ℕ := fun x => ((rep x).1.1.graph.neighborSet (rep x).2).ncard
  refine ⟨∑ x, D x, fun g hg v => ?_⟩
  let p : Point 𝒢 := ⟨⟨g, hg⟩, v⟩
  obtain ⟨φ, hφ⟩ := rootedBallIso_iff.1 (ty_eq.1 (ty_rep (ty 1 p)).symm)
  have hN : ∀ w ∈ g.graph.neighborSet v, w ∈ ball g.graph v 1 := fun w hw =>
    mem_ball_succ_of_adj (mem_ball_self _ _ 0) hw
  have h2 : (g.graph.neighborSet v).encard ≤
      ((rep (ty 1 p)).1.1.graph.neighborSet (rep (ty 1 p)).2).encard := by
    have hi : InjOn φ (g.graph.neighborSet v) := fun a ha b hb h =>
      hφ.inj a (hN a ha) b (hN b hb) h
    rw [← hi.encard_image]
    apply encard_le_encard
    rintro _ ⟨w, hw, rfl⟩
    have := (hφ.adj v (mem_ball_self _ _ 1) w (hN w hw)).2 hw
    rwa [hφ.root] at this
  refine h2.trans ?_
  rw [← (hlf _ (rep (ty 1 p)).1.2 _).cast_ncard_eq]
  exact_mod_cast Finset.single_le_sum (f := D) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

/-- Theorem 1 with a given degree bound. -/
theorem exists_host_of_maxDeg {C : ℝ} (hC : 1 ≤ C) (𝒢 : Set Gph) {d : ℕ}
    (hd : ∀ g ∈ 𝒢, MaxDegLE g.graph d) (hβ : ∀ r ≥ 1, BallCountLE 𝒢 r (C ^ r)) :
    ∃ H : Gph, MaxDegLE H.graph (d * (1 + ⌈4 * C⌉₊)) ∧
      ∀ g ∈ 𝒢, g.graph.IsIndContained H.graph := by
  classical
  rcases isEmpty_or_nonempty (Point 𝒢) with hE | ⟨⟨p⟩⟩
  · refine ⟨⟨PUnit, ⊥⟩, fun v => by simp [SimpleGraph.neighborSet], fun g hg => ?_⟩
    have : IsEmpty g.V := ⟨fun v => hE.false ⟨⟨g, hg⟩, v⟩⟩
    exact ⟨⟨⟨isEmptyElim, fun a => isEmptyElim a⟩, fun {a} => isEmptyElim a⟩⟩
  have hsub0 : Subsingleton (BallType 𝒢 0) := by
    refine ⟨fun x y => ?_⟩
    rw [← ty_rep x, ← ty_rep y]
    refine ty_eq.2 (rootedBallIso_iff.2 ⟨fun _ => (rep y).2, rfl, ?_, ?_, ?_, ?_⟩)
    · intro a _; exact mem_ball_self _ _ _
    · intro a ha b hb _; rw [mem_ball_zero.1 ha, mem_ball_zero.1 hb]
    · intro b hb; exact ⟨_, mem_ball_self _ _ _, (mem_ball_zero.1 hb).symm⟩
    · intro a ha b hb; rw [mem_ball_zero.1 ha, mem_ball_zero.1 hb]; simp
  have hfin : ∀ r, Finite (BallType 𝒢 r) := fun r => by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · infer_instance
    · exact (hβ r h).1
  have : ∀ r, Fintype (BallType 𝒢 r) := fun r => Fintype.ofFinite _
  have : Nonempty (BallType 𝒢 0) := ⟨ty 0 p⟩
  have hcard : ∀ r, (Fintype.card (BallType 𝒢 r) : ℝ) ≤ C ^ r := by
    intro r
    rcases Nat.eq_zero_or_pos r with rfl | h
    · have := Fintype.card_le_one_iff_subsingleton.2 hsub0
      simpa using this
    · rw [← Nat.card_eq_fintype_card]; exact (hβ r h).2
  have hsurj : ∀ r, Function.Surjective (par (𝒢 := 𝒢) r) := fun r x =>
    ⟨ty (r + 1) (rep x), by rw [par_ty, ty_rep]⟩
  obtain ⟨φ, h1, h2⟩ := exists_codes (Q := BallType 𝒢) par C hC hsurj hcard
  have hlf : ∀ g ∈ 𝒢, ∀ v, (g.graph.neighborSet v).Finite := fun g hg v =>
    finite_of_encard_le_coe (hd g hg v)
  exact ⟨⟨_, hostGraph φ⟩, hostGraph_maxDeg hd φ, fun g hg => isIndContained_hostGraph hlf h1 h2 hg⟩

/-- **Theorem 1.**  A class of locally finite graphs with at most `C ^ r` types of rooted balls of
radius `r`, for every `r ≥ 1`, has a host of finite maximum degree that contains every member as an
induced subgraph.  If all members have maximum degree at most `d`, there is such a host of maximum
degree at most `d (1 + ⌈4C⌉)`. -/
theorem exists_host {C : ℝ} (hC : 1 ≤ C) (𝒢 : Set Gph)
    (hlf : ∀ g ∈ 𝒢, ∀ v, (g.graph.neighborSet v).Finite)
    (hβ : ∀ r ≥ 1, BallCountLE 𝒢 r (C ^ r)) :
    (∃ H : Gph, FiniteMaxDeg H.graph ∧ ∀ g ∈ 𝒢, g.graph.IsIndContained H.graph) ∧
    ∀ d, (∀ g ∈ 𝒢, MaxDegLE g.graph d) →
      ∃ H : Gph, MaxDegLE H.graph (d * (1 + ⌈4 * C⌉₊)) ∧
        ∀ g ∈ 𝒢, g.graph.IsIndContained H.graph := by
  refine ⟨?_, fun d hd => exists_host_of_maxDeg hC 𝒢 hd hβ⟩
  obtain ⟨d, hd⟩ := exists_maxDeg hlf (hβ 1 le_rfl).1
  obtain ⟨H, h1, h2⟩ := exists_host_of_maxDeg hC 𝒢 hd hβ
  exact ⟨H, ⟨_, h1⟩, h2⟩

end SmallClassUniversal
