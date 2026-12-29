import GPCycleBase

/-!
# Rotating a cycle and placing singletons

A rotation changes the position labels and the indexing of the
representatives together. If no pair of singleton positions has a
given cyclic spacing, the singleton positions must alternate with
the enlarged ones. This forces even cycle length and odd spacing.
-/

namespace GPInterval.Copies.Cycle

variable {V : Type*} {m : ℕ}

private theorem next_mod {i j : ℕ} (hi : i < m) (hj : j < m) :
    Next m i j ↔ (i + 1) % m = j := by
  unfold Next
  by_cases step : i + 1 < m
  · rw [Nat.mod_eq_of_lt step]
    omega
  rw [show i + 1 = m by omega, Nat.mod_self]
  omega

private theorem next_shift {i j : ℕ} (hi : i < m) (hj : j < m)
    (edge : Next m i j) (a : ℕ) : Next m ((i + a) % m) ((j + a) % m) := by
  have pos : 0 < m := by omega
  rw [next_mod (Nat.mod_lt _ pos) (Nat.mod_lt _ pos), Nat.mod_add_mod, Nat.add_right_comm]
  rw [← (next_mod hi hj).mp edge, Nat.mod_add_mod]

private theorem undo {i a b : ℕ} (hi : i < m) (eq : a + b = m) :
    ((i + a) % m + b) % m = i := by
  rw [Nat.mod_add_mod, Nat.add_assoc, eq, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

variable (C : Cycle V m)

/-- The old position corresponding to a new label i is i + k modulo m. -/
private theorem rotate (k : ℕ) (hk : k < m) :
    ∃ B : Cycle V m, B.graph = C.graph ∧
      ∀ i < m, B.Single i ↔ C.Single ((i + k) % m) := by
  have pos : 0 < m := by omega
  let p (v : V) := (C.pos v + (m - k)) % m
  let b (i : ℕ) := C.rep ((i + k) % m)
  have bound (v : V) : p v < m := Nat.mod_lt _ pos
  have back (v : V) : (p v + k) % m = C.pos v := undo (C.lt v) (Nat.sub_add_cancel hk.le)
  have label (v : V) (i : ℕ) (hi : i < m) : p v = i ↔ C.pos v = (i + k) % m := by
    constructor
    · intro eq
      rw [← eq, back]
    intro eq
    unfold p
    rw [eq]
    exact undo hi (by omega)
  have single (i : ℕ) (hi : i < m) :
      (∀ v, p v = i → v = b i) ↔ C.Single ((i + k) % m) := by
    simp only [label _ i hi, b, Single]
  let B : Cycle V m := {
    hm := C.hm
    pos := p
    lt := bound
    rep := b
    at_rep := fun i hi => (label _ i hi).mpr (C.at_rep _ (Nat.mod_lt _ pos))
    sparse := fun i hi j hj edge =>
      (C.sparse _ (Nat.mod_lt _ pos) _ (Nat.mod_lt _ pos)
        (next_shift hi hj edge k)).imp (single i hi).mpr (single j hj).mpr }
  have next (u v : V) : Next m (p u) (p v) ↔ Next m (C.pos u) (C.pos v) := by
    constructor
    · intro edge
      simpa only [back] using next_shift (bound u) (bound v) edge k
    exact fun edge => next_shift (C.lt u) (C.lt v) edge (m - k)
  refine ⟨B, ?_, single⟩
  funext u v
  exact propext (or_congr (next u v) (next v u))

/-- Rotate an enlarged position to any prescribed label. -/
theorem enlarged_at (i : ℕ) (hi : i < m) (big : ¬ C.Single i) (j : ℕ) (hj : j < m) :
    ∃ B : Cycle V m, B.graph = C.graph ∧ ¬ B.Single j := by
  obtain ⟨B, graph, single⟩ := C.rotate ((m - j + i) % m) (Nat.mod_lt _ (by omega))
  refine ⟨B, graph, ?_⟩
  rw [single j hj, Nat.add_mod_mod, show j + (m - j + i) = i + m by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  exact big

/-- Adjacent singletons suffice for every spacing. Otherwise the
positions alternate, so any even spacing works. -/
private theorem spaced (l : ℕ) (parity : m % 2 = 1 ∨ l % 2 = 0) :
    ∃ i, C.Single (i % m) ∧ C.Single ((i + l) % m) := by
  have pos : 0 < m := lt_of_lt_of_le (by decide) C.hm
  let P (i : ℕ) := C.Single (i % m)
  have neigh (i : ℕ) : P i ∨ P (i + 1) := by
    have edge : Next m (i % m) ((i + 1) % m) :=
      (next_mod (Nat.mod_lt _ pos) (Nat.mod_lt _ pos)).mpr (Nat.mod_add_mod _ _ _)
    exact C.sparse _ (Nat.mod_lt _ pos) _ (Nat.mod_lt _ pos) edge
  change ∃ i, P i ∧ P (i + l)
  by_contra no
  have avoid (i : ℕ) (hi : P i) : ¬ P (i + l) := fun h => no ⟨i,hi,h⟩
  have alternate (i : ℕ) : P i ↔ ¬ P (i + 1) := by
    refine ⟨?_,(neigh i).resolve_right⟩
    intro a b
    have forced := (neigh (i + l)).resolve_left (avoid i a)
    rw [Nat.add_right_comm] at forced
    exact avoid (i + 1) b forced
  have even (i k : ℕ) : P (i + 2*k) ↔ P i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show i + 2*(k+1) = i + 2*k + 1 + 1 by omega, ← ih]
      rw [alternate (i + 2*k), alternate (i + 2*k + 1), not_not]
  rcases parity with odd | step
  · have eq : P m ↔ P 1 := by
      rw [show m = 1 + 2*(m/2) by omega]
      exact even 1 _
    have agree : P 0 ↔ P 1 := by simpa only [P, Nat.mod_self, Nat.zero_mod] using eq
    have first := (neigh 0).elim id agree.mpr
    exact (alternate 0).mp first (agree.mp first)
  obtain ⟨i,hi⟩ : ∃ i, P i := (neigh 0).elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)
  apply avoid i hi
  rw [show l = 2*(l/2) by omega]
  exact (even i _).mpr hi

/-- Place two singleton positions at labels 1 and l + 1. -/
theorem pair_at (l : ℕ) (hl : 2 ≤ l) (hr : l + 1 < m)
    (parity : m % 2 = 1 ∨ l % 2 = 0) :
    ∃ B : Cycle V m, B.graph = C.graph ∧ B.Single 1 ∧ B.Single (l + 1) := by
  obtain ⟨i,hi,hj⟩ := C.spaced l parity
  obtain ⟨B,graph,single⟩ := C.rotate ((m - 1 + i) % m) (Nat.mod_lt _ (by omega))
  refine ⟨B,graph,?_,?_⟩
  · rw [single 1 (by omega), Nat.add_mod_mod, show 1 + (m - 1 + i) = i + m by omega,
      Nat.add_mod_right]
    exact hi
  rw [single _ hr, Nat.add_mod_mod, show l + 1 + (m - 1 + i) = i + l + m by omega,
    Nat.add_mod_right]
  exact hj

end GPInterval.Copies.Cycle

/-! # Prescribing the representative edges and the status of extra copies

An extra copy is a source or a sink, so a walk between representatives
stays on the representative cycle. Cutting that cycle after any forward
edge gives a numbering in which an arc advances by at most one.
-/

namespace GPInterval.Copies.Cycle

variable {V : Type*} {m : ℕ} (C : Cycle V m)

/-- An extra copy can emit an arc only in a source position. -/
theorem patched_extra_out (f a : ℕ → Prop) {u v : V} (hu : ¬ C.Main u)
    (arc : C.patched f a u v) : a (C.pos u) := by
  have hv := (C.one_main arc.1).resolve_left hu
  rcases arc.2 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
  · exact (hu h).elim
  · exact h
  · exact (h hv).elim

/-- An extra copy can receive an arc only in a sink position. -/
theorem patched_extra_in (f a : ℕ → Prop) {u v : V} (hv : ¬ C.Main v)
    (arc : C.patched f a u v) : ¬ a (C.pos v) := by
  have hu := (C.one_main arc.1).resolve_right hv
  rcases arc.2 with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
  · exact (hv h).elim
  · exact (h hu).elim
  · exact h

theorem patched_main (f a : ℕ → Prop) {u v : V} (hu : C.Main u) (hv : C.Main v)
    (arc : C.patched f a u v) :
    (Next m (C.pos u) (C.pos v) ∧ f (C.pos u)) ∨
      (Next m (C.pos v) (C.pos u) ∧ ¬ f (C.pos v)) := by
  rcases arc.2 with ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact h
  · exact (h hu).elim
  · exact (h hv).elim

/-- The choices f on representative edges and a at extra copies are independent. -/
theorem patched_orients (f a : ℕ → Prop) : Orients C.graph (C.patched f a) := by
  intro u v
  refine ⟨And.left, ?_, ?_⟩
  · intro uv vu
    by_cases hu : C.Main u
    · by_cases hv : C.Main v
      · rcases C.patched_main f a hu hv uv with ⟨e, h⟩ | ⟨e, h⟩ <;>
          rcases C.patched_main f a hv hu vu with ⟨g, k⟩ | ⟨g, k⟩
        · exact (C.cyclic_orients u v).2.1 e g
        · exact k h
        · exact h k
        · exact (C.cyclic_orients v u).2.1 e g
      exact C.patched_extra_in f a hv uv (C.patched_extra_out f a hv vu)
    exact C.patched_extra_in f a hu vu (C.patched_extra_out f a hu uv)
  intro edge
  have rev := (C.sym u v).mp edge
  by_cases hu : C.Main u
  · by_cases hv : C.Main v
    · rcases edge with e | e
      · by_cases h : f (C.pos u)
        · exact .inl ⟨.inl e, .inl ⟨hu, hv, .inl ⟨e, h⟩⟩⟩
        exact .inr ⟨rev, .inl ⟨hv, hu, .inr ⟨e, h⟩⟩⟩
      by_cases h : f (C.pos v)
      · exact .inr ⟨rev, .inl ⟨hv, hu, .inl ⟨e, h⟩⟩⟩
      exact .inl ⟨.inr e, .inl ⟨hu, hv, .inr ⟨e, h⟩⟩⟩
    by_cases h : a (C.pos v)
    · exact .inr ⟨rev, .inr (.inl ⟨hv, h⟩)⟩
    exact .inl ⟨edge, .inr (.inr ⟨hv, h⟩)⟩
  by_cases h : a (C.pos u)
  · exact .inl ⟨edge, .inr (.inl ⟨hu, h⟩)⟩
  exact .inr ⟨rev, .inr (.inr ⟨hu, h⟩)⟩

/-- Follow the initial directed path between two given positions. -/
theorem patched_walk (f a : ℕ → Prop) (i j : ℕ) (ij : i ≤ j) (jm : j < m)
    (path : ∀ t < j, f t) : Walk (C.patched f a) (j-i) (C.rep i) (C.rep j) := by
  induction eq : j-i generalizing i with
  | zero => rw [show i = j by omega]; rfl
  | succ n ih =>
    have hi : i < m := by omega
    have hs : i + 1 < m := by omega
    have edge : Next m (C.pos (C.rep i)) (C.pos (C.rep (i+1))) := by
      rw [C.at_rep i hi, C.at_rep _ hs]
      exact .inl rfl
    have forward : f (C.pos (C.rep i)) := by rw [C.at_rep i hi]; exact path i (by omega)
    exact ⟨C.rep (i+1), ⟨.inl edge, .inl ⟨C.main_rep hi, C.main_rep hs,
      .inl ⟨edge, forward⟩⟩⟩, ih _ (by omega) (by omega)⟩

/-- Number the positions starting just after b. -/
private def unroll (m b i : ℕ) : ℕ := if i ≤ b then i + m else i

/-- Only the reverse arc across the cut could increase this number by
more than one, and the prescribed direction at b excludes that arc. -/
private theorem arc_bound (f a : ℕ → Prop) {b : ℕ} (bm : b < m) (cut : f b)
    {u v : V} (hu : C.Main u) (hv : C.Main v) (uv : C.patched f a u v) :
    unroll m b (C.pos v) ≤ unroll m b (C.pos u) + 1 := by
  have := C.lt u
  have := C.lt v
  rcases C.patched_main f a hu hv uv with ⟨e, _⟩ | ⟨e, back⟩
  · unfold Next at e
    unfold unroll
    split_ifs <;> omega
  have ne : C.pos v ≠ b := fun eq => back (eq ▸ cut)
  unfold Next at e
  unfold unroll
  split_ifs <;> omega

/-- An intermediate vertex has both an incoming and an outgoing arc,
so it cannot be an extra copy. -/
private theorem segment_bound (f a : ℕ → Prop) {b : ℕ} (bm : b < m) (cut : f b)
    {u v : V} (hu : C.Main u) (hv : C.Main v) {n : ℕ}
    (walk : Walk (C.patched f a) n u v) :
    unroll m b (C.pos v) ≤ unroll m b (C.pos u) + n := by
  induction n generalizing u with
  | zero =>
    rw [show u = v from walk]
    exact le_rfl
  | succ n ih =>
    obtain ⟨w, uw, tail⟩ := walk
    have hw : C.Main w := by
      by_contra extra
      cases n with
      | zero => exact extra ((show w = v from tail).symm ▸ hv)
      | succ n =>
        obtain ⟨_, edge, _⟩ := tail
        exact C.patched_extra_in f a extra uw (C.patched_extra_out f a extra edge)
    have := C.arc_bound f a bm cut hu hw uw
    have := ih hw tail
    omega

/-- The segment from i to k is geodesic whenever the forward cut
edge lies outside the segment. The cut may be on either side. -/
theorem patched_between (f a : ℕ → Prop) {i j k b : ℕ} (ij : i < j) (jk : j < k)
    (km : k < m) (path : ∀ t < k, f t) (bm : b < m) (cut : f b) (side : k ≤ b ∨ b < i) :
    Between (C.patched f a) (C.rep i) (C.rep j) (C.rep k) := by
  have im := (ij.trans jk).trans km
  refine ⟨j-i, k-j, C.patched_walk f a i j ij.le (jk.trans km)
    (fun t tj => path t (tj.trans jk)), C.patched_walk f a j k jk.le km path, ?_⟩
  intro n short walk
  have bound := C.segment_bound f a bm cut (C.main_rep im) (C.main_rep km) walk
  rw [C.at_rep i im, C.at_rep k km] at bound
  unfold unroll at bound
  split_ifs at bound <;> omega

/-- A forward edge on the complementary route prevents any shortcut. -/
theorem path_between (f a : ℕ → Prop) (l : ℕ) (hl : l < m) (path : ∀ i < l, f i)
    (breaks : ∃ j, l ≤ j ∧ j < m ∧ f j) {i j k : ℕ} (ij : i < j) (jk : j < k)
    (kl : k ≤ l) : Between (C.patched f a) (C.rep i) (C.rep j) (C.rep k) := by
  obtain ⟨b, lb, bm, cut⟩ := breaks
  exact C.patched_between f a ij jk (kl.trans_lt hl)
    (fun t tk => path t (tk.trans_le kl)) bm cut (.inl (kl.trans lb))

end GPInterval.Copies.Cycle

/-! # Counting on a consecutive interval of representatives -/

namespace GPInterval.Copies.Cycle
open Finset

variable {V : Type*} {m : ℕ} [DecidableEq V] (C : Cycle V m)

theorem path_count (D : Arcs V) (S : Finset V) (gen : General D S) (P : Finset ℕ)
    (lt : ∀ i ∈ P, i < m)
    (bet : ∀ i ∈ P, ∀ j ∈ P, ∀ k ∈ P, i < j → j < k →
      Between D (C.rep i) (C.rep j) (C.rep k)) : (S ∩ P.image C.rep).card ≤ 2 := by
  have aux : ∀ x ∈ S ∩ P.image C.rep, C.pos x ∈ P ∧ C.Main x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_inter.mp hx).2
    exact ⟨by rwa [C.at_rep _ (lt i hi)], C.main_rep (lt i hi)⟩
  refine rank_count D _ C.pos 1 ?_ ?_ ?_
  · exact fun x hx y hy z hz => gen x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
      z (mem_inter.mp hz).1
  · intro x hx y hy z hz xy yz
    obtain ⟨a, ax⟩ := aux x hx
    obtain ⟨b, ay⟩ := aux y hy
    obtain ⟨c, az⟩ := aux z hz
    have h := bet _ a _ b _ c xy yz
    unfold Main at ax ay az
    rwa [← ax, ← ay, ← az] at h
  · intro j
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx, ex⟩ := mem_filter.mp hx
    obtain ⟨hy, ey⟩ := mem_filter.mp hy
    exact (aux x hx).2.trans ((congrArg C.rep (ex.trans ey.symm)).trans (aux y hy).2.symm)

variable [Fintype V]

theorem path_upper (l : ℕ) (hl : l < m) (f a : ℕ → Prop) (path : ∀ i < l, f i)
    (cut : ∃ j, l ≤ j ∧ j < m ∧ f j) :
    score (C.patched f a) ≤ Fintype.card V - l + 1 := by
  obtain ⟨S, gen, eq⟩ := score_max (C.patched f a)
  let P := range (l+1)
  have lt : ∀ i ∈ P, i < m := fun i hi => (mem_range.mp hi).trans_le hl
  have small := C.path_count _ _ gen P lt (fun _ _ _ _ _ hk ij jk =>
    C.path_between f a l hl path cut ij jk (Nat.le_of_lt_succ (mem_range.mp hk)))
  have card : (P.image C.rep).card = l+1 := by
    rw [card_image_of_injOn, card_range]
    exact fun i hi j hj h => C.inj_rep (lt i hi) (lt j hj) h
  have sum := card_union_add_card_inter S (P.image C.rep)
  have all := card_le_univ (S ∪ P.image C.rep)
  omega

theorem path_score (l : ℕ) (hl : l < m)
    (witness : ∃ f a : ℕ → Prop, (∀ i < l, f i) ∧ (∃ j, l ≤ j ∧ j < m ∧ f j) ∧
      Fintype.card V - l + 1 ≤ score (C.patched f a)) :
    C.HasScore (Fintype.card V - l + 1) := by
  obtain ⟨f, a, path, cut, bound⟩ := witness
  exact ⟨_, C.patched_orients f a, le_antisymm (C.path_upper l hl f a path cut) bound⟩

end GPInterval.Copies.Cycle
