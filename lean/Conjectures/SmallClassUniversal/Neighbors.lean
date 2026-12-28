import Conjectures.SmallClassUniversal.Chain
import Conjectures.SmallClassUniversal.Local

/-!
# The neighbours of a vertex in the chain of trees

Explicit neighbour lists, the degree bound `3`, and the counts of neighbours with a given label.
-/

namespace SmallClassUniversal

open Set Vtx

variable {h : ℕ → ℕ}

namespace Vtx

/-- The two children of a vertex of positive height in a tree. -/
def child (a : Vtx h) (e : ℕ) (he : e < 2) (h1 : 1 ≤ a.j) (h2 : a.j ≤ h a.k) : Vtx h :=
  ⟨a.k, a.j - 1, 2 * a.q + e, by omega, by
    have := a.hq
    rw [show h a.k - (a.j - 1) = h a.k - a.j + 1 by omega, pow_succ]
    omega⟩

/-- The root of the `k`-th tree. -/
def root (h : ℕ → ℕ) (k : ℕ) : Vtx h := ⟨k, h k, 0, by omega, by positivity⟩

/-- The partner of a leaf. -/
def partner (μ : ∀ k, PerfMatching (h k)) (a : Vtx h) (ha : a.j = 0) : Vtx h :=
  ⟨a.k, 0, (μ a.k).f a.q, by omega, by simpa using (μ a.k).lt _ (leaf_lt ha)⟩

theorem eq_path {a : Vtx h} (ha : h a.k < a.j) : a = path h a.k := by
  have h1 := a.hj
  have h2 := a.hq
  rw [show h a.k - a.j = 0 by omega] at h2
  exact Vtx.ext rfl (show a.j = h a.k + 1 by omega) (show a.q = 0 by omega)

theorem up_root (k : ℕ) : (root h k).up = path h k := by
  obtain ⟨h1, h2, h3⟩ := up_of_le (a := root h k) le_rfl
  exact Vtx.ext h1 h2 (by rw [h3]; simp [root, path])

theorem up_path (k : ℕ) : (path h k).up = path h (k + 1) := up_of_lt (Nat.lt_succ_self _)

theorem up_child (a : Vtx h) (e : ℕ) (he : e < 2) (h1 : 1 ≤ a.j) (h2 : a.j ≤ h a.k) :
    (child a e he h1 h2).up = a := by
  obtain ⟨h3, h4, h5⟩ := up_of_le (a := child a e he h1 h2) (show a.j - 1 ≤ h a.k by omega)
  refine Vtx.ext h3 (h4.trans (show a.j - 1 + 1 = a.j by omega)) (h5.trans ?_)
  change (2 * a.q + e) / 2 = a.q
  omega

theorem eq_child {a b : Vtx h} (hab : a = b.up) (h1 : 1 ≤ a.j) (h2 : a.j ≤ h a.k) :
    b = child a 0 (by omega) h1 h2 ∨ b = child a 1 (by omega) h1 h2 := by
  have hb : b.j ≤ h b.k := by
    by_contra hc
    rw [up_of_lt (Nat.lt_of_not_le hc)] at hab
    subst hab
    simp [path] at h2
  obtain ⟨h3, h4, h5⟩ := up_of_le hb
  rw [← hab] at h3 h4 h5
  rcases Nat.mod_two_eq_zero_or_one b.q with hm | hm
  · exact Or.inl (Vtx.ext h3.symm (show b.j = a.j - 1 by omega) (show b.q = 2 * a.q + 0 by omega))
  · exact Or.inr (Vtx.ext h3.symm (show b.j = a.j - 1 by omega) (show b.q = 2 * a.q + 1 by omega))

theorem eq_of_up_path {k : ℕ} {b : Vtx h} (hb : path h (k + 1) = b.up) :
    b = root h (k + 1) ∨ b = path h k := by
  rcases Nat.lt_or_ge (h b.k) b.j with hc | hc
  · right
    have h1 := eq_path hc
    rw [up_of_lt hc] at hb
    have h2 : k + 1 = b.k + 1 := congrArg Vtx.k hb
    rw [h1, show b.k = k by omega]
  · left
    obtain ⟨h3, h4, h5⟩ := up_of_le hc
    rw [← hb] at h3 h4 h5
    simp only [path] at h3 h4 h5
    have h6 := b.hq
    rw [← h3, show h (k + 1) - b.j = 0 by omega] at h6
    exact Vtx.ext h3.symm (show b.j = h (k + 1) by omega) (show b.q = 0 by omega)

theorem eq_of_up_path_zero {b : Vtx h} (hb : path h 0 = b.up) : b = root h 0 := by
  rcases Nat.lt_or_ge (h b.k) b.j with hc | hc
  · rw [up_of_lt hc] at hb
    exact absurd (congrArg Vtx.k hb) (Nat.succ_ne_zero _).symm
  · obtain ⟨h3, h4, h5⟩ := up_of_le hc
    rw [← hb] at h3 h4 h5
    simp only [path] at h3 h4 h5
    have h6 := b.hq
    rw [← h3, show h 0 - b.j = 0 by omega] at h6
    exact Vtx.ext h3.symm (show b.j = h 0 by omega) (show b.q = 0 by omega)

end Vtx

variable (μ : ∀ k, PerfMatching (h k))

theorem neighborSet_inner {a : Vtx h} (h1 : 1 ≤ a.j) (h2 : a.j ≤ h a.k) :
    (chain h μ).neighborSet a =
      {a.up, child a 0 (by omega) h1 h2, child a 1 (by omega) h1 h2} := by
  ext b
  simp only [mem_insert_iff, mem_singleton_iff, SimpleGraph.mem_neighborSet]
  constructor
  · rintro ((hb | hb) | ⟨-, h3, -⟩)
    · exact Or.inl hb
    · exact Or.inr (eq_child hb h1 h2)
    · omega
  · rintro (rfl | rfl | rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (up_child _ _ _ _ _).symm)
    · exact Or.inl (Or.inr (up_child _ _ _ _ _).symm)

theorem neighborSet_leaf {a : Vtx h} (h1 : a.j = 0) :
    (chain h μ).neighborSet a = {a.up, partner μ a h1} := by
  ext b
  simp only [mem_insert_iff, mem_singleton_iff, SimpleGraph.mem_neighborSet]
  constructor
  · rintro ((hb | hb) | ⟨h2, h3, h4, h5⟩)
    · exact Or.inl hb
    · rcases Nat.lt_or_ge (h b.k) b.j with hc | hc
      · rw [up_of_lt hc] at hb; subst hb; simp [path] at h1
      · have := (up_of_le hc).2.1; rw [← hb] at this; omega
    · exact Or.inr (Vtx.ext h2.symm h4 h5)
  · rintro (rfl | rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr ⟨rfl, h1, rfl, rfl⟩

theorem neighborSet_path_succ (k : ℕ) :
    (chain h μ).neighborSet (path h (k + 1)) =
      {path h (k + 2), root h (k + 1), path h k} := by
  ext b
  simp only [mem_insert_iff, mem_singleton_iff, SimpleGraph.mem_neighborSet]
  constructor
  · rintro ((hb | hb) | ⟨-, h3, -⟩)
    · exact Or.inl (hb.trans (up_path _))
    · exact Or.inr (eq_of_up_path hb)
    · simp [path] at h3
  · rintro (rfl | rfl | rfl)
    · exact Or.inl (Or.inl (up_path _).symm)
    · exact Or.inl (Or.inr (up_root _).symm)
    · exact Or.inl (Or.inr (up_path _).symm)

theorem neighborSet_path_zero :
    (chain h μ).neighborSet (path h 0) ⊆ {path h 1, root h 0} := by
  rintro b ((hb | hb) | ⟨-, h3, -⟩)
  · exact Or.inl (hb.trans (up_path _))
  · exact Or.inr (eq_of_up_path_zero hb)
  · simp [path] at h3

theorem encard_triple_le {α : Type*} (a b c : α) : ({a, b, c} : Set α).encard ≤ 3 := by
  refine (encard_insert_le _ _).trans ?_
  refine (add_le_add (encard_insert_le _ _) le_rfl).trans ?_
  rw [encard_singleton]; norm_num

theorem chain_maxDeg : MaxDegLE (chain h μ) 3 := by
  intro a
  rcases Nat.lt_or_ge (h a.k) a.j with hc | hc
  · rw [eq_path hc]
    rcases a.k with _ | k
    · refine (encard_le_encard (neighborSet_path_zero μ)).trans ?_
      have := encard_triple_le (path h 1) (root h 0) (root h 0)
      rwa [pair_eq_singleton] at this
    · rw [neighborSet_path_succ]; exact encard_triple_le _ _ _
  · rcases Nat.eq_zero_or_pos a.j with h1 | h1
    · rw [neighborSet_leaf μ h1]
      have := encard_triple_le a.up (partner μ a h1) (partner μ a h1)
      rwa [pair_eq_singleton] at this
    · rw [neighborSet_inner μ h1 hc]; exact encard_triple_le _ _ _

theorem chain_degree_three : ((chain h μ).neighborSet (path h 1)).encard = 3 := by
  rw [neighborSet_path_succ μ 0, encard_insert_of_notMem, encard_pair]
  · norm_num
  · intro hc; exact absurd (congrArg Vtx.k hc) (by simp [root, path])
  · rintro (hc | hc)
    · exact absurd (congrArg Vtx.k hc) (by simp [root, path])
    · exact absurd (congrArg Vtx.k hc) (by simp [path])

theorem chain_finite (a : Vtx h) : ((chain h μ).neighborSet a).Finite :=
  finite_of_encard_le_coe (chain_maxDeg μ a)

theorem reachable_path (a : Vtx h) : (chain h μ).Reachable a (path h a.k) := by
  have key : ∀ n (a : Vtx h), h a.k + 1 - a.j = n → (chain h μ).Reachable a (path h a.k) := by
    intro n
    induction n with
    | zero => intro a ha; rw [← eq_path (by omega : h a.k < a.j)]
    | succ n ih =>
      intro a ha
      obtain ⟨h1, h2, -⟩ := up_of_le (by omega : a.j ≤ h a.k)
      have h3 := ih a.up (by rw [h1, h2]; omega)
      rw [h1] at h3
      exact (SimpleGraph.Adj.reachable (Or.inl (Or.inl rfl))).trans h3
  exact key _ a rfl

theorem chain_connected : (chain h μ).Connected := by
  have h1 : ∀ k, (chain h μ).Reachable (path h k) (path h 0) := by
    intro k
    induction k with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      exact (SimpleGraph.Adj.reachable (Or.inl (Or.inr (up_path k).symm))).trans ih
  have : Nonempty (Vtx h) := ⟨path h 0⟩
  exact ⟨fun a b => ((reachable_path μ a).trans (h1 _)).trans
    ((reachable_path μ b).trans (h1 _)).symm⟩

/-! ### Neighbours with a given label -/

variable {V W Λ : Type}

theorem ncard_triple (lab : V → Λ) [DecidableEq Λ] {a b c : V} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (l : Λ) : (({a, b, c} : Set V) ∩ lab ⁻¹' {l}).ncard =
      (if lab a = l then 1 else 0) + ((if lab b = l then 1 else 0) + if lab c = l then 1 else 0) := by
  classical
  have : ({a, b, c} : Set V) ∩ lab ⁻¹' {l} =
      ((({a, b, c} : Finset V).filter fun x => lab x = l : Finset V) : Set V) := by
    ext x; simp
  rw [this, ncard_coe_finset, Finset.card_filter, Finset.sum_insert (by simp [hab, hac]),
    Finset.sum_insert (by simpa using hbc), Finset.sum_singleton]

theorem ncard_pair_label (lab : V → Λ) [DecidableEq Λ] {a b : V} (hab : a ≠ b) (l : Λ) :
    (({a, b} : Set V) ∩ lab ⁻¹' {l}).ncard =
      (if lab a = l then 1 else 0) + if lab b = l then 1 else 0 := by
  classical
  have : ({a, b} : Set V) ∩ lab ⁻¹' {l} =
      ((({a, b} : Finset V).filter fun x => lab x = l : Finset V) : Set V) := by
    ext x; simp
  rw [this, ncard_coe_finset, Finset.card_filter, Finset.sum_insert (by simpa using hab),
    Finset.sum_singleton]

theorem ncard_inner (lab : Vtx h → Λ) [DecidableEq Λ] {a : Vtx h} (h1 : 1 ≤ a.j) (h2 : a.j ≤ h a.k)
    {x y : Λ} (hx : lab a.up = x) (hy : ∀ e he, lab (child a e he h1 h2) = y) (l : Λ) :
    ((chain h μ).neighborSet a ∩ lab ⁻¹' {l}).ncard =
      (if x = l then 1 else 0) + ((if y = l then 1 else 0) + if y = l then 1 else 0) := by
  have hr : ∀ e he, a.up ≠ child a e he h1 h2 := by
    intro e he hc
    have := (up_of_le h2).2.1
    rw [hc] at this
    simp only [child] at this
    omega
  rw [neighborSet_inner μ h1 h2, ncard_triple lab (hr _ _) (hr _ _), hx, hy, hy]
  intro hc
  have := congrArg Vtx.q hc
  simp [child] at this

theorem ncard_leaf (lab : Vtx h → Λ) [DecidableEq Λ] {a : Vtx h} (h1 : a.j = 0)
    {x y : Λ} (hx : lab a.up = x) (hy : lab (partner μ a h1) = y) (l : Λ) :
    ((chain h μ).neighborSet a ∩ lab ⁻¹' {l}).ncard =
      (if x = l then 1 else 0) + if y = l then 1 else 0 := by
  rw [neighborSet_leaf μ h1, ncard_pair_label lab, hx, hy]
  intro hc
  have := (up_of_le (h1 ▸ Nat.zero_le _ : a.j ≤ h a.k)).2.1
  rw [hc] at this
  simp [partner] at this

theorem ncard_path (lab : Vtx h → Λ) [DecidableEq Λ] {k : ℕ} (hk : 1 ≤ k) {x y : Λ}
    (hx : ∀ i, lab (path h i) = x) (hy : lab (root h k) = y) (l : Λ) :
    ((chain h μ).neighborSet (path h k) ∩ lab ⁻¹' {l}).ncard =
      (if x = l then 1 else 0) + ((if y = l then 1 else 0) + if x = l then 1 else 0) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [neighborSet_path_succ μ, ncard_triple lab, hx, hx, hy]
  · intro hc; exact absurd (congrArg Vtx.k hc) (by simp [root, path])
  · intro hc; exact absurd (congrArg Vtx.k hc) (by simp [path])
  · intro hc; exact absurd (congrArg Vtx.k hc) (by simp [root, path])

end SmallClassUniversal
