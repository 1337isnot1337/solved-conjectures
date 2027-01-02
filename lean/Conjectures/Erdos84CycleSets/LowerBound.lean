import Conjectures.Erdos84CycleSets.Count

/-!
# The elementary lower bound

For even `n ≥ 4`, take a path on `n` vertices and join its first vertex to any subset of the last
`n / 2` vertices. The cycle lengths above `n / 2` recover the subset.
-/

set_option linter.style.header false

open Finset SimpleGraph

namespace Erdos84CycleSets

/-- The path `0, 1, …, n - 1` and the edges from `0` to the vertices in `S`. -/
def fan (n : ℕ) (S : Finset ℕ) : SimpleGraph (Fin n) :=
  fromRel fun i j => j.val = i.val + 1 ∨ i.val = 0 ∧ j.val ∈ S

variable {n : ℕ} {S : Finset ℕ}

private lemma fan_adj {i j : Fin n} : (fan n S).Adj i j ↔ i ≠ j ∧
    ((j.val = i.val + 1 ∨ i.val = 0 ∧ j.val ∈ S) ∨ (i.val = j.val + 1 ∨ j.val = 0 ∧ i.val ∈ S)) :=
  fromRel_adj _ _ _

private lemma fan_step {i j : Fin n} (h : (fan n S).Adj i j) (hi : i.val ≠ 0) (hj : j.val ≠ 0) :
    j.val = i.val + 1 ∨ i.val = j.val + 1 := by
  rcases (fan_adj.1 h).2 with (h | h) | (h | h)
  · exact .inl h
  · exact absurd h.1 hi
  · exact .inr h
  · exact absurd h.1 hj

/-- A walk that avoids the first vertex meets every vertex between its ends. -/
private lemma mem_support_of_between {i j : Fin n} (p : (fan n S).Walk i j)
    (h0 : ∀ x ∈ p.support, x.val ≠ 0) (z : Fin n)
    (hz : i.val ≤ z.val ∧ z.val ≤ j.val ∨ j.val ≤ z.val ∧ z.val ≤ i.val) : z ∈ p.support := by
  induction p with
  | nil => simp only [Walk.support_nil, List.mem_singleton]; exact Fin.ext (by omega)
  | @cons i k j h p ih =>
    rw [Walk.support_cons, List.mem_cons]
    by_cases hzi : z = i
    · exact .inl hzi
    have hzi' : z.val ≠ i.val := fun h => hzi (Fin.ext h)
    have h1 := fan_step h (h0 i (by simp)) (h0 k (by simp))
    exact .inr (ih (fun x hx => h0 x (by simp [hx])) (by omega))

/-- A path that avoids the first vertex has the length of the interval between its ends. -/
private lemma length_of_path {i j : Fin n} (p : (fan n S).Walk i j) (hp : p.IsPath)
    (h0 : ∀ x ∈ p.support, x.val ≠ 0) :
    p.length + i.val = j.val ∨ p.length + j.val = i.val := by
  induction p with
  | nil => simp
  | @cons i k j h p ih =>
    rw [Walk.cons_isPath_iff] at hp
    have h1 := fan_step h (h0 i (by simp)) (h0 k (by simp))
    have h0' : ∀ x ∈ p.support, x.val ≠ 0 := fun x hx => h0 x (by simp [hx])
    have h2 := ih hp.1 h0'
    have h3 : ¬ (k.val ≤ i.val ∧ i.val ≤ j.val ∨ j.val ≤ i.val ∧ i.val ≤ k.val) := fun h =>
      hp.2 (mem_support_of_between p h0' i h)
    rw [Walk.length_cons]
    omega

/-- A cycle through `u` consists of two edges at `u` and a path that avoids `u`. -/
lemma exists_cycle_split {V : Type*} {G : SimpleGraph V} {u : V} {p : G.Walk u u} (hp : p.IsCycle) :
    ∃ (x y : V) (_ : G.Adj u x) (_ : G.Adj u y) (r : G.Walk y x), r.IsPath ∧ u ∉ r.support ∧
      x ≠ y ∧ p.length = r.length + 2 ∧ x ∈ p.support ∧ y ∈ p.support := by
  cases p with
  | nil => exact (Walk.not_isCycle_nil hp).elim
  | @cons _ x _ hx q =>
    have hlen := hp.three_le_length
    obtain ⟨hq, -⟩ := Walk.cons_isCycle_iff _ _ |>.1 hp
    obtain ⟨q', hq'⟩ : ∃ q', q' = q.reverse := ⟨_, rfl⟩
    have h1 : q'.IsPath := hq' ▸ hq.reverse
    have h2 : q.length = q'.length := by rw [hq', Walk.length_reverse]
    have h3 : ∀ z ∈ q'.support, z ∈ q.support := by simp [hq']
    rw [Walk.length_cons] at hlen
    clear hq'
    cases q' with
    | nil => rw [Walk.length_nil] at h2; omega
    | @cons _ y _ hy r =>
      rw [Walk.cons_isPath_iff] at h1
      rw [Walk.length_cons] at h2
      refine ⟨x, y, hx, hy, r, h1.1, h1.2, ?_, by rw [Walk.length_cons, h2], by simp, ?_⟩
      · rintro rfl
        rw [(Walk.isPath_iff_nil.1 h1.1).length_eq_zero] at h2
        omega
      · rw [Walk.support_cons]
        exact List.mem_cons_of_mem _ (h3 y (by simp))

/-- Every cycle of a fan uses two edges at the first vertex. -/
private lemma exists_of_mem_cycleLengths {ℓ : ℕ} (h : ℓ ∈ cycleLengths (fan n S)) :
    ∃ x y : ℕ, x < y ∧ y < n ∧ (x = 1 ∨ x ∈ S) ∧ (y = 1 ∨ y ∈ S) ∧ ℓ + x = y + 2 := by
  obtain ⟨v, p, hp, rfl⟩ := h
  have hzero : ∃ u ∈ p.support, u.val = 0 := by
    obtain ⟨u, hu, hmin⟩ := exists_min_image p.support.toFinset (fun u => u.val) ⟨v, by simp⟩
    rw [List.mem_toFinset] at hu
    refine ⟨u, hu, ?_⟩
    by_contra hu0
    obtain ⟨x, y, hx, hy, r, -, -, hne, -, hxm, hym⟩ := exists_cycle_split (hp.rotate hu)
    have hmem : ∀ z ∈ (p.rotate u hu).support, u.val ≤ z.val := fun z hz =>
      hmin z (List.mem_toFinset.2 ((Walk.mem_support_rotate_iff _ _ hu).1 hz))
    have h1 := hmem x hxm
    have h2 := hmem y hym
    have h3 := fan_step hx hu0 (by omega)
    have h4 := fan_step hy hu0 (by omega)
    exact hne (Fin.ext (by omega))
  obtain ⟨u, hu, hu0⟩ := hzero
  obtain ⟨x, y, hx, hy, r, hr, hur, hne, hlen, -, -⟩ := exists_cycle_split (hp.rotate hu)
  rw [Walk.length_rotate] at hlen
  have hr0 : ∀ z ∈ r.support, z.val ≠ 0 := fun z hz h =>
    hur (by rwa [show u = z from Fin.ext (by omega)])
  have hnb : ∀ z, (fan n S).Adj u z → z.val = 1 ∨ z.val ∈ S := by
    intro z hz
    have hne := hz.ne
    have hz0 : z.val ≠ 0 := fun h => hne (Fin.ext (by omega))
    rcases (fan_adj.1 hz).2 with (h | h) | (h | h)
    · exact .inl (by omega)
    · exact .inr h.2
    · omega
    · exact absurd h.1 hz0
  have hv : x.val ≠ y.val := fun h => hne (Fin.ext h)
  rcases length_of_path r hr hr0 with h | h
  · exact ⟨y, x, by omega, x.2, hnb y hy, hnb x hx, by omega⟩
  · exact ⟨x, y, by omega, y.2, hnb x hx, hnb y hy, by omega⟩

private lemma succ_mem_cycleLengths {i : ℕ} (hi : i ∈ S) (h2 : 2 ≤ i) (hn : i < n) :
    i + 1 ∈ cycleLengths (fan n S) := by
  have hr : Rim (fan n S) (fun k => if hk : k - 1 < n then ⟨k - 1, hk⟩ else ⟨0, by omega⟩)
      (i + 1) := by
    refine ⟨by omega, fun a ha b hb hab => ?_, fun a h3 h4 => ?_, ?_⟩
    · rw [Set.mem_Icc] at ha hb
      rw [dite_eq_left (by omega), dite_eq_left (by omega), Fin.mk.injEq] at hab
      omega
    · rw [dite_eq_left (by omega), dite_eq_left (by omega)]
      exact fan_adj.2 ⟨fun h => by rw [Fin.mk.injEq] at h; omega, .inl (.inl (by simp; omega))⟩
    · rw [dite_eq_left (by omega), dite_eq_left (by omega)]
      exact fan_adj.2 ⟨fun h => by rw [Fin.mk.injEq] at h; omega,
        .inr (.inr ⟨by simp, by simpa using hi⟩)⟩
  have h3 := (hr.path le_rfl (by omega) le_rfl).close (by omega) hr.wrap
  simpa using h3

/-- **The lower bound.** For even `n ≥ 4`, graphs on `n` vertices have at least `2 ^ (n / 2)`
different sets of cycle lengths. -/
theorem lower_bound (hn : Even n) (h4 : 4 ≤ n) : 2 ^ (n / 2) ≤ numSpectra n := by
  obtain ⟨m, rfl⟩ := hn
  have hm : (m + m) / 2 = m := by omega
  rw [hm]
  have hrec : ∀ S ⊆ Ico m (m + m), ∀ i ∈ Ico m (m + m),
      (i ∈ S ↔ i + 1 ∈ cycleLengths (fan (m + m) S)) := by
    intro S hS i hi
    rw [mem_Ico] at hi
    refine ⟨fun h => succ_mem_cycleLengths h (by omega) hi.2, fun h => ?_⟩
    obtain ⟨x, y, h1, h2, h3, h5, h6⟩ := exists_of_mem_cycleLengths h
    have hx : x = 1 ∨ x ∈ S ∧ m ≤ x := h3.imp_right fun h => ⟨h, (mem_Ico.1 (hS h)).1⟩
    rcases hx with rfl | ⟨h7, h8⟩
    · rw [show i = y by omega]
      exact h5.resolve_left (by omega)
    · rwa [show i = x by omega]
  have hinj : Set.InjOn (fun S => cycleLengths (fan (m + m) S))
      ((Ico m (m + m)).powerset : Set (Finset ℕ)) := by
    intro S hS T hT h
    rw [mem_coe, mem_powerset] at hS hT
    simp only at h
    ext i
    by_cases hi : i ∈ Ico m (m + m)
    · rw [hrec S hS i hi, hrec T hT i hi, h]
    · exact ⟨fun h => absurd (hS h) hi, fun h => absurd (hT h) hi⟩
  have h1 := hinj.ncard_image
  rw [Set.ncard_coe_finset, card_powerset, Nat.card_Ico, Nat.add_sub_cancel] at h1
  rw [← h1]
  exact Set.ncard_le_ncard (by rintro _ ⟨S, -, rfl⟩; exact ⟨_, rfl⟩) (Set.finite_range _)

end Erdos84CycleSets
