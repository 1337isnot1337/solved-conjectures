import Conjectures.WidthSurfaceTrail
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Finset.Card

/-!
# Extending a coloring over the hexagon

The boundary colors `0` and `1` are used almost everywhere on the perimeter. The next hexagon gets
colors at least `2`, and the smaller ones alternate between the pairs `0,1` and `2,3`.
-/

namespace WidthSurface

theorem per_dist_one {L i j : ℤ} (_ : 0 < L) (_ : 0 ≤ i) (_ : i ≤ j) (_ : j < 6 * L)
    (h : Hex 1 (per L j - per L i)) : j - i ≤ 1 ∨ 6 * L - (j - i) ≤ 1 := by
  unfold per Hex at h
  split_ifs at h <;> simp only [Prod.mk_sub_mk] at h <;> omega

/-- The perimeter index above index `j` of the next smaller hexagon. -/
def above (L j : ℤ) : ℤ :=
  if j < L - 1 then j else if j < 2 * (L - 1) then j + 1 else if j < 3 * (L - 1) then j + 2
  else if j < 4 * (L - 1) then j + 3 else if j < 5 * (L - 1) then j + 4 else j + 5

theorem above_step {L j : ℤ} (_ : 3 ≤ L) (_ : 0 < j) (_ : j < 6 * (L - 1)) :
    above L (j - 1) = above L j - 1 ∨ Corner L (above L j) := by
  unfold above Corner; split_ifs <;> omega

theorem above_mem {L j : ℤ} (_ : 3 ≤ L) (_ : 0 ≤ j) (_ : j < 6 * (L - 1)) :
    0 ≤ above L j ∧ above L j < 6 * L := by
  unfold above; split_ifs <;> omega

/-- Perimeter points next to a point of the next smaller hexagon. -/
theorem above_near {L i j : ℤ} (_ : 3 ≤ L) (_ : 0 ≤ j) (_ : j < 6 * (L - 1)) (_ : 0 ≤ i)
    (_ : i < 6 * L) (h : Hex 1 (per L i - per (L - 1) j)) :
    i = above L j ∨ i = above L j + 1 ∨ (i = 0 ∧ above L j + 1 = 6 * L) ∨
      (Corner L (above L j) ∧ (i = above L j - 1 ∨ (above L j = 0 ∧ i = 6 * L - 1))) := by
  unfold per Hex at h
  unfold above Corner
  split_ifs at h ⊢ <;> simp only [Prod.mk_sub_mk] at h <;> omega

/-- List coloring of a cycle when one list has three colors and each other list has two, or misses
its predecessor. -/
theorem exists_cyclic (M : ℕ → Finset ℕ) (N : ℕ) (hN : 2 ≤ N) (h0 : 3 ≤ (M 0).card)
    (h : ∀ j, 0 < j → j < N → 2 ≤ (M j).card ∨ ((M j).Nonempty ∧ Disjoint (M j) (M (j - 1)))) :
    ∃ d : ℕ → ℕ, (∀ j < N, d j ∈ M j) ∧ (∀ j, 0 < j → j < N → d (j - 1) ≠ d j) ∧
      d (N - 1) ≠ d 0 := by
  have key : ∀ n, n < N → ∃ d : ℕ → ℕ, ∀ j, 0 < j → j ≤ n →
      d j ∈ M j ∧ (2 ≤ j → d (j - 1) ≠ d j) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨fun _ => 0, fun j h1 h2 => by omega⟩
    | succ n ih =>
      intro hn
      obtain ⟨d, hd⟩ := ih (by omega)
      have : ∃ x ∈ M (n + 1), 1 ≤ n → d n ≠ x := by
        rcases h (n + 1) (by omega) hn with h2 | ⟨⟨x, hx⟩, h2⟩
        · obtain ⟨x, hx, hne⟩ := Finset.exists_mem_ne (s := M (n + 1)) (by omega) (d n)
          exact ⟨x, hx, fun _ => hne.symm⟩
        · refine ⟨x, hx, fun h1 e => ?_⟩
          rw [Nat.add_sub_cancel] at h2
          exact Finset.disjoint_left.1 h2 hx (e ▸ (hd n (by omega) le_rfl).1)
      obtain ⟨x, hx, hne⟩ := this
      refine ⟨fun j => if j = n + 1 then x else d j, fun j j0 j1 => ?_⟩
      rcases eq_or_lt_of_le j1 with rfl | j1
      · simp only [ite_true]
        refine ⟨hx, fun h2 => ?_⟩
        rw [ite_eq_right (by omega)]
        exact hne (by omega)
      · simp only [show j ≠ n + 1 by omega, show j - 1 ≠ n + 1 by omega, ite_false]
        exact hd j j0 (by omega)
  obtain ⟨d, hd⟩ := key (N - 1) (by omega)
  have : ∃ x ∈ M 0, x ≠ d 1 ∧ x ≠ d (N - 1) := by
    by_contra hc
    push Not at hc
    have : M 0 ⊆ {d 1, d (N - 1)} := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : x = d 1
      · exact .inl h1
      · exact .inr (hc x hx h1)
    have := (Finset.card_le_card this).trans Finset.card_le_two
    omega
  obtain ⟨x, hx, h1, h2⟩ := this
  refine ⟨fun j => if j = 0 then x else d j, fun j hj => ?_, fun j j0 hj => ?_, ?_⟩
  · by_cases e : j = 0
    · simp only [e, ite_true]; exact hx
    · simp only [e, ite_false]; exact (hd j (by omega) (by omega)).1
  · simp only [show j ≠ 0 by omega, ite_false]
    by_cases e : j - 1 = 0
    · simp only [e, ite_true]; rwa [show j = 1 by omega]
    · simp only [e, ite_false]; exact (hd j j0 (by omega)).2 (by omega)
  · simp only [show N - 1 ≠ 0 by omega, ite_false, ite_true]
    exact h2.symm

/-- Each point of a hexagon is the center or lies on the perimeter of a smaller one. -/
theorem exists_rim (n : ℕ) : ∀ p, Hex n p → p = 0 ∨ ∃ m : ℤ, 1 ≤ m ∧ m ≤ n ∧ Rim m p := by
  induction n with
  | zero =>
    rintro ⟨x, y⟩ hp
    left
    simp only [Hex, Prod.mk_eq_zero] at *; omega
  | succ n ih =>
    intro p hp
    by_cases h : Hex n p
    · rcases ih p h with h | ⟨m, h1, h2, h3⟩
      · exact .inl h
      · exact .inr ⟨m, h1, by push_cast; omega, h3⟩
    · refine .inr ⟨n + 1, by omega, by push_cast; omega, by exact_mod_cast hp, ?_⟩
      rwa [add_sub_cancel_right]

theorem rim_unique {m n : ℤ} {p : ℤ × ℤ} (h : Rim m p) (h' : Rim n p) : m = n := by
  unfold Rim Hex at *; omega

theorem rim_step {m n : ℤ} {p u : ℤ × ℤ} (hu : Unit6 u) (h : Rim m p) (h' : Rim n (p + u)) :
    n ≤ m + 1 ∧ m ≤ n + 1 := by
  have a := hu.hex
  unfold Rim Hex at *
  simp only [Prod.fst_add, Prod.snd_add] at *
  omega

/-- Colors at the interior points. -/
theorem exists_inner (L : ℤ) (hL : 3 ≤ L) (d : ℤ → ℕ) : ∃ col : ℤ × ℤ → ℕ,
    (∀ j, 0 ≤ j → j < 6 * (L - 1) → col (per (L - 1) j) = d j) ∧
    (∀ m, 1 ≤ m → m < L - 1 → ∀ j, 0 ≤ j → j < 6 * m →
      col (per m j) = (if (L - m) % 2 = 0 then 0 else 2) + (j % 2).toNat) ∧
    col 0 = if L % 2 = 0 then 0 else 2 := by
  classical
  refine ⟨fun p => if p = 0 then (if L % 2 = 0 then 0 else 2) else
    if h : ∃ x : ℤ × ℤ, 1 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.2 < 6 * x.1 ∧ per x.1 x.2 = p then
      if h.choose.1 = L - 1 then d h.choose.2 else
        (if (L - h.choose.1) % 2 = 0 then 0 else 2) + (h.choose.2 % 2).toNat else 0, ?_, ?_, ?_⟩
  all_goals try (simp only [ite_true])
  all_goals
    have nz : ∀ m j, 1 ≤ m → 0 ≤ j → j < 6 * m → per m j ≠ 0 := by
      intro m j h1 h2 h3 e
      have := (per_rim h2 h3).2
      rw [e] at this
      exact this (by simp [Hex]; omega)
    have uq : ∀ m j, 1 ≤ m → 0 ≤ j → j < 6 * m → ∀ x : ℤ × ℤ,
        1 ≤ x.1 → 0 ≤ x.2 → x.2 < 6 * x.1 → per x.1 x.2 = per m j → x = (m, j) := by
      rintro m j h1 h2 h3 ⟨m', j'⟩ h4 h5 h6 e
      simp only at h4 h5 h6 e
      have := rim_unique (per_rim h5 h6) (e ▸ per_rim h2 h3)
      subst this
      rw [per_inj h5 h6 h2 h3 e]
  · intro j h2 h3
    have h : ∃ x : ℤ × ℤ, 1 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.2 < 6 * x.1 ∧ per x.1 x.2 = per (L - 1) j :=
      ⟨(L - 1, j), by simp only; omega, h2, h3, rfl⟩
    have hs := h.choose_spec
    have := uq (L - 1) j (by omega) h2 h3 _ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
    simp only [nz (L - 1) j (by omega) h2 h3, ite_false, dite_eq_left h]
    rw [this]
    simp
  · intro m h1 hm j h2 h3
    have h : ∃ x : ℤ × ℤ, 1 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.2 < 6 * x.1 ∧ per x.1 x.2 = per m j :=
      ⟨(m, j), h1, h2, h3, rfl⟩
    have hs := h.choose_spec
    have := uq m j h1 h2 h3 _ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
    simp only [nz m j h1 h2 h3, ite_false, dite_eq_left h]
    rw [this]
    simp only [show m ≠ L - 1 by omega, ite_false]

namespace Wall

variable {V : Type*} {L : ℤ} (W : Wall V L)

/-- The conditions on a boundary coloring that let it extend. Two consecutive colors that are
at least `2` are preceded by two that are less, and the corners are away from such pairs. -/
structure Good (c : V → ℕ) (k : ℕ) : Prop where
  lt : ∀ i, c (W.w i) < k
  ne : ∀ i, c (W.w i) ≠ c (W.w (i + 1))
  bad : ∀ i, 2 ≤ c (W.w i) → 2 ≤ c (W.w (i + 1)) → c (W.w (i - 1)) < 2 ∧ c (W.w (i - 2)) < 2
  corner : ∀ i, Corner L i → c (W.w i) < 2 ∧ c (W.w (i - 1)) < 2 ∧ c (W.w (i + 1)) < 2 ∧
    ¬ (2 ≤ c (W.w (i + 2)) ∧ 2 ≤ c (W.w (i + 3)))

/-- Colors for the vertices next to the perimeter. -/
theorem exists_ring {c : V → ℕ} {k : ℕ} (hk : 5 ≤ k) (hc : W.Good c k) :
    ∃ d : ℤ → ℕ, (∀ j, 0 ≤ j → j < 6 * (L - 1) →
        2 ≤ d j ∧ d j < k ∧ d j ≠ c (W.w (above L j)) ∧ d j ≠ c (W.w (above L j + 1))) ∧
      (∀ j, 0 < j → j < 6 * (L - 1) → d (j - 1) ≠ d j) ∧ d (6 * (L - 1) - 1) ≠ d 0 := by
  classical
  have hL := W.three
  let a : ℤ → ℕ := fun i => c (W.w i)
  let F : Finset ℕ := Finset.Ico 2 k
  have hF : F.card = k - 2 := by simp [F]
  have avoid : ∀ x y : ℕ, ∃ z ∈ F, z ≠ x ∧ z ≠ y := by
    intro x y
    by_contra h
    push Not at h
    have : F ⊆ {x, y} := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : z = x
      · exact .inl h1
      · exact .inr (h z hz h1)
    have := (Finset.card_le_card this).trans Finset.card_le_two
    omega
  choose z hzF hz1 hz2 using fun i => avoid (a i) (a (i + 1))
  choose y hyF hy1 hy2 using fun i => avoid (a (i + 1)) (z (i + 1))
  let Bad : ℤ → Prop := fun i => 2 ≤ a i ∧ 2 ≤ a (i + 1)
  have nb1 : ∀ i, Bad (i + 1) → a i < 2 ∧ a (i - 1) < 2 := by
    intro i h
    have := hc.bad (i + 1) h.1 h.2
    rwa [add_sub_cancel_right, show i + 1 - 2 = i - 1 by ring] at this
  let M : ℤ → Finset ℕ := fun i => if Bad i then {z i} else if Bad (i + 1) then {y i} else
    if Bad (i + 2) then F.erase (y (i + 1)) else (F.erase (a i)).erase (a (i + 1))
  have M0 : ∀ i x, x ∈ M i → x ∈ F ∧ x ≠ a i ∧ x ≠ a (i + 1) := by
    intro i x hx
    simp only [M] at hx
    split_ifs at hx with h1 h2 h3
    · rw [Finset.mem_singleton] at hx; subst hx; exact ⟨hzF i, hz1 i, hz2 i⟩
    · rw [Finset.mem_singleton] at hx; subst hx
      refine ⟨hyF i, ?_, hy1 i⟩
      have := (nb1 i h2).1
      have := (Finset.mem_Ico.1 (hyF i)).1
      omega
    · rw [Finset.mem_erase] at hx
      have h4 := nb1 (i + 1) (by rwa [add_assoc])
      rw [add_sub_cancel_right] at h4
      have := (Finset.mem_Ico.1 hx.2).1
      exact ⟨hx.2, by omega, by omega⟩
    · rw [Finset.mem_erase, Finset.mem_erase] at hx
      exact ⟨hx.2.2, hx.2.1, hx.1⟩
  have card4 : ∀ i, ¬ Bad i → 2 ≤ ((F.erase (a i)).erase (a (i + 1))).card := by
    intro i h
    by_cases h1 : 2 ≤ a i
    · have h2 : a (i + 1) ∉ F.erase (a i) := by
        intro h2
        exact h ⟨h1, (Finset.mem_Ico.1 (Finset.mem_erase.1 h2).2).1⟩
      rw [Finset.erase_eq_of_notMem h2]
      have := Finset.pred_card_le_card_erase (s := F) (a := a i)
      omega
    · have h2 : a i ∉ F := fun h2 => h1 (Finset.mem_Ico.1 h2).1
      rw [Finset.erase_eq_of_notMem h2]
      have := Finset.pred_card_le_card_erase (s := F) (a := a (i + 1))
      omega
  have M1 : ∀ i, 2 ≤ (M i).card ∨ ((M i).Nonempty ∧ Disjoint (M i) (M (i - 1))) := by
    intro i
    by_cases h1 : Bad i
    · right
      have h2 := (nb1 (i - 1) (by rwa [sub_add_cancel])).1
      have h3 : ¬ Bad (i - 1) := fun h => by have := h.1; omega
      have e1 : M i = {z i} := by simp only [M, h1, ite_true]
      have e2 : M (i - 1) = {y (i - 1)} := by
        simp only [M, h3, ite_false, sub_add_cancel, h1, ite_true]
      rw [e1, e2]
      refine ⟨Finset.singleton_nonempty _, ?_⟩
      rw [Finset.disjoint_singleton]
      have := hy2 (i - 1)
      rw [sub_add_cancel] at this
      exact this.symm
    by_cases h2 : Bad (i + 1)
    · right
      have h3 := nb1 i h2
      have h4 : ¬ Bad (i - 1) := fun h => by have := h.1; omega
      have e1 : M i = {y i} := by simp only [M, h1, h2, ite_true, ite_false]
      have e2 : M (i - 1) = F.erase (y i) := by
        simp only [M, h4, h1, ite_false, sub_add_cancel, show i - 1 + 2 = i + 1 by ring, h2,
          ite_true]
      rw [e1, e2]
      exact ⟨Finset.singleton_nonempty _, by simp⟩
    left
    by_cases h3 : Bad (i + 2)
    · have e1 : M i = F.erase (y (i + 1)) := by simp only [M, h1, h2, h3, ite_true, ite_false]
      rw [e1]
      have := Finset.pred_card_le_card_erase (s := F) (a := y (i + 1))
      omega
    · have e1 : M i = (F.erase (a i)).erase (a (i + 1)) := by
        simp only [M, h1, h2, h3, ite_false]
      rw [e1]; exact card4 i h1
  have M2 : ∀ i, Corner L i → M i = F := by
    intro i hi
    obtain ⟨c1, c2, c3, c4⟩ := hc.corner i hi
    have h1 : ¬ Bad i := fun h => by have := h.1; simp only [a] at this; omega
    have h2 : ¬ Bad (i + 1) := fun h => by have := h.1; simp only [a] at this; omega
    have h3 : ¬ Bad (i + 2) := fun h => c4 ⟨h.1, by have := h.2; rwa [add_assoc] at this⟩
    simp only [M, h1, h2, h3, ite_false]
    rw [Finset.erase_eq_of_notMem, Finset.erase_eq_of_notMem]
    · intro h; have := (Finset.mem_Ico.1 h).1; simp only [a] at this; omega
    · intro h
      have := (Finset.mem_Ico.1 (Finset.mem_erase.1 h).2).1
      simp only [a] at this; omega
  have a0 : above L 0 = 0 := by unfold above; split_ifs <;> omega
  obtain ⟨d, d1, d2, d3⟩ := exists_cyclic (fun j => M (above L j)) (6 * (L - 1)).toNat (by omega)
    (by simp only [Nat.cast_zero, a0]; rw [M2 0 (.inl rfl), hF]; omega)
    (by
      intro j j0 j1
      rw [show ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 by omega]
      rcases above_step (L := L) (j := j) hL (by omega) (by omega) with h | h
      · rw [h]; exact M1 _
      · left; rw [M2 _ h, hF]; omega)
  refine ⟨fun j => d j.toNat, fun j j0 j1 => ?_, fun j j0 j1 => ?_, ?_⟩
  · have h := d1 j.toNat (by omega)
    simp only [Int.toNat_of_nonneg j0] at h
    obtain ⟨h1, h2, h3⟩ := M0 _ _ h
    rw [Finset.mem_Ico] at h1
    exact ⟨h1.1, h1.2, h2, h3⟩
  · have := d2 j.toNat (by omega) (by omega)
    rwa [show j.toNat - 1 = (j - 1).toNat by omega] at this
  · change d (6 * (L - 1) - 1).toNat ≠ d (0 : ℤ).toNat
    rw [show (6 * (L - 1) - 1).toNat = (6 * (L - 1)).toNat - 1 by omega]
    exact d3

/-- A good boundary coloring extends to the surface. -/
theorem colorable {c : V → ℕ} {k : ℕ} (hk : 5 ≤ k) (hc : W.Good c k) :
    ∃ C : W.surface.graph.Coloring (Fin k),
      ∀ (x : W.Vert) i, x.1 = .inl (W.w i) → (C x : ℕ) = c (W.w i) := by
  have hL := W.three
  obtain ⟨d, d1, d2, d3⟩ := W.exists_ring hk hc
  obtain ⟨col, c1, c2, c3⟩ := exists_inner L hL d
  let C : V ⊕ (ℤ × ℤ) → ℕ := Sum.elim c col
  have lt : ∀ p, Hex L p → C (W.pt p) < k := by
    intro p hp
    rcases W.cases hp with ⟨h, e⟩ | ⟨i, _, _, _, e⟩ <;> rw [e]
    · change col p < k
      rcases exists_rim (L - 1).toNat p (by rwa [Int.toNat_of_nonneg (by omega)]) with
        rfl | ⟨m, h1, h2, h3⟩
      · rw [c3]; split_ifs <;> omega
      · obtain ⟨j, j0, j1, rfl⟩ := per_surj (by omega) h3
        rcases eq_or_lt_of_le (show m ≤ L - 1 by omega) with rfl | h4
        · rw [c1 j j0 j1]; exact (d1 j j0 j1).2.1
        · rw [c2 m h1 h4 j j0 j1]; split_ifs <;> omega
    · exact hc.lt i
  have key : ∀ p u, Unit6 u → Hex L p → Hex L (p + u) → Hex (L - 1) p →
      C (W.pt p) ≠ C (W.pt (p + u)) := by
    intro p u hu hp hq h
    rw [W.pt_inner h]
    change col p ≠ _
    rcases W.cases hq with ⟨h', e⟩ | ⟨i, i0, i1, i2, e⟩ <;> rw [e]
    · change col p ≠ col (p + u)
      rcases exists_rim (L - 1).toNat p (by rwa [Int.toNat_of_nonneg (by omega)]) with
          hp0 | ⟨m, h1, h2, h3⟩ <;>
        rcases exists_rim (L - 1).toNat (p + u) (by rwa [Int.toNat_of_nonneg (by omega)]) with
          hq0 | ⟨n, n1, n2, n3⟩
      · rw [hp0, zero_add] at hq0; exact absurd hq0 hu.ne_zero
      · have hn : n = 1 := by
          rw [hp0, zero_add] at n3
          have a := hu.hex
          unfold Rim Hex at *; omega
        subst hn
        obtain ⟨j, j0, j1, j2⟩ := per_surj (by omega) n3
        rw [hp0, c3, ← hp0, ← j2, c2 1 le_rfl (by omega) j j0 j1]
        split_ifs <;> omega
      · have hn : m = 1 := by
          have a := hu.neg.hex
          have : p = -u := eq_neg_of_add_eq_zero_left hq0
          rw [this] at h3
          unfold Rim Hex at *; omega
        subst hn
        obtain ⟨j, j0, j1, j2⟩ := per_surj (by omega) h3
        rw [hq0, c3, ← j2, c2 1 le_rfl (by omega) j j0 j1]
        split_ifs <;> omega
      · have hs := rim_step hu h3 n3
        obtain ⟨i, i0, i1, i2⟩ := per_surj (by omega) h3
        obtain ⟨j, j0, j1, j2⟩ := per_surj (by omega) n3
        have hd : Hex 1 (per n j - per m i) := by
          rw [i2, j2, add_sub_cancel_left]; exact hu.hex
        have hne : per m i ≠ per n j := by
          rw [i2, j2]; intro e; exact hu.ne_zero (left_eq_add.1 e)
        rw [← j2, ← i2]
        clear i2 j2 h3 n3 h h' hq e
        rcases (by omega : m = n ∨ m ≠ n) with rfl | hmn
        · have hij : i ≠ j := fun e => hne (by rw [e])
          have near : i = j + 1 ∨ j = i + 1 ∨ (i = 0 ∧ j = 6 * m - 1) ∨
              (j = 0 ∧ i = 6 * m - 1) := by
            rcases le_total i j with h | h
            · have := per_dist_one (by omega) i0 h j1 hd; omega
            · have hd := hd.neg
              rw [neg_sub] at hd
              have := per_dist_one (by omega) j0 h i1 hd; omega
          rcases eq_or_lt_of_le (show m ≤ L - 1 by omega) with rfl | h4
          · rw [c1 i i0 i1, c1 j j0 j1]
            rcases near with h | h | ⟨h, h'⟩ | ⟨h, h'⟩
            · have := d2 i (by omega) i1
              rw [h, add_sub_cancel_right] at this
              rw [h]; exact this.symm
            · have := d2 j (by omega) j1
              rw [h, add_sub_cancel_right] at this
              rw [h]; exact this
            · rw [h, h']; exact d3.symm
            · rw [h, h']; exact d3
          · rw [c2 m h1 h4 i i0 i1, c2 m h1 h4 j j0 j1]
            omega
        · rcases (by omega : (m < L - 1 ∧ n < L - 1) ∨ (m = L - 1 ∧ n = L - 2) ∨
            (n = L - 1 ∧ m = L - 2)) with ⟨a, b⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [c2 m h1 a i i0 i1, c2 n n1 b j j0 j1]
            split_ifs <;> omega
          · rw [c1 i i0 i1, c2 _ n1 (by omega) j j0 j1, ite_eq_left (by omega)]
            have := (d1 i i0 i1).1
            omega
          · rw [c1 j j0 j1, c2 _ h1 (by omega) i i0 i1, ite_eq_left (by omega)]
            have := (d1 j j0 j1).1
            omega
    · change col p ≠ c (W.w i)
      have hr : Rim (L - 1) p := by
        refine ⟨h, fun h' => ?_⟩
        have h2 := (per_rim i0 i1).2
        rw [i2] at h2
        exact h2 ((h'.add hu.hex).mono (by omega))
      obtain ⟨j, j0, j1, rfl⟩ := per_surj (by omega) hr
      rw [c1 j j0 j1]
      obtain ⟨e1, e2, e3, e4⟩ := d1 j j0 j1
      have hd : Hex 1 (per L i - per (L - 1) j) := by
        rw [i2, add_sub_cancel_left]; exact hu.hex
      rcases above_near hL j0 j1 i0 i1 hd with a | a | ⟨a, b⟩ | ⟨a, b⟩
      · rw [a]; exact e3
      · rw [a]; exact e4
      · rw [b] at e4
        have := W.period 0
        rw [zero_add] at this
        rwa [this, ← a] at e4
      · have h2 := (hc.corner _ a).2.1
        have : W.w i = W.w (above L j - 1) := by
          rcases b with b | ⟨b1, b2⟩
          · rw [b]
          · rw [b1, b2, ← W.period (0 - 1)]; congr 1; ring
        rw [this]; omega
  have proper : ∀ a b, W.Ad a b → C a ≠ C b := by
    rintro _ _ ⟨_, p, u, hf, rfl, rfl, -⟩
    rcases W.cases hf.2.1 with ⟨h, _⟩ | ⟨i, i0, i1, rfl, e⟩
    · exact key p u hf.1 hf.2.1 hf.2.2.1 h
    · rcases W.cases hf.2.2.1 with ⟨h, _⟩ | ⟨j, j0, j1, j2, e'⟩
      · have := key (per L i + u) (-u) hf.1.neg hf.2.2.1 (by
          rw [add_neg_cancel_right]; exact hf.2.1) h
        rw [add_neg_cancel_right] at this
        exact this.symm
      · have hu := hf.eq_dir (by omega) i0 i1 (by rw [← j2]; exact (per_rim j0 j1).2)
        rw [hu, ← per_succ i0 i1, W.pt_per i0 i1, W.pt_per' (by omega) (by omega)]
        exact hc.ne i
  refine ⟨SimpleGraph.Coloring.mk (fun x : W.Vert => ⟨C x.1, ?_⟩) ?_, ?_⟩
  · obtain ⟨p, hp, e⟩ := x.2
    rw [← e]; exact lt p hp
  · intro x y h e
    exact proper _ _ h (congrArg Fin.val e)
  · intro x i h
    change C x.1 = _
    rw [h]; rfl

end Wall
end WidthSurface
