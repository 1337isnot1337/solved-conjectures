import Conjectures.FullStarMatching.ThreeB

/-!
# Three leaves: the exact value (Theorem 4)

For `q = 2` and `m ≥ 100 s ^ 3` the value `E s 2 m` is `s ⌊m² / 4⌋` plus one of two constants that
depend only on `s` and the parity of `m`.
-/

namespace FullStarMatching

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

/-- `C_{s,i}`: the excess over `s ⌊u² / 4⌋` of the largest covered system with triangle-free links
on `s` centers and `u = 100 s ^ 3 + i` other points. -/
def excess (s i : ℕ) : ℤ :=
  (coveredMax s 2 (100 * s ^ 3 + i) : ℤ) - s * ((100 * s ^ 3 + i) ^ 2 / 4 : ℕ)

theorem E_eq_coveredMax {s q m : ℕ} (hs : 1 ≤ s) (hq : 2 ≤ q) (hm : 100 * s ^ 2 ≤ m) :
    E s q m = coveredMax s q m := by
  obtain ⟨h1, T, hT, h2⟩ := coveredMax_spec (s := s) (u := m) hq
  obtain ⟨S, hS, h3⟩ := exists_sys hs hq hm
  refine le_antisymm (h3 ▸ h1 S hS) ?_
  rw [← h2]
  exact T.val_le_E' (by omega) hT (by simp) (by simp)

theorem sq_le_cube (s : ℕ) : 100 * s ^ 2 ≤ 100 * s ^ 3 := by
  rcases Nat.eq_zero_or_pos s with rfl | h
  · simp
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h (by norm_num))

theorem E_two_steps {s : ℕ} (hs : 1 ≤ s) (i k : ℕ) :
    E s 2 (100 * s ^ 3 + i + 2 * k) + s * ((100 * s ^ 3 + i) ^ 2 / 4) =
      E s 2 (100 * s ^ 3 + i) + s * ((100 * s ^ 3 + i + 2 * k) ^ 2 / 4) := by
  induction k with
  | zero => simp
  | succ k ih =>
    set u := 100 * s ^ 3 + i + 2 * k with hu
    have h1 := Sys.E_add_two (m := u) hs (by omega)
    have h2 : (u + 2) ^ 2 / 4 = u ^ 2 / 4 + (u + 1) := by
      rw [show (u + 2) ^ 2 = u ^ 2 + 4 * (u + 1) by ring]; omega
    rw [show 100 * s ^ 3 + i + 2 * (k + 1) = u + 2 by omega, h1, h2,
      mul_add s (u ^ 2 / 4) (u + 1)]
    omega

/-- **Theorem 4**, equation (15). -/
theorem E_two_eq {s m : ℕ} (hs : 1 ≤ s) (hm : 100 * s ^ 3 ≤ m) :
    (E s 2 m : ℤ) = s * (m ^ 2 / 4 : ℕ) + excess s (m % 2) := by
  have hpar : (100 * s ^ 3) % 2 = 0 := by omega
  obtain ⟨k, hk⟩ : ∃ k, m = 100 * s ^ 3 + m % 2 + 2 * k :=
    ⟨(m - 100 * s ^ 3) / 2, by omega⟩
  have h1 := E_two_steps hs (m % 2) k
  rw [← hk] at h1
  rw [excess, ← E_eq_coveredMax hs le_rfl (by have := sq_le_cube s; omega)]
  have h2 : (E s 2 m : ℤ) + s * ((100 * s ^ 3 + m % 2) ^ 2 / 4 : ℕ) =
    E s 2 (100 * s ^ 3 + m % 2) + s * (m ^ 2 / 4 : ℕ) := by exact_mod_cast h1
  linarith

/-- The upper bound for the two constants. -/
theorem excess_le {s : ℕ} (hs : 1 ≤ s) (i : ℕ) : excess s i ≤ 3 * (s : ℤ) ^ 3 := by
  set u := 100 * s ^ 3 + i with hu
  obtain ⟨S, hfree, hval⟩ := exists_sys (q := 2) (m := u) hs le_rfl
    (by have := sq_le_cube s; omega)
  have hS : S.Ext 2 := ⟨hfree, hval⟩
  have h1 : ∑ a, ne (S.G a) ≤ s * (u ^ 2 / 4) := by
    refine (sum_le_sum fun a _ => ?_).trans (b := ∑ _a : Fin s, u ^ 2 / 4) (by simp)
    have := ne_le_turan (Sys.free_G hfree a)
    rwa [Fintype.card_fin, SimpleGraph.turanNumber_two] at this
  have h2 := hS.dbl_le_two hs
  have h3 := S.card_C_le
  have h4 := Sys.choose_three_le s
  have h5 : ((S.dbl + S.C.card : ℕ) : ℝ) ≤ ((3 * s ^ 3 : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ s ^ 3 := by positivity
    push_cast; linarith
  have h6 : S.dbl + S.C.card ≤ 3 * s ^ 3 := by exact_mod_cast h5
  have h7 : E s 2 u ≤ s * (u ^ 2 / 4) + 3 * s ^ 3 := by
    rw [← hval, Sys.val]
    change S.dbl + _ ≤ _ at h6
    have : S.dbl = ∑ x, ne (S.D x) := rfl
    omega
  rw [excess, ← E_eq_coveredMax hs le_rfl (by have := sq_le_cube s; omega), ← hu]
  have h8 : (E s 2 u : ℤ) ≤ s * (u ^ 2 / 4 : ℕ) + 3 * s ^ 3 := by exact_mod_cast h7
  linarith

/-- Three classes of centers. -/
def cls (s : ℕ) (a : Fin s) : Fin 3 :=
  if a.1 < s / 3 then 0 else if a.1 < 2 * (s / 3) then 1 else 2

/-- Balanced bipartite links on the noncenters and all triples across three classes of centers. -/
noncomputable def tripartiteSys (s m : ℕ) : Sys (Fin s) (Fin m) where
  G _ := SimpleGraph.turanGraph m 2
  D _ := ⊥
  C := univ.filter fun e => e.card = 3 ∧ ∀ a ∈ e, ∀ b ∈ e, a ≠ b → cls s a ≠ cls s b
  hC := fun _ he => (mem_filter.1 he).2.1

theorem tripartiteSys_free (s m : ℕ) : (tripartiteSys s m).Free 2 := by
  constructor
  · intro a
    refine ofLabel_cliqueFree _ (Sum.elim (fun c => if cls s c = cls s a + 1 then 0 else 1)
      (fun x => ⟨x % 2, Nat.mod_lt _ (by omega)⟩)) ?_
    rintro (c | x) (d | y) h
    · have h0 : (tripartiteSys s m).relA a (.inl c) (.inl d) := h
      have h1 : ({a, c, d} : Finset (Fin s)) ∈ (tripartiteSys s m).C := by
        simp only [Sys.relA] at h0
        convert h0
      obtain ⟨e1, e2, e3⟩ := Sys.triple_ne (tripartiteSys s m).hC h1
      have h2 := (mem_filter.1 h1).2.2
      have h3 := h2 a (by simp) c (by simp) e1
      have h4 := h2 a (by simp) d (by simp) e2
      have h5 := h2 c (by simp) d (by simp) e3
      simp only [Sum.elim_inl]
      generalize cls s a = i at *
      generalize cls s c = j at *
      generalize cls s d = k at *
      revert i j k; decide
    · exact h.elim
    · exact h.elim
    · intro h'
      exact h (by simpa using h')
  · intro x
    refine ofLabel_cliqueFree _ (Sum.elim (fun _ => 0) (fun _ => 1)) ?_
    rintro (c | x) (d | y) h
    · exact h.elim
    · simp
    · simp
    · exact h.elim

theorem card_tripartite (s m : ℕ) : (s / 3) ^ 3 ≤ (tripartiteSys s m).C.card := by
  set k := s / 3 with hk
  have h3 : 3 * k ≤ s := by omega
  let i0 : Fin k → Fin s := fun i => ⟨i, by omega⟩
  let i1 : Fin k → Fin s := fun i => ⟨k + i, by omega⟩
  let i2 : Fin k → Fin s := fun i => ⟨2 * k + i, by omega⟩
  have c0 : ∀ i, cls s (i0 i) = 0 := fun i => by simp [cls, i0, ← hk]
  have c1 : ∀ i, cls s (i1 i) = 1 := fun i => by
    have : k + i.1 < 2 * k := by omega
    simp [cls, i1, ← hk, this]
  have c2 : ∀ i, cls s (i2 i) = 2 := fun i => by
    have : ¬ 2 * k + i.1 < k := by omega
    simp [cls, i2, ← hk, this]
  have hcard : Fintype.card (Fin k × Fin k × Fin k) = k ^ 3 := by simp; ring
  rw [← hcard, ← card_univ]
  refine card_le_card_of_injOn (fun p => {i0 p.1, i1 p.2.1, i2 p.2.2}) ?_ ?_
  · intro p _
    have n01 : i0 p.1 ≠ i1 p.2.1 := fun h => by have := congrArg (cls s) h; simp [c0, c1] at this
    have n02 : i0 p.1 ≠ i2 p.2.2 := fun h => by have := congrArg (cls s) h; simp [c0, c2] at this
    have n12 : i1 p.2.1 ≠ i2 p.2.2 := fun h => by have := congrArg (cls s) h; simp [c1, c2] at this
    refine mem_filter.2 ⟨mem_univ _, card_eq_three.2 ⟨_, _, _, n01, n02, n12, rfl⟩, ?_⟩
    intro a ha b hb hab
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact absurd rfl hab | (simp only [c0, c1, c2]; decide)
  · intro p _ p' _ h
    have hm : ∀ (j : Fin 3) (a b : Fin s), a ∈ ({i0 p.1, i1 p.2.1, i2 p.2.2} : Finset (Fin s)) →
        b ∈ ({i0 p.1, i1 p.2.1, i2 p.2.2} : Finset (Fin s)) → cls s a = j → cls s b = j → a = b := by
      intro j a b ha hb h1 h2
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | rfl | (simp only [c0, c1, c2] at h1 h2; exact absurd (h1.trans h2.symm) (by decide))
    have h' : ({i0 p.1, i1 p.2.1, i2 p.2.2} : Finset (Fin s)) = {i0 p'.1, i1 p'.2.1, i2 p'.2.2} := h
    have e0 := hm 0 (i0 p.1) (i0 p'.1) (by simp) (by rw [h']; simp) (c0 _) (c0 _)
    have e1 := hm 1 (i1 p.2.1) (i1 p'.2.1) (by simp) (by rw [h']; simp) (c1 _) (c1 _)
    have e2 := hm 2 (i2 p.2.2) (i2 p'.2.2) (by simp) (by rw [h']; simp) (c2 _) (c2 _)
    simp only [i0, i1, i2, Fin.mk.injEq] at e0 e1 e2
    ext <;> omega

/-- The lower bound for the two constants. -/
theorem le_excess {s : ℕ} (i : ℕ) : ((s / 3 : ℕ) : ℤ) ^ 3 ≤ excess s i := by
  set u := 100 * s ^ 3 + i with hu
  have h1 := (coveredMax_spec (s := s) (u := u) le_rfl).1 _ (tripartiteSys_free s u)
  have h2 : (tripartiteSys s u).val = s * (u ^ 2 / 4) + (tripartiteSys s u).C.card := by
    have : ne (⊥ : SimpleGraph (Fin s)) = 0 := by simp [ne]
    rw [Sys.val]
    simp only [tripartiteSys, this, ne_turanGraph, SimpleGraph.turanNumber_two]
    simp
  have h3 := card_tripartite s u
  have h4 : s * (u ^ 2 / 4) + (s / 3) ^ 3 ≤ coveredMax s 2 u := by omega
  rw [excess, ← hu]
  have h5 : (s : ℤ) * (u ^ 2 / 4 : ℕ) + ((s / 3 : ℕ) : ℤ) ^ 3 ≤ coveredMax s 2 u := by
    exact_mod_cast h4
  linarith

end FullStarMatching
