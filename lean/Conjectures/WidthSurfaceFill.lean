import Conjectures.WidthSurfaceBasic
import Conjectures.WidthSurfaceHex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# Filling a one-face boundary walk by a hexagon

A periodic vertex sequence of length `6L` that passes each edge once in each direction, and whose
corners at each vertex form a single cycle, is glued to the perimeter of the hexagon of side `L`.
-/

namespace WidthSurface

open Relation

/-- The boundary walk of a one-face embedding, with `6L` steps. -/
structure Wall (V : Type*) (L : ℤ) where
  w : ℤ → V
  three : 3 ≤ L
  period : ∀ i, w (i + 6 * L) = w i
  symm : ∀ i, ∃ j, w j = w (i + 1) ∧ w (j + 1) = w i
  inj : ∀ {i j}, 0 ≤ i → i < 6 * L → 0 ≤ j → j < 6 * L → w i = w j → w (i + 1) = w (j + 1) → i = j
  irrefl : ∀ i, w i ≠ w (i + 1)
  norev : ∀ i, w i ≠ w (i + 2)
  link : ∀ i j, w i = w j →
    ReflTransGen (fun b a => ∃ k, w k = w i ∧ w (k + 1) = b ∧ w (k - 1) = a) (w (i + 1)) (w (j + 1))

namespace Wall

variable {V : Type*} {L : ℤ} (W : Wall V L)

theorem period_mul (i k : ℤ) : W.w (i + 6 * L * k) = W.w i := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih => rw [← ih, mul_add, mul_one, ← add_assoc, W.period]
  | pred n ih => rw [← ih, mul_sub, mul_one, ← W.period (i + (6 * L * -n - 6 * L))]; congr 1; ring

/-- Every index has a representative in one period. -/
theorem rep (i : ℤ) : ∃ j, 0 ≤ j ∧ j < 6 * L ∧ ∀ t, W.w (i + t) = W.w (j + t) := by
  have h := W.three
  refine ⟨i % (6 * L), Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega), fun t => ?_⟩
  rw [← W.period_mul (i % (6 * L) + t) (i / (6 * L))]
  congr 1
  have := Int.emod_add_mul_ediv i (6 * L)
  omega

open Classical in
/-- The image in the glued surface of a point of the hexagon. -/
noncomputable def pt (p : ℤ × ℤ) : V ⊕ (ℤ × ℤ) :=
  if h : ∃ i, 0 ≤ i ∧ i < 6 * L ∧ per L i = p then .inl (W.w h.choose) else .inr p

theorem pt_per {i : ℤ} (h0 : 0 ≤ i) (h1 : i < 6 * L) : W.pt (per L i) = .inl (W.w i) := by
  have h : ∃ j, 0 ≤ j ∧ j < 6 * L ∧ per L j = per L i := ⟨i, h0, h1, rfl⟩
  rw [pt, dite_eq_left h]
  obtain ⟨h2, h3, h4⟩ := h.choose_spec
  rw [per_inj h2 h3 h0 h1 h4]

theorem pt_per' {i : ℤ} (h0 : 0 ≤ i) (h1 : i ≤ 6 * L) : W.pt (per L i) = .inl (W.w i) := by
  have h := W.three
  rcases eq_or_lt_of_le h1 with rfl | h1
  · rw [per_last L (by omega), W.pt_per le_rfl (by omega)]
    have := W.period 0
    rw [zero_add] at this
    rw [this]
  · exact W.pt_per h0 h1

theorem pt_inner {p : ℤ × ℤ} (h : Hex (L - 1) p) : W.pt p = .inr p := by
  have : ¬ ∃ i, 0 ≤ i ∧ i < 6 * L ∧ per L i = p := by
    rintro ⟨i, h0, h1, rfl⟩
    exact (per_rim h0 h1).2 h
  rw [pt, dite_eq_right this]

theorem cases {p : ℤ × ℤ} (h : Hex L p) :
    (Hex (L - 1) p ∧ W.pt p = .inr p) ∨
      ∃ i, 0 ≤ i ∧ i < 6 * L ∧ per L i = p ∧ W.pt p = .inl (W.w i) := by
  have hL := W.three
  by_cases h' : Hex (L - 1) p
  · exact .inl ⟨h', W.pt_inner h'⟩
  · obtain ⟨i, h0, h1, rfl⟩ := per_surj (by omega) ⟨h, h'⟩
    exact .inr ⟨i, h0, h1, rfl, W.pt_per h0 h1⟩

/-- Equal vertices at lattice distance at most two on the perimeter are equal points. -/
theorem near_le {i j : ℤ} (h0 : 0 ≤ i) (hij : i ≤ j) (h1 : j < 6 * L)
    (hd : Hex 2 (per L j - per L i)) (hw : W.w i = W.w j) : i = j := by
  have hL := W.three
  by_contra hne
  rcases per_dist h0 hij h1 (by omega) hd with h | h
  · rcases (by omega : j = i + 1 ∨ j = i + 2) with rfl | rfl
    · exact W.irrefl _ hw
    · exact W.norev _ hw
  · have hp := W.period i
    rcases (by omega : i + 6 * L = j + 1 ∨ i + 6 * L = j + 2) with e | e
    · rw [e] at hp; exact W.irrefl j (hw.symm.trans hp.symm)
    · rw [e] at hp; exact W.norev j (hw.symm.trans hp.symm)

theorem near {i j : ℤ} (h0 : 0 ≤ i) (h1 : i < 6 * L) (h2 : 0 ≤ j) (h3 : j < 6 * L)
    (hd : Hex 2 (per L j - per L i)) (hw : W.w i = W.w j) : i = j := by
  rcases le_total i j with h | h
  · exact W.near_le h0 h h3 hd hw
  · refine (W.near_le h2 h h1 ?_ hw.symm).symm
    have := hd.neg
    rwa [neg_sub] at this

/-- Points at distance at most two with the same image are equal. -/
theorem pt_near {p q : ℤ × ℤ} (hp : Hex L p) (hq : Hex L q) (hd : Hex 2 (q - p))
    (h : W.pt p = W.pt q) : p = q := by
  rcases W.cases hp with ⟨_, e1⟩ | ⟨i, h0, h1, rfl, e1⟩ <;>
    rcases W.cases hq with ⟨_, e2⟩ | ⟨j, h2, h3, rfl, e2⟩ <;> rw [e1, e2] at h
  · exact Sum.inr_injective h
  · cases h
  · cases h
  · rw [W.near h0 h1 h2 h3 hd (Sum.inl_injective h)]

end Wall

/-- A flag of the hexagon: a point and a unit step with a triangle of the hexagon on its left. -/
def Flag (L : ℤ) (p u : ℤ × ℤ) : Prop :=
  Unit6 u ∧ Hex L p ∧ Hex L (p + u) ∧ Hex L (p + rot u)

theorem Flag.next {L : ℤ} {p u : ℤ × ℤ} (h : Flag L p u) :
    Flag L (p + u) (rot (rot u)) ∧ p + u + rot (rot u) = p + rot u ∧
      p + u + rot (rot (rot u)) = p := by
  have e1 : p + u + rot (rot u) = p + rot u := by rw [rot_rot]; abel
  have e2 : p + u + rot (rot (rot u)) = p := by rw [rot_three]; abel
  exact ⟨⟨h.1.rot.rot, h.2.2.1, e1 ▸ h.2.2.2, e2.symm ▸ h.2.1⟩, e1, e2⟩

/-- A flag along the perimeter follows the positive direction. -/
theorem Flag.eq_dir {L i : ℤ} (hL : 2 ≤ L) (h0 : 0 ≤ i) (h1 : i < 6 * L) {u : ℤ × ℤ}
    (h : Flag L (per L i) u) (hr : ¬ Hex (L - 1) (per L i + u)) : u = dir L i := by
  obtain ⟨hu, _, h2, h3⟩ := h
  rcases per_only h0 h1 hu h2 with rfl | rfl | rfl | rfl
  · rfl
  · refine absurd ?_ hr
    clear h2 h3 hu
    unfold per dir Hex rot
    split_ifs <;> simp only [Prod.mk_add_mk] <;> omega
  · rw [rot_three] at h3
    have h4 := (per_in3 h0 h1).1 (by rwa [sub_eq_add_neg])
    refine absurd ?_ hr
    clear h2 h3 hu
    unfold per dir Hex rot Corner at *
    split_ifs <;> simp only [Prod.mk_add_mk] <;> omega
  · exfalso
    clear hr h2 hu
    unfold per dir Hex rot at *
    split_ifs at h3 <;> simp only [Prod.mk_add_mk, Prod.neg_mk] at h3 <;> omega

theorem flag_dir {L i : ℤ} (h0 : 0 ≤ i) (h1 : i < 6 * L) : Flag L (per L i) (dir L i) := by
  refine ⟨dir_unit L i, (per_rim h0 h1).1, ?_, per_in1 h0 h1⟩
  rw [← per_succ h0 h1]
  rcases (by omega : i + 1 < 6 * L ∨ i + 1 = 6 * L) with h | h
  · exact (per_rim (by omega) h).1
  · rw [h, per_last L (by omega)]
    exact (per_rim le_rfl (by omega)).1

/-- An edge of the hexagon has a triangle on its left unless it is a positive perimeter edge
traversed backwards. -/
theorem flag_or {L : ℤ} (hL : 2 ≤ L) {p u : ℤ × ℤ} (hu : Unit6 u) (hp : Hex L p)
    (hq : Hex L (p + u)) :
    Flag L p u ∨ ∃ i, 0 ≤ i ∧ i < 6 * L ∧ p = per L (i + 1) ∧ p + u = per L i := by
  by_cases h : Hex L (p + rot u)
  · exact .inl ⟨hu, hp, hq, h⟩
  right
  have hr : Rim L (p + u) := by
    refine ⟨hq, fun h' => h ?_⟩
    have := h'.add hu.rot.rot.hex
    rw [rot_rot, sub_add_cancel] at this
    convert this using 1
    abel
  obtain ⟨i, h0, h1, e⟩ := per_surj (by omega) hr
  refine ⟨i, h0, h1, ?_, e.symm⟩
  rw [per_succ h0 h1, e]
  have e3 : p + u + -u = p := by abel
  have hf : Flag L (per L i) (-u) := by
    refine ⟨hu.neg, by rw [e]; exact hq, by rw [e, e3]; exact hp, ?_⟩
    rw [e]
    have e4 : p + u + rot (-u) = p + (u - rot u) := by
      ext <;> simp [rot] <;> ring
    rw [e4]
    obtain ⟨x, y⟩ := p
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Hex, rot] at * <;> omega
  have hn : ¬ Hex (L - 1) (per L i + -u) := by
    rw [e, e3]
    intro h'
    apply h
    have := h'.add hu.rot.hex
    rwa [sub_add_cancel] at this
  rw [← hf.eq_dir hL h0 h1 hn]
  abel

end WidthSurface
