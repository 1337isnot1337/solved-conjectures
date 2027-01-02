import Conjectures.GyarfasNearlyBipartite.Balance
import Conjectures.GyarfasNearlyBipartite.GridSearch
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Nearly bipartite subdivisions of Möbius grids

Five deletions suffice for every nearly bipartite graph obtained from a Möbius grid by replacing
its edges with paths of arbitrary positive lengths.
-/

namespace GyarfasNearlyBipartite

open SimpleGraph Finset

variable {h w : ℕ}

theorem mobiusGrid_adj (hh : 3 ≤ h) {u v : Fin h × Fin w} :
    (mobiusGrid h w).Adj u v ↔
      (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
      (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) ∨
      seamRel u v ∨ seamRel v u := by
  have : u ≠ v ↔ ¬(u.1.val = v.1.val ∧ u.2.val = v.2.val) := by
    rw [ne_eq, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
  simp only [mobiusGrid, SimpleGraph.fromRel_adj, seamRel, this, Fin.ext_iff]
  omega

theorem weight_eq_zero {W : Type*} {σ : W → W → ZMod 2} : ∀ l : List W,
    (∀ x ∈ l, ∀ y ∈ l, σ x y = 0) → Routing.weight σ l = 0
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: l, hl => by
    rw [Routing.weight, hl x (by simp) y (by simp), zero_add]
    exact weight_eq_zero (y :: l) fun a ha b hb =>
      hl a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)

/-- The chosen rows: the first five and the last. -/
def rowOf (h r : ℕ) : ℕ := if r < 5 then r else h - 1

/-- The chosen columns: the first three and the last three. -/
def colOf (w k : ℕ) : ℕ := if k < 3 then k else w - 6 + k

theorem rowOf_lt (hh : 6 ≤ h) {r : ℕ} : rowOf h r < h := by
  unfold rowOf; split_ifs <;> omega

theorem colOf_lt (hw : 6 ≤ w) {k : ℕ} (hk : k < 6) : colOf w k < w := by
  unfold colOf; split_ifs <;> omega

section Coordinates

variable [NeZero h] [NeZero w]

/-- The vertex in row `y` and column `x`. -/
def pt (h w : ℕ) [NeZero h] [NeZero w] (y x : ℕ) : Fin h × Fin w := (Fin.ofNat h y, Fin.ofNat w x)

theorem pt_fst {y : ℕ} (x : ℕ) (hy : y < h) : (pt h w y x).1.val = y := Nat.mod_eq_of_lt hy

theorem pt_snd (y : ℕ) {x : ℕ} (hx : x < w) : (pt h w y x).2.val = x := Nat.mod_eq_of_lt hx

theorem pt_self (u : Fin h × Fin w) : pt h w u.1.val u.2.val = u :=
  Prod.ext (Fin.ext (pt_fst _ u.1.2)) (Fin.ext (pt_snd _ u.2.2))

theorem adj_row (hh : 3 ≤ h) {y x : ℕ} (hx : x + 1 < w) :
    (mobiusGrid h w).Adj (pt h w y x) (pt h w y (x + 1)) := by
  rw [mobiusGrid_adj hh]
  refine Or.inl ⟨rfl, Or.inl ?_⟩
  rw [pt_snd _ (by omega), pt_snd _ hx]

theorem adj_col (hh : 3 ≤ h) {y x : ℕ} (hy : y + 1 < h) :
    (mobiusGrid h w).Adj (pt h w y x) (pt h w (y + 1) x) := by
  rw [mobiusGrid_adj hh]
  refine Or.inr (Or.inl ⟨rfl, Or.inl ?_⟩)
  rw [pt_fst _ (by omega), pt_fst _ hy]

theorem adj_seam (hh : 3 ≤ h) {x x' : ℕ} (hx : x + x' + 1 = w) :
    (mobiusGrid h w).Adj (pt h w 0 x) (pt h w (h - 1) x') := by
  rw [mobiusGrid_adj hh]
  refine Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_⟩))
  · rw [pt_fst _ (by omega)]
  · rw [pt_fst _ (by omega)]; omega
  · rw [pt_snd _ (by omega), pt_snd _ (by omega)]; exact hx

/-- If the labels on the edges sum to zero around every walk of length four, they are differences
of vertex bits up to a constant on the seam. -/
theorem exists_bits (hh : 3 ≤ h) (ℓ : Fin h × Fin w → Fin h × Fin w → ZMod 2)
    (hsymm : ∀ u v, ℓ u v = ℓ v u)
    (hsq : ∀ u v a b, (mobiusGrid h w).Adj u v → (mobiusGrid h w).Adj v a →
      (mobiusGrid h w).Adj a b → (mobiusGrid h w).Adj b u → ℓ u v + ℓ v a + ℓ a b + ℓ b u = 0) :
    ∃ (c : Fin h × Fin w → ZMod 2) (ε : ZMod 2), ∀ u v, (mobiusGrid h w).Adj u v →
      ℓ u v = c u + c v + ε * seamSign u v := by
  let a : ℕ → ℕ → ZMod 2 := fun y x => ℓ (pt h w y x) (pt h w y (x + 1))
  let b : ℕ → ℕ → ZMod 2 := fun y x => ℓ (pt h w y x) (pt h w (y + 1) x)
  let c : ℕ → ℕ → ZMod 2 := fun y x => ∑ j ∈ range x, a 0 j + ∑ i ∈ range y, b i x
  have two : ∀ t : ZMod 2, t + t = 0 := CharTwo.add_self_eq_zero
  have hb : ∀ y x, b y x = c y x + c (y + 1) x := by
    intro y x
    simp only [c, sum_range_succ]
    have : ∀ p q r : ZMod 2, r = p + q + (p + (q + r)) := by decide
    exact this _ _ _
  have hsquare : ∀ y x, y + 1 < h → x + 1 < w →
      a y x + b y (x + 1) + a (y + 1) x + b y x = 0 := by
    intro y x hy hx
    have := hsq _ _ _ _ (adj_row hh (y := y) hx) (adj_col hh (x := x + 1) hy)
      (adj_row hh (y := y + 1) hx).symm (adj_col hh (x := x) hy).symm
    rw [hsymm (pt h w (y + 1) (x + 1)), hsymm (pt h w (y + 1) x) (pt h w y x)] at this
    exact this
  have ha : ∀ y x, y < h → x + 1 < w → a y x = c y x + c y (x + 1) := by
    intro y x hy hx
    induction y with
    | zero =>
      simp only [c, sum_range_succ, range_zero, sum_empty, add_zero]
      have : ∀ p r : ZMod 2, r = p + (p + r) := by decide
      exact this _ _
    | succ y ih =>
      have h1 := hsquare y x hy hx
      rw [ih (by omega), hb, hb] at h1
      have key : ∀ p q r s t : ZMod 2, p + q + (q + s) + t + (p + r) = 0 → t = r + s := by decide
      exact key _ _ _ _ _ h1
  let s : ℕ → ZMod 2 := fun x => ℓ (pt h w 0 x) (pt h w (h - 1) (w - 1 - x))
  have hs : ∀ x, x < w → s x + c 0 x + c (h - 1) (w - 1 - x) =
      s 0 + c 0 0 + c (h - 1) (w - 1 - 0) := by
    intro x
    induction x with
    | zero => intro _; rfl
    | succ x ih =>
      intro hx
      rw [← ih (by omega)]
      obtain ⟨z, hz⟩ : ∃ z, w - 1 - x = z + 1 := ⟨w - 2 - x, by omega⟩
      have hz' : w - 1 - (x + 1) = z := by omega
      have := hsq _ _ _ _ (adj_row hh (y := 0) hx)
        (adj_seam hh (x := x + 1) (x' := z) (by omega))
        (adj_row hh (y := h - 1) (x := z) (by omega))
        (adj_seam hh (x := x) (x' := z + 1) (by omega)).symm
      rw [hsymm (pt h w (h - 1) (z + 1))] at this
      have h1 : a 0 x + s (x + 1) + a (h - 1) z + s x = 0 := by
        simp only [s, hz, hz']; exact this
      rw [ha 0 x (by omega) hx, ha (h - 1) z (by omega) (by omega)] at h1
      rw [hz, hz']
      have key : ∀ p q r t m n : ZMod 2, p + q + m + (r + t) + n = 0 → m + q + r = n + p + t := by
        decide
      exact key _ _ _ _ _ _ h1
  refine ⟨fun u => c u.1.val u.2.val, s 0 + c 0 0 + c (h - 1) (w - 1 - 0), ?_⟩
  have hrow : ∀ u v : Fin h × Fin w, u.1 = v.1 → u.2.val + 1 = v.2.val →
      ℓ u v = c u.1.val u.2.val + c v.1.val v.2.val := by
    intro u v h1 h2
    have := ha u.1.val u.2.val u.1.2 (by omega)
    rw [← h1]
    simp only [a] at this
    rwa [pt_self, h2, show u.1.val = v.1.val by rw [h1], pt_self, ← h1] at this
  have hcol : ∀ u v : Fin h × Fin w, u.2 = v.2 → u.1.val + 1 = v.1.val →
      ℓ u v = c u.1.val u.2.val + c v.1.val v.2.val := by
    intro u v h1 h2
    have := hb u.1.val u.2.val
    rw [← h1]
    simp only [b] at this
    rwa [pt_self, h2, show u.2.val = v.2.val by rw [h1], pt_self, ← h1] at this
  have hseam : ∀ u v : Fin h × Fin w, seamRel u v →
      ℓ u v = c u.1.val u.2.val + c v.1.val v.2.val + (s 0 + c 0 0 + c (h - 1) (w - 1 - 0)) := by
    intro u v ⟨h1, h2, h3⟩
    rw [← hs u.2.val u.2.2]
    have e1 : w - 1 - u.2.val = v.2.val := by omega
    have e2 : h - 1 = v.1.val := by omega
    have : s u.2.val = ℓ u v := by
      simp only [s]
      rw [e1, e2, pt_self, ← h1, pt_self]
    rw [this, e1, e2, h1]
    have key : ∀ p q r : ZMod 2, p = q + r + (p + q + r) := by decide
    exact key _ _ _
  have hno : ∀ u v : Fin h × Fin w, (u.1 = v.1 ∨ (u.2 = v.2 ∧
      (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val))) → seamSign u v = 0 := by
    intro u v huv
    refine ite_eq_right ?_
    simp only [Fin.ext_iff] at huv
    simp only [seamRel]
    omega
  intro u v huv
  beta_reduce
  rw [mobiusGrid_adj hh] at huv
  rcases huv with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | h1 | h1
  · rw [hno u v (Or.inl h1), mul_zero, add_zero, hrow u v h1 h2]
  · rw [hno u v (Or.inl h1), mul_zero, add_zero, hsymm, hrow v u h1.symm h2, add_comm]
  · rw [hno u v (Or.inr ⟨h1, Or.inl h2⟩), mul_zero, add_zero, hcol u v h1 h2]
  · rw [hno u v (Or.inr ⟨h1, Or.inr h2⟩), mul_zero, add_zero, hsymm, hcol v u h1.symm h2, add_comm]
  · rw [show seamSign u v = 1 from ite_eq_left (Or.inl h1), mul_one, hseam u v h1]
  · rw [show seamSign u v = 1 from ite_eq_left (Or.inr h1), mul_one, hsymm, hseam v u h1,
      add_comm (c v.1.val v.2.val)]

/-! ### The six-by-six grid inside a larger one -/

theorem exists_row_path (hh : 3 ≤ h) {y : ℕ} (hy : y < h) (a : ℕ) : ∀ k, a + k < w →
    ∃ p : (mobiusGrid h w).Walk (pt h w y a) (pt h w y (a + k)), p.IsPath ∧
      ∀ z ∈ p.support, z.1.val = y ∧ a ≤ z.2.val ∧ z.2.val ≤ a + k := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨.nil, .nil, fun z hz => ?_⟩
    rw [Walk.support_nil, List.mem_singleton] at hz
    rw [hz, pt_fst _ hy, pt_snd _ (by omega)]
    omega
  | succ k ih =>
    intro hk
    obtain ⟨p, hp, hps⟩ := ih (by omega)
    have hadj := adj_row hh (y := y) (x := a + k) hk
    refine ⟨p.append (.cons hadj .nil), isPath_append_of hp ?_ ?_, ?_⟩
    · simp [Walk.cons_isPath_iff, hadj.ne]
    · intro x hx hx'
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx'
      rcases hx' with h' | rfl
      · exact h'
      · have := hps _ hx
        rw [pt_snd _ (show a + k + 1 < w from hk)] at this
        omega
    · intro z hz
      rw [Walk.mem_support_append_iff] at hz
      rcases hz with hz | hz
      · have := hps z hz; omega
      · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        rcases hz with rfl | rfl
        · rw [pt_fst _ hy, pt_snd _ (by omega)]; omega
        · rw [pt_fst _ hy, pt_snd _ (show a + k + 1 < w from hk)]; omega

theorem exists_col_path (hh : 3 ≤ h) {x : ℕ} (hx : x < w) (a : ℕ) : ∀ k, a + k < h →
    ∃ p : (mobiusGrid h w).Walk (pt h w a x) (pt h w (a + k) x), p.IsPath ∧
      ∀ z ∈ p.support, z.2.val = x ∧ a ≤ z.1.val ∧ z.1.val ≤ a + k := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨.nil, .nil, fun z hz => ?_⟩
    rw [Walk.support_nil, List.mem_singleton] at hz
    rw [hz, pt_snd _ hx, pt_fst _ (by omega)]
    omega
  | succ k ih =>
    intro hk
    obtain ⟨p, hp, hps⟩ := ih (by omega)
    have hadj := adj_col (h := h) (w := w) hh (x := x) (y := a + k) hk
    refine ⟨p.append (.cons hadj .nil), isPath_append_of hp ?_ ?_, ?_⟩
    · simp [Walk.cons_isPath_iff, hadj.ne]
    · intro z hz hz'
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz'
      rcases hz' with h' | rfl
      · exact h'
      · have := hps _ hz
        rw [pt_fst _ (show a + k + 1 < h from hk)] at this
        omega
    · intro z hz
      rw [Walk.mem_support_append_iff] at hz
      rcases hz with hz | hz
      · have := hps z hz; omega
      · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        rcases hz with rfl | rfl
        · rw [pt_snd _ hx, pt_fst _ (by omega)]; omega
        · rw [pt_snd _ hx, pt_fst _ (show a + k + 1 < h from hk)]; omega

/-- The vertex of the large grid representing a vertex of the six-by-six grid. -/
def big (h w : ℕ) [NeZero h] [NeZero w] (u : Fin 6 × Fin 6) : Fin h × Fin w :=
  pt h w (rowOf h u.1.val) (colOf w u.2.val)

theorem big_fst (hh : 6 ≤ h) (u : Fin 6 × Fin 6) : (big h w u).1.val = rowOf h u.1.val :=
  pt_fst _ (rowOf_lt hh)

theorem big_snd (hw : 6 ≤ w) (u : Fin 6 × Fin 6) : (big h w u).2.val = colOf w u.2.val :=
  pt_snd _ (colOf_lt hw u.2.2)

theorem big_injective (hh : 6 ≤ h) (hw : 6 ≤ w) : Function.Injective (big h w) := by
  intro u v huv
  have h1 := big_fst (w := w) hh u
  have h2 := big_snd (h := h) hw u
  rw [huv, big_fst hh] at h1
  rw [huv, big_snd hw] at h2
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · unfold rowOf at h1; split_ifs at h1 <;> omega
  · unfold colOf at h2; split_ifs at h2 <;> omega

/-- The vertices that a path between the representatives of `u` and `v` may use. -/
def Region (u v : Fin 6 × Fin 6) (z : Fin h × Fin w) : Prop :=
  (u.1 = v.1 ∧ z.1.val = rowOf h u.1.val ∧
    ((colOf w u.2.val ≤ z.2.val ∧ z.2.val ≤ colOf w v.2.val ∧ u.2.val + 1 = v.2.val) ∨
      (colOf w v.2.val ≤ z.2.val ∧ z.2.val ≤ colOf w u.2.val ∧ v.2.val + 1 = u.2.val))) ∨
  (u.2 = v.2 ∧ z.2.val = colOf w u.2.val ∧
    ((rowOf h u.1.val ≤ z.1.val ∧ z.1.val ≤ rowOf h v.1.val ∧ u.1.val + 1 = v.1.val) ∨
      (rowOf h v.1.val ≤ z.1.val ∧ z.1.val ≤ rowOf h u.1.val ∧ v.1.val + 1 = u.1.val))) ∨
  ((seamRel u v ∨ seamRel v u) ∧ (z = big h w u ∨ z = big h w v))

theorem region_symm {u v : Fin 6 × Fin 6} {z : Fin h × Fin w} (hz : Region u v z) :
    Region v u z := by
  rcases hz with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h1 ▸ h2, h3.symm⟩
  · exact Or.inr (Or.inl ⟨h1.symm, h1 ▸ h2, h3.symm⟩)
  · exact Or.inr (Or.inr ⟨h1.symm, h2.symm⟩)

theorem seam_big (hh : 6 ≤ h) (hw : 6 ≤ w) {u v : Fin 6 × Fin 6} :
    seamRel (big h w u) (big h w v) ↔ seamRel u v := by
  have hu := u.1.2
  have hv := v.1.2
  have hu' := u.2.2
  have hv' := v.2.2
  simp only [seamRel, big_fst hh, big_snd hw, rowOf, colOf]
  split_ifs <;> omega

theorem exists_region_path (hh : 6 ≤ h) (hw : 6 ≤ w) {u v : Fin 6 × Fin 6}
    (huv : (mobiusGrid 6 6).Adj u v) :
    ∃ p : (mobiusGrid h w).Walk (big h w u) (big h w v), p.IsPath ∧
      (∀ z ∈ p.support, Region u v z) ∧ Routing.weight seamSign p.support = seamSign u v := by
  have hrow : ∀ u v : Fin 6 × Fin 6, u.1 = v.1 → u.2.val + 1 = v.2.val →
      ∃ p : (mobiusGrid h w).Walk (big h w u) (big h w v), p.IsPath ∧
      (∀ z ∈ p.support, Region u v z) := by
    intro u v h1 h2
    have hle : colOf w u.2.val ≤ colOf w v.2.val := by
      unfold colOf; split_ifs <;> omega
    have hex := exists_row_path (h := h) (w := w) (by omega) (rowOf_lt hh (r := u.1.val))
      (colOf w u.2.val) (colOf w v.2.val - colOf w u.2.val)
      (by have := colOf_lt hw v.2.2; omega)
    have e : pt h w (rowOf h u.1.val) (colOf w u.2.val + (colOf w v.2.val - colOf w u.2.val)) =
        big h w v := by
      rw [Nat.add_sub_cancel' hle, h1]; rfl
    rw [e] at hex
    obtain ⟨p, hp, hps⟩ := hex
    refine ⟨p, hp, fun z hz => ?_⟩
    have := hps z hz
    exact Or.inl ⟨h1, this.1, Or.inl ⟨this.2.1, by omega, h2⟩⟩
  have hcol : ∀ u v : Fin 6 × Fin 6, u.2 = v.2 → u.1.val + 1 = v.1.val →
      ∃ p : (mobiusGrid h w).Walk (big h w u) (big h w v), p.IsPath ∧
      (∀ z ∈ p.support, Region u v z) := by
    intro u v h1 h2
    have hle : rowOf h u.1.val ≤ rowOf h v.1.val := by
      unfold rowOf; split_ifs <;> omega
    have hex := exists_col_path (h := h) (w := w) (by omega) (colOf_lt hw u.2.2)
      (rowOf h u.1.val) (rowOf h v.1.val - rowOf h u.1.val)
      (by have := rowOf_lt hh (r := v.1.val); omega)
    have e : pt h w (rowOf h u.1.val + (rowOf h v.1.val - rowOf h u.1.val)) (colOf w u.2.val) =
        big h w v := by
      rw [Nat.add_sub_cancel' hle, h1]; rfl
    rw [e] at hex
    obtain ⟨p, hp, hps⟩ := hex
    refine ⟨p, hp, fun z hz => ?_⟩
    have := hps z hz
    exact Or.inr (Or.inl ⟨h1, this.1, Or.inl ⟨this.2.1, by omega, h2⟩⟩)
  have hrev : ∀ u v : Fin 6 × Fin 6, (∃ p : (mobiusGrid h w).Walk (big h w u) (big h w v),
      p.IsPath ∧ (∀ z ∈ p.support, Region u v z)) →
      ∃ p : (mobiusGrid h w).Walk (big h w v) (big h w u), p.IsPath ∧
      (∀ z ∈ p.support, Region v u z) := by
    rintro u v ⟨p, hp, hps⟩
    exact ⟨p.reverse, hp.reverse, fun z hz => region_symm (hps z (by simpa using hz))⟩
  by_cases hs : seamRel u v ∨ seamRel v u
  · have hadj : (mobiusGrid h w).Adj (big h w u) (big h w v) := by
      rw [mobiusGrid_adj (by omega), seam_big hh hw, seam_big hh hw]
      exact Or.inr (Or.inr hs)
    refine ⟨.cons hadj .nil, by simp [Walk.cons_isPath_iff, hadj.ne], ?_, ?_⟩
    · intro z hz
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz
      exact Or.inr (Or.inr ⟨hs, hz⟩)
    · simp only [Walk.support_cons, Walk.support_nil, Routing.weight, add_zero, seamSign,
        seam_big hh hw]
  · have hp : ∃ p : (mobiusGrid h w).Walk (big h w u) (big h w v), p.IsPath ∧
        (∀ z ∈ p.support, Region u v z) := by
      rw [mobiusGrid_adj (by omega)] at huv
      rcases huv with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | h1 | h1
      · exact hrow u v h1 h2
      · exact hrev _ _ (hrow v u h1.symm h2)
      · exact hcol u v h1 h2
      · exact hrev _ _ (hcol v u h1.symm h2)
      · exact absurd (Or.inl h1) hs
      · exact absurd (Or.inr h1) hs
    obtain ⟨p, hp, hps⟩ := hp
    refine ⟨p, hp, hps, ?_⟩
    rw [show seamSign u v = 0 from ite_eq_right hs]
    refine weight_eq_zero _ fun x hx y hy => ?_
    -- The path stays in one row, or its rows are between two consecutive chosen ones.
    have key : ∀ x y : Fin h × Fin w, Region u v x → Region u v y → ¬seamRel x y := by
      intro x y hx hy ⟨q1, q2, q3⟩
      have hu := u.1.2
      have hv := v.1.2
      rcases hx with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2⟩
      · rcases hy with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2⟩
        · omega
        · rw [Fin.ext_iff] at a1; omega
        · exact hs b1
      · rcases hy with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2⟩
        · rw [Fin.ext_iff] at b1; omega
        · unfold rowOf at a3 b3
          split_ifs at a3 b3 <;> omega
        · exact hs b1
      · exact hs a1
    exact ite_eq_right (by
      rintro (h' | h')
      · exact key x y (hps x hx) (hps y hy) h'
      · exact key y x (hps y hy) (hps x hx) h')

/-- A vertex in a region that is not a chosen one lies in one of the two long gaps, which determines
the edge. -/
theorem region_cases (hh : 6 ≤ h) (hw : 6 ≤ w) {u v : Fin 6 × Fin 6} {z : Fin h × Fin w}
    (hz : Region u v z) (hb : ¬∃ t, z = big h w t) :
    (∃ r : Fin 6, z.1.val = rowOf h r.val ∧ 2 < z.2.val ∧ z.2.val < w - 3 ∧
      s(u, v) = s((r, 2), (r, 3))) ∨
    (∃ k : Fin 6, z.2.val = colOf w k.val ∧ 4 < z.1.val ∧ z.1.val < h - 1 ∧
      s(u, v) = s((4, k), (5, k))) := by
  have hne : ∀ r k : Fin 6, ¬(z.1.val = rowOf h r.val ∧ z.2.val = colOf w k.val) := by
    rintro r k ⟨h1, h2⟩
    exact hb ⟨(r, k), Prod.ext (Fin.ext (h1.trans (big_fst hh (r, k)).symm))
      (Fin.ext (h2.trans (big_snd hw (r, k)).symm))⟩
  have hR : ∀ u v : Fin 6 × Fin 6, u.1 = v.1 → z.1.val = rowOf h u.1.val →
      colOf w u.2.val ≤ z.2.val → z.2.val ≤ colOf w v.2.val → u.2.val + 1 = v.2.val →
      2 < z.2.val ∧ z.2.val < w - 3 ∧ u = (u.1, 2) ∧ v = (u.1, 3) := by
    intro u v h1 h2 h3 h4 h5
    have n1 := hne u.1 u.2
    have n2 := hne u.1 v.2
    have hv := v.2.2
    have h6 : u.2.val = 2 ∧ 2 < z.2.val ∧ z.2.val < w - 3 := by
      unfold colOf at *
      split_ifs at * <;> omega
    exact ⟨h6.2.1, h6.2.2, Prod.ext rfl (Fin.ext h6.1), Prod.ext h1.symm (Fin.ext (by
      change v.2.val = 3; omega))⟩
  have hC : ∀ u v : Fin 6 × Fin 6, u.2 = v.2 → z.2.val = colOf w u.2.val →
      rowOf h u.1.val ≤ z.1.val → z.1.val ≤ rowOf h v.1.val → u.1.val + 1 = v.1.val →
      4 < z.1.val ∧ z.1.val < h - 1 ∧ u = (4, u.2) ∧ v = (5, u.2) := by
    intro u v h1 h2 h3 h4 h5
    have n1 := hne u.1 u.2
    have n2 := hne v.1 u.2
    have hv := v.1.2
    have h6 : u.1.val = 4 ∧ 4 < z.1.val ∧ z.1.val < h - 1 := by
      unfold rowOf at *
      split_ifs at * <;> omega
    exact ⟨h6.2.1, h6.2.2, Prod.ext (Fin.ext h6.1) rfl, Prod.ext (Fin.ext (by
      change v.1.val = 5; omega)) h1.symm⟩
  rcases hz with ⟨h1, h2, ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩⟩ | ⟨h1, h2, ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩⟩ |
    ⟨-, h2 | h2⟩
  · obtain ⟨a, b, e1, e2⟩ := hR u v h1 h2 h3 h4 h5
    exact Or.inl ⟨u.1, h2, a, b, by rw [← e1, ← e2]⟩
  · obtain ⟨a, b, e1, e2⟩ := hR v u h1.symm (h1 ▸ h2) h3 h4 h5
    exact Or.inl ⟨v.1, h1 ▸ h2, a, b, by rw [← e1, ← e2, Sym2.eq_swap]⟩
  · obtain ⟨a, b, e1, e2⟩ := hC u v h1 h2 h3 h4 h5
    exact Or.inr ⟨u.2, h2, a, b, by rw [← e1, ← e2]⟩
  · obtain ⟨a, b, e1, e2⟩ := hC v u h1.symm (h1 ▸ h2) h3 h4 h5
    exact Or.inr ⟨v.2, h1 ▸ h2, a, b, by rw [← e1, ← e2, Sym2.eq_swap]⟩
  · exact absurd ⟨u, h2⟩ hb
  · exact absurd ⟨v, h2⟩ hb

theorem region_branch (hh : 6 ≤ h) (hw : 6 ≤ w) {u v t : Fin 6 × Fin 6}
    (ht : Region u v (big h w t)) : t = u ∨ t = v := by
  have h1 := big_fst (w := w) hh t
  have h2 := big_snd (h := h) hw t
  have b1 := t.1.2
  have b2 := t.2.2
  have b3 := u.1.2
  have b4 := u.2.2
  have b5 := v.1.2
  have b6 := v.2.2
  have key : (t.1.val = u.1.val ∧ t.2.val = u.2.val) ∨ (t.1.val = v.1.val ∧ t.2.val = v.2.val) →
      t = u ∨ t = v := by
    rintro (⟨a, b⟩ | ⟨a, b⟩)
    · exact Or.inl (Prod.ext (Fin.ext a) (Fin.ext b))
    · exact Or.inr (Prod.ext (Fin.ext a) (Fin.ext b))
  rcases ht with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ | ⟨-, h3 | h3⟩
  · rw [Fin.ext_iff] at h3
    rw [h1] at h4
    rw [h2] at h5
    apply key
    have e : t.1.val = u.1.val := by unfold rowOf at h4; split_ifs at h4 <;> omega
    unfold colOf at h5
    split_ifs at h5 <;> omega
  · rw [Fin.ext_iff] at h3
    rw [h2] at h4
    rw [h1] at h5
    apply key
    have e : t.2.val = u.2.val := by unfold colOf at h4; split_ifs at h4 <;> omega
    unfold rowOf at h5
    split_ifs at h5 <;> omega
  · exact Or.inl (big_injective hh hw h3)
  · exact Or.inr (big_injective hh hw h3)

/-- The six-by-six grid inside a larger grid. -/
noncomputable def gridRouting (hh : 6 ≤ h) (hw : 6 ≤ w) :
    Routing (mobiusGrid 6 6) (mobiusGrid h w) where
  branch := big h w
  branch_injective := big_injective hh hw
  path huv := (exists_region_path hh hw huv).choose
  isPath huv := (exists_region_path hh hw huv).choose_spec.1
  branch_mem huv t ht :=
    region_branch hh hw ((exists_region_path hh hw huv).choose_spec.2.1 _ ht)
  disjoint h1 h2 hne z hz hz' := by
    by_contra hb
    have c1 := region_cases hh hw ((exists_region_path hh hw h1).choose_spec.2.1 _ hz) hb
    have c2 := region_cases hh hw ((exists_region_path hh hw h2).choose_spec.2.1 _ hz') hb
    rcases c1 with ⟨r, a1, a2, a3, a4⟩ | ⟨r, a1, a2, a3, a4⟩ <;>
    rcases c2 with ⟨r', b1, b2, b3, b4⟩ | ⟨r', b1, b2, b3, b4⟩
    · have hr : r.val = r'.val := by
        have := r.2
        have := r'.2
        rw [a1] at b1; unfold rowOf at b1; split_ifs at b1 <;> omega
      exact hne (by rw [a4, b4, Fin.ext hr])
    · have := r.2
      rw [a1] at b2 b3; unfold rowOf at b2 b3; split_ifs at b2 b3 <;> omega
    · have := r'.2
      rw [b1] at a2 a3; unfold rowOf at a2 a3; split_ifs at a2 a3 <;> omega
    · have hr : r.val = r'.val := by
        have := r.2
        have := r'.2
        rw [a1] at b1; unfold colOf at b1; split_ifs at b1 <;> omega
      exact hne (by rw [a4, b4, Fin.ext hr])

end Coordinates

/-! ### The totally odd subdivision -/

theorem getD_mem {α : Type*} {d : α} : ∀ (l : List α) (i : ℕ), i < l.length → l.getD i d ∈ l
  | [], _, h => by simp at h
  | a :: _, 0, _ => by simp
  | a :: l, i + 1, h => by
    have := getD_mem (d := d) l i (by simpa using h)
    simpa using Or.inr this

theorem vertex_numbers : ∀ ps ∈ gridPaths, ps.length = 6 ∧
    ∀ l ∈ ps, l ≠ [] ∧ ∀ x ∈ l, x < 36 := by decide +kernel

theorem seamSign_vertex : ∀ a < 36, ∀ b < 36, seamSign (vertex a) (vertex b) =
    if (Nat.beq (a + b) 35 && (Nat.ble a 5 || Nat.ble b 5)) = true then 1 else 0 := by
  decide +kernel

theorem weight_vertex : ∀ l : List ℕ, (∀ x ∈ l, x < 36) →
    Routing.weight seamSign (l.map vertex) = if listParity l = true then 1 else 0
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: l, hl => by
    have h1 := weight_vertex (b :: l) fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have h2 := seamSign_vertex a (hl a (by simp)) b (hl b (by simp))
    rw [List.map_cons, List.map_cons, Routing.weight, ← List.map_cons, h1, h2, listParity]
    have key : ∀ s t : Bool, (if s = true then (1 : ZMod 2) else 0) + (if t = true then 1 else 0) =
        if (s ^^ t) = true then 1 else 0 := by decide
    exact key _ _

/-- Every switching of the canonical signature contains a totally odd subdivision. -/
theorem hasTotallyOddK4_of_bits {V : Type*} {G : SimpleGraph V} (R : Routing (mobiusGrid 6 6) G)
    (c : Fin 6 × Fin 6 → ZMod 2)
    (hc : ∀ {u v} (h : (mobiusGrid 6 6).Adj u v),
      ((R.path h).length : ZMod 2) = c u + c v + seamSign u v) : HasTotallyOddK4 G := by
  obtain ⟨k, hk, hodd⟩ := exists_entry fun n => decide (c (vertex n) = 1)
  obtain ⟨v1, v2, v3⟩ := entryValid k hk
  have hlen : gridPaths.length = 68 := by decide +kernel
  have hmem : gridPaths.getD k [] ∈ gridPaths := by
    exact getD_mem _ _ (by omega)
  obtain ⟨n1, n2⟩ := vertex_numbers _ hmem
  have hex : ∀ i j : Fin 4, ∃ p : (mobiusGrid 6 6).Walk (gridBranch k i) (gridBranch k j),
      i < j → p.support = gridPath k i j := by
    intro i j
    by_cases hij : i < j
    · obtain ⟨p, hp⟩ := exists_walk_of_list _ _ _ (v2 i j hij).1 (v2 i j hij).2.1
        (v2 i j hij).2.2.2.1
      exact ⟨p, fun _ => hp⟩
    · have hconn : ∀ i : Fin 4, (mobiusGrid 6 6).Reachable (gridBranch k 0) (gridBranch k i) := by
        intro i
        by_cases hi : i = 0
        · subst hi; exact Reachable.refl _
        · have hi := Fin.pos_of_ne_zero hi
          obtain ⟨p, -⟩ := exists_walk_of_list _ _ _ (v2 0 i hi).1 (v2 0 i hi).2.1
            (v2 0 i hi).2.2.2.1
          exact ⟨p⟩
      obtain ⟨p⟩ := (hconn i).symm.trans (hconn j)
      exact ⟨p, fun h => absurd h hij⟩
  choose p hp using hex
  refine R.hasTotallyOddK4 (gridBranch k) (fun i j hij => by
    by_contra hne; exact v1 i j hne hij) p fun i j hij => ⟨?_, ?_, ?_, ?_⟩
  · rw [Walk.isPath_def, hp i j hij]; exact (v2 i j hij).2.2.1
  · rw [← ZMod.natCast_eq_one_iff_odd, R.length_lift hc, hp i j hij]
    have hidx : pathIndex i j < 6 := by
      have : ∀ i j : Fin 4, i < j → pathIndex i j < 6 := by decide
      exact this i j hij
    set l := (gridPaths.getD k []).getD (pathIndex i j) [] with hl
    have hlm : l ∈ gridPaths.getD k [] := by
      exact getD_mem _ _ (by omega)
    obtain ⟨m1, m2⟩ := n2 l hlm
    have e1 := (v2 i j hij).1
    have e2 := (v2 i j hij).2.1
    change Routing.weight seamSign (l.map vertex) |> fun t => c _ + c _ + t = 1
    change (l.map vertex).head? = _ at e1
    change (l.map vertex).getLast? = _ at e2
    rw [weight_vertex l m2]
    cases hcase : l with
    | nil => exact absurd hcase m1
    | cons a l' =>
      have hq := hodd a l' (hcase ▸ hlm)
      rw [hcase] at e1 e2
      have f1 : vertex a = gridBranch k i := by simpa using e1
      have f2 : vertex (l'.getLastD a) = gridBranch k j := by
        rw [List.getLast?_map, List.getLast?_cons] at e2
        have h3 := Option.some.inj e2
        rw [← h3, List.getLastD_eq_getLast?]
      rw [f1, f2] at hq
      generalize listParity (a :: l') = t at hq
      have key : ∀ (x y : ZMod 2) (t : Bool), (decide (x = 1) ^^ decide (y = 1) ^^ t) = true →
          x + y + (if t = true then 1 else 0) = 1 := by decide
      exact key _ _ _ hq
  · intro m hm
    rw [hp i j hij] at hm
    exact (v2 i j hij).2.2.2.2 m hm
  · intro k' l hkl hne x hx hx'
    rw [hp i j hij] at hx
    rw [hp k' l hkl] at hx'
    exact v3 i j k' l hij hkl hne x hx hx'

/-- **Nearly bipartite subdivisions of Möbius grids.** If a subdivision of the grid with `h` rows
and `w` columns, with its first row joined to its last row in reversed order, is nearly bipartite,
then deleting at most five vertices makes it bipartite. -/
theorem mobiusGrid_subdivision {V : Type*} {G : SimpleGraph V} (hh : 3 ≤ h) (hw : 3 ≤ w)
    (S : Subdivision (mobiusGrid h w) G) (hG : NearlyBipartite G) : DeletableTo G 5 := by
  classical
  have : NeZero h := ⟨by omega⟩
  have : NeZero w := ⟨by omega⟩
  let ℓ : Fin h × Fin w → Fin h × Fin w → ZMod 2 := fun u v =>
    if huv : (mobiusGrid h w).Adj u v then ((S.path huv).length : ZMod 2) else 0
  have hℓ : ∀ {u v} (huv : (mobiusGrid h w).Adj u v), ℓ u v = ((S.path huv).length : ZMod 2) :=
    fun huv => by simp only [ℓ, huv, dite_true]
  have hsymm : ∀ u v, ℓ u v = ℓ v u := by
    intro u v
    by_cases huv : (mobiusGrid h w).Adj u v
    · rw [hℓ huv, hℓ huv.symm, S.path_symm, Walk.length_reverse]
    · have hvu : ¬(mobiusGrid h w).Adj v u := fun h => huv h.symm
      simp only [ℓ, huv, hvu, dite_false]
  by_cases hsq : ∀ u v a b, (mobiusGrid h w).Adj u v → (mobiusGrid h w).Adj v a →
      (mobiusGrid h w).Adj a b → (mobiusGrid h w).Adj b u → ℓ u v + ℓ v a + ℓ a b + ℓ b u = 0
  swap
  · push Not at hsq
    obtain ⟨u, v, a, b, h1, h2, h3, h4, hne⟩ := hsq
    let p : (mobiusGrid h w).Walk u u := .cons h1 (.cons h2 (.cons h3 (.cons h4 .nil)))
    have hodd : Odd (S.lift p).length := by
      rw [← ZMod.natCast_eq_one_iff_odd]
      have key : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
      refine key _ ?_
      rw [hℓ h1, hℓ h2, hℓ h3, hℓ h4] at hne
      simpa [p, Routing.lift, add_assoc] using hne
    obtain ⟨D, hD, hb⟩ := S.deletableTo_of_odd hG p hodd
    exact ⟨D, hD.trans (by simp [p]), hb⟩
  obtain ⟨c, ε, hc⟩ := exists_bits hh ℓ hsymm hsq
  have hε : ε = 0 ∨ ε = 1 := by
    have : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    exact this ε
  rcases hε with rfl | rfl
  · refine S.deletableTo ∅ (by simp) c fun {u v} huv _ _ => ?_
    rw [← hℓ huv, hc u v huv, zero_mul, add_zero]
  by_cases hw5 : w ≤ 5
  · refine S.deletableTo (univ.image fun x : Fin w => ((0 : Fin h), x))
      (card_image_le.trans (by simpa using hw5)) c fun {u v} huv hu hv => ?_
    have hrow : ∀ u : Fin h × Fin w, u ∉ univ.image (fun x : Fin w => ((0 : Fin h), x)) →
        u.1.val ≠ 0 := by
      intro u hu h0
      exact hu (mem_image.2 ⟨u.2, mem_univ _, Prod.ext (Fin.ext (by simp [h0])) rfl⟩)
    have hu := hrow u hu
    have hv := hrow v hv
    rw [← hℓ huv, hc u v huv, show seamSign u v = 0 from ite_eq_right (by
      simp only [seamRel]; omega), mul_zero, add_zero]
  by_cases hh5 : h ≤ 5
  · let m : Fin w := ⟨w / 2, by omega⟩
    refine S.deletableTo (univ.image fun y : Fin h => (y, m))
      (card_image_le.trans (by simpa using hh5))
      (fun u => c u + if u.2.val < w / 2 then 1 else 0) fun {u v} huv hu hv => ?_
    have hcol : ∀ u : Fin h × Fin w, u ∉ univ.image (fun y : Fin h => (y, m)) →
        u.2.val ≠ w / 2 := by
      intro u hu h0
      exact hu (mem_image.2 ⟨u.1, mem_univ _, Prod.ext rfl (Fin.ext h0.symm)⟩)
    have hu := hcol u hu
    have hv := hcol v hv
    have key : ∀ x y : ZMod 2, x + y = x + 1 + (y + 1) ∧ x + y = x + 0 + (y + 0) ∧
        x + y + 1 = x + 1 + (y + 0) ∧ x + y + 1 = x + 0 + (y + 1) := by decide
    rw [← hℓ huv, hc u v huv, one_mul]
    rw [mobiusGrid_adj hh] at huv
    by_cases hs : seamRel u v ∨ seamRel v u
    · rw [show seamSign u v = 1 from ite_eq_left hs]
      simp only [seamRel] at hs
      split_ifs
      · omega
      · exact (key _ _).2.2.1
      · exact (key _ _).2.2.2
      · omega
    · rw [show seamSign u v = 0 from ite_eq_right hs, add_zero]
      simp only [Fin.ext_iff] at huv
      have huv : (u.1.val = v.1.val ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
          (u.2.val = v.2.val ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) := by tauto
      split_ifs
      · exact (key _ _).1
      · omega
      · omega
      · exact (key _ _).2.1
  · refine absurd ?_ hG.not_hasTotallyOddK4
    refine hasTotallyOddK4_of_bits
      (S.toRouting.comp (gridRouting (h := h) (w := w) (by omega) (by omega)))
      (c ∘ big h w) fun {u v} huv => ?_
    have h1 : ∀ {u v} (huv : (mobiusGrid h w).Adj u v),
        ((S.path huv).length : ZMod 2) = c u + c v + seamSign u v := by
      intro u v huv
      rw [← hℓ huv, hc u v huv, one_mul]
    have h2 := S.length_lift h1 (exists_region_path (h := h) (w := w) (by omega) (by omega)
      huv).choose
    rw [(exists_region_path (h := h) (w := w) (by omega) (by omega) huv).choose_spec.2.2] at h2
    exact h2

end GyarfasNearlyBipartite
