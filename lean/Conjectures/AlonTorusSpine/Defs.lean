import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# The discrete torus, nontrivial cycles and vertex spines

`torus m d` is the graph on `(ℤ/m)^d` in which two vertices are adjacent when they differ by `±1`
in exactly one coordinate, and `lattice d` is the same graph on `ℤ^d`. A lift of a walk of the
torus is a walk of the lattice whose vertices reduce modulo `m`, one after the other, to the
vertices of the given walk. A cycle is nontrivial when it has a lift that is not closed. For
`m ≥ 3` every walk has a lift from every starting point above its first vertex (`exists_lift`),
and all lifts have the same displacement (`IsLift.displacement_unique`), so it does not matter
which lift is used.
-/

namespace AlonTorusSpine

open SimpleGraph

/-- Vectors with entries in `R`; adjacent when they are distinct, one coordinate changes by `+1` or
`-1`, and all other coordinates agree. -/
def grid (R : Type) [CommRing R] (d : ℕ) : SimpleGraph (Fin d → R) where
  Adj x y := x ≠ y ∧ ∃ i, (y i = x i + 1 ∨ y i = x i - 1) ∧ ∀ j, j ≠ i → y j = x j
  symm := ⟨by
    rintro x y ⟨hne, i, h, h'⟩
    refine ⟨hne.symm, i, ?_, fun j hj => (h' j hj).symm⟩
    rcases h with h | h
    · right; rw [h]; ring
    · left; rw [h]; ring⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The `d`-dimensional discrete torus `T(m, d)` of side `m`. -/
abbrev torus (m d : ℕ) : SimpleGraph (Fin d → ZMod m) := grid (ZMod m) d

/-- The nearest-neighbour graph on `ℤ^d`. -/
abbrev lattice (d : ℕ) : SimpleGraph (Fin d → ℤ) := grid ℤ d

/-- The quotient map `ℤ^d → (ℤ/m)^d`. -/
def proj (m : ℕ) {d : ℕ} (x : Fin d → ℤ) : Fin d → ZMod m := fun i => (x i : ZMod m)

/-- The lattice walk `w` is a lift of the torus walk `c`. -/
def IsLift {m d : ℕ} {x y : Fin d → ℤ} {a b : Fin d → ZMod m}
    (w : (lattice d).Walk x y) (c : (torus m d).Walk a b) : Prop :=
  w.support.map (proj m) = c.support

/-- A closed walk of the torus is nontrivial when it has a lift that is not closed. -/
def IsNontrivial {m d : ℕ} {a : Fin d → ZMod m} (c : (torus m d).Walk a a) : Prop :=
  ∃ (x y : Fin d → ℤ) (w : (lattice d).Walk x y), IsLift w c ∧ x ≠ y

/-- A vertex spine: a set of vertices that meets every nontrivial cycle. -/
def IsSpine (m d : ℕ) (S : Finset (Fin d → ZMod m)) : Prop :=
  ∀ (a : Fin d → ZMod m) (c : (torus m d).Walk a a), c.IsCycle → IsNontrivial c →
    ∃ v ∈ c.support, v ∈ S

/-- `S₁(m, d)`: the least number of vertices of a vertex spine of `T(m, d)`. -/
noncomputable def spineNumber (m d : ℕ) : ℕ :=
  sInf {n | ∃ S : Finset (Fin d → ZMod m), IsSpine m d S ∧ S.card = n}

theorem spineNumber_le {m d : ℕ} {S : Finset (Fin d → ZMod m)} (hS : IsSpine m d S) :
    spineNumber m d ≤ S.card := Nat.sInf_le ⟨S, hS, rfl⟩

theorem isSpine_univ (m d : ℕ) [NeZero m] : IsSpine m d Finset.univ :=
  fun a c _ _ => ⟨a, c.start_mem_support, Finset.mem_univ _⟩

/-- The minimum in the definition of `S₁(m, d)` is attained. -/
theorem exists_minimal_spine (m d : ℕ) [NeZero m] :
    ∃ S : Finset (Fin d → ZMod m), IsSpine m d S ∧ S.card = spineNumber m d :=
  Nat.sInf_mem (s := {n | ∃ S : Finset (Fin d → ZMod m), IsSpine m d S ∧ S.card = n})
    ⟨_, _, isSpine_univ m d, rfl⟩

theorem lattice_adj {d : ℕ} {x y : Fin d → ℤ} : (lattice d).Adj x y ↔
    ∃ i, (y i = x i + 1 ∨ y i = x i - 1) ∧ ∀ j, j ≠ i → y j = x j := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rintro rfl
  obtain ⟨i, h, -⟩ := h
  omega

theorem lattice_adj_add {d : ℕ} {x y : Fin d → ℤ} (c : Fin d → ℤ) (h : (lattice d).Adj x y) :
    (lattice d).Adj (c + x) (c + y) := by
  rw [lattice_adj] at h ⊢
  obtain ⟨i, h, h'⟩ := h
  refine ⟨i, ?_, fun j hj => by simp [h' j hj]⟩
  simp only [Pi.add_apply]
  omega

/-- Translation of the lattice by `c`. -/
def shiftHom {d : ℕ} (c : Fin d → ℤ) : lattice d →g lattice d := ⟨(c + ·), lattice_adj_add c⟩

theorem proj_add {m d : ℕ} (x y : Fin d → ℤ) : proj m (x + y) = proj m x + proj m y := by
  ext i; simp [proj]

theorem proj_smul {m d : ℕ} (v : Fin d → ℤ) : proj m ((m : ℤ) • v) = 0 := by
  ext i; simp [proj]

theorem proj_eq_iff {m d : ℕ} {x y : Fin d → ℤ} :
    proj m x = proj m y ↔ ∃ v : Fin d → ℤ, y = x + (m : ℤ) • v := by
  constructor
  · intro h
    have h1 : ∀ i, ∃ v : ℤ, y i = x i + m * v := fun i => by
      have h2 : ((x i : ℤ) : ZMod m) = (y i : ZMod m) := congrFun h i
      obtain ⟨v, hv⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h2
      exact ⟨v, by omega⟩
    choose v hv using h1
    exact ⟨v, funext fun i => by simp [hv i]⟩
  · rintro ⟨v, rfl⟩
    rw [proj_add, proj_smul, add_zero]

theorem proj_surjective (m d : ℕ) : Function.Surjective (proj m (d := d)) := fun y => by
  choose x hx using fun i => ZMod.intCast_surjective (y i)
  exact ⟨x, funext hx⟩

/-- A unit step is determined by its reduction modulo `m ≥ 3`. -/
theorem step_unique {m d : ℕ} (hm : 3 ≤ m) {x z x' z' : Fin d → ℤ}
    (h : (lattice d).Adj x z) (h' : (lattice d).Adj x' z')
    (hx : proj m x = proj m x') (hz : proj m z = proj m z') : z' - x' = z - x := by
  obtain ⟨v, rfl⟩ := proj_eq_iff.1 hx
  obtain ⟨u, rfl⟩ := proj_eq_iff.1 hz
  have key : ∀ {a b : Fin d → ℤ}, (lattice d).Adj a b → ∀ j, |b j - a j| ≤ 1 := by
    intro a b hab j
    obtain ⟨i, h1, h2⟩ := lattice_adj.1 hab
    by_cases hj : j = i
    · subst hj
      rcases h1 with h1 | h1 <;> simp [h1]
    · simp [h2 j hj]
  ext j
  have h1 := abs_le.1 (key h j)
  have h2 := abs_le.1 (key h' j)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at h2 ⊢
  have h3 : u j = v j := by
    have h5 : (3 : ℤ) ≤ m := by exact_mod_cast hm
    by_contra hne
    rcases lt_or_gt_of_ne hne with h4 | h4
    · nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ v j - u j by omega)
        (show (0 : ℤ) ≤ m by omega)]
    · nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ u j - v j by omega)
        (show (0 : ℤ) ≤ m by omega)]
  rw [h3]; ring

theorem proj_adj {m d : ℕ} (hm : 3 ≤ m) {x y : Fin d → ℤ} (h : (lattice d).Adj x y) :
    (torus m d).Adj (proj m x) (proj m y) := by
  refine ⟨fun he => ?_, ?_⟩
  · have h1 := step_unique hm h h.symm he he.symm
    obtain ⟨i, h2, -⟩ := lattice_adj.1 h
    have h3 := congrFun h1 i
    simp only [Pi.sub_apply] at h3
    omega
  · obtain ⟨i, h2, h3⟩ := lattice_adj.1 h
    refine ⟨i, ?_, fun j hj => by simp [proj, h3 j hj]⟩
    rcases h2 with h2 | h2
    · left; simp [proj, h2]
    · right; simp [proj, h2]

/-- The quotient map as a graph homomorphism. -/
def projHom {m : ℕ} (d : ℕ) (hm : 3 ≤ m) : lattice d →g torus m d := ⟨proj m, proj_adj hm⟩

/-- Every neighbour in the torus of the image of `x` is the image of a neighbour of `x`. -/
theorem exists_adj_lift {m d : ℕ} {x : Fin d → ℤ} {b : Fin d → ZMod m}
    (h : (torus m d).Adj (proj m x) b) : ∃ y, (lattice d).Adj x y ∧ proj m y = b := by
  obtain ⟨-, i, h1, h2⟩ := h
  have aux : ∀ e : ℤ, (e = 1 ∨ e = -1) → b i = proj m x i + e →
      ∃ y, (lattice d).Adj x y ∧ proj m y = b := by
    intro e he hb
    refine ⟨Function.update x i (x i + e), lattice_adj.2 ⟨i, ?_, ?_⟩, funext fun j => ?_⟩
    · simp only [Function.update_self]; omega
    · intro j hj; simp [Function.update_of_ne hj]
    · by_cases hj : j = i
      · subst hj; simp [proj, hb]
      · simp [proj, Function.update_of_ne hj, h2 j hj]
  rcases h1 with h1 | h1
  · exact aux 1 (Or.inl rfl) (by simp [h1])
  · exact aux (-1) (Or.inr rfl) (by simp [h1, sub_eq_add_neg])

/-- Every walk of the torus has a lift from every point above its first vertex. -/
theorem exists_lift {m d : ℕ} {a b : Fin d → ZMod m} (c : (torus m d).Walk a b) :
    ∀ x : Fin d → ℤ, proj m x = a → ∃ (y : Fin d → ℤ) (w : (lattice d).Walk x y), IsLift w c := by
  induction c with
  | nil => intro x hx; exact ⟨x, .nil, by simp [IsLift, hx]⟩
  | cons h c ih =>
    intro x hx
    subst hx
    obtain ⟨z, hz, hz'⟩ := exists_adj_lift h
    obtain ⟨y, w, hw⟩ := ih z hz'
    exact ⟨y, .cons hz w, by simpa [IsLift] using hw⟩

theorem displacement_unique {m d : ℕ} (hm : 3 ≤ m) {x y : Fin d → ℤ} (w : (lattice d).Walk x y) :
    ∀ {x' y' : Fin d → ℤ} (w' : (lattice d).Walk x' y'),
      w.support.map (proj m) = w'.support.map (proj m) → y' - x' = y - x := by
  induction w with
  | nil =>
    intro x' y' w' h
    cases w' with
    | nil => simp
    | cons h1 w' => simp at h
  | cons h1 w ih =>
    intro x' y' w' h
    cases w' with
    | nil => simp at h
    | cons h2 w' =>
      simp only [Walk.support_cons, List.map_cons, List.cons.injEq] at h
      have h3 := ih w' h.2
      have h4 := h.2
      rw [← Walk.cons_tail_support, ← Walk.cons_tail_support w', List.map_cons, List.map_cons,
        List.cons.injEq] at h4
      have h5 := step_unique hm h1 h2 h.1 h4.1
      rw [← sub_add_sub_cancel' _ _ _, h5, h3]
      abel

/-- For `m ≥ 3` all lifts of a walk have the same displacement. In particular, either all lifts of
a closed walk are closed or none is. -/
theorem IsLift.displacement_unique {m d : ℕ} (hm : 3 ≤ m) {x y x' y' : Fin d → ℤ}
    {a b : Fin d → ZMod m} {c : (torus m d).Walk a b} {w : (lattice d).Walk x y}
    {w' : (lattice d).Walk x' y'} (h : IsLift w c) (h' : IsLift w' c) : y' - x' = y - x :=
  AlonTorusSpine.displacement_unique hm w w' (h.trans h'.symm)

/-- For `m ≥ 3` a closed walk is nontrivial exactly when none of its lifts is closed. -/
theorem isNontrivial_iff_forall {m d : ℕ} (hm : 3 ≤ m) {a : Fin d → ZMod m}
    (c : (torus m d).Walk a a) : IsNontrivial c ↔
      ∀ (x y : Fin d → ℤ) (w : (lattice d).Walk x y), IsLift w c → x ≠ y := by
  constructor
  · rintro ⟨x, y, w, hw, hne⟩ x' y' w' hw' rfl
    have := hw.displacement_unique hm hw'
    exact hne (sub_eq_zero.1 (by simpa using this.symm)).symm
  · intro h
    obtain ⟨x, hx⟩ := proj_surjective m d a
    obtain ⟨y, w, hw⟩ := exists_lift c x hx
    exact ⟨x, y, w, hw, h x y w hw⟩

/-- A set of vertices that is closed under steps inside the support of a walk contains the whole
support as soon as it contains one vertex of it. -/
theorem support_subset_of_closed {V : Type*} {G : SimpleGraph V} (P Q : V → Prop)
    (hcl : ∀ x y, G.Adj x y → P x → Q y → P y) {a b : V} (w : G.Walk a b)
    (hQ : ∀ v ∈ w.support, Q v) {u : V} (hu : u ∈ w.support) (hP : P u) :
    ∀ v ∈ w.support, P v := by
  classical
  have fwd : ∀ {a b : V} (w : G.Walk a b), (∀ v ∈ w.support, Q v) → P a →
      ∀ v ∈ w.support, P v := by
    intro a b w
    induction w with
    | nil => intro _ h v hv; simp at hv; exact hv ▸ h
    | cons h w ih =>
      intro hQ ha v hv
      rw [Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact ha
      · exact ih (fun v hv => hQ v (by simp [hv]))
          (hcl _ _ h ha (hQ _ (by simp))) v hv
  have h1 : P a := fwd (w.takeUntil u hu).reverse
    (fun v hv => hQ v (w.support_takeUntil_subset_support hu (by simpa using hv))) hP a (by simp)
  exact fwd w hQ h1

end AlonTorusSpine
