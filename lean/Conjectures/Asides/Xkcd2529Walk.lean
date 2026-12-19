import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold

/-!
# The walk in the middle panel of xkcd 2529

The sample space consists of all completed walks, with equal weight. Paths are
stored latest vertex first. This lets the transfer algorithm add a step by cons.
-/

namespace MarbleWalk

abbrev Point := ℤ × ℤ
abbrev Path := List Point

def origin : Point := (0, 0)

/-- A single unit step in the square lattice. -/
def Adj (p q : Point) : Prop :=
  (q.1 - p.1).natAbs + (q.2 - p.2).natAbs = 1

def neighbors (p : Point) : List Point :=
  [(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1)]

theorem mem_neighbors {p q : Point} : q ∈ neighbors p ↔ Adj p q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨a,b⟩
  simp [neighbors, Adj]
  omega

theorem neighbors_nodup (p : Point) : (neighbors p).Nodup := by
  simp [neighbors]
  omega

/-- The independent path specification. The last list entry is the start. -/
def FromOrigin : Path → Prop
  | [] => False
  | [p] => p = origin
  | p :: q :: t => Adj q p ∧ FromOrigin (q :: t)

def SAW (n : ℕ) (w : Path) : Prop :=
  w.length = n + 1 ∧ FromOrigin w ∧ w.Nodup

/-- Multiply a term by the adjacency matrix and the next vertex variable.
The square-zero rule kills a term as soon as a vertex repeats. -/
def extend (w : Path) : List Path :=
  ((neighbors (w.headD origin)).filter (fun q => q ∉ w)).map (· :: w)

def step (ws : List Path) : List Path := ws.flatMap extend

def walks : ℕ → List Path
  | 0 => [[origin]]
  | n + 1 => step (walks n)

theorem mem_extend {w u : Path} :
    u ∈ extend w ↔ ∃ p, Adj (w.headD origin) p ∧ p ∉ w ∧ p :: w = u := by
  simp [extend, mem_neighbors, and_assoc]

theorem mem_step {ws : List Path} {p : Point} {w : Path} :
    p :: w ∈ step ws ↔ w ∈ ws ∧ Adj (w.headD origin) p ∧ p ∉ w := by
  rw [step, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨q, hq, hn, eq⟩ := mem_extend.mp h
    cases eq
    exact ⟨ha, hq, hn⟩
  · rintro ⟨hw, h, hn⟩
    exact ⟨w, hw, mem_extend.mpr ⟨p, h, hn, rfl⟩⟩

theorem mem_walks {n : ℕ} {w : Path} : w ∈ walks n ↔ SAW n w := by
  induction n generalizing w with
  | zero =>
    cases w with
    | nil => simp [SAW, walks]
    | cons p w =>
      cases w <;> simp [SAW, walks, FromOrigin]
  | succ n ih =>
    cases w with
    | nil => simp [walks, step, extend, SAW]
    | cons p w =>
      rw [walks, mem_step, ih]
      cases w with
      | nil => simp [SAW]
      | cons q t =>
        simp only [SAW, FromOrigin, List.length_cons, Nat.add_right_cancel_iff,
          List.headD_cons, List.nodup_cons]
        tauto

theorem walks_nodup (n : ℕ) : (walks n).Nodup := by
  induction n with
  | zero => simp [walks]
  | succ n ih =>
    refine List.nodup_flatMap.mpr ⟨fun w _ => ?_, ih.imp ?_⟩
    · exact ((neighbors_nodup _).filter _).map (by simp [Function.Injective])
    · intro a b hab u hu hv
      obtain ⟨p, _, _, rfl⟩ := mem_extend.mp hu
      obtain ⟨q, _, _, eq⟩ := mem_extend.mp hv
      exact hab (List.cons.inj eq).2.symm

/-- The straight walk proves the denominator is positive for every length. -/
theorem walks_nonempty (n : ℕ) : ∃ w ∈ walks n,
    w.headD origin = ((n : ℤ), 0) ∧ ∀ p ∈ w, p.1 ≤ (n : ℤ) := by
  induction n with
  | zero => exact ⟨[origin], by simp [walks], rfl, by simp [origin]⟩
  | succ n ih =>
    obtain ⟨w, hw, h, maxX⟩ := ih
    let p : Point := (n + 1, 0)
    refine ⟨p :: w, mem_step.mpr ⟨hw, ?_, ?_⟩, by simp [p], ?_⟩
    · rw [h]
      simp [Adj, p]
      omega
    · intro hp
      have := maxX p hp
      simp [p] at this
      omega
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · simp [p]
      · have := maxX q hq
        omega

def space (n : ℕ) : Finset Path := (walks n).toFinset

@[simp] theorem mem_space {w : Path} {n : ℕ} : w ∈ space n ↔ SAW n w := by
  simp [space, mem_walks]

theorem space_card (n : ℕ) : (space n).card = (walks n).length :=
  List.toFinset_card_of_nodup (walks_nodup n)

theorem space_pos (n : ℕ) : 0 < (space n).card := by
  obtain ⟨w, hw, _⟩ := walks_nonempty n
  exact Finset.card_pos.mpr ⟨w, List.mem_toFinset.mpr hw⟩

/-- Take the latest mark, skip N steps and repeat. No mark at time zero. -/
def marks (N : ℕ) : ℕ → Path → List Point
  | 0, _ => []
  | k + 1, w => w.headD origin :: marks N k (w.drop N)

@[simp] theorem marks_length (N k : ℕ) (w : Path) : (marks N k w).length = k := by
  induction k generalizing w <;> simp [marks, *]

theorem marks_sublist {N k : ℕ} (hN : 0 < N) {w : Path} (hw : w.length = N * k + 1) :
    (marks N k w).Sublist w := by
  induction k generalizing w with
  | zero => simp [marks]
  | succ k ih =>
    rw [Nat.mul_succ] at hw
    cases w with
    | nil => simp at hw
    | cons p w =>
      cases N with
      | zero => omega
      | succ n =>
        rw [marks, List.headD_cons, List.drop_succ_cons]
        apply List.Sublist.cons_cons
        exact (ih (w := w.drop n) (by rw [List.length_drop]; simp at hw; omega)).trans
          (List.drop_sublist _ _)

theorem marks_index {N k i : ℕ} {w : Path} (hi : i < k)
    (hw : w.length = N * k + 1) :
    (marks N k w)[i]'(by simpa) = w[N * i]'(by have := Nat.mul_le_mul_left N hi.le; omega) := by
  induction k generalizing i w with
  | zero => omega
  | succ k ih =>
    have len : w.length = N * k + N + 1 := by simpa only [Nat.mul_succ] using hw
    cases i with
    | zero =>
      cases w with
      | nil => simp at len
      | cons p w => simp [marks]
    | succ i =>
      have hw' : (w.drop N).length = N * k + 1 := by rw [List.length_drop]; omega
      simp only [marks, List.getElem_cons_succ, ih (Nat.lt_of_succ_lt_succ hi) hw',
        List.getElem_drop, Nat.mul_succ, Nat.add_comm N (N * i)]

def beads (N k : ℕ) (w : Path) : Finset Point := (marks N k w).toFinset

theorem beads_card {N k : ℕ} (hN : 0 < N) {w : Path} (hw : SAW (N * k) w) :
    (beads N k w).card = k := by
  exact (List.toFinset_card_of_nodup
    (hw.2.2.sublist (marks_sublist hN hw.1))).trans (marks_length N k w)

end MarbleWalk
