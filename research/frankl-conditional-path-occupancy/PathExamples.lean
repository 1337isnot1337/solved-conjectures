import PathFibres
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Shorter paths and sharpness

Attach three more vertices in a line at each end. The same host realizes all
nine pairs of endpoint modes by changing just the exterior trace.
-/

namespace PathOccupancy
open Sum

abbrev Tail := Bool × Fin 3

/-- Modes 0, 1 and 2 are externally dominated, free and forced selected.
The bits in order outwards from the path are 101, 010 and 001. -/
def traces (l r : Fin 3) (u : Tail) : Bool :=
  let m := if u.1 then r else l
  if u.2 = 0 then m == 0 else if u.2 = 1 then m == 1 else m != 1

def attach {n : ℕ} (i : Fin (n+1)) (u : Tail) : Prop :=
  u.2 = 0 ∧ i = (if u.1 then Fin.last n else 0)

def edges (n : ℕ) : Vertices n Tail → Vertices n Tail → Prop
  | inl i, inl j => j.val+1 = i.val ∨ i.val+1 = j.val
  | inl i, inr u | inr u, inl i => attach i u
  | inr u, inr v => u.1 = v.1 ∧ (u.2.val+1 = v.2.val ∨ v.2.val+1 = u.2.val)

def line (n : ℕ) : SimpleGraph (Vertices n Tail) where
  Adj := edges n
  symm := by
    constructor
    rintro (i|u) (j|v) <;> simp [edges,or_comm,eq_comm]
  loopless := by
    constructor
    rintro (i|u) <;> simp [edges]

theorem line_corridor (n : ℕ) : Corridor (line n) := by
  refine ⟨fun _ _ => Iff.rfl,?_⟩
  rintro i ⟨b,j⟩ h
  cases b <;> simp [line,edges,attach] at h <;> simp [h.2]

theorem outer_bits {n : ℕ} (hn : 0 < n) (l r : Fin 3) :
    extBit (line n) (traces l r) 0 = (l == 0) ∧
    extBit (line n) (traces l r) (Fin.last n) = (r == 0) := by
  have nz : Fin.last n ≠ 0 := by simp [Fin.ext_iff,hn.ne']
  constructor <;> apply Bool.eq_iff_iff.mpr <;>
    simp [extBit,line,edges,attach,Prod.exists,nz,nz.symm,traces]

theorem outer_test {n : ℕ} (hn : 0 < n) (l r : Fin 3) (x y : Bool) :
    gate (line n) (traces l r) x y = ((l != 2 || x) && (r != 2 || y)) := by
  have nz : Fin.last n ≠ 0 := by simp [Fin.ext_iff,hn.ne']
  apply Bool.eq_iff_iff.mpr
  have lf (u : Tail) : attach (n := n) 0 u ↔ u.2 = 0 ∧ u.1 = false := by
    rcases u with ⟨_|_,i⟩ <;> simp [attach,nz.symm]
  have rt (u : Tail) : attach (Fin.last n) u ↔ u.2 = 0 ∧ u.1 = true := by
    rcases u with ⟨_|_,i⟩ <;> simp [attach,nz]
  open Classical in rw [gate,decide_eq_true_eq]
  simp only [Outside,line,edges,lf,rt]
  clear lf rt nz hn n
  simp only [Tail,Prod.forall,Prod.exists]
  revert l r x y
  set_option synthInstance.maxSize 4096 in
    decide +kernel

def testCount (n : ℕ) (l r : Fin 3) (k : ℕ) : ℕ :=
  total n k (l == 0) (r == 0) fun x y => (l != 2 || x) && (r != 2 || y)

theorem line_count {n : ℕ} (hn : 0 < n) (l r : Fin 3) (k : ℕ) :
    ways (line n) (traces l r) k = testCount n l r k := by
  rw [ways_eq _ _ (line_corridor n),(outer_bits hn l r).1,(outer_bits hn l r).2,testCount]
  congr 1
  funext x y
  exact outer_test hn l r x y

/-- For a path on n+1 vertices, choose a pair i+1, i+2 before seeing
the trace. Up to ten vertices one of its probabilities can exceed 1/2.
Up to thirteen one can reach at least 1/2. Through sixteen vertices the best
uniform upper bound on both is at least 16/37. -/
def Witness (n d x y : ℕ) : Prop :=
  0 < d ∧
    (n < 10 → d < 2 * max x y) ∧
    (n < 13 → d ≤ 2 * max x y) ∧
    16 * d ≤ 37 * max x y

set_option maxHeartbeats 4000000 in
theorem lower_table :
    ∀ j : Fin 15, ∀ i : Fin (j.val+1), ∃ l r : Fin 3,
      let t := testCount (j.val+1) l r
      Witness (j.val+1) (t 0) (t (i.val+1)) (t (i.val+2)) := by
  unfold Witness
  decide +kernel

theorem line_bipartite (n : ℕ) : (line n).IsBipartite := by
  let pos : Vertices n Tail → ℕ
    | inl i => i.val
    | inr u => (if u.1 then n else 0) + u.2.val + 1
  refine ⟨SimpleGraph.Coloring.mk (fun x => ⟨pos x % 2,by omega⟩) ?_⟩
  rintro (i|u) (j|v) h
  · change _ ∨ _ at h
    simp only [ne_eq,Fin.ext_iff,pos]
    omega
  · change attach i v at h
    rcases h with ⟨e,rfl⟩
    cases hv : v.1 <;> simp [Fin.ext_iff,pos,hv,e]
    omega
  · change attach j u at h
    rcases h with ⟨e,rfl⟩
    cases hu : u.1 <;> simp [Fin.ext_iff,pos,hu,e]
    omega
  · simp only [line,edges] at h
    simp only [ne_eq,Fin.ext_iff,pos,h.1]
    omega

/-- One fixed bipartite host per order suffices for all the lower bounds.
The exterior trace can depend on the proposed adjacent pair. -/
theorem shorter_paths {n : ℕ} (hn : 1 ≤ n) (hu : n ≤ 15) (i : Fin n) :
    ∃ T : Tail → Bool, let t := ways (line n) T
      0 < t 0 ∧
      (n < 10 → t 0 < 2 * max (t (i.val+1)) (t (i.val+2))) ∧
      (n < 13 → t 0 ≤ 2 * max (t (i.val+1)) (t (i.val+2))) ∧
      16 * t 0 ≤ 37 * max (t (i.val+1)) (t (i.val+2)) := by
  obtain _|j := n
  · omega
  obtain ⟨l,r,h⟩ := lower_table ⟨j,by omega⟩ i
  refine ⟨traces l r,?_⟩
  simp only [line_count hn]
  exact h

theorem middle_attained :
    (ways (line 13) (traces 1 0) 0 = 37 ∧ ways (line 13) (traces 1 0) 7 = 16) ∧
    (ways (line 13) (traces 0 1) 0 = 37 ∧ ways (line 13) (traces 0 1) 8 = 16) := by
  simp only [line_count (show 0 < 13 by decide)]
  decide +kernel

/-- Can one choose an adjacent pair in every finite bipartite host
before seeing the trace? R compares the larger selected count with
the number of completions of that trace. -/
def Guarantee (n : ℕ) (R : ℕ → ℕ → Prop) : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph (Vertices n W)),
    H.IsBipartite → Corridor H → ∃ i : Fin n, ∀ T : W → Bool,
      let t := ways H T
      0 < t 0 → R (max (t (i.val+1)) (t (i.val+2))) (t 0)

theorem guarantee_of_bound {n p q : ℕ} (hn : 10 ≤ n) (h : Bound n p q)
    {R : ℕ → ℕ → Prop} (cmp : ∀ x d, 0 < d → q*x ≤ p*d → R x d) :
    Guarantee n R := by
  intro W _ H _ P
  refine ⟨⟨n-7,by omega⟩,?_⟩
  intro T
  dsimp
  rw [show n-7+1 = n-6 by omega,show n-7+2 = n-5 by omega]
  intro d
  apply cmp _ _ d
  rcases max_choice (ways H T (n-6)) (ways H T (n-5)) with e|e
  · rw [e]
    exact (path_pair H T P h).1
  rw [e]
  exact (path_pair H T P h).2

/-- At least eleven vertices are necessary and sufficient for a pair
with both conditional probabilities at most one half. -/
theorem half_iff {n : ℕ} (hn : 1 ≤ n) :
    Guarantee n (fun x d => 2*x ≤ d) ↔ 10 ≤ n := by
  constructor
  · intro good
    by_contra! h
    obtain ⟨i,ok⟩ := good Tail (line n) (line_bipartite n) (line_corridor n)
    obtain ⟨T,pos,bad,_⟩ := shorter_paths hn (by omega) i
    exact (bad h).not_ge (ok T pos)
  intro h
  exact guarantee_of_bound h (half_bound h) (by intros; omega)

/-- Fourteen vertices are necessary and sufficient for strictness. -/
theorem strict_iff {n : ℕ} (hn : 1 ≤ n) :
    Guarantee n (fun x d => 2*x < d) ↔ 13 ≤ n := by
  constructor
  · intro good
    by_contra! h
    obtain ⟨i,ok⟩ := good Tail (line n) (line_bipartite n) (line_corridor n)
    obtain ⟨T,pos,_,bad,_⟩ := shorter_paths hn (by omega) i
    exact (bad h).not_gt (ok T pos)
  intro h
  exact guarantee_of_bound (by omega) (strict_bound h) (by intros; omega)

end PathOccupancy
