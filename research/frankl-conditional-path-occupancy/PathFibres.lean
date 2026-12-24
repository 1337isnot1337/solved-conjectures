import PathWords

/-!
# Maximal independent sets with a fixed exterior trace

The vertex type separates the numbered path from its exterior. Only the
endpoints have exterior neighbors. No bipartition is assumed.
-/

namespace PathOccupancy
open Finset Sum
open scoped Classical

/-- Independence plus domination, in the form used by the path recurrence. -/
theorem local_rule {V : Type*} (G : SimpleGraph V) (U : V → Bool) :
    Maximal G.IsIndepSet {x | U x = true} ↔
      ∀ x, U x = true ↔ ¬ ∃ y, G.Adj x y ∧ U y = true := by
  rw [G.isMaximalIndepSet_iff]
  constructor
  · rintro ⟨hi,hm⟩ x
    constructor
    · rintro hx ⟨y,xy,hy⟩
      exact (G.isIndepSet_iff.mp hi) hx hy xy.ne xy
    intro h
    apply hm (insert x {y | U y = true}) _ (Set.subset_insert ..) (Set.mem_insert _ _)
    rw [G.isIndepSet_iff]
    rintro u (rfl|hu) v (rfl|hv) ne uv
    · exact ne rfl
    · exact h ⟨_,uv,hv⟩
    · exact h ⟨_,uv.symm,hu⟩
    exact (G.isIndepSet_iff.mp hi) hu hv ne uv
  intro h
  constructor
  · rw [G.isIndepSet_iff]
    intro u hu v hv _ uv
    exact (h u).mp hu ⟨v,uv,hv⟩
  intro t ht sub x hx
  apply (h x).mpr
  rintro ⟨y,xy,hy⟩
  exact (G.isIndepSet_iff.mp ht) hx (sub hy) xy.ne xy

variable {n : ℕ} {W : Type*}
abbrev Vertices (n : ℕ) (W : Type*) := Fin (n+1) ⊕ W

structure Corridor (G : SimpleGraph (Vertices n W)) : Prop where
  path : ∀ i j, G.Adj (inl i) (inl j) ↔ j.val+1 = i.val ∨ i.val+1 = j.val
  ends : ∀ i w, G.Adj (inl i) (inr w) → i = 0 ∨ i = Fin.last n

variable (G : SimpleGraph (Vertices n W)) (T : W → Bool)

/-- Domination of a path vertex by an exterior vertex in the trace. -/
noncomputable def extBit (i : Fin (n+1)) : Bool :=
  decide (∃ w, G.Adj (inl i) (inr w) ∧ T w = true)

/-- Independence in the exterior and domination of missing exterior vertices.
A missing vertex can have both endpoints as neighbors. -/
def Outside (x y : Bool) : Prop :=
  (∀ u v, T u = true → T v = true → ¬ G.Adj (inr u) (inr v)) ∧
  ∀ u, T u = false →
    (∃ v, G.Adj (inr u) (inr v) ∧ T v = true) ∨
    (G.Adj (inr u) (inl 0) ∧ x = true) ∨
    (G.Adj (inr u) (inl (Fin.last n)) ∧ y = true)

noncomputable def gate (x y : Bool) : Bool := decide (Outside G T x y)

theorem gate_increasing :
    Increasing (gate G T false false) (gate G T false true)
      (gate G T true false) (gate G T true true) := by
  simp only [Increasing,gate,decide_eq_true_eq,Outside,Bool.false_eq_true,and_false,
    or_false,and_true]
  grind

theorem neighboring (P : Corridor G) (s : Word (n+1)) (i : Fin (n+1)) :
    (∃ y, G.Adj (inl i) y ∧ Sum.elim s T y = true) ↔
      (bit s (extBit G T 0) (extBit G T (Fin.last n)) i.val ||
       bit s (extBit G T 0) (extBit G T (Fin.last n)) (i.val+2)) = true := by
  rw [Bool.or_eq_true]
  constructor
  · rintro ⟨j|w,h,hj⟩
    · change s j = true at hj
      rcases (P.path i j).mp h with e|e
      · left
        rw [← e]
        simpa [bit,j.isLt] using hj
      right
      rw [show i.val+2 = j.val+1 by omega]
      simpa [bit,j.isLt] using hj
    have v : extBit G T i = true := decide_eq_true ⟨w,h,hj⟩
    rcases P.ends i w h with e|e
    · subst i
      exact Or.inl v
    subst i
    right
    simpa [bit] using v
  rintro (l|r)
  · by_cases zero : i.val = 0
    · have e : i = 0 := Fin.ext zero
      rw [e] at l ⊢
      change extBit G T 0 = true at l
      obtain ⟨w,h,t⟩ := of_decide_eq_true l
      exact ⟨inr w,h,t⟩
    have lt : i.val - 1 < n+1 := by omega
    simp only [bit,zero,lt,↓reduceIte] at l
    exact ⟨inl ⟨_,lt⟩,(P.path _ _).mpr (.inl (by dsimp; omega)),l⟩
  by_cases last : i.val = n
  · have e : i = Fin.last n := Fin.ext last
    rw [e] at r ⊢
    have d : extBit G T (Fin.last n) = true := by simpa [bit] using r
    obtain ⟨w,h,t⟩ := of_decide_eq_true d
    exact ⟨inr w,h,t⟩
  have lt : i.val + 1 < n+1 := by omega
  simp [bit,lt] at r
  exact ⟨inl ⟨_,lt⟩,(P.path _ _).mpr (.inr rfl),r⟩

/-- Each bit string specifies exactly one possible extension of T.
For k = 0 there is no condition on a selected position. -/
def Completion (k : ℕ) (s : Word (n+1)) : Prop :=
  Maximal G.IsIndepSet {x | Sum.elim s T x = true} ∧
    ∀ i, k = i.val+1 → s i = true

noncomputable def ways (k : ℕ) : ℕ :=
  (univ.filter fun s => Completion G T k s).card

theorem completion_iff (P : Corridor G) (k : ℕ) (s : Word (n+1)) :
    Completion G T k s ↔ Valid (extBit G T 0) (extBit G T (Fin.last n))
      (gate G T (s 0)) k s := by
  rw [Completion, local_rule, Valid,gate,decide_eq_true_eq]
  constructor
  · rintro ⟨rule,pick⟩
    refine ⟨fun i => ⟨?_,pick i⟩,?_,?_⟩
    · have r := rule (inl i)
      rw [neighboring G T P s i] at r
      apply Bool.eq_iff_iff.mpr
      simpa using r
    · intro u v hu hv h
      exact (rule (inr u)).mp hu ⟨inr v,h,hv⟩
    intro u hu
    have d : ∃ y, G.Adj (inr u) y ∧ Sum.elim s T y = true := by
      by_contra z
      have w : T u = true := (rule (inr u)).mpr z
      exact Bool.false_ne_true (hu.symm.trans w)
    obtain ⟨i|v,h,t⟩ := d
    · right
      rcases P.ends i u h.symm with rfl|rfl
      · exact .inl ⟨h,t⟩
      exact .inr ⟨h,t⟩
    exact .inl ⟨v,h,t⟩
  rintro ⟨localBits,hi,hd⟩
  have onPath (i : Fin (n+1)) :
      s i = true ↔ ¬ ∃ y, G.Adj (inl i) y ∧ Sum.elim s T y = true := by
    rw [neighboring G T P s i,(localBits i).1]
    simp
  refine ⟨?_,fun i => (localBits i).2⟩
  rintro (i|u)
  · exact onPath i
  change T u = true ↔ _
  constructor
  · rintro hu ⟨j|v,h,t⟩
    · exact (onPath j).mp t ⟨inr u,h.symm,hu⟩
    exact hi u v hu t h
  intro z
  by_contra h
  rcases hd u (by simpa using h) with ⟨v,hv,t⟩|⟨hv,t⟩|⟨hv,t⟩
  · exact z ⟨inr v,hv,t⟩
  · exact z ⟨inl 0,hv,t⟩
  exact z ⟨inl (Fin.last n),hv,t⟩

theorem ways_eq (P : Corridor G) (k : ℕ) :
    ways G T k = total n k (extBit G T 0) (extBit G T (Fin.last n)) (gate G T) := by
  rw [ways,← total_eq]
  congr 1
  exact filter_congr fun s _ => completion_iff G T P k s

theorem boundary (P : Corridor G) :
    ∃ a b u v w z, Increasing u v w z ∧
      ∀ k, ways G T k = total n k a b (table u v w z) := by
  refine ⟨extBit G T 0,extBit G T (Fin.last n),_,_,_,_,gate_increasing G T,fun k => ?_⟩
  rw [ways_eq G T P]
  congr 1
  funext x y
  cases x <;> cases y <;> rfl

theorem path_pair {p q : ℕ} (P : Corridor G) (bound : Bound n p q) :
    q * ways G T (n-6) ≤ p * ways G T 0 ∧ q * ways G T (n-5) ≤ p * ways G T 0 := by
  obtain ⟨a,b,u,v,w,z,h,eq⟩ := boundary G T P
  simp only [eq]
  exact bound a b u v w z h

theorem half (P : Corridor G) (hn : 10 ≤ n) :
    2 * ways G T (n-6) ≤ ways G T 0 ∧ 2 * ways G T (n-5) ≤ ways G T 0 := by
  simpa only [one_mul] using path_pair G T P (half_bound hn)

theorem strict (P : Corridor G) (hn : 13 ≤ n) :
    37 * ways G T (n-6) ≤ 16 * ways G T 0 ∧
    37 * ways G T (n-5) ≤ 16 * ways G T 0 :=
  path_pair G T P (strict_bound hn)

theorem eleven (H : SimpleGraph (Vertices 10 W)) (P : Corridor H) :
    2 * ways H T 4 ≤ ways H T 0 ∧ 2 * ways H T 5 ≤ ways H T 0 :=
  half H T P le_rfl

theorem fourteen (H : SimpleGraph (Vertices 13 W)) (P : Corridor H) :
    37 * ways H T 7 ≤ 16 * ways H T 0 ∧ 37 * ways H T 8 ≤ 16 * ways H T 0 :=
  strict H T P le_rfl

theorem sixteen (H : SimpleGraph (Vertices 15 W)) (P : Corridor H) :
    37 * ways H T 9 ≤ 16 * ways H T 0 ∧ 37 * ways H T 10 ≤ 16 * ways H T 0 :=
  strict H T P (by decide)

end PathOccupancy
