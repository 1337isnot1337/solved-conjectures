import GPFrontRotation
import GPTwinPath

/-!
# Reordering a clique at the start of a spanning path

Move the vertex just beyond the clique to rank zero. The final vertex
of the reordered clique must see the next vertex of the original path.
The suffix starting there stays fixed, including both attachments
and the separated block between them. The prefix permutation is the one in
GPFrontRotation, with a separate argument for the whole middle interval.
-/

namespace GPInterval.Rank.Pair.Gap
open Finset

variable {V : Type*} [Fintype V] {U : Arcs V} {r : V → ℕ} {X : Finset V} {p q a y h : V} {t : ℕ}

variable [DecidableEq V]

private theorem retain_middle (sym : ∀ u v, U u v ↔ U v u) (path : GapPath U t r X p q)
    (ay : r a + 1 = r y) (yx : r y ≤ r p + 1)
    (hh : r h < r a) (hy : U h y) (f : Equiv.Perm V)
    (fix : ∀ w, r y ≤ r w → f w = w) (ord : PathOrder U univ (fun w => r (f w))) :
    GapPath U t (fun w => r (f w)) X p q := by
  have := path.pq
  have before : r y ≤ r p := by
    by_contra! no
    have inside := (path.inside y).mpr ⟨no, by omega⟩
    rcases path.ear.adj y inside h ((sym _ _).mp hy) with h | e | e
    · have := (path.inside _).mp h
      omega
    all_goals have := congrArg r e; omega
  have fp := fix p before
  have fq := fix q (by omega)
  refine ⟨ord, path.ear, by rw [fp, fq]; exact path.pq, ?_, ?_, path.high⟩
  · intro z
    rw [path.inside, fp, fq]
    by_cases hz : r y ≤ r z
    · rw [fix z hz]
    have : r (f z) < r y := by
      by_contra! bad
      exact hz (by rwa [f.injective (fix _ bad)] at bad)
    omega
  intro size
  simpa only [reverseRank, fp, fq] using path.sides size

/-- Start with a, then a neighbour and a non-neighbour in the clique.
Reserve h for the last step back to the original suffix. -/
theorem reorder_front (m : MissingDegree U t) (path : GapPath U t r X p q)
    (ay : r a + 1 = r y) (yx : r y ≤ r p + 1) (cl : Clique U (front r (r a)))
    (u z h : V) (hu : r u < r a) (hz : r z < r a) (hh : r h < r a)
    (near : U a u) (far : ¬ U a z) (hy : U h y) (uh : u ≠ h) (zh : z ≠ h) :
    ∃ s : V → ℕ, GapPath U t s X p q ∧ s a = 0 ∧ s u = 1 ∧ s z = 2 := by
  obtain ⟨f, ord, keep, fa, fu, fz⟩ := permute_front path.ord ay cl u z h hu hz hh near far hy uh zh
  exact ⟨_, retain_middle m.sym path ay yx hh hy f keep ord, fa, fu, fz⟩

/-- For a complete prefix any order with a first and h last works. -/
theorem turn_complete (m : MissingDegree U t) (path : GapPath U t r X p q)
    (ay : r a + 1 = r y) (yx : r y ≤ r p + 1) (cl : Clique U (front r (r a+1)))
    (h : V) (hh : r h < r a) (hy : U h y) :
    ∃ s : V → ℕ, GapPath U t s X p q ∧ s a = 0 ∧ ∀ w, r y ≤ r w → s w = r w := by
  obtain ⟨f, ord, keep, fa⟩ := permute_complete path.ord ay cl h hh hy
  exact ⟨_, retain_middle m.sym path ay yx hh hy f keep ord, fa, fun w hw => congrArg r (keep w hw)⟩

end GPInterval.Rank.Pair.Gap
