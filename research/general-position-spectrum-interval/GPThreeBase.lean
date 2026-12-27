import GPThreeDefs

/-! # The four stretches of a Hamilton order -/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V}
    {r : V → ℕ} {I M N J C : Finset V} {p q z : V} {t : ℕ}

variable (sc : ThreeCut U r I M N J p q z C)
include sc

theorem ThreeCut.lt (v : V) : r v < Fintype.card V := by simpa using sc.ord.lt v (mem_univ _)

theorem ThreeCut.eqr (u v : V) : u = v ↔ r u = r v :=
  ⟨congrArg r, sc.ord.inj _ (mem_univ _) _ (mem_univ _)⟩

theorem ThreeCut.ix (a) (ha : a ∈ I) : a ∉ ({p,q,z} : Finset V) := by
  have := sc.pq
  have := sc.qz
  rw [sc.fst] at ha
  simp only [mem_insert, mem_singleton, sc.eqr]
  omega

theorem ThreeCut.mx (a) (ha : a ∈ M) : a ∉ ({p,q,z} : Finset V) := by
  have := sc.pq
  have := sc.qz
  rw [sc.mid] at ha
  simp only [mem_insert, mem_singleton, sc.eqr]
  omega

theorem ThreeCut.nx (a) (ha : a ∈ N) : a ∉ ({p,q,z} : Finset V) := by
  have := sc.pq
  have := sc.qz
  rw [sc.nxt] at ha
  simp only [mem_insert, mem_singleton, sc.eqr]
  omega

theorem ThreeCut.jx (a) (ha : a ∈ J) : a ∉ ({p,q,z} : Finset V) := by
  have := sc.pq
  have := sc.qz
  rw [sc.lst] at ha
  simp only [mem_insert, mem_singleton, sc.eqr]
  omega

theorem ThreeCut.separation (x) (hx : x ∈ I) (y) (hy : y ∈ J) : ¬ U x y :=
  fun e => disjoint_left.mp sc.cj hy ((sc.split _ (sc.ix _ hx) _ (sc.jx _ hy) e).mp (sc.ci hx))

theorem ThreeCut.front_eq : I = front r (r p) := by ext v; rw [sc.fst, mem_front]

theorem ThreeCut.back_eq : J = front (reverseRank r) (reverseRank r z) := by
  ext v
  rw [sc.lst, mem_front]
  have := sc.lt z
  have := sc.lt v
  unfold reverseRank
  omega

theorem ThreeCut.span : r p + reverseRank r z ≤ Fintype.card V := by
  have := sc.pq
  have := sc.qz
  have := sc.lt z
  unfold reverseRank
  omega

theorem ThreeCut.fst_path : HasPath U I :=
  ⟨r, sc.front_eq.symm ▸ front_order sc.ord _ (sc.lt p).le⟩

theorem ThreeCut.mid_path : HasPath U M :=
  ⟨_, middle_order sc.ord M (r p + 1) (r q) sc.pq (sc.lt q).le (by
    intro x
    rw [sc.mid]
    omega)⟩

theorem ThreeCut.nxt_path : HasPath U N :=
  ⟨_, middle_order sc.ord N (r q + 1) (r z) sc.qz (sc.lt z).le (by
    intro x
    rw [sc.nxt]
    omega)⟩

theorem ThreeCut.rev (sym : ∀ u v, U u v ↔ U v u) :
    ThreeCut U (reverseRank r) J N M I z q p (univ \ C) := by
  have := sc.lt p
  have := sc.lt q
  have := sc.lt z
  have := sc.pq
  have := sc.qz
  refine ⟨reverse_order sym sc.ord, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sc.right, sc.left⟩
  · unfold reverseRank; omega
  · unfold reverseRank; omega
  · intro v
    have := sc.lt v
    rw [sc.lst]
    unfold reverseRank
    omega
  · intro v
    have := sc.lt v
    rw [sc.nxt]
    unfold reverseRank
    omega
  · intro v
    have := sc.lt v
    rw [sc.mid]
    unfold reverseRank
    omega
  · intro v
    have := sc.lt v
    rw [sc.fst]
    unfold reverseRank
    omega
  · intro x hx y hy xy
    have eq : ({p,q,z} : Finset V) = {z,q,p} := by
      ext a
      simp only [mem_insert, mem_singleton]
      tauto
    rw [← eq] at hx hy
    simp only [mem_sdiff, mem_univ, true_and, sc.split _ hx _ hy xy]
  · exact fun x hx => mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp sc.cj hx⟩
  exact disjoint_left.mpr fun x hx h => (mem_sdiff.mp h).2 (sc.ci hx)

end GPInterval.Rank.Pair
