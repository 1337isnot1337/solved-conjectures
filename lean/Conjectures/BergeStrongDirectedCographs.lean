import Conjectures.BergeStrongDirectedCographs.Strong
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Berge's strong path-partition statement for directed cographs

Formalization of `results/berge-strong-directed-cographs/PROOF.md`.

Main result: `berge_strong_directed_cograph`. Let `G` be a directed cograph on a finite vertex
type and `k` a natural number. For each directed path partition `P` of `G` of minimum cost
`∑ min(k, |p|)` there are `k` pairwise disjoint stable sets (some possibly empty), given as the
color classes of a partial `k`-coloring, such that each path `p` of `P` meets exactly
`min(k, |p|)` of them. The coloring depends on `P`; no common coloring for all optimal partitions
is claimed, and nothing is claimed for digraphs that are not directed cographs, except in the
all-short case.

Other statements of the written proof:

* `CographOn.nested` (Section 1): the vertex set of any maximum `r`-pack of a directed cograph
  contains a maximum `s`-pack for each `s ≤ r`.
* `OrdJoin.piCost_eq` (Section 2): the truncated-cost identity of an ordered join.
* `DisjUnion.strong`, `OrdJoin.strong` (Section 2) and `BiJoin.strong` (Section 3): the strong
  statement passes through the three operations.
* `cost_transform`: the formula `π_k = min_t (kt + n - λ_t)` for every finite digraph.
* `exists_lam_disj` with `lam_disj_le`, `OrdJoin.lam_eq`, `BiJoin.lam_eq`: the packing formulas.
* `berge_strong_of_all_short`: the all-short case for every loopless finite digraph.
* `exists_isOptimal`: every finite digraph has an optimal path partition for every parameter.

No published theorem is assumed. Where the written proof cites the theorem of Aharoni and Hartman
for optimal partitions whose paths all have order greater than `k`, the argument here treats that
case inside the induction on directed cographs. The general all-long theorem is neither used nor
proved. Instead of universal length profiles, only concavity of the packing numbers is used
(`CographOn.concave`).
-/

set_option linter.unusedSectionVars false

namespace BergeStrongDirectedCographs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `G` is a directed cograph: its vertex set is built from single loopless vertices by disjoint
unions, ordered joins and bidirected joins. -/
def IsDirectedCograph (G : Digraph V) : Prop := CographOn G Finset.univ

/-- `P` is a partition of the vertices of `G` into nonempty directed simple paths. A path is the
list of its vertices in order. -/
structure IsPathPartition (G : Digraph V) (P : Finset (List V)) : Prop where
  ne_nil : ∀ p ∈ P, p ≠ []
  nodup : ∀ p ∈ P, p.Nodup
  chain : ∀ p ∈ P, p.IsChain G.Adj
  exists_unique : ∀ v, ∃! p, p ∈ P ∧ v ∈ p

/-- The `k`-cost of a path partition: the sum of `min(k, |p|)` over its paths. -/
def pathCost (k : ℕ) (P : Finset (List V)) : ℕ := ∑ p ∈ P, min k p.length

/-- `P` is a `k`-optimal path partition: no path partition has smaller `k`-cost. -/
def IsOptimal (G : Digraph V) (k : ℕ) (P : Finset (List V)) : Prop :=
  IsPathPartition G P ∧ ∀ Q, IsPathPartition G Q → pathCost k P ≤ pathCost k Q

/-- A partial proper `k`-coloring: vertices with the same color are not joined by an arc. Its
color classes are `k` pairwise disjoint stable sets. -/
def IsPartialColoring (G : Digraph V) {k : ℕ} (c : V → Option (Fin k)) : Prop :=
  ∀ i u v, c u = some i → c v = some i → ¬ G.Adj u v

/-- The colors that occur on the path `p`. -/
def colorsMet {k : ℕ} (c : V → Option (Fin k)) (p : List V) : Finset (Fin k) :=
  Finset.univ.filter fun i => ∃ v ∈ p, c v = some i

/-- The coloring `c` is orthogonal to `P`: each path `p` of `P` meets exactly `min(k, |p|)` color
classes. -/
def IsOrthogonal {k : ℕ} (c : V → Option (Fin k)) (P : Finset (List V)) : Prop :=
  ∀ p ∈ P, (colorsMet c p).card = min k p.length

variable {G : Digraph V} {k : ℕ} {P : Finset (List V)}

/-! ### Transfer between finite sets of paths and packs -/

lemma IsPathPartition.isFull (h : IsPathPartition G P) : IsFull G Finset.univ P.toList := by
  refine ⟨⟨?_, by simp, fun p hp => h.chain p (Finset.mem_toList.1 hp)⟩, fun v _ => ?_⟩
  · rw [List.nodup_flatten]
    refine ⟨fun p hp => h.nodup p (Finset.mem_toList.1 hp), ?_⟩
    refine P.nodup_toList.imp_of_mem fun {p q} hp hq hne v hvp hvq => hne ?_
    exact (h.exists_unique v).unique ⟨Finset.mem_toList.1 hp, hvp⟩ ⟨Finset.mem_toList.1 hq, hvq⟩
  · obtain ⟨p, ⟨hp, hv⟩, -⟩ := h.exists_unique v
    exact List.mem_flatten.2 ⟨p, Finset.mem_toList.2 hp, hv⟩

lemma cost_toList : cost k P.toList = pathCost k P := Finset.sum_map_toList P _

/-- Dropping the padding of a full pack gives a path partition of the same cost. -/
lemma IsFull.exists_partition {L : List (List V)} (h : IsFull G Finset.univ L) :
    ∃ Q, IsPathPartition G Q ∧ pathCost k Q = cost k L := by
  have hmem : ∀ {p}, p ∈ L.filter (fun p => !p.isEmpty) ↔ p ∈ L ∧ p ≠ [] := by
    intro p; simp
  have hf := List.nodup_flatten.1 h.nodup
  have hnd : (L.filter fun p => !p.isEmpty).Nodup := by
    refine (hf.2.sublist List.filter_sublist).imp_of_mem fun {p q} hp _ hd hpq => ?_
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil p (hmem.1 hp).2
    exact hd hv (hpq ▸ hv)
  refine ⟨(L.filter fun p => !p.isEmpty).toFinset, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun p hp => (hmem.1 (List.mem_toFinset.1 hp)).2
  · exact fun p hp => hf.1 p (hmem.1 (List.mem_toFinset.1 hp)).1
  · exact fun p hp => h.chain p (hmem.1 (List.mem_toFinset.1 hp)).1
  · intro v
    obtain ⟨p, hp, hv⟩ := List.mem_flatten.1 (h.cover v (Finset.mem_univ v))
    refine ⟨p, ⟨List.mem_toFinset.2 (hmem.2 ⟨hp, List.ne_nil_of_mem hv⟩), hv⟩, ?_⟩
    rintro q ⟨hq, hvq⟩
    by_contra hne
    have : Std.Symm (List.Disjoint (α := V)) := ⟨fun _ _ h => h.symm⟩
    exact hf.2.forall (hmem.1 (List.mem_toFinset.1 hq)).1 hp hne hvq hv
  · rw [pathCost, List.sum_toFinset _ hnd, cost]
    clear hmem hf hnd h
    induction L with
    | nil => rfl
    | cons p L ih => cases p <;> simp [ih]

lemma IsOptimal.isOpt (h : IsOptimal G k P) : IsOpt G Finset.univ k P.toList := by
  refine ⟨h.1.isFull, fun M hM => ?_⟩
  obtain ⟨Q, hQ, e⟩ := hM.exists_partition (k := k)
  rw [cost_toList, ← e]
  exact h.2 Q hQ

/-- A path never meets more than `min(k, |p|)` color classes. -/
lemma colorsMet_card_le (c : V → Option (Fin k)) (p : List V) :
    (colorsMet c p).card ≤ min k p.length := by
  refine le_min ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k)) ?_
  have hsub : (colorsMet c p).image some ⊆ p.toFinset.image c := by
    intro o ho
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ho
    obtain ⟨v, hv, e⟩ := (Finset.mem_filter.1 hi).2
    exact Finset.mem_image.2 ⟨v, List.mem_toFinset.2 hv, e⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (Option.some_injective _)] at h
  exact h.trans (Finset.card_image_le.trans (List.toFinset_card_le p))

/-- Turn a coloring by natural numbers into a partial coloring by `Fin k`. -/
lemma exists_orthogonal {c : V → ℕ} (hc : IsCol G Finset.univ k c)
    (h : ∀ p ∈ P.toList, min k p.length ≤ (seen c k p).card) :
    ∃ c' : V → Option (Fin k), IsPartialColoring G c' ∧ IsOrthogonal c' P := by
  let c' : V → Option (Fin k) := fun v => if hv : c v < k then some ⟨c v, hv⟩ else none
  have key : ∀ v i, c' v = some i ↔ c v = i := by
    intro v i
    by_cases hv : c v < k
    · simp [c', hv, Fin.ext_iff]
    · have := i.2
      simp only [c', hv, dite_false, reduceCtorEq, false_iff]
      omega
  refine ⟨c', fun i u v hu hv => ?_, fun p hp => ?_⟩
  · rw [key] at hu hv
    exact hc u (Finset.mem_univ u) v (Finset.mem_univ v) (hu.trans hv.symm) (hu ▸ i.2)
  · refine le_antisymm (colorsMet_card_le c' p) ((h p (Finset.mem_toList.2 hp)).trans ?_)
    have hsub : seen c k p ⊆ (colorsMet c' p).image Fin.val := by
      intro i hi
      obtain ⟨⟨v, hv, e⟩, hk⟩ := mem_seen.1 hi
      exact Finset.mem_image.2 ⟨⟨i, hk⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, v, hv, (key v ⟨i, hk⟩).2 e⟩, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-! ### Main theorems -/

/-- **Berge's strong path-partition statement for directed cographs.** For each parameter `k` and
each specified `k`-optimal directed path partition `P` of a directed cograph `G` there is a partial
proper `k`-coloring in which every path `p` of `P` meets exactly `min(k, |p|)` color classes. -/
theorem berge_strong_directed_cograph (hG : IsDirectedCograph G) (k : ℕ) (P : Finset (List V))
    (hP : IsOptimal G k P) :
    ∃ c : V → Option (Fin k), IsPartialColoring G c ∧ IsOrthogonal c P := by
  obtain ⟨c, hc, h⟩ := hG.strong k _ hP.isOpt
  exact exists_orthogonal hc h

/-- **The all-short case**, for every finite loopless digraph: if all paths of a `k`-optimal path
partition have order at most `k`, then it has an orthogonal partial `k`-coloring. -/
theorem berge_strong_of_all_short (hG : ∀ v, ¬ G.Adj v v) (k : ℕ) (P : Finset (List V))
    (hP : IsOptimal G k P) (hs : ∀ p ∈ P, p.length ≤ k) :
    ∃ c : V → Option (Fin k), IsPartialColoring G c ∧ IsOrthogonal c P := by
  obtain ⟨c, hc, h⟩ := exists_col_of_short (fun v _ => hG v) hP.isOpt
    fun p hp => hs p (Finset.mem_toList.1 hp)
  exact exists_orthogonal hc h

end BergeStrongDirectedCographs

namespace BergeStrongDirectedCographs

/-- Every parameter has an optimal path partition, so the main theorem is never vacuous. -/
theorem exists_isOptimal {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) (k : ℕ) :
    ∃ P, IsOptimal G k P := by
  obtain ⟨L, hL⟩ := exists_isOpt G Finset.univ k
  obtain ⟨P, hP, e⟩ := hL.1.exists_partition (k := k)
  refine ⟨P, hP, fun Q hQ => ?_⟩
  rw [e, ← cost_toList]
  exact hL.2 _ hQ.isFull

/-- The truncated-cost identity for an ordered join of directed cographs, without a separate
concavity hypothesis. -/
theorem CographOn.piCost_ordJoin {V : Type*} [DecidableEq V] {G : Digraph V} {A B : Finset V}
    (hA : CographOn G A) (hB : CographOn G B) (hJ : OrdJoin G A B) (k : ℕ) :
    (∀ j ≤ k, piCost G A j + piCost G B (k - j) ≤ piCost G (A ∪ B) k) ∧
      ∃ j ≤ k, piCost G (A ∪ B) k = piCost G A j + piCost G B (k - j) :=
  hJ.piCost_eq hA.concave hB.concave k

end BergeStrongDirectedCographs
