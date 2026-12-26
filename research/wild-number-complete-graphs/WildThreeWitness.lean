import WildThreeCore
import WildThreeReduction
import WildThreeRainbow

/-!
# A successful branch from a rainbow five-set

A presentation specifies the seven-set, a two-double deletion and the
type of its seventh vertex. The search runs on the original labels here.
Equivalence under relabelling, the concrete local test and the computational
search results are separate from this reduction.
-/
namespace WildThree.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C] (F : Factorization V C)
    {E U : Finset V} {forced : Bool} {p a : V} {n : ℕ}

/-- Conditions on the initial seven vertices. The extra vertex may be
exceptional only in the forced case. -/
structure Presentation (E : Finset V) (J : Judge C) (U : Finset V) (forced : Bool)
    (n : ℕ) : Prop where
  size : U.card = 7
  clean : F.NoTriple U
  doubles : (F.doubles U).card = n
  shape : n = 6 ∨ n = 7
  forced_six : forced = true → n = 6
  tested : F.BaseTest E J U
  faces : ∀ x ∈ U, 2 ≤ (F.doubles (U.erase x)).card
  source : ∃ a ∈ U, (forced = true ↔ a ∈ E) ∧ Disjoint E (U.erase a) ∧ F.Core (U.erase a) ∧
    Function.Injective (F.star E (U.erase a) a).spoke ∧
    (∀ i : U.erase a, i.val ∉ F.ends (U.erase a) ((F.star E (U.erase a) a).spoke i)) ∧
    F.hits (F.star E (U.erase a) a) = 0 ∧ F.carries (F.star E (U.erase a) a) + n = 8

/-- The extension brings in two missing colours for six doubles,
and one for seven doubles. None of the old doubles may be touched. -/
theorem extension (E : Finset V) (hc : Fintype.card C = 15)
    (b : F.Base p U n) (ha : a ∈ U) (core : F.Core (U.erase a)) :
    F.hits (F.star E (U.erase a) a) = 0 ∧ F.carries (F.star E (U.erase a) a) + n = 8 := by
  constructor
  · apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro c hm
    obtain ⟨hd, hu⟩ := mem_filter.mp hm
    have h4 := (mem_filter.mp hd).2
    have count := F.insert_count (notMem_erase a U) c
    rw [insert_erase ha, h4, ite_eq_left ((F.mem_used E (notMem_erase a U) c).mp hu)] at count
    have := b.2.2.1 c
    omega
  · have face := F.relation core.2.1
    rw [core.1, core.2.2, hc] at face
    have miss := F.missing_insert E (notMem_erase a U)
    rw [insert_erase ha] at miss
    have := F.missing_card hc b
    omega

private theorem present (hc : Fintype.card C = 15) (J : Judge C) (h : F.Local E J)
    (b : F.Base p U n) (hn : n = 6 ∨ n = 7) (hf : forced = true → n = 6)
    (ha : a ∈ U) (flag : forced = true ↔ a ∈ E) (out : Disjoint E (U.erase a))
    (core : F.Core (U.erase a)) : F.Presentation E J U forced n := by
  refine ⟨b.2.1, b.2.2.1, b.2.2.2.1, hn, hf, F.base_local J h U, ?_, a, ha, flag, out, core,
    F.spoke_inj E (notMem_erase a U), F.spoke_free E (notMem_erase a U),
    F.extension E hc b ha core⟩
  intro x hx
  have size : (U.erase x).card = 6 := by rw [card_erase_of_mem hx, b.2.1]
  have clean : F.NoTriple (U.erase x) := by
    intro c
    have hc' := F.insert_count (notMem_erase x U) c
    rw [insert_erase hx] at hc'
    have := b.2.2.1 c
    split at hc' <;> omega
  have bound := F.relation clean
  rw [size, hc] at bound
  have := h.six _ size
  omega

/-- Every ordered search covering the specified local tests has a successful branch. -/
def Survives (E : Finset V) (J : Judge C) (U : Finset V) (forced : Bool) (n : ℕ) : Prop :=
  ∀ (P : Search (Star U C)), F.Covers E J forced n P →
    ∀ (_ : LinearOrder (Star U C)), P.Ordered → P.Success 0 ∅

variable [Fintype V]

private theorem survive (hv : Fintype.card V = 16) (hc : Fintype.card C = 15)
    (J : Judge C) (h : F.Local E J) (ex : F.Extra E n) (b : F.Base p U n)
    (hn : n = 6 ∨ n = 7) (count : (E \ U).card = if forced then 1 else 2)
    (old : F.OldTypes E U forced n) : F.Survives E J U forced n := by
  intro P cov ord ordered
  obtain ⟨_, good⟩ := F.feasible hv hc J h ex b hn count old P cov
  exact P.complete_of_feasible ordered good

private theorem ordinary (hv : Fintype.card V = 16) (hc : Fintype.card C = 15)
    (he : E.card = 2) (J : Judge C) (h : F.Local E J) (ex : F.Extra E n)
    (b : F.Base p U n) (hn : n = 6 ∨ n = 7) (out : Disjoint E U) :
    F.Presentation E J U false n ∧ F.Survives E J U false n := by
  obtain ⟨a,ha,core⟩ := b.2.2.2.2
  have absent : a ∉ E := disjoint_right.mp out ha
  refine ⟨F.present hc J h b hn (by simp) ha (by simp [absent])
    (out.mono_right (erase_subset _ _)) core, ?_⟩
  exact F.survive hv hc J h ex b hn (by simp [sdiff_eq_self_of_disjoint out, he]) (by simp [OldTypes])

/-- Pick an ordinary six-double base first whenever one exists. This
justifies imposing the extra local prohibition on seven-double bases. -/
theorem branch (hv : Fintype.card V = 16) (hc : Fintype.card C = 15)
    (he : E.card = 2) (J : Judge C) (h : F.Local E J) :
    ∃ U forced n, F.Presentation E J U forced n ∧ F.Survives E J U forced n := by
  have ex6 : F.Extra E 6 := by simp [Extra]
  by_cases six : ∃ U p, Disjoint E U ∧ F.Base p U 6
  · obtain ⟨U, p, out, b⟩ := six
    exact ⟨U, false, 6, F.ordinary hv hc he J h ex6 b (.inl rfl) out⟩
  obtain ⟨T, ht, core⟩ := F.core_pair hv hc he h.six (F.rainbow_pair hv he)
  rcases F.anchor hc he ht core with ⟨U, p, n, hp, out, b, hn⟩ | ⟨U, p, a, eq, b, ha, core', old⟩
  · have ex : F.Extra E n := by
      intro _ W clear h7 clean hd
      exact six ⟨W, p, clear, F.six_base hc (disjoint_left.mp clear hp) h7 clean hd h.six⟩
    exact ⟨U, false, n, F.ordinary hv hc he J h ex b hn out⟩
  have only : ∀ v ∈ E, v ∈ U → v = a := by
    intro v hv' hu
    rcases (show v = a ∨ v = p by simpa [eq] using hv') with rfl | rfl
    · rfl
    exact (b.1 hu).elim
  have out : Disjoint E (U.erase a) := by
    refine disjoint_left.mpr fun x hx h' => ?_
    exact (mem_erase.mp h').1 (only x hx (mem_erase.mp h').2)
  have count : E \ U = {p} := by
    ext x
    rw [eq, mem_sdiff, mem_insert, mem_singleton]
    have hp := b.1
    grind
  have types : F.OldTypes E U true 6 := by
    intro _
    refine ⟨rfl, fun v hv' hu => ?_⟩
    rw [only v hv' hu]
    exact old
  exact ⟨U, true, 6, F.present hc J h b (.inl rfl) (by simp) ha (by simp [eq]) out core',
    F.survive hv hc J h ex6 b (.inl rfl) (by simp [count]) types⟩

/-- For each admissible presentation, exhibit a covering pool, an order
respecting the stages and failure of the ordered search. This is the
finite exclusion hypothesis, left to the separate computation. -/
def Excluded (E : Finset V) (J : Judge C) : Prop :=
  ∀ U forced n, F.Presentation E J U forced n →
    ∃ P : Search (Star U C), F.Covers E J forced n P ∧
      ∃ _ : LinearOrder (Star U C), P.Ordered ∧ ¬ P.Success 0 ∅

/-- Conditional reduction. If the covering searches all fail then some
six-set misses fewer than two colours or a seven-frame fails the local test. -/
theorem local_obstruction (hv : Fintype.card V = 16) (hc : Fintype.card C = 15)
    (he : E.card = 2) (J : Judge C) (none : F.Excluded E J) :
    (∃ T : Finset V, T.card = 6 ∧ (F.missing T).card < 2) ∨
    (∃ f : Fin 7 ↪ V, ¬ J (fun i j => F.paint (f i) (f j)) (fun i => decide (f i ∈ E))) := by
  classical
  by_contra fail
  push Not at fail
  obtain ⟨U, forced, n, present, survive⟩ := F.branch hv hc he J ⟨fail.1, fail.2⟩
  obtain ⟨P, cov, ord, ordered, stop⟩ := none U forced n present
  exact stop (survive P cov ord ordered)

end WildThree.Factorization
