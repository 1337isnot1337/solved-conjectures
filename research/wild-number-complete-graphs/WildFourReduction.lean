import WildFourQuotas
import WildFourAnchor
import WildFourStages
import WildFourFrames
import WildFourCapacity

/-!
# From local tests to a feasible search branch

The pool and join lists may contain extra possibilities. Every admissible
star and join must survive, and the terminal guard must accept selections
that pass the capacity bound. The reduction is independent of the actual
scoring procedure, canonical labelling and the enumeration of the pool.
-/
namespace WildFour
open Finset

variable {V C : Type*} {E U W : Finset V} {f : Family} {a p x y : V} {n : ℕ}

/-- Keep just the spokes on the smaller set. -/
def Star.restrict (s : Star U C) (h : W ⊆ U) : Star W C :=
  ⟨s.exceptional, fun i => s.spoke ⟨i.val, h i.property⟩⟩

namespace Factorization

variable [DecidableEq V] [Fintype C] [DecidableEq C] (F : Factorization V C)

/-- Vertex a is the last vertex of the presentation. W is the distinguished
rainbow five-set in the saturated cases, and the empty set otherwise. -/
structure Eligible (E W : Finset V) (a : V) (J : Judge C) (f : Family) (s : Star U C) : Prop where
  role : F.Role f.forced f.n s
  proper : Function.Injective s.spoke
  available : ∀ i : U, i.val ∉ F.ends U (s.spoke i)
  slack : f = .P → F.Allowed 3 (s.restrict (erase_subset a U))
  old : f = .S0 → F.Types (s.restrict (erase_subset a U))
  rank : f.sat = true → ∀ h : W ⊆ U, F.carries (s.restrict h) = 2 + s.e
  single : F.Single E W J f s

structure Join (E W : Finset V) (J : Judge C) (f : Family) (s t : Star U C) (c : C) : Prop where
  distinct : ∀ i : U, s.spoke i ≠ t.spoke i
  left : c ∉ s.used
  right : c ∉ t.used
  absent : F.absent f.n s → F.absent f.n t → c ∈ F.missing U
  pair : F.Pair E W J f s t c

/-- In O7 a single assignment of joining colours on each triangle must
pass the tests on every choice of four base vertices. Different triangles
are allowed to use different assignments. -/
def Triangles (E W : Finset V) (J : Judge C) (f : Family)
    (t : Finset (Star U C)) : Prop :=
  f = .O7 → ∀ s : Fin 3 ↪ Star U C, (∀ i, s i ∈ t) →
    ∃ d : Fin 3 → Fin 3 → C, (∀ i j, d i j = d j i) ∧
      (∀ i j, i ≠ j → F.Join E W J f (s i) (s j) (d i j)) ∧
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k → d i j ≠ d i k) ∧
      F.patch E W J f s (fun i j => if i = j then none else some (d i j))

/-- Coverage and pruning hypotheses on the supplied search. -/
structure Covers (E W : Finset V) (a : V) (J : Judge C) (f : Family)
    (P : Search (Star U C)) : Prop where
  pool : ∀ s, F.Eligible E W a J f s → s ∈ P.pool
  compatible : ∀ s ∈ P.pool, ∀ t ∈ P.pool, s ≠ t → ∀ c, F.Join E W J f s t c → P.ok s t
  weights : P.w = F.weight f.forced f.n
  targets : P.target = f.target
  absent : P.missing = F.absent f.n
  exceptional : P.exceptional = fun s => s.exceptional = true
  limit : P.limit = f.limit
  terminal : ∀ t ⊆ P.pool, F.Capacity (F.Join E W J f) t →
    F.Triangles E W J f t → P.guard t

/-- Additional tests specific to exterior stars of a given family. -/
structure StarRules (E W U : Finset V) (a : V) (f : Family) : Prop where
  sub : W ⊆ U
  slack : f = .P → ∀ x ∉ U, F.Allowed 3 (F.star E (U.erase a) x)
  old : f = .S0 → ∀ x ∉ U, x ∉ E → F.Types (F.star E (U.erase a) x)
  rank : f.sat = true → ∀ x ∉ W, F.carries (F.star E W x) = 2 + (F.star E W x).e

variable [Fintype V]
open scoped Classical

private theorem exterior {forced : Bool} (hx : x ∈ F.selected E U forced n) : x ∉ U :=
  mem_compl.mp (mem_filter.mp hx).1

private theorem ordinary_zero (hx : x ∈ F.selected E U Family.S0.forced Family.S0.n) : x ∉ E := by
  have role := (mem_filter.mp hx).2
  intro hxE
  simp [Role, Family.n, Family.forced, star, Star.e, hxE] at role

private theorem real_eligible (he : E.card = 3) (J : Judge C) (h : F.Local E J)
    (ex : F.Extra E W f) (r : F.StarRules E W U a f)
    (hx : x ∈ F.selected E U f.forced f.n) :
    F.Eligible E W a J f (F.star E U x) := by
  have out := F.exterior hx
  refine ⟨(mem_filter.mp hx).2, F.spoke_inj E out, F.spoke_free E out, ?_, ?_, ?_,
    F.single_local he J h ex r.sub out⟩
  · exact fun hf => r.slack hf x out
  · rintro rfl
    exact r.old rfl x out (F.ordinary_zero hx)
  · exact fun hf hs => r.rank hf x (fun hw => out (hs hw))

private theorem real_join (hv : Fintype.card V = 16) (hc : Fintype.card C = 15)
    (he : E.card = 3) (J : Judge C) (h : F.Local E J) (ex : F.Extra E W f)
    (sub : W ⊆ U) (b : F.Base p U f.n) (hx : x ∉ U) (hy : y ∉ U) (hne : x ≠ y) :
    F.Join E W J f (F.star E U x) (F.star E U y) (F.colour x y) := by
  refine ⟨F.spoke_distinct E hx hy hne, F.join_free E hx hy hne,
    by rw [F.symm]; exact F.join_free E hy hx hne.symm, ?_, F.pair_local he J h ex sub hx hy hne⟩
  intro h₁ h₂
  have hn := h₁.1
  rw [hn] at b
  unfold absent at h₁ h₂
  rw [hn] at h₁ h₂
  exact F.forced_join (E := E) hv hc b (mem_filter.mpr ⟨mem_compl.mpr hx,h₁⟩)
    (mem_filter.mpr ⟨mem_compl.mpr hy,h₂⟩) hne

private theorem quiet_le (E : Finset V) (hv : Fintype.card V = 16) (hc : Fintype.card C = 15)
    (b : F.Base p U n) : (F.quiet E U n).card ≤ 2 := by
  by_cases hn : n = 7
  · subst n
    exact (F.quiet_card E hv hc b).le
  simp [quiet, absent, hn]

omit [Fintype V] in
/-- Lift a triangle of selected stars to its actual centres and use their
three joining colours at once. -/
theorem triangles (he : E.card = 3) (J : Judge C) (h : F.Local E J)
    (ex : F.Extra E W f) (sub : W ⊆ U) {D : Finset V} (out : ∀ x ∈ D, x ∉ U)
    (allow : ∀ x ∈ D, ∀ y ∈ D, x ≠ y →
      F.Join E W J f (F.star E U x) (F.star E U y) (F.colour x y)) :
    ∀ t ⊆ D.image (F.star E U), F.Triangles E W J f t := by
  intro t ht _ s hs
  choose g hg eq using (fun i => mem_image.mp (ht (hs i)))
  let e : Fin 3 ↪ V := ⟨g, fun i j heq =>
    s.injective ((eq i).symm.trans ((congrArg (F.star E U) heq).trans (eq j)))⟩
  have stars : (fun i => F.star E U (e i)) = s := funext eq
  refine ⟨fun i j => F.colour (e i) (e j), fun i j => F.symm _ _, ?_, ?_, ?_⟩
  · intro i j ne
    rw [← stars]
    exact allow (e i) (hg i) (e j) (hg j) (e.injective.ne ne)
  · intro i j k ij ik jk same
    exact e.injective.ne jk (F.colour_inj (e.injective.ne ij) (e.injective.ne ik) same)
  · have patch := F.patch_local he J h ex sub e (fun i => out _ (hg i))
    rw [stars] at patch
    simpa [paint] using patch

/-- The selected real stars form a feasible set for every covering search,
including the capacity constraint on every partial choice. -/
theorem feasible (hv : Fintype.card V = 16) (hc : Fintype.card C = 15)
    (he : E.card = 3) (J : Judge C) (h : F.Local E J) (ex : F.Extra E W f)
    (b : F.Base p U f.n) (count : (E ∩ U).card = f.flags) (r : F.StarRules E W U a f)
    (P : Search (Star U C)) (cov : F.Covers E W a J f P) :
    ∃ S, P.Feasible S := by
  let D := F.selected E U f.forced f.n
  have out : ∀ x ∈ D, x ∉ U := fun _ hx => F.exterior hx
  have sub : D.image (F.star E U) ⊆ P.pool := by
    intro s hs
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
    exact cov.pool _ (F.real_eligible he J h ex r hx)
  have allow : ∀ x ∈ D, ∀ y ∈ D, x ≠ y →
      F.Join E W J f (F.star E U x) (F.star E U y) (F.colour x y) :=
    fun _ hx _ hy hne => F.real_join hv hc he J h ex r.sub b (out _ hx) (out _ hy) hne
  refine ⟨D.image (F.star E U), sub, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine card_image_le.trans ((card_filter_le _ _).trans ?_)
    rw [card_compl, hv, b.2.1]
  · intro s hs t ht hne
    have accept := cov.compatible _ (sub hs) _ (sub ht) hne
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
    obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
    exact accept _ (allow x hx y hy (fun eq => hne (eq ▸ rfl)))
  · unfold Search.absent
    rw [filter_image]
    refine card_image_le.trans ((card_le_card ?_).trans (F.quiet_le E hv hc b))
    intro x hx
    obtain ⟨hx, hmiss⟩ := mem_filter.mp hx
    rw [cov.absent] at hmiss
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, hmiss⟩
  · unfold Search.exceptions
    rw [filter_image, cov.limit]
    refine card_image_le.trans ?_
    by_cases hf : f = .S0
    · subst f
      refine (card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)).le
      intro x hx
      obtain ⟨hx, hex⟩ := mem_filter.mp hx
      rw [cov.exceptional] at hex
      exact F.ordinary_zero hx (of_decide_eq_true hex)
    have hle : (E \ U).card ≤ f.limit := by
      rw [card_sdiff, inter_comm U E, he, count]
      cases f <;> first | decide | contradiction
    refine (card_le_card ?_).trans hle
    intro x hx
    obtain ⟨hx, hex⟩ := mem_filter.mp hx
    rw [cov.exceptional] at hex
    exact mem_sdiff.mpr ⟨of_decide_eq_true hex, out _ hx⟩
  · intro i
    rw [cov.targets, cov.weights, sum_image]
    · exact F.selected_quota hv hc he f b count i
    intro x hx y hy eq
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < U.card by rw [b.2.1]; decide)
    by_contra hne
    exact F.spoke_distinct E (out _ hx) (out _ hy) hne ⟨u,hu⟩
      (congrArg (fun s : Star U C => s.spoke ⟨u,hu⟩) eq)
  · exact fun t ht => cov.terminal t (ht.trans sub) (F.capacity hv b.2.1 E _ out allow t ht)
      (F.triangles he J h ex r.sub out allow t ht)

end Factorization
end WildFour
