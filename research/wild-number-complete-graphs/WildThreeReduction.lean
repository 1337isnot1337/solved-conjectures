import WildThreeQuotas
import WildThreeStages
import WildThreeFrames

/-!
# From local tests to a feasible search branch

The pool may contain extra stars, and a pair test may allow extra pairs.
The two coverage implications only require that every locally admissible
star and pair survive. The theorem is independent of the implementation of
the local judge, canonical labelling and the enumeration of the pool.
-/
namespace WildThree

open Finset
variable {V C : Type*} {E U : Finset V} {forced : Bool} {p x y : V} {n : ℕ}

/-- Delete the spoke to the distinguished vertex. -/
def Star.erase [DecidableEq V] (s : Star U C) (a : V) : Star (U.erase a) C :=
  ⟨s.exceptional, fun i => s.spoke ⟨i.val, (mem_erase.mp i.property).2⟩⟩

namespace Factorization

variable [DecidableEq V] [Fintype C] [DecidableEq C] (F : Factorization V C)

structure Eligible (E : Finset V) (J : Judge C) (forced : Bool) (n : ℕ) (s : Star U C) : Prop where
  role : F.Role forced n s
  proper : Function.Injective s.spoke
  available : ∀ i : U, i.val ∉ F.ends U (s.spoke i)
  old : forced = true → ∀ a ∈ E, a ∈ U → F.Types (s.erase a)
  single : F.Single E J n s

structure Compatible (E : Finset V) (J : Judge C) (n : ℕ) (s t : Star U C) : Prop where
  distinct : ∀ i : U, s.spoke i ≠ t.spoke i
  join : ∃ c, c ∉ s.used ∧ c ∉ t.used ∧
    (F.absent n s → F.absent n t → c ∈ F.missing U) ∧ F.Pair E J n s t c

/-- It suffices that the supplied search accept all admissible inputs. -/
structure Covers (E : Finset V) (J : Judge C) (forced : Bool) (n : ℕ)
    (P : Search (Star U C)) : Prop where
  pool : ∀ s, F.Eligible E J forced n s → s ∈ P.pool
  compatible : ∀ s ∈ P.pool, ∀ t ∈ P.pool, s ≠ t → F.Compatible E J n s t → P.ok s t
  weights : P.w = F.weight forced n
  targets : P.target = target forced n
  absent : P.missing = F.absent n
  exceptional : P.exceptional = fun s => s.exceptional = true

/-- In the forced case every ordinary exterior vertex has one of
the two permitted forms on the original six vertices. -/
def OldTypes (E U : Finset V) (forced : Bool) (n : ℕ) : Prop :=
  forced = true → n = 6 ∧ ∀ a ∈ E, a ∈ U →
    ∀ x ∉ U, x ∉ E → F.Types (F.star E (U.erase a) x)

variable [Fintype V]
open scoped Classical

private theorem exterior (hx : x ∈ F.selected E U forced n) : x ∉ U :=
  mem_compl.mp (mem_filter.mp hx).1

private theorem real_eligible (J : Judge C) (h : F.Local E J) (ex : F.Extra E n)
    (old : F.OldTypes E U forced n) (hx : x ∈ F.selected E U forced n) :
    F.Eligible E J forced n (F.star E U x) := by
  have role := (mem_filter.mp hx).2
  have out := F.exterior hx
  refine ⟨role, F.spoke_inj E out, F.spoke_free E out, ?_, F.single_local J h ex out⟩
  intro hf a ha ha'
  obtain ⟨hn, kind⟩ := old hf
  refine kind a ha ha' x out ?_
  intro hxE
  simp [Role, hn, hf, star, Star.e, hxE] at role

private theorem real_compatible (hv : Fintype.card V = 16) (hc : Fintype.card C = 15)
    (J : Judge C) (h : F.Local E J) (ex : F.Extra E n) (b : F.Base p U n)
    (hx : x ∉ U) (hy : y ∉ U) (hne : x ≠ y) :
    F.Compatible E J n (F.star E U x) (F.star E U y) := by
  refine ⟨F.spoke_distinct E hx hy hne, F.colour x y, F.join_free E hx hy hne,
    by rw [F.symm]; exact F.join_free E hy hx hne.symm, ?_, F.pair_local J h ex hx hy hne⟩
  intro h₁ h₂
  obtain rfl := h₁.1
  exact F.forced_join (E := E) hv hc b (mem_filter.mpr ⟨mem_compl.mpr hx,h₁⟩)
    (mem_filter.mpr ⟨mem_compl.mpr hy,h₂⟩) hne

private theorem quiet_le (E : Finset V) (hv : Fintype.card V = 16) (hc : Fintype.card C = 15)
    (b : F.Base p U n) : (F.quiet E U n).card ≤ 2 := by
  by_cases hn : n = 7
  · subst n
    exact (F.quiet_card E hv hc b).le
  simp [quiet, absent, hn]

/-- The selected real stars form a feasible set for any covering search. -/
theorem feasible (hv : Fintype.card V = 16) (hc : Fintype.card C = 15)
    (J : Judge C) (h : F.Local E J) (ex : F.Extra E n) (b : F.Base p U n)
    (hn : n = 6 ∨ n = 7) (count : (E \ U).card = if forced then 1 else 2)
    (old : F.OldTypes E U forced n) (P : Search (Star U C)) (cov : F.Covers E J forced n P) :
    ∃ S, P.Feasible S := by
  refine ⟨(F.selected E U forced n).image (F.star E U), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
    exact cov.pool _ (F.real_eligible J h ex old hx)
  · refine card_image_le.trans ((card_filter_le _ _).trans ?_)
    rw [card_compl, hv, b.2.1]
  · intro s hs t ht hne
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
    obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
    exact cov.compatible _ (cov.pool _ (F.real_eligible J h ex old hx))
      _ (cov.pool _ (F.real_eligible J h ex old hy)) hne
      (F.real_compatible hv hc J h ex b (F.exterior hx)
        (F.exterior hy) (fun he => hne (he ▸ rfl)))
  · unfold Search.absent
    rw [filter_image]
    refine card_image_le.trans ((card_le_card ?_).trans (F.quiet_le E hv hc b))
    intro x hx
    obtain ⟨hx, hmiss⟩ := mem_filter.mp hx
    rw [cov.absent] at hmiss
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, hmiss⟩
  · unfold Search.exceptions
    rw [filter_image]
    have hle : (E \ U).card ≤ 2 := by rw [count]; split <;> decide
    refine card_image_le.trans ((card_le_card ?_).trans hle)
    intro x hx
    obtain ⟨hx, hex⟩ := mem_filter.mp hx
    rw [cov.exceptional] at hex
    exact mem_sdiff.mpr ⟨of_decide_eq_true hex, F.exterior hx⟩
  · intro i
    rw [cov.targets, cov.weights, sum_image]
    · exact F.selected_quota hv hc b hn count i
    intro x hx y hy he
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < U.card by rw [b.2.1]; decide)
    by_contra hne
    exact F.spoke_distinct E (F.exterior hx) (F.exterior hy) hne ⟨u,hu⟩
      (congrArg (fun s : Star U C => s.spoke ⟨u,hu⟩) he)

end Factorization
end WildThree
