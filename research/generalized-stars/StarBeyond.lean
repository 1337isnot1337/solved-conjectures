import StarBeyondSize
import StarBeyondMissing
import StarBeyondHit

/-!
# An exact vertex bound beyond forced support

The host cap bounds each clique component by k+1 vertices. A component
larger than k has strictly fewer cliques than a complete k-set. Removing
it gives a strict inequality, so equality restores the smaller support cap.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {E H : Finset (Finset A)}
    {X : Finset A} {k r j D : ℕ}

private theorem oversized_zone (bad : ¬ ShortLinks E 1 (k-1)) (pos : 0 < k) :
    ∃ X ∈ E, k < (zone E X).card := by
  unfold ShortLinks at bad
  push Not at bad
  obtain ⟨P, hp, many⟩ := bad
  obtain ⟨v, rfl⟩ := card_eq_one.mp hp
  obtain ⟨x, hx⟩ := card_pos.mp ((Nat.zero_le _).trans_lt many)
  obtain ⟨X, hX, _⟩ := mem_biUnion.mp (mem_sdiff.mp hx).1
  obtain ⟨ex, vx⟩ := mem_filter.mp hX
  have sub : ((E.filter fun F => {v} ⊆ F).biUnion id) ⊆ zone E X := by
    intro y hy
    obtain ⟨Y, hY, xy⟩ := mem_biUnion.mp hy
    obtain ⟨ey, vy⟩ := mem_filter.mp hY
    exact mem_biUnion.mpr ⟨Y, mem_filter.mpr ⟨ey, not_disjoint_iff.mpr
      ⟨v, singleton_subset_iff.mp vx, singleton_subset_iff.mp vy⟩⟩, xy⟩
  have pv : {v} ⊆ zone E X := vx.trans ((subset_biUnion_of_mem id hX).trans sub)
  have bound := card_le_card (sdiff_subset_sdiff sub (Subset.refl ({v} : Finset A)))
  rw [card_sdiff_of_subset pv, card_singleton] at bound
  exact ⟨X, ex, by omega⟩

private theorem zone_few (size : Uniform E r) (shadow : ∀ F ∈ E, powersetCard (j+1) F ⊆ H)
    (lo : 2 ≤ j) (hi : j+1 ≤ r) (fit : r < k)
    (hit : (j+1)^2 * (k+1-r-1) < k) (cost : D < extraCliqueCost k r j)
    (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ D)
    (sz : (zone E X).card = k+1) : (touching E X).card < k.choose r := by
  have localData (F : Finset A) (hf : F ∈ touching E X) :
      F ⊆ zone E X ∧ F.card = r ∧ powersetCard (j+1) F ⊆ H :=
    ⟨subset_biUnion_of_mem id hf, size F (mem_filter.mp hf).1, shadow F (mem_filter.mp hf).1⟩
  refine double_hit_bound sz fit hit (missing_point sz lo hi fit cost degree ?_) localData
  intro x hx
  obtain ⟨F, hf, xf⟩ := mem_biUnion.mp hx
  exact ⟨F, (localData F hf).1, xf, (localData F hf).2⟩

private theorem rounded_extra {n : ℕ} (pos : 0 < k) (hr : 1 ≤ r) :
    k.choose r + rounded n k r ≤ rounded (n+(k+1)) k r := by
  rw [← Nat.add_assoc]
  exact (rounded_step (n := n) le_rfl pos hr).trans
    ((Nat.le_add_left _ _).trans (rounded_step (x := 1) pos pos hr))

/-- Remove any oversized component. Without one the usual rank-one
estimate applies. The strict loss on removal excludes this case at equality. -/
private theorem beyond_on (lo : 2 ≤ j) (hi : j+1 ≤ r) (fit : r < k)
    (wide : 3*(k+1-r) < k+1) (room : (k+1-r+2)^2 < 4*r)
    (hit : (j+1)^2 * (k+1-r-1) < k) (cost : D < extraCliqueCost k r j)
    (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ D)
    (size : Uniform E r) (cap : ShortLinks E 1 k)
    (shadow : ∀ F ∈ E, powersetCard (j+1) F ⊆ H)
    (V : Finset A) (inside : ∀ F ∈ E, F ⊆ V) :
    E.card ≤ rounded V.card k r ∧
      (E.card = rounded V.card k r → ShortLinks E 1 (k-1)) := by
  induction V using Finset.strongInductionOn generalizing E with
  | _ V ih =>
    by_cases small : ShortLinks E 1 (k-1)
    · have h := small.rank_one size (by omega) V inside
      rw [Nat.sub_add_cancel (show 1 ≤ k by omega)] at h
      exact ⟨h, fun _ => small⟩
    obtain ⟨X, hx, large⟩ := oversized_zone small (by omega)
    have sz := le_antisymm (zone_card size cap fit room hx) large
    have few := zone_few size shadow lo hi fit hit cost degree sz
    have sub : zone E X ⊆ V := by
      intro x hv
      obtain ⟨F, hF, xf⟩ := mem_biUnion.mp hv
      exact inside F (mem_filter.mp hF).1 xf
    obtain ⟨x, xz⟩ := card_pos.mp (show 0 < (zone E X).card by omega)
    have strict : V \ zone E X ⊂ V :=
      ⟨sdiff_subset, fun h => (mem_sdiff.mp (h (sub xz))).2 xz⟩
    let R := E \ touching E X
    have rest : R ⊆ E := sdiff_subset
    have left (Y : Finset A) (hy : Y ∈ R) : Y ⊆ V \ zone E X :=
      subset_sdiff.mpr ⟨inside Y (rest hy),
        zone_disjoint size cap wide hx (rest hy) (mem_sdiff.mp hy).2⟩
    have rem := (ih _ strict (fun Y h => size Y (rest h)) (cap.mono rest)
      (fun Y h => shadow Y (rest h)) left).1
    have total := rounded_extra (n := (V \ zone E X).card) (r := r)
      (show 0 < k by omega) (by omega)
    rw [← sz, card_sdiff_add_card_eq_card sub] at total
    have part : R.card + (touching E X).card = E.card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    have loss : E.card < rounded V.card k r := by omega
    exact ⟨loss.le, fun eq => (loss.ne eq).elim⟩

/-- Beyond the local threshold, equality still forces every vertex to
have at most k-1 other vertices in its incident cliques. -/
theorem beyond_bound [Fintype A] (lo : 2 ≤ j) (hi : j+1 ≤ r) (fit : r < k)
    (wide : 3*(k+1-r) < k+1) (room : (k+1-r+2)^2 < 4*r)
    (hit : (j+1)^2 * (k+1-r-1) < k)
    (rank : HostRankRoom (r-1) j k D) (cost : D < extraCliqueCost k r j)
    (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ D) :
    (cliques H j r).card ≤ rounded (Fintype.card A) k r ∧
      ((cliques H j r).card = rounded (Fintype.card A) k r →
        ShortLinks (cliques H j r) 1 (k-1)) := by
  have cap := cliques_short_of_room (i := 1) (j := j) degree (by omega) hi
    (by omega : r ≤ 1+k) (by simpa using rank)
  simpa using beyond_on lo hi fit wide room hit cost degree (cliques_uniform H j r) cap
    (fun _ hf => (mem_filter.mp hf).2) univ (fun _ _ => subset_univ _)

end Stars
