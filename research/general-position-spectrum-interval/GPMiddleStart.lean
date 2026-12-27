import GPPairChoice
import GPPairEnds
import GPPairOrder

/-!
# Starting capacity for a separated middle block

For a path X, a missing target within the capacity of its complement
is at most one more than the anchored capacity after deleting p.
Adding back a vertex with only q as a possible neighbour supplies
that extra place, with an orientation pointing from the vertex to q.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V}
    {X B : Finset V} {x y p q : V} {s : V → ℕ} {t : ℕ}

/-- Extend a maximum anchored set by a source x. A two-step path
starting at x would have to continue out of the sink q. -/
theorem middle_anchor (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (hx : x ∉ B) (only : ∀ v ∈ B, U x v → v = q) :
    ∃ R ⊆ insert x B, x ∈ R ∧ R.card = anchoredCap U q B + 1 ∧
      ∃ D, Orients U D ∧ TransitiveOn D R ∧ ∀ v, U x v → D x v := by
  obtain ⟨D, o⟩ := simple_orientation U sym loopless
  obtain ⟨M, sub, ⟨E, oe, tr, sink⟩, size⟩ := anchored_max o q B
  have rev : TransitiveOn (Bip.rev E) M :=
    fun u hu v hv w hw uv vw => tr w hw v hv u hu vw uv
  have pred : ∀ u ∈ M, u ≠ x → ∀ v ∈ M, Bip.rev E u v → U v x → U u x := by
    intro u hu _ v hv uv vx
    have vq := only v (sub hv) ((sym _ _).mp vx)
    subst v
    exact (sink hv u hu uv).elim
  obtain ⟨F, ofF, tf, _, last⟩ := insert_sink sym loopless (Bip.orients_rev sym oe) rev x pred
  have out : x ∉ M := fun h => hx (sub h)
  refine ⟨insert x M, insert_subset_insert x sub, mem_insert_self ..,
    by rw [card_insert_of_notMem out, size], Bip.rev F, Bip.orients_rev sym ofF, ?_, ?_⟩
  · exact fun u hu v hv w hw uv vw => tf w hw v hv u hu vw uv
  exact fun v e => ((ofF x v).2.2 e).resolve_left (last v)

/-- The anchored orientation gains one vertex even if q is omitted. -/
theorem middle_anchor_le (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (hx : x ∉ B) (only : ∀ v ∈ B, U x v → v = q) :
    anchoredCap U q B + 1 ≤ cap U (insert x B) := by
  obtain ⟨R, sub, _, size, D, o, tr, _⟩ := middle_anchor sym loopless hx only
  exact size.symm.trans_le (trans_bound o sub tr)

/-- If the leaf is selected, its neighbour is a source or sink on
the remaining selection. If the leaf is absent, delete q instead. -/
theorem middle_anchor_ge (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (hx : x ∉ B) (only : ∀ v ∈ B, U x v ↔ v = q) :
    cap U (insert x B) ≤ anchoredCap U q B + 1 := by
  obtain ⟨D, o⟩ := simple_orientation U sym loopless
  obtain ⟨S, E, sub, oe, tr, size⟩ := cap_attained U D o (insert x B)
  have inside (v) (hv : v ∈ S) : v ∈ B ↔ v ≠ x :=
    ⟨fun vb eq => hx (eq ▸ vb), fun ne => (mem_insert.mp (sub hv)).resolve_left ne⟩
  have restrict (z : V) : TransitiveOn E (S.erase z) :=
    fun _ a _ b _ c => tr _ (mem_of_mem_erase a) _ (mem_of_mem_erase b) _ (mem_of_mem_erase c)
  suffices ∃ z, S.erase z ⊆ B ∧ Anchored U q (S.erase z) by
    obtain ⟨z, inc, ok⟩ := this
    have bound := anchored_le inc ok
    rw [card_erase_eq_ite] at bound
    split at bound <;> omega
  by_cases xs : x ∈ S
  case neg =>
    refine ⟨q, ?_, E, oe, restrict q, fun h => (notMem_erase q S h).elim⟩
    intro v hv
    have vs := mem_of_mem_erase hv
    exact (inside v vs).mpr (fun eq => xs (eq ▸ vs))
  have rest : S.erase x ⊆ B := fun _ h =>
    (inside _ (mem_of_mem_erase h)).mpr (mem_erase.mp h).1
  refine ⟨x, rest, ?_⟩
  by_cases qs : q ∈ S.erase x
  case neg => exact ⟨E, oe, restrict x, fun h => (qs h).elim⟩
  have forward {F : Arcs V} (ofF : Orients U F) (tf : TransitiveOn F S) (xq : F x q) :
      Anchored U q (S.erase x) := by
    refine ⟨F, ofF, fun _ a _ b _ c =>
      tf _ (mem_of_mem_erase a) _ (mem_of_mem_erase b) _ (mem_of_mem_erase c), ?_⟩
    intro _ v hv qv
    have xv := tf _ xs _ (mem_of_mem_erase qs) _ (mem_of_mem_erase hv) xq qv
    have vq := (only v (rest hv)).mp ((ofF _ _).1 xv)
    exact loopless q ((ofF q q).1 (vq ▸ qv))
  rcases (oe x q).2.2 ((only q (rest qs)).mpr rfl) with e | e
  · exact forward oe tr e
  exact forward (Bip.orients_rev sym oe)
    (fun u hu v hv w hw uv vw => tr w hw v hv u hu vw uv) e

/-- Force an exclusion order on the complement of X, then omit p
from the selected vertices. If no induced three-vertex path exists
after deleting p, the whole remainder can take q as a sink. -/
theorem middle_start_bound (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (miss : Bip.Missing U t) (ord : PathOrder U X s) (hq : q ∈ (univ \ X).erase p)
    (hi : t ≤ cap U (univ \ X)) : t ≤ anchoredCap U q ((univ \ X).erase p) + 1 := by
  let W := univ \ X
  let T := W.erase p
  have comp : univ \ W = X := Finset.sdiff_sdiff_eq_self (subset_univ _)
  obtain ⟨D, R, state, _, sub, size, gen⟩ := initial U sym loopless W
    (show PathOrder U (univ \ W) s by rwa [comp])
  have high := hi.trans (size.symm.trans_le (score_bound D R gen))
  change t ≤ anchoredCap U q T + 1
  by_cases p3 : ContainsP3 U T
  · obtain ⟨k, inj, exclude⟩ := leaf_order sym loopless hq p3
    obtain ⟨r, one, mono⟩ := refine_blocks k
    obtain ⟨S, sw, E, oe, tr, fwd, many⟩ :=
      selected_order U sym W r (fun _ _ _ _ h => one h) state high miss
    have rest : S.erase p ⊆ T := erase_subset_erase p sw
    have small := exclude _ rest E oe
      (fun _ a _ b _ c => tr _ (mem_of_mem_erase a) _ (mem_of_mem_erase b) _ (mem_of_mem_erase c))
      (by
        intro u hu v hv uv
        have lt := fwd u (mem_of_mem_erase hu) v (mem_of_mem_erase hv) uv
        rcases lt_trichotomy (k u) (k v) with h | h | h
        · exact h
        · exact (lt.ne (congrArg r (inj _ (rest hu) _ (rest hv) h))).elim
        exact (lt.asymm (mono v u h)).elim)
    change (S.erase p).card < anchoredCap U q T at small
    rw [card_erase_eq_ite] at small
    split at small <;> omega
  obtain ⟨F, ofF, dec, step⟩ := key_order sym loopless (fun v => if v = q then 0 else 1)
  have all : Anchored U q T := by
    refine ⟨F, ofF, ?_, ?_⟩
    · intro a ha b hb c hc ab bc
      obtain ⟨ne, direct⟩ := step a b c ab bc
      exact direct (by_contra fun gap =>
        p3 ⟨a, ha, b, hb, c, hc, (ofF _ _).1 ab, (ofF _ _).1 bc, ne, gap⟩)
    intro _ v _ qv
    have vq : v ≠ q := fun eq => loopless q ((ofF q q).1 (eq ▸ qv))
    simpa [vq] using dec q v qv
  have bound := anchored_le (Subset.refl T) all
  have le : t ≤ W.card := hi.trans (size.symm.trans_le (card_le_card sub))
  have drop : W.card ≤ T.card + 1 := by
    unfold T
    rw [card_erase_eq_ite]
    split <;> omega
  omega

/-- Starting capacity after moving p to the path and retaining y. -/
theorem middle_start (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (miss : Bip.Missing U t) (ord : PathOrder U X s) (hq : q ∈ (univ \ X).erase p)
    (hi : t ≤ cap U (univ \ X)) (hy : y ∈ X)
    (only : ∀ v ∈ (univ \ X).erase p, U y v → v = q) :
    t ≤ cap U (insert y ((univ \ X).erase p)) :=
  (middle_start_bound sym loopless miss ord hq hi).trans
    (middle_anchor_le sym loopless (fun h => (mem_sdiff.mp (mem_of_mem_erase h)).2 hy) only)

end GPInterval.Rank.Pair
