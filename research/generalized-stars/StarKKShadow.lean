import StarResidual
import Mathlib.Combinatorics.SetFamily.KruskalKatona

/-!
# A colex comparison across a complete layer

Write the shadow of a uniform family as a union of families of subsets.
Mathlib's iterated Kruskal–Katona theorem compares these unions directly.
An initial segment just past the complete layer on t points splits at the
next point into that whole layer and a link on the same t points.
-/

namespace Stars.KK
open Finset Finset.Colex

variable {α : Type*} [DecidableEq α] {n m u t a : ℕ}

/-- The shadow of a complete uniform family. -/
theorem complete_shadow (X : Finset α) (gap : u ≤ m) (fit : m ≤ X.card) :
    (powersetCard m X).biUnion (powersetCard u) = powersetCard u X := by
  ext P
  constructor
  · intro mem
    obtain ⟨F, hf, pf⟩ := mem_biUnion.mp mem
    obtain ⟨sub, size⟩ := mem_powersetCard.mp pf
    exact mem_powersetCard.mpr ⟨sub.trans (mem_powersetCard.mp hf).1, size⟩
  intro mem
  obtain ⟨sub, size⟩ := mem_powersetCard.mp mem
  obtain ⟨F, pf, fx, hf⟩ := exists_subsuperset_card_eq sub (size.trans_le gap) fit
  exact mem_biUnion.mpr ⟨F, mem_powersetCard.mpr ⟨fx, hf⟩, mem_powersetCard.mpr ⟨pf, size⟩⟩

/-- Separate the sets avoiding a point from the link at that point. -/
theorem split_card (E : Finset (Finset α)) (x : α) :
    (linkFamily E {x}).card + (E.filter (x ∉ ·)).card = E.card := by
  rw [linkFamily_card, linkDegree]
  simpa only [singleton_subset_iff] using
    (card_filter_add_card_filter_not (s := E) ({x} ⊆ ·))

/-- The two contributions to the shadow are disjoint according to whether
the marked point occurs. There can be additional sets avoiding x. -/
theorem split_shadow (E : Finset (Finset α)) (x : α) (u : ℕ) :
    ((E.filter (x ∉ ·)).biUnion (powersetCard (u+1))).card +
      ((linkFamily E {x}).biUnion (powersetCard u)).card ≤
        (E.biUnion (powersetCard (u+1))).card := by
  let D := (E.filter (x ∉ ·)).biUnion (powersetCard (u+1))
  let L := (linkFamily E {x}).biUnion (powersetCard u)
  have hit (P) (hp : P ∈ L) : x ∉ P ∧ insert x P ∈ E.biUnion (powersetCard (u+1)) := by
    obtain ⟨F, hf, pf⟩ := mem_biUnion.mp hp
    obtain ⟨G, hg, rfl⟩ := mem_image.mp hf
    obtain ⟨edge, xg⟩ := mem_filter.mp hg
    obtain ⟨sub, size⟩ := mem_powersetCard.mp pf
    have out : x ∉ P := fun h => (mem_sdiff.mp (sub h)).2 (mem_singleton_self _)
    exact ⟨out, mem_biUnion.mpr ⟨G, edge, mem_powersetCard.mpr
      ⟨insert_subset (singleton_subset_iff.mp xg) (sub.trans sdiff_subset),
       by rw [card_insert_of_notMem out, size]⟩⟩⟩
  have inj : Set.InjOn (insert x) (↑L : Set (Finset α)) := by
    intro P hp Q hq eq
    simpa only [erase_insert (hit P hp).1, erase_insert (hit Q hq).1] using
      congrArg (fun R : Finset α => R.erase x) eq
  have dis : Disjoint D (L.image (insert x)) := by
    apply disjoint_left.mpr
    intro P hp hx
    obtain ⟨Q, _, rfl⟩ := mem_image.mp hx
    obtain ⟨F, hf, sub⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp hf).2 ((mem_powersetCard.mp sub).1 (mem_insert_self ..))
  change D.card + L.card ≤ _
  rw [← card_image_of_injOn inj, ← card_union_of_disjoint dis]
  apply card_le_card
  refine union_subset ?_ ?_
  · intro P hp
    obtain ⟨F, hf, sub⟩ := mem_biUnion.mp hp
    exact mem_biUnion.mpr ⟨F, (mem_filter.mp hf).1, sub⟩
  intro P hp
  obtain ⟨Q, hq, rfl⟩ := mem_image.mp hp
  exact (hit Q hq).2

/-- Removing the marked point lowers the uniformity by one. -/
theorem link_uniform {E : Finset (Finset α)} (unif : Uniform E (m+1)) (x : α) :
    Uniform (linkFamily E {x}) m := by
  intro F hf
  obtain ⟨G, hg, rfl⟩ := mem_image.mp hf
  obtain ⟨mem, sub⟩ := mem_filter.mp hg
  rw [card_sdiff_of_subset sub, unif G mem, card_singleton, Nat.succ_sub_one]

private theorem iterated_shadow {E : Finset (Finset α)} (unif : Uniform E m) (le : u ≤ m) :
    shadow^[m-u] E = E.biUnion (powersetCard u) := by
  ext P
  rw [mem_shadow_iterate_iff_exists_mem_card_add, mem_biUnion]
  refine exists_congr fun F => and_congr_right fun hf => ?_
  rw [mem_powersetCard, unif F hf]
  exact and_congr_right fun _ => by omega

variable {E C : Finset (Finset (Fin n))}

/-- Compare the union of the u-shadows with an initial segment. -/
private theorem shadow_compare (unif : Uniform E m) (le : u ≤ m)
    (init : IsInitSeg C m) (size : C.card ≤ E.card) :
    (C.biUnion (powersetCard u)).card ≤ (E.biUnion (powersetCard u)).card := by
  have hu : Uniform C m := fun _ h => init.1 h
  rw [← iterated_shadow hu le, ← iterated_shadow unif le]
  exact iterated_kk (fun F h => unif F h) size init

/-- Trim an initial segment to any smaller size by removing its last member. -/
private theorem trim_segment (init : IsInitSeg C m) (le : a ≤ C.card) :
    ∃ D ⊆ C, IsInitSeg D m ∧ D.card = a := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    rcases le.eq_or_lt with eq | lt
    · exact ⟨C, Subset.rfl, init, eq.symm⟩
    obtain ⟨X, hx, top⟩ := exists_max_image C toColex
      (card_pos.mp (show 0 < C.card by omega))
    have next : IsInitSeg (C.erase X) m := by
      refine ⟨fun Y hy => init.1 (mem_erase.mp hy).2, ?_⟩
      rintro Y Z hy ⟨zy, size⟩
      have mem := (mem_erase.mp hy).2
      exact mem_erase.mpr ⟨fun eq => (zy.trans_le (top Y mem)).ne (congrArg toColex eq),
        init.2 mem ⟨zy, size⟩⟩
    obtain ⟨D, sub, segment, size⟩ := ih _ (erase_ssubset hx) next
      (by rw [card_erase_of_mem hx]; omega)
    exact ⟨D, sub.trans (erase_subset ..), segment, size⟩

private theorem initial_lt (z : Fin n) (m : ℕ) : IsInitSeg (powersetCard m (Iio z)) m := by
  refine ⟨Set.sized_powersetCard _ _, ?_⟩
  rintro X Y hx ⟨lt, size⟩
  exact mem_powersetCard.mpr ⟨fun y hy => mem_Iio.mpr
    (forall_lt_mono lt.le (fun _ h => mem_Iio.mp ((mem_powersetCard.mp hx).1 h)) _ hy), size⟩

private theorem initial_le (z : Fin n) (m : ℕ) : IsInitSeg (powersetCard m (Iic z)) m := by
  refine ⟨Set.sized_powersetCard _ _, ?_⟩
  rintro X Y hx ⟨lt, size⟩
  exact mem_powersetCard.mpr ⟨fun y hy => mem_Iic.mpr
    (forall_le_mono lt.le (fun _ h => mem_Iic.mp ((mem_powersetCard.mp hx).1 h)) _ hy), size⟩

/-- If the cardinality fits in the layer below z, compare on that layer. -/
theorem on_layer (unif : Uniform E m) (le : u ≤ m) (z : Fin n)
    (small : E.card ≤ z.val.choose m) :
    ∃ D ⊆ powersetCard m (Iio z), D.card = E.card ∧
      (D.biUnion (powersetCard u)).card ≤ (E.biUnion (powersetCard u)).card := by
  obtain ⟨D, sub, init, size⟩ := trim_segment (initial_lt z m)
    (a := E.card) (by rw [card_powersetCard, Fin.card_Iio]; exact small)
  exact ⟨D, sub, size, shadow_compare unif le init size.le⟩

/-- Crossing a complete layer gives its full shadow plus at least the
shadow of a family on the same points, with one lower rank. -/
theorem over_layer (unif : Uniform E (m+1)) (le : u ≤ m) (z : Fin n)
    (fit : m+1 ≤ z.val) (low : z.val.choose (m+1) < E.card)
    (high : E.card ≤ (z.val+1).choose (m+1)) :
    ∃ D ⊆ powersetCard m (Iio z), D.card + z.val.choose (m+1) = E.card ∧
      z.val.choose (u+1) + (D.biUnion (powersetCard u)).card ≤
        (E.biUnion (powersetCard (u+1))).card := by
  obtain ⟨C, sub, init, size⟩ := trim_segment (initial_le z (m+1))
    (a := E.card) (by rw [card_powersetCard, Fin.card_Iic]; exact high)
  have below : powersetCard (m+1) (Iio z) ⊆ C := by
    rcases (initial_lt z (m+1)).total init with h | h
    · exact h
    have := card_le_card h
    rw [size, card_powersetCard, Fin.card_Iio] at this
    exact (low.not_ge this).elim
  have split : C.filter (z ∉ ·) = powersetCard (m+1) (Iio z) := by
    ext F
    constructor
    · intro hf
      obtain ⟨mem, out⟩ := mem_filter.mp hf
      refine mem_powersetCard.mpr ⟨fun x hx => mem_Iio.mpr ?_, init.1 mem⟩
      exact lt_of_le_of_ne (mem_Iic.mp ((mem_powersetCard.mp (sub mem)).1 hx))
        (fun eq => out (eq ▸ hx))
    intro hf
    exact mem_filter.mpr ⟨below hf, fun h =>
      (lt_irrefl z) (mem_Iio.mp ((mem_powersetCard.mp hf).1 h))⟩
  refine ⟨linkFamily C {z}, ?_, ?_, ?_⟩
  · intro F hf
    refine mem_powersetCard.mpr ⟨?_, link_uniform (fun _ h => init.1 h) z F hf⟩
    obtain ⟨G, hg, rfl⟩ := mem_image.mp hf
    obtain ⟨mem, _⟩ := mem_filter.mp hg
    intro x hx
    obtain ⟨xg, out⟩ := mem_sdiff.mp hx
    exact mem_Iio.mpr (lt_of_le_of_ne (mem_Iic.mp ((mem_powersetCard.mp (sub mem)).1 xg))
      (fun eq => out (mem_singleton.mpr eq)))
  · have eq := split_card C z
    rwa [split, card_powersetCard, Fin.card_Iio, size] at eq
  have cmp := (split_shadow C z u).trans (shadow_compare unif (Nat.succ_le_succ le) init size.le)
  rwa [split, complete_shadow _ (Nat.succ_le_succ le) (by rwa [Fin.card_Iio]),
    card_powersetCard, Fin.card_Iio] at cmp

end Stars.KK
