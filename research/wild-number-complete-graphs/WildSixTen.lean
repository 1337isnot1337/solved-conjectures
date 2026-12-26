import WildFourTen
import WildFiveCollision

/-!
# Ten prescribed vertices do not suffice

Use the matching rows of `tenExample` in `WildFourTen`. For a seven-set,
sum n(n−2) over the fifteen endpoint counts n. By `collision_mass` this
is eight times its weight. The finite evaluation uses kernel reduction.
-/

namespace WildFour.Factorization
open Finset

private def labels : List (Fin 16) := [0,1,2,3,4,5,6,7,8,9]

private theorem labels_distinct : labels.Nodup := by decide +kernel

private noncomputable def cost (L : List (Fin 16)) : ℕ :=
  ((List.finRange 15).map fun c =>
    let n := L.countP fun x => L.contains (tenExample.mate c x)
    n * (n - 2)).sum

private theorem checked :
    ((labels.sublistsLen 7).all fun L => decide (64 ≤ cost L)) = true := by
  decide +kernel

private theorem scaled (L : List (Fin 16)) (nd : L.Nodup) :
    8 * (tenExample.collisions L.toFinset).card = cost L := by
  have counts (c : Fin 15) : (tenExample.ends L.toFinset c).card =
      L.countP fun x => L.contains (tenExample.mate c x) := by
    have eq : tenExample.ends L.toFinset c =
        (L.filter fun x => L.contains (tenExample.mate c x)).toFinset := by
      ext x
      simp only [ends, mem_filter, List.mem_toFinset, List.mem_filter, List.contains_iff_mem]
    rw [eq, List.toFinset_card_of_nodup (nd.filter _), List.countP_eq_length_filter]
  rw [tenExample.collision_mass, ← List.toFinset_finRange 15,
    List.sum_toFinset _ (List.nodup_finRange 15)]
  simp_rw [counts]
  rfl

private theorem all_sevens : (labels.sublistsLen 7).toFinset.image List.toFinset =
    tenVertices.powersetCard 7 := by
  ext B
  rw [mem_image, mem_powersetCard]
  constructor
  · rintro ⟨L, hL, rfl⟩
    obtain ⟨hl, sz⟩ := List.mem_sublistsLen.mp (List.mem_toFinset.mp hL)
    exact ⟨fun _ h => List.mem_toFinset.mpr (hl.subset (List.mem_toFinset.mp h)),
      (List.toFinset_card_of_nodup (hl.nodup labels_distinct)).trans sz⟩
  rintro ⟨sub, sz⟩
  let L := labels.filter fun x => decide (x ∈ B)
  have eq : L.toFinset = B := by
    ext x
    simp only [L, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hx => ⟨List.mem_toFinset.mp (sub hx), hx⟩⟩
  have len : L.length = 7 := by
    rw [← List.toFinset_card_of_nodup (labels_distinct.filter _), eq, sz]
  exact ⟨L, List.mem_toFinset.mpr (List.mem_sublistsLen.mpr ⟨List.filter_sublist, len⟩), eq⟩

/-- Every seven-set of the prescribed ten has at least eight collisions. -/
theorem ten_many_collisions (B : Finset (Fin 16)) (sub : B ⊆ tenVertices) (sz : B.card = 7) :
    8 ≤ (tenExample.collisions B).card := by
  have mem : B ∈ (labels.sublistsLen 7).toFinset.image List.toFinset := by
    rw [all_sevens]
    exact mem_powersetCard.mpr ⟨sub, sz⟩
  obtain ⟨L, hl, rfl⟩ := mem_image.mp mem
  have m := List.mem_toFinset.mp hl
  have nd := (List.mem_sublistsLen.mp m).1.nodup labels_distinct
  have low := of_decide_eq_true (List.all_eq_true.mp checked L m)
  rw [← scaled L nd] at low
  omega

private theorem count_sevens (k : ℕ) :
    ((tenVertices.powersetCard 7).filter (fun B => (tenExample.collisions B).card = k)).card =
      (labels.sublistsLen 7).countP (fun L => cost L == 8 * k) := by
  have nd := List.nodup_sublistsLen 7 labels_distinct
  have inj : Set.InjOn List.toFinset (↑(labels.sublistsLen 7).toFinset : Set (List (Fin 16))) := by
    apply card_image_iff.mp
    rw [all_sevens, card_powersetCard, ten_card, List.toFinset_card_of_nodup nd,
      List.length_sublistsLen]
    rfl
  rw [← all_sevens, filter_image, card_image_of_injOn (inj.mono (filter_subset _ _)),
    List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (nd.filter _), List.toFinset_filter]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro L h
  have nodup := (List.mem_sublistsLen.mp (List.mem_toFinset.mp h)).1.nodup labels_distinct
  rw [beq_iff_eq, ← scaled L nodup]
  omega

/-- The distribution over all 120 seven-subsets in order of weights 8, 9, 10 and 11. -/
theorem ten_collision_histogram :
    [8,9,10,11].map (fun k =>
      ((tenVertices.powersetCard 7).filter (fun B => (tenExample.collisions B).card = k)).card) =
      [8,28,80,4] := by
  simp_rw [count_sevens]
  decide +kernel

end WildFour.Factorization
