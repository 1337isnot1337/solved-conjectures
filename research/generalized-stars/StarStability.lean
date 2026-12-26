import StarSteiner

/-!
# Stability for short links

Remove every link block that occurs at a deficient i-set. The remaining
blocks form a packing, and the total incidence deficit bounds both the
number of uncovered i-sets and the number of discarded edges.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] [Fintype A] {E : Finset (Finset A)} {r i t : ℕ}

/-- The difference between the incidence bound and the actual incidence count. -/
def linkDeficit (E : Finset (Finset A)) (r i t : ℕ) : ℕ :=
  (Fintype.card A).choose i * t.choose (r-i) - E.card * r.choose i

def badLinks (E : Finset (Finset A)) (r i t : ℕ) : Finset (Finset A) :=
  (powersetCard i univ).filter fun P => ¬ GoodLink E r i t P

/-- Every deficient link contributes at least one unit to the deficit. -/
theorem ShortLinks.bad_count (cap : ShortLinks E i t) (u : Uniform E r) :
    (badLinks E r i t).card ≤ linkDeficit E r i t := by
  apply Nat.le_sub_of_add_le
  have count : ∑ _P ∈ powersetCard i (univ : Finset A), t.choose (r-i) =
      (Fintype.card A).choose i * t.choose (r-i) := by simp
  rw [badLinks, card_filter, ← sum_linkDegree u i, ← sum_add_distrib, ← count]
  refine sum_le_sum fun P hp => ?_
  have upper := cap.degree_le u (mem_powersetCard.mp hp).2
  split
  · rename_i bad
    unfold GoodLink at bad
    omega
  · exact (Nat.zero_add _).le.trans upper

private def keptBlocks (E : Finset (Finset A)) (r i t : ℕ) : Finset (Finset A) :=
  (powersetCard i univ).image (linkBlock E) \ (badLinks E r i t).image (linkBlock E)

/-- Count a family of j-sets outside the retained blocks by covering it
with at most one cell per deficient link. -/
private theorem uncovered (cap : ShortLinks E i t) (u : Uniform E r)
    {T : Finset (Finset A)} {j L : ℕ} (size : Uniform T j)
    (cover : ∀ F ∈ T, ∃ P : Finset A, P.card = i ∧ F ⊆ linkBlock E P)
    (bound : ∀ P ∈ badLinks E r i t, (powersetCard j (linkBlock E P) ∩ T).card ≤ L) :
    (T \ (keptBlocks E r i t).biUnion (powersetCard j)).card ≤ L * linkDeficit E r i t := by
  let cell (P : Finset A) := powersetCard j (linkBlock E P) ∩ T
  have sub : T \ (keptBlocks E r i t).biUnion (powersetCard j) ⊆
      (badLinks E r i t).biUnion cell := by
    intro F hf
    obtain ⟨mem, out⟩ := mem_sdiff.mp hf
    obtain ⟨P, hp, inside⟩ := cover F mem
    have inBlock := mem_powersetCard.mpr ⟨inside, size F mem⟩
    have bad : linkBlock E P ∈ (badLinks E r i t).image (linkBlock E) := by
      by_contra h
      exact out (mem_biUnion.mpr ⟨_, mem_sdiff.mpr
        ⟨mem_image.mpr ⟨P, mem_powersetCard.mpr ⟨subset_univ _, hp⟩, rfl⟩, h⟩, inBlock⟩)
    obtain ⟨Q, hq, eq⟩ := mem_image.mp bad
    exact mem_biUnion.mpr ⟨Q, hq, mem_inter.mpr ⟨by rwa [eq], mem⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_card_nsmul _ _ L bound).trans ?_
  rw [smul_eq_mul, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (cap.bad_count u)

/-- A deficient block has too few vertices or lacks at least one r-edge. -/
private theorem bad_edges (cap : ShortLinks E i t) (u : Uniform E r)
    (hi : i < r) (fit : r-i ≤ t) (P : Finset A) (hp : P ∈ badLinks E r i t) :
    (powersetCard r (linkBlock E P) ∩ E).card ≤ (i+t).choose r - 1 := by
  obtain ⟨mem, bad⟩ := mem_filter.mp hp
  have size := (mem_powersetCard.mp mem).2
  have bound := cap.block_card_le size
  apply Nat.le_sub_one_of_lt
  by_cases full : (linkBlock E P).card = i+t
  · rw [← full, ← card_powersetCard]
    refine card_lt_card ⟨inter_subset_left, fun sub => bad ?_⟩
    refine (goodLink_iff cap u size hi fit).mpr ⟨full, fun F hf _ inside => ?_⟩
    exact (mem_inter.mp (sub (mem_powersetCard.mpr ⟨inside, hf⟩))).2
  refine (card_le_card inter_subset_left).trans_lt ?_
  rw [card_powersetCard]
  have step := Nat.choose_succ_succ (i+t-1) (r-1)
  rw [show (i+t-1).succ = i+t by omega, show (r-1).succ = r by omega] at step
  rw [step]
  exact (Nat.choose_le_choose _ (by omega : (linkBlock E P).card ≤ i+t-1)).trans_lt
    (Nat.lt_add_of_pos_left (Nat.choose_pos (by omega)))

/-- Removing at most the indicated number of edges leaves the union of
complete r-graphs on (i+t)-sets with pairwise disjoint i-shadows. The same
packing covers all but at most the indicated number of i-sets. -/
theorem ShortLinks.stability (cap : ShortLinks E i t) (u : Uniform E r)
    (gap : i+2 ≤ r) (fit : r-i ≤ t) :
    ∃ B : Finset (Finset A), Uniform B (i+t) ∧
      (↑B : Set (Finset A)).PairwiseDisjoint (powersetCard i) ∧
      B.biUnion (powersetCard r) ⊆ E ∧
      (powersetCard i univ \ B.biUnion (powersetCard i)).card ≤
        (i+t).choose i * linkDeficit E r i t ∧
      (E \ B.biUnion (powersetCard r)).card ≤
        ((i+t).choose r - 1) * linkDeficit E r i t := by
  let B := keptBlocks E r i t
  have all (X : Finset A) (hx : X ∈ B) :
      ∀ P ⊆ X, P.card = i → GoodLink E r i t P ∧ linkBlock E P = X := by
    obtain ⟨inBlocks, out⟩ := mem_sdiff.mp hx
    obtain ⟨Q, hq, rfl⟩ := mem_image.mp inBlocks
    rcases cap.walk u gap fit Q (mem_powersetCard.mp hq).2 with full | ⟨P, _, hp, bad, eq⟩
    · exact full
    exact (out (mem_image.mpr ⟨P, mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _, hp⟩, bad⟩, eq⟩)).elim
  refine ⟨B, ?_, ?_, ?_, ?_, ?_⟩
  · intro X hx
    obtain ⟨P, hp, rfl⟩ := mem_image.mp (mem_sdiff.mp hx).1
    have size := (mem_powersetCard.mp hp).2
    exact ((goodLink_iff cap u size (by omega) fit).mp
      (all _ hx P (subset_linkBlock E P) size).1).1
  · intro X hx Y hy ne
    apply disjoint_left.mpr
    intro P px py
    obtain ⟨sub, hp⟩ := mem_powersetCard.mp px
    exact ne ((all X hx P sub hp).2.symm.trans
      (all Y hy P (mem_powersetCard.mp py).1 hp).2)
  · intro F hf
    obtain ⟨X, hx, hf⟩ := mem_biUnion.mp hf
    obtain ⟨fx, hf⟩ := mem_powersetCard.mp hf
    obtain ⟨P, pf, hp⟩ := exists_subset_card_eq (show i ≤ F.card by omega)
    obtain ⟨good, eq⟩ := all X hx P (pf.trans fx) hp
    exact ((goodLink_iff cap u hp (by omega) fit).mp good).2 F hf pf (by rwa [eq])
  · refine uncovered cap u (fun _ h => (mem_powersetCard.mp h).2)
       (fun P hp => ⟨P, (mem_powersetCard.mp hp).2, subset_linkBlock E P⟩) ?_
    intro P hp
    refine (card_le_card inter_subset_left).trans ?_
    rw [card_powersetCard]
    exact Nat.choose_le_choose _ (cap.block_card_le (mem_powersetCard.mp (mem_filter.mp hp).1).2)
  · refine uncovered cap u u ?_ (bad_edges cap u (by omega) fit)
    intro F hf
    obtain ⟨P, pf, hp⟩ := exists_subset_card_eq (show i ≤ F.card by have := u F hf; omega)
    exact ⟨P, hp, subset_linkBlock_of_edge hf pf⟩

end Stars
