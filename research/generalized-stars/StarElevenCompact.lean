import StarElevenRemoval

/-!
# Seven cliques through one point on six vertices

At most three of the ten triples on the other five points are unused.
A missing host triple through the distinguished point determines a pair.
The three triples extending that pair are then exactly the unused triples.
Every other missing host triple must contain the same pair.
-/

namespace Stars.Eleven
open Finset

variable {A : Type*} [DecidableEq A] {E H : Finset (Finset A)}
    {V W : Finset A} {x : A}

/-- Any missing triple through x forces every hole to contain its other pair. -/
private theorem common_pair {F : Finset (Finset A)} (five : W.card = 5)
    (few : (powersetCard 3 W \ F).card ≤ 3)
    (host : ∀ Y ∈ F, powersetCard 3 (insert x Y) ⊆ H)
    {T : Finset A} (hole : T ∈ missingInside H (insert x W) 3) (hit : x ∈ T) :
    ∃ P : Finset A, P.card = 2 ∧ ∀ B ∈ missingInside H (insert x W) 3, P ⊆ B := by
  obtain ⟨ht, missing⟩ := mem_sdiff.mp hole
  obtain ⟨tw, three⟩ := mem_powersetCard.mp ht
  let P := T.erase x
  have two : P.card = 2 := by unfold P; rw [card_erase_of_mem hit, three]
  have pw : P ⊆ W := subset_insert_iff.mp tw
  have unused : (powersetCard 3 W).filter (P ⊆ ·) = powersetCard 3 W \ F := by
    apply eq_of_subset_of_card_le
    · intro Y hy
      obtain ⟨hw, py⟩ := mem_filter.mp hy
      exact mem_sdiff.mpr ⟨hw, fun h => missing (host Y h
        (mem_powersetCard.mpr ⟨subset_insert_iff.mpr py, three⟩))⟩
    rw [card_filter_powersetCard_subset P W 3 pw (by omega), five, two]
    exact few
  refine ⟨P, two, ?_⟩
  intro B hb
  obtain ⟨mem, absent⟩ := mem_sdiff.mp hb
  obtain ⟨bw, size⟩ := mem_powersetCard.mp mem
  by_contra fail
  obtain ⟨p, hp, out⟩ := not_subset.mp fail
  -- Extend B away from p to a four-set through x, using a triple in F.
  have sub : B.erase x ⊆ W.erase p := subset_erase.mpr
    ⟨subset_insert_iff.mp bw, fun h => out (mem_of_mem_erase h)⟩
  obtain ⟨Y, byx, yw, sy⟩ := exists_subsuperset_card_eq sub
    ((card_le_card (erase_subset _ _)).trans_eq size)
    (by rw [card_erase_of_mem (pw hp), five]; decide)
  have used : Y ∈ F := by
    by_contra miss
    have h : Y ∈ powersetCard 3 W \ F :=
      mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨yw.trans (erase_subset _ _), sy⟩, miss⟩
    rw [← unused] at h
    exact notMem_erase p W (yw ((mem_filter.mp h).2 hp))
  exact absent (host Y used (mem_powersetCard.mpr ⟨subset_insert_iff.mpr byx, size⟩))

private theorem compact_holes (s : Setup E H V) (five : W.card = 5)
    (many : 7 ≤ ((linkFamily E {x}).filter (· ⊆ W)).card) :
    ∃ C ⊆ V, C.card = 6 ∧ ((missingInside H C 3).card ≤ 3 ∨
      ∃ P : Finset A, P.card = 2 ∧ ∀ T ∈ missingInside H C 3, P ⊆ T) := by
  let F := (linkFamily E {x}).filter (· ⊆ W)
  change 7 ≤ F.card at many
  have data (Y : Finset A) (hy : Y ∈ F) : x ∉ Y ∧ insert x Y ∈ E := by
    obtain ⟨Z, hz, rfl⟩ := mem_image.mp (mem_filter.mp hy).1
    obtain ⟨mem, hit⟩ := mem_filter.mp hz
    rw [sdiff_singleton_eq_erase, insert_erase (singleton_subset_iff.mp hit)]
    exact ⟨notMem_erase _ _, mem⟩
  have host (Y : Finset A) (hy : Y ∈ F) : powersetCard 3 (insert x Y) ⊆ H := by
    rw [s.shadow]
    exact subset_biUnion_of_mem _ (data Y hy).2
  have family : F ⊆ powersetCard 3 W := fun Y hy =>
    mem_powersetCard.mpr ⟨(mem_filter.mp hy).2, KK.link_uniform s.uniform x Y (mem_filter.mp hy).1⟩
  have support (p : A) (hp : p ∈ W) : ∃ Y ∈ F, p ∈ Y := by
    by_contra! absent
    have small : F ⊆ powersetCard 3 (W.erase p) := by
      intro Y hy
      obtain ⟨inc, three⟩ := mem_powersetCard.mp (family hy)
      exact mem_powersetCard.mpr ⟨subset_erase.mpr ⟨inc, absent Y hy⟩, three⟩
    have le := card_le_card small
    rw [card_powersetCard, card_erase_of_mem hp, five, show Nat.choose (5 - 1) 3 = 4 by decide] at le
    omega
  have out : x ∉ W := by
    intro hx
    obtain ⟨Y, hy, xy⟩ := support x hx
    exact (data Y hy).1 xy
  have sub : insert x W ⊆ V := by
    obtain ⟨Z, hz⟩ := card_pos.mp (show 0 < F.card by omega)
    refine insert_subset (s.inside _ (data Z hz).2 (mem_insert_self ..)) ?_
    intro p hp
    obtain ⟨Y, hy, py⟩ := support p hp
    exact s.inside _ (data Y hy).2 (mem_insert_of_mem py)
  have few : (powersetCard 3 W \ F).card ≤ 3 := by
    rw [card_sdiff_of_subset family, card_powersetCard, five, show Nat.choose 5 3 = 10 by decide]
    omega
  refine ⟨insert x W, sub, by rw [card_insert_of_notMem out, five], ?_⟩
  by_cases h : ∃ T ∈ missingInside H (insert x W) 3, x ∈ T
  · obtain ⟨T, ht, hit⟩ := h
    exact .inr (common_pair five few host ht hit)
  left
  refine (card_le_card ?_).trans few
  intro T ht
  have outT : x ∉ T := fun hit => h ⟨T, ht, hit⟩
  obtain ⟨mem, absent⟩ := mem_sdiff.mp ht
  obtain ⟨inc, size⟩ := mem_powersetCard.mp mem
  exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨(subset_insert_iff_of_notMem outT).mp inc, size⟩,
    fun hy => absent (host T hy (mem_powersetCard.mpr ⟨subset_insert _ _, size⟩))⟩

/-- The resulting deletion costs at most fifteen, with equality
only on a complete six-set of the host. -/
theorem compact_loss [Fintype A] (s : Setup E H V) (five : W.card = 5)
    (many : 7 ≤ ((linkFamily E {x}).filter (· ⊆ W)).card) :
    ∃ C ⊆ V, C.card = 6 ∧ (E.filter fun T => ¬ Disjoint T C).card ≤ 15 ∧
      (15 ≤ (E.filter fun T => ¬ Disjoint T C).card → powersetCard 3 C ⊆ H) := by
  obtain ⟨C, sub, six, holes⟩ := compact_holes s five many
  refine ⟨C, sub, six, ?_⟩
  rcases holes with few | ⟨P, two, common⟩
  · exact loss_few s six few
  · exact loss_pair s six two common

/-- Seven cliques through x supported on five other points permit deletion. -/
theorem compact_remove [Fintype A] (s : Setup E H V) (five : W.card = 5)
    (many : 7 ≤ ((linkFamily E {x}).filter (· ⊆ W)).card) : Removable E V := by
  obtain ⟨C, sub, six, loss, _⟩ := compact_loss s five many
  exact ⟨C, sub, six, loss⟩

end Stars.Eleven
