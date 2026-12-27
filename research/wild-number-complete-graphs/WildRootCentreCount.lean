import WildRootDefs

/-!
# Counting cliques in rooted links

Marking a point of a set and then deleting that point gives a clique
in its link exactly when every triple through the marked point occurs.
This works for both triangles and four-cliques.
-/

namespace WildFour.Factorization.Rooted
open Finset

theorem clique_member {V : Type*} [DecidableEq V] {B A : Finset V} {N : V → Finset V} {k : ℕ} :
    B ∈ cliques A N k ↔ B ∈ A.powersetCard k ∧ ∀ u ∈ B, ∀ v ∈ B, u ≠ v → v ∈ N u :=
  mem_filter

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C]
    (F : Factorization V C) (z : V) {G : Finset V} {x : V}

theorem all_cliques (k : ℕ) :
    (∑ G ∈ (pool z).powersetCard (k+1),
      (G.filter fun x => G.erase x ∈ cliques ((pool z).erase x) (nb F z x) k).card) =
    ∑ x ∈ pool z, (cliques ((pool z).erase x) (nb F z x) k).card := by
  let R (G : Finset V) (x : V) := x ∈ G ∧
    G.erase x ∈ cliques ((pool z).erase x) (nb F z x) k
  have count (G) (h : G ∈ (pool z).powersetCard (k+1)) :
      (G.filter fun x => G.erase x ∈ cliques ((pool z).erase x) (nb F z x) k).card =
        ∑ x ∈ pool z, if R G x then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext x
    simp only [mem_filter, R]
    exact ⟨fun t => ⟨(mem_powersetCard.mp h).1 t.1, t⟩, fun t => t.2⟩
  rw [sum_congr rfl count, sum_comm]
  refine sum_congr rfl ?_
  intro x hx
  rw [← card_filter]
  apply card_bij (fun G _ => G.erase x)
  · exact fun G h => (mem_filter.mp h).2.2
  · intro G h B hb eq
    have xg := (mem_filter.mp h).2.1
    have xb := (mem_filter.mp hb).2.1
    exact (insert_erase xg).symm.trans ((congrArg (insert x) eq).trans (insert_erase xb))
  intro B hb
  obtain ⟨sub, size⟩ := mem_powersetCard.mp (clique_member.mp hb).1
  have out : x ∉ B := fun h => notMem_erase _ _ (sub h)
  have erase := erase_insert out
  refine ⟨insert x B, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hx
    (sub.trans (erase_subset ..)), ?_⟩, mem_insert_self .., by rwa [erase]⟩, erase⟩
  rw [card_insert_of_notMem out, size]

theorem fours_eq : (∑ G ∈ (pool z).powersetCard 5, (centres F z G).card) = fours F z :=
  all_cliques F z 4

theorem erase_clique_iff {k : ℕ} (hg : G ∈ (pool z).powersetCard (k+1)) (hx : x ∈ G) :
    G.erase x ∈ cliques ((pool z).erase x) (nb F z x) k ↔
      ∀ T ∈ G.powersetCard 3, x ∈ T → 0 < wt F z T := by
  obtain ⟨sub, size⟩ := mem_powersetCard.mp hg
  have inc : G.erase x ⊆ (pool z).erase x := erase_subset_erase _ sub
  constructor
  · intro cl T ht xt
    obtain ⟨tg, three⟩ := mem_powersetCard.mp ht
    obtain ⟨a, b, ne, eq⟩ := card_eq_two.mp
      (show (T.erase x).card = 2 by rw [card_erase_of_mem xt, three])
    have ab : ({a,b} : Finset V) ⊆ G.erase x := by rw [← eq]; exact erase_subset_erase _ tg
    obtain ⟨ha, hb⟩ := insert_subset_iff.mp ab
    have w := (mem_filter.mp ((clique_member.mp cl).2 a ha b (singleton_subset_iff.mp hb) ne)).2.2
    rwa [← eq, insert_erase xt] at w
  intro all
  have four : (G.erase x).card = k := by rw [card_erase_of_mem hx, size, Nat.add_sub_cancel]
  refine clique_member.mpr ⟨mem_powersetCard.mpr ⟨inc, four⟩, ?_⟩
  intro a ha b hb ne
  refine mem_filter.mpr ⟨inc hb, ne.symm, all _ (mem_powersetCard.mpr ⟨?_, ?_⟩) (mem_insert_self ..)⟩
  · exact insert_subset hx (insert_subset (mem_of_mem_erase ha)
      (singleton_subset_iff.mpr (mem_of_mem_erase hb)))
  rw [card_insert_of_notMem (by simp [Ne.symm (mem_erase.mp ha).1, Ne.symm (mem_erase.mp hb).1]),
    card_pair ne]

theorem mem_centre_iff (hg : G ∈ (pool z).powersetCard 5) :
    x ∈ centres F z G ↔ x ∈ G ∧ ∀ T ∈ G.powersetCard 3, x ∈ T → 0 < wt F z T := by
  rw [centres, mem_filter]
  exact and_congr_right fun hx => erase_clique_iff F z (k := 4) hg hx

end WildFour.Factorization.Rooted
