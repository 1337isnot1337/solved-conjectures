import WildSupportSquares

/-!
# Counting pairs by deleting four-cliques

Represent an undirected graph by a predicate on two-element sets. The
predicate need not be constrained on other sets. We prove the Turán bound
by removing a largest clique, then allow four-cliques subject to a bound
on their common neighbours.
-/

namespace WildFour.Factorization.Rooted.Design.Tight
open Finset

variable {C : Type*} [DecidableEq C] (G : Finset C → Prop)

def Clique (K : Finset C) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G {x,y}

def Free (S : Finset C) (n : ℕ) : Prop :=
  ¬ ∃ K ⊆ S, K.card = n ∧ Clique G K

variable [DecidablePred G]

def edges (S : Finset C) := (S.powersetCard 2).filter G

def links (K : Finset C) (x : C) := (K.filter fun y => G {x,y}).card

/-- Cover edges by those left, those inside K and the edges across the cut. -/
theorem deletion (S K : Finset C) :
    (edges G S).card ≤ (edges G (S \ K)).card + K.card.choose 2 +
      ∑ x ∈ S \ K, links G K x := by
  let crossing (x : C) := (K.filter fun y => G {x,y}).image fun y => ({x,y} : Finset C)
  have sub : edges G S ⊆ (edges G (S \ K) ∪ K.powersetCard 2) ∪
      (S \ K).biUnion crossing := by
    intro P hp
    obtain ⟨pp,hg⟩ := mem_filter.mp hp
    obtain ⟨ps,two⟩ := mem_powersetCard.mp pp
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp two
    obtain ⟨xs,ys⟩ := show x ∈ S ∧ y ∈ S by simpa [insert_subset_iff] using ps
    by_cases xk : x ∈ K
    · by_cases yk : y ∈ K
      · exact mem_union_left _ (mem_union_right _ (mem_powersetCard.mpr
          ⟨by simp [insert_subset_iff,xk,yk],card_pair ne⟩))
      · refine mem_union_right _ (mem_biUnion.mpr ⟨y,mem_sdiff.mpr ⟨ys,yk⟩,?_⟩)
        exact mem_image.mpr ⟨x,mem_filter.mpr ⟨xk,by rwa [pair_comm]⟩,pair_comm ..⟩
    · by_cases yk : y ∈ K
      · refine mem_union_right _ (mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨xs,xk⟩,?_⟩)
        exact mem_image.mpr ⟨y,mem_filter.mpr ⟨yk,hg⟩,rfl⟩
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨by simp [insert_subset_iff,xs,ys,xk,yk],card_pair ne⟩,hg⟩))
  refine (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add ?_ ?_))
  · rw [← card_powersetCard]
    exact card_union_le ..
  · exact card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)

private theorem drop_clique {S K : Finset C} {k : ℕ} (ks : K ⊆ S)
    (size : K.card = k) (cl : Clique G K) (no : Free G S (k+1)) :
    (edges G S).card ≤ (edges G (S \ K)).card + k.choose 2 +
      (S \ K).card * (k-1) := by
  have row (x) (hx : x ∈ S \ K) : links G K x ≤ k - 1 := by
    by_contra! lt
    have bound := card_filter_le K (fun y => G {x,y})
    unfold links at lt
    have all := card_filter_eq_iff.mp (show (K.filter fun y => G {x,y}).card = K.card by omega)
    have h := mem_sdiff.mp hx
    refine no ⟨insert x K,insert_subset h.1 ks,by rw [card_insert_of_notMem h.2,size],?_⟩
    intro y hy z hz ne
    rcases mem_insert.mp hy with rfl|yK <;> rcases mem_insert.mp hz with rfl|zK
    · exact (ne rfl).elim
    · exact all z zK
    · rw [pair_comm]
      exact all y yK
    · exact cl y yK z zK ne
  have h := deletion G S K
  rw [size] at h
  have b := sum_le_sum row
  rw [sum_const_nat (fun _ _ => rfl)] at b
  exact h.trans (Nat.add_le_add_left b _)

/-- The K₄-free case. Delete a triangle if possible. Otherwise remove
one edge of the triangle-free graph. -/
theorem turan (S : Finset C) (free : Free G S 4) :
    3 * (edges G S).card ≤ S.card ^ 2 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have step {K : Finset C} {k : ℕ} (ks : K ⊆ S) (size : K.card = k)
        (cl : Clique G K) (no : Free G S (k+1)) (choice : k = 2 ∨ k = 3) :
        3 * (edges G S).card ≤ S.card ^ 2 := by
      have h := drop_clique G ks size cl no
      have card := card_sdiff_add_card_eq_card ks
      have strict : S \ K ⊂ S :=
        ⟨sdiff_subset,fun sub => by have := card_le_card sub; omega⟩
      have prev := ih _ strict fun ⟨L,sub,num,p⟩ => free ⟨L,sub.trans strict.1,num,p⟩
      rw [← card] at ⊢
      rcases choice with rfl|rfl <;> rw [size] <;> norm_num [Nat.choose] at h <;> nlinarith
    by_cases three : Free G S 3
    · by_cases two : Free G S 2
      · have empty : edges G S = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro P hP
          obtain ⟨p,g⟩ := mem_filter.mp hP
          obtain ⟨sub,num⟩ := mem_powersetCard.mp p
          refine two ⟨P,sub,num,fun x hx y hy ne => ?_⟩
          have he : ({x,y} : Finset C) = P :=
            eq_of_subset_of_card_le (by simp [insert_subset_iff,hx,hy]) (by rw [num,card_pair ne])
          rwa [he]
        simp [empty]
      · unfold Free at two
        obtain ⟨K,ks,sz,c⟩ := not_not.mp two
        exact step ks sz c three (Or.inl rfl)
    · unfold Free at three
      obtain ⟨K,ks,sz,c⟩ := not_not.mp three
      exact step ks sz c free (Or.inr rfl)


variable [Fintype C]

def outside (K : Finset C) := (univ \ K).filter (fun x => 3 ≤ links G K x)

def Sparse : Prop := ∀ K, K.card = 4 → Clique G K → (outside G K).card ≤ 5

/-- At most six edges inside, two per outsider, and two extra for
each of at most five outsiders. -/
theorem deletion_four (bound : Sparse G) {S K : Finset C}
    (ks : K ⊆ S) (size : K.card = 4) (cl : Clique G K) :
    (edges G S).card ≤ (edges G (S \ K)).card + (2 * S.card + 8) := by
  have h := deletion G S K
  rw [size,show Nat.choose 4 2 = 6 by decide] at h
  have row (x) (_ : x ∈ S \ K) :
      links G K x ≤ 2 + (if 3 ≤ links G K x then 2 else 0) := by
    have cap : links G K x ≤ K.card := card_filter_le ..
    split <;> omega
  have cost := sum_le_sum row
  rw [sum_add_distrib,← sum_filter,sum_const_nat (fun _ _ => rfl),
    sum_const_nat (fun _ _ => rfl)] at cost
  have fewer := (card_le_card (filter_subset_filter (fun x => 3 ≤ links G K x)
    (sdiff_subset_sdiff_left K (subset_univ S)))).trans (bound K size cl)
  have := card_sdiff_add_card_eq_card ks
  omega

def Limit (n b : ℕ) : Prop := ∀ S : Finset C, S.card = n → (edges G S).card ≤ b

private theorem next (bound : Sparse G) {n b t : ℕ} (prev : Limit G n b)
    (free : (n+4)^2 ≤ 3*t+2) (cost : b + (2*(n+4)+8) ≤ t) :
    Limit G (n+4) t := by
  intro S hs
  by_cases small : Free G S 4
  · have h := turan G S small
    rw [hs] at h
    omega
  unfold Free at small
  obtain ⟨K,ks,sz,cl⟩ := not_not.mp small
  have := card_sdiff_add_card_eq_card ks
  have ih := prev (S \ K) (by omega)
  have h := deletion_four G bound ks sz cl
  omega

theorem pairs_bound (bound : Sparse G) : Limit G 33 363 := by
  have nine : Limit G 9 36 := by
    intro S h
    refine (card_filter_le (S.powersetCard 2) G).trans ?_
    rw [card_powersetCard,h]
    decide
  have thirteen : Limit G 13 70 := next G bound nine (by decide) (by decide)
  have seventeen : Limit G 17 112 := next G bound thirteen (by decide) (by decide)
  have twentyOne : Limit G 21 162 := next G bound seventeen (by decide) (by decide)
  have twentyFive : Limit G 25 220 := next G bound twentyOne (by decide) (by decide)
  have twentyNine : Limit G 29 286 := next G bound twentyFive (by decide) (by decide)
  exact next G bound twentyNine (by decide) (by decide)

end WildFour.Factorization.Rooted.Design.Tight
