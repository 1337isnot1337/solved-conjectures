import WildRootBasic

/-!
# Rooted and ordinary matching counts on ordinary four-sets

For a fixed ordinary triple the three pairings supply three fourth
points with multiplicity. Separating the extensions by the root gives
both the ordinary total and the mixed moment.
-/

namespace WildFour.Factorization.Rooted
open Finset

variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype V] [Fintype C]
  (F : Factorization V C) (z : V)

/-- A triple has three extensions, including those by the root. -/
private theorem ordinary_mass {T : Finset V} (ht : T ∈ (pool z).powersetCard 3) :
    (∑ x ∈ pool z \ T, (F.doubles (insert x T)).card) + wt F z T = 3 := by
  obtain ⟨sub, size⟩ := mem_powersetCard.mp ht
  have fresh : z ∈ univ \ T :=
    mem_sdiff.mpr ⟨mem_univ _, fun hz => notMem_erase z univ (sub hz)⟩
  rw [pool, erase_sdiff_comm, wt,
    sum_erase_add _ (fun x => (F.doubles (insert x T)).card) fresh]
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp size
  refine Eq.trans ?_ (F.link_sum ab ac bc)
  calc
    _ = ∑ x ∈ univ \ ({a,b,c} : Finset V), F.link a b c x := by
      apply sum_congr rfl
      intro x hx
      have four : ({x,a,b,c} : Finset V).card = 4 := by
        rw [card_insert_of_notMem (mem_sdiff.mp hx).2, size]
      rw [doubles_eq_link F four, F.link_root x a b c, F.link_swap a x b c,
        F.link_flip a b x c]
    _ = _ := by
      refine sum_subset sdiff_subset ?_
      intro x hx out
      have mem : x ∈ ({a,b,c} : Finset V) := by_contra fun h => out (mem_sdiff.mpr ⟨hx,h⟩)
      simp only [mem_insert, mem_singleton] at mem
      rcases mem with rfl | rfl | rfl <;> simp [link]

/-- Count each rooted occurrence at each of its three ordinary pairs. -/
private theorem rooted_mass (nv : Fintype.card V = 16) :
    (∑ T ∈ (pool z).powersetCard 3, wt F z T) = 105 := by
  have mass : 3 * (∑ T ∈ (pool z).powersetCard 3, wt F z T) =
      ((pool z).powersetCard 2).card * 3 := by
    rw [mul_sum]
    refine Eq.trans ?_ ((face_sum (S := pool z) 2 (fun T _ => wt F z T)).trans
      (sum_const_nat (fun _ hp => pair_mass F z hp)))
    apply sum_congr rfl
    intro T ht
    rw [sum_const_nat (m := wt F z T) (fun _ _ => rfl),
      card_powersetCard, (mem_powersetCard.mp ht).2]
    rfl
  rw [card_powersetCard, pool_size z nv, show Nat.choose 15 2 = 105 by decide] at mass
  omega

/-- Each ordinary triple lies in twelve ordinary four-sets. -/
private theorem triple_sum (nv : Fintype.card V = 16) (w : Finset V → ℕ) :
    (∑ Q ∈ (pool z).powersetCard 4, ∑ T ∈ Q.powersetCard 3, w T) =
      12 * ∑ T ∈ (pool z).powersetCard 3, w T := by
  refine (face_sum (S := pool z) 3 (fun _ T => w T)).trans ?_
  rw [mul_sum]
  apply sum_congr rfl
  intro T ht
  obtain ⟨sub, size⟩ := mem_powersetCard.mp ht
  rw [sum_const_nat (m := w T) (fun _ _ => rfl), card_sdiff_of_subset sub, pool_size z nv, size]

private theorem local_mixed (v w : ℕ) (h : v + w = 3) :
    w * v + 3 * (w - 1) = 2 * w + (if w = 2 then 1 else 0) := by
  rcases (show w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 by omega) with e | e | e | e <;>
    rw [e] <;> split <;> omega

/-- Each tripled support costs six units against 210 and each doubled
support costs two. The term on the right restores one unit for a double. -/
theorem mixed_exact (nv : Fintype.card V = 16) :
    (∑ Q ∈ (pool z).powersetCard 4, occ F z Q * (F.doubles Q).card) + 3 * reps F z =
      210 + (((pool z).powersetCard 3).filter fun T => wt F z T = 2).card := by
  have ext := face_sum (S := pool z) 3 (fun Q T => wt F z T * (F.doubles Q).card)
  simp only [← sum_mul, ← mul_sum] at ext
  unfold occ reps
  rw [ext, show 210 = 2 * (∑ T ∈ (pool z).powersetCard 3, wt F z T)
        by rw [rooted_mass F z nv], card_filter, mul_sum, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun _ ht => local_mixed _ _ (ordinary_mass F z ht)

/-- Ordinary doubles, their joint count with rooted occurrences, the total
rooted occurrences, and the total supported faces after deleting repeats. -/
theorem moments (nv : Fintype.card V = 16) :
    (∑ Q ∈ (pool z).powersetCard 4, (F.doubles Q).card) = 315 ∧
    210 ≤ (∑ Q ∈ (pool z).powersetCard 4, occ F z Q * (F.doubles Q).card) + 3 * reps F z ∧
    (∑ Q ∈ (pool z).powersetCard 4, occ F z Q) = 1260 ∧
    (∑ Q ∈ (pool z).powersetCard 4, (faces F z Q).card) + 12 * reps F z = 1260 := by
  have root := rooted_mass F z nv
  have total : (∑ Q ∈ (pool z).powersetCard 4, occ F z Q) = 1260 := by
    unfold occ
    rw [triple_sum z nv, root]
  refine ⟨?_, ?_, total, ?_⟩
  · have eq : 4 * (∑ Q ∈ (pool z).powersetCard 4, (F.doubles Q).card) +
        (∑ T ∈ (pool z).powersetCard 3, wt F z T) =
        ((pool z).powersetCard 3).card * 3 := by
      have all : 4 * (∑ Q ∈ (pool z).powersetCard 4, (F.doubles Q).card) =
          ∑ T ∈ (pool z).powersetCard 3, ∑ x ∈ pool z \ T, (F.doubles (insert x T)).card := by
        refine Eq.trans ?_ (face_sum (S := pool z) 3 (fun Q _ => (F.doubles Q).card))
        rw [mul_sum]
        apply sum_congr rfl
        intro Q hQ
        rw [sum_const_nat (m := (F.doubles Q).card) (fun _ _ => rfl),
          card_powersetCard, (mem_powersetCard.mp hQ).2]
        rfl
      rw [all, ← sum_add_distrib]
      exact sum_const_nat fun _ ht => ordinary_mass F z ht
    rw [card_powersetCard, pool_size z nv, show Nat.choose 15 3 = 455 by decide] at eq
    omega
  · rw [mixed_exact F z nv]
    exact Nat.le_add_right _ _
  · rw [← total]
    unfold faces reps occ
    rw [← triple_sum z nv, ← sum_add_distrib]
    apply sum_congr rfl
    intro Q _
    rw [card_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro T _
    unfold repeatAt
    split <;> omega

end WildFour.Factorization.Rooted
