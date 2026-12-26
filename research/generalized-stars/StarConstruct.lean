import SuffixLower
import StarHost
import StarAvoid

/-!
# A lower bound from maximal codes and exact continuation sizes

Fix a prefix of size i. A code determined by any i coordinates lets us
reserve T free labels per coordinate without using more than (r-i)T
vertices in the link of that prefix. We compare this budget with the
full number of vertices below the prefix, including internal vertices.
A maximal code works over every alphabet, with a loss of at most
the binomial coefficient r.choose i in its size.
-/

namespace Stars
open Finset

variable {r i p T n : ℕ}

private theorem projection_card (x : Fin r → Fin p) (S : Finset (Fin r)) :
    (fiber univ S x).card ≤ p ^ (r - S.card) := by
  let D := univ \ S
  let f (y : Fin r → Fin p) (j : D) := y j
  have h : (fiber univ S x).card ≤ (univ : Finset (D → Fin p)).card := by
    apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
    intro y hy z hz eq
    funext j
    by_cases hj : j ∈ S
    · exact ((mem_fiber.mp hy).2 j hj).symm.trans ((mem_fiber.mp hz).2 j hj)
    · exact congrFun eq ⟨j, mem_sdiff.mpr ⟨mem_univ _, hj⟩⟩
  unfold D at h
  rwa [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at h

/-- A maximal code covers the whole alphabet power by its i-coordinate
fibers. Each word of the code contributes at most r.choose i such fibers. -/
theorem greedy_code (hi : i ≤ r) (hp : 0 < p) :
    ∃ C : Finset (Fin r → Fin p), Determines C i ∧ p ^ i ≤ r.choose i * C.card := by
  classical
  let V := Fin r → Fin p
  let codes := univ.filter fun C : Finset V => Determines C i
  have init : (∅ : Finset V) ∈ codes :=
    mem_filter.mpr ⟨mem_univ _, fun _ _ _ h => (notMem_empty _ h).elim⟩
  obtain ⟨C, hc, top⟩ := exists_max_image codes card ⟨∅, init⟩
  have code := (mem_filter.mp hc).2
  let parts := powersetCard i (univ : Finset (Fin r))
  let near (x : V) := parts.biUnion fun S => fiber univ S x
  have cover : (univ : Finset V) ⊆ C.biUnion near := by
    intro y _
    by_contra miss
    have excl (x : V) (hx : x ∈ C) (S : Finset (Fin r)) (hs : S.card = i)
        (ag : Agree S x y) : False :=
      miss (mem_biUnion.mpr ⟨x, hx, mem_biUnion.mpr ⟨S,
        mem_powersetCard.mpr ⟨subset_univ _, hs⟩,
        mem_fiber.mpr ⟨mem_univ _, ag⟩⟩⟩)
    have hy : y ∉ C := by
      obtain ⟨S, _, hs⟩ := exists_subset_card_eq
        (s := (univ : Finset (Fin r))) (by simpa using hi)
      exact fun h => excl y h S hs (Agree.refl S y)
    have bigger : Determines (insert y C) i := by
      intro S hs z hz x hx ag
      rcases mem_insert.mp hz with ez | hzc <;> rcases mem_insert.mp hx with ex | hxc
      · exact ez.trans ex.symm
      · exact (excl x hxc S hs (ez ▸ ag.symm)).elim
      · exact (excl z hzc S hs (ex ▸ ag)).elim
      · exact code S hs z hzc x hxc ag
    have bad := top _ (mem_filter.mpr ⟨mem_univ _, bigger⟩)
    rw [card_insert_of_notMem hy] at bad
    exact Nat.not_succ_le_self _ bad
  have size (x : V) (_ : x ∈ C) : (near x).card ≤ r.choose i * p ^ (r-i) := by
    have k : parts.card = r.choose i := by simp [parts]
    rw [← k]
    exact card_biUnion_le_card_mul _ _ _ fun S hs =>
      (mem_powersetCard.mp hs).2 ▸ projection_card x S
  have bound := (card_le_card cover).trans (card_biUnion_le_card_mul _ _ _ size)
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at bound
  refine ⟨C, code, Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (n := r-i) hp)⟩
  rw [← pow_add, Nat.add_sub_of_le hi, Nat.mul_comm (r.choose i), Nat.mul_assoc]
  exact bound

/-- The number of vertices of a continuation after fixing i vertices of a path. -/
def continuationSize (d : ℕ → ℕ) (i r : ℕ) : ℕ :=
  ∑ j ∈ Ico i r, blockProduct d i (j+1)

/-- The leaves contribute the final product and each intermediate level
contributes at least one vertex. -/
theorem continuation_lower {d : ℕ → ℕ} (lo : 1 ≤ i) (hi : i < r)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k) :
    r-i-1 + blockProduct d i r ≤ continuationSize d i r := by
  have last : r-1 ∈ Ico i r := mem_Ico.mpr (by omega)
  unfold continuationSize
  rw [← sum_erase_add _ _ last, Nat.sub_add_cancel (by omega : 1 ≤ r)]
  apply Nat.add_le_add_right
  calc
    r-i-1 = ∑ _j ∈ (Ico i r).erase (r-1), 1 := by
      simp [card_erase_of_mem last]
    _ ≤ _ := sum_le_sum fun j hj =>
      blockProduct_pos pos lo (mem_Ico.mp (mem_of_mem_erase hj)).2

/-- A finite lower bound for every feasible choice of alphabet p and
number T of free labels. The vertex budget is r p T, and the extension
budget is strictly smaller than the exact size of a continuation. -/
theorem packing_lower (d : ℕ → ℕ) (lo : 1 ≤ i) (hi : i < r)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k) (hp : 0 < p) (fit : r * (p*T) ≤ n)
    (small : (r-i)*T < continuationSize d i r) :
    ∃ E : Finset (Finset (Fin n)), Uniform E r ∧ ¬ HasStar E r d ∧
      p ^ i * T ^ r ≤ r.choose i * E.card := by
  obtain ⟨C, code, size⟩ := greedy_code hi.le hp
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin p × Fin T) (β := Fin (p*T)) (by simp)
  obtain ⟨R, sizeR, fib⟩ := tagged_relation C code e
  obtain ⟨E, uniform, sizeE, bound⟩ := host_from_relation fit R fib
  refine ⟨E, uniform, ?_, ?_⟩
  · rintro ⟨U, b⟩
    obtain ⟨P, W, _, hP, t⟩ := b.at_level pos (by simp) (by simp) hi.le
    have sz : P.card + (r-i) = r := by omega
    have cap := (card_le_card (t.support pos sz)).trans (bound P hP)
    rw [t.card_levels (by omega) sz, hP] at cap
    exact small.not_ge cap
  · rw [sizeE, sizeR, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ size

/-- If a positive divisor fits, its floor quotient loses at most a factor two. -/
private theorem rounded {a b : ℕ} (hb : 0 < b) (fit : b ≤ a) :
    a + 1 ≤ (2*b) * (a/b) := by
  have pos := Nat.div_pos fit hb
  calc
    _ ≤ b * (a/b + 1) := Nat.lt_mul_div_succ a hb
    _ ≤ b * (2 * (a/b)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ac_rfl

/-- Every suffix with more than one leaf gives a construction, even
if the split occurs after the chosen prefix. We take as many free
labels as the continuation and vertex budgets jointly allow. -/
theorem direct_lower (d : ℕ → ℕ) (lo : 1 ≤ i) (hi : i < r)
    (split : 1 < blockProduct d i r) (pos : ∀ k ∈ Ico 1 r, 0 < d k) (room : r ≤ n) :
    ∃ E : Finset (Finset (Fin n)), Uniform E r ∧ ¬ HasStar E r d ∧
      n^i * (min n (continuationSize d i r))^(r-i) ≤ (2*r)^r * r.choose i * E.card := by
  let L := continuationSize d i r
  let T := min (n/r) ((L-1)/(r-i))
  let p := n / (r*T)
  have hr : 0 < r := by omega
  have gap : 0 < r-i := by omega
  have big : r-i ≤ L-1 := by
    have h := continuation_lower lo hi pos
    unfold L
    omega
  have ht : 0 < T := lt_min (Nat.div_pos room hr) (Nat.div_pos big gap)
  have budget : r*T ≤ n := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hr).mp (min_le_left _ _)
  have hp : 0 < p := Nat.div_pos budget (Nat.mul_pos hr ht)
  have fit : r * (p*T) ≤ n := by
    rw [Nat.mul_comm p T, ← Nat.mul_assoc]
    exact Nat.mul_div_le n (r*T)
  have small : (r-i)*T < L := by
    have h : (r-i)*T ≤ L-1 :=
      (Nat.mul_le_mul_left _ (min_le_right _ _)).trans (Nat.mul_div_le _ _)
    omega
  have labels : min n L ≤ (2*r)*T := by
    rcases le_total (n/r) ((L-1)/(r-i)) with h | h
    · rw [show T = n/r from min_eq_left h]
      exact (min_le_left _ _).trans ((Nat.le_succ _).trans (rounded hr room))
    · rw [show T = (L-1)/(r-i) from min_eq_right h]
      have bound := rounded gap big
      rw [Nat.sub_add_cancel (by omega : 1 ≤ L)] at bound
      exact (min_le_right _ _).trans (bound.trans (Nat.mul_le_mul_right _ (by omega)))
  have vertices : n ≤ (2*r) * (p*T) := by
    calc
      _ ≤ (2*(r*T)) * p := (Nat.le_succ _).trans (rounded (Nat.mul_pos hr ht) budget)
      _ = _ := by ac_rfl
  obtain ⟨E, uniform, free, count⟩ := packing_lower d lo hi pos hp fit small
  refine ⟨E, uniform, free, ?_⟩
  calc
    _ ≤ ((2*r) * (p*T))^i * ((2*r)*T)^(r-i) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left vertices i) (Nat.pow_le_pow_left labels (r-i))
    _ = (2*r)^r * (p^i * T^r) := by
      rw [Nat.mul_pow (2*r) (p*T), Nat.mul_pow (2*r) T, Nat.mul_pow p T,
        show (2*r)^r = (2*r)^i * (2*r)^(r-i) by rw [← pow_add, Nat.add_sub_of_le hi.le],
        show T^r = T^i * T^(r-i) by rw [← pow_add, Nat.add_sub_of_le hi.le]]
      ac_rfl
    _ ≤ _ := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ count

end Stars
