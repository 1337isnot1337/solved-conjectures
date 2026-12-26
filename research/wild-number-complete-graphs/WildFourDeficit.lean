import WildFourBlocks

/-!
# Deficit inequality with two or three excluded vertices

On eleven vertices we remove up to two triangle components. Removing
two leaves five vertices, for which we have a stronger estimate. On
twelve vertices the bound for small deficit uses the component
analysis in WildFourBlocks. The final nonedge count is common to both.
-/

namespace WildFour
open Finset

variable {V : Type*} [DecidableEq V] {S : Finset V} {N : V → Finset V}

namespace Deficit

private def mass (S : Finset V) (N : V → Finset V) :=
  ∑ c ∈ S, (3 - (N c).card)

private def weight (S : Finset V) (N : V → Finset V) :=
  2 * (∑ c ∈ S, (3 - (N c).card) * (8 + (3 - (N c).card))) +
    ∑ c ∈ S, ∑ d ∈ S, if c ≠ d ∧ d ∉ N c then (N c ∩ N d).card else 0

private def triangle (S : Finset V) (N : V → Finset V) : Prop :=
  ∃ K : Finset V, K ⊆ S ∧ K.card = 3 ∧ ∀ a ∈ K, insert a (N a) = K

/-- Removing a triangle component also removes three vertices of degree two. -/
private theorem peel
    (sub : ∀ c ∈ S, N c ⊆ S) (off : ∀ c ∈ S, c ∉ N c)
    (sym : ∀ c ∈ S, ∀ d ∈ S, d ∈ N c ↔ c ∈ N d) (h : triangle S N) :
    ∃ R ⊆ S, R.card + 3 = S.card ∧ (∀ c ∈ R, N c ⊆ R) ∧
      mass R N + 3 = mass S N ∧ weight R N + 54 ≤ weight S N := by
  obtain ⟨B, sb, cb, fb⟩ := h
  let R := S \ B
  have sr : R ⊆ S := sdiff_subset
  have nr : R.card + 3 = S.card := by
    simpa only [R, cb] using card_sdiff_add_card_eq_card sb
  have closed (x) (hx : x ∈ R) : N x ⊆ R := by
    intro y hy
    have ys := sub x (sr hx) hy
    have mem : x ∈ insert y (N y) := mem_insert_of_mem ((sym x (sr hx) y ys).mp hy)
    refine mem_sdiff.mpr ⟨ys, fun h => (mem_sdiff.mp hx).2 ?_⟩
    rwa [fb y h] at mem
  have partition (f : ℕ → ℕ) :
      (∑ c ∈ S, f (3 - (N c).card)) = (∑ c ∈ R, f (3 - (N c).card)) + 3 * f 1 := by
    have one (x) (hx : x ∈ B) : f (3 - (N x).card) = f 1 := by
      have eq := congrArg Finset.card (fb x hx)
      rw [card_insert_of_notMem (off x (sb hx)), cb] at eq
      rw [show 3 - (N x).card = 1 by omega]
    rw [← sum_sdiff sb, sum_const_nat one, cb]
  refine ⟨R, sr, nr, closed, ?_, ?_⟩
  · exact (partition id).symm
  let w (c d : V) := if c ≠ d ∧ d ∉ N c then (N c ∩ N d).card else 0
  have mono : (∑ c ∈ R, ∑ d ∈ R, w c d) ≤ ∑ c ∈ S, ∑ d ∈ S, w c d := by
    refine le_trans ?_ (sum_le_sum_of_subset sr)
    exact sum_le_sum fun _ _ => sum_le_sum_of_subset sr
  have weights := partition (fun x => x * (8 + x))
  unfold w at mono
  unfold weight
  omega

/-- At most two triangle removals suffice. In the second case the
remaining five vertices have total degree deficit at most three. -/
private theorem small_deficit (size : S.card = 11)
    (sub : ∀ c ∈ S, N c ⊆ S) (off : ∀ c ∈ S, c ∉ N c)
    (sym : ∀ c ∈ S, ∀ d ∈ S, d ∈ N c ↔ c ∈ N d)
    (deg : ∀ c ∈ S, (N c).card ≤ 3)
    (small : mass S N ≤ 9) :
    20 * mass S N ≤ weight S N + 6 := by
  by_cases first : triangle S N
  · obtain ⟨A, ha, ca, sa, ma, wa⟩ := peel sub off sym first
    have oa (c) (hc : c ∈ A) := off c (ha hc)
    have ya (c) (hc : c ∈ A) (d) (hd : d ∈ A) := sym c (ha hc) d (ha hd)
    have da (c) (hc : c ∈ A) := deg c (ha hc)
    by_cases second : triangle A N
    · obtain ⟨B, hb, cb, sb, mb, wb⟩ := peel sa oa ya second
      have bound : 15 + 17 * mass B N ≤ weight B N :=
        rainbow_five_bound B N (by omega) sb (fun c hc => oa c (hb hc))
          (fun c hc d hd => ya c (hb hc) d (hb hd)) (fun c hc => da c (hb hc))
      omega
    have bound : 20 * mass A N ≤ weight A N := rainbow_no_three sa oa ya da second
    omega
  have bound : 20 * mass S N ≤ weight S N := rainbow_no_three sub off sym deg first
  omega

/-- A vertex of degree 3−δ has 10−u+δ nonneighbours other than itself. -/
private theorem row_count {u : ℕ} (hu : u = 2 ∨ u = 3) (size : S.card + u = 14)
    (sub : ∀ c ∈ S, N c ⊆ S) (off : ∀ c ∈ S, c ∉ N c)
    (deg : ∀ c ∈ S, (N c).card ≤ 3) (c : V) (hc : c ∈ S) :
    (S.filter fun d => c ≠ d ∧ d ∉ N c).card = (10 - u) + (3 - (N c).card) := by
  have eq : (S.filter fun d => c ≠ d ∧ d ∉ N c) = S \ insert c (N c) := by
    ext d
    simp [ne_comm (a := c) (b := d)]
  rw [eq, card_sdiff_of_subset (insert_subset_iff.mpr ⟨hc, sub c hc⟩),
    card_insert_of_notMem (off c hc)]
  have := deg c hc
  omega

private def shared (N : V → Finset V) (c d : V) : ℕ :=
  if c ≠ d ∧ d ∉ N c then (N c ∩ N d).card else 0

end Deficit
open Deficit

/-- Ordered nonedge inequality for the two sizes of the support graph.
The term e counts ordered edges internal to the excluded set. -/
theorem ordered_deficit (S : Finset V) (N : V → Finset V) (e : ℕ)
    {u : ℕ} (hu : u = 2 ∨ u = 3) (size : S.card + u = 14)
    (sub : ∀ c ∈ S, N c ⊆ S) (off : ∀ c ∈ S, c ∉ N c)
    (sym : ∀ c ∈ S, ∀ d ∈ S, d ∈ N c ↔ c ∈ N d)
    (deg : ∀ c ∈ S, (N c).card ≤ 3)
    (loss : u * 3 ≤ e + ∑ c ∈ S, (3 - (N c).card)) :
    u * (∑ c ∈ S, ∑ d ∈ S, if c ≠ d ∧ d ∉ N c then 1 else 0) + u * 18 ≤
      2 * (∑ c ∈ S, ∑ d ∈ S, if c ≠ d ∧ d ∉ N c then 6 - (N c ∪ N d).card else 0) +
        (if u = 2 then 38 else 33) * e := by
  let F (c d : V) := if c ≠ d ∧ d ∉ N c then 3 - (N c).card else 0
  have count (c : V) (hc : c ∈ S) :
      (∑ d ∈ S, if c ≠ d ∧ d ∉ N c then 1 else 0) = (10 - u) + (3 - (N c).card) := by
    rw [← sum_filter, sum_const_nat (m := 1) (fun _ _ => rfl), Nat.mul_one]
    exact row_count hu size sub off deg c hc
  have value (c) (hc : c ∈ S) (d) (hd : d ∈ S) :
      (if c ≠ d ∧ d ∉ N c then 6 - (N c ∪ N d).card else 0) =
        F c d + F d c + shared N c d := by
    simp only [F, shared, sym c hc d hd, ne_comm (a := c) (b := d)]
    have := card_union_add_card_inter (N c) (N d)
    have := deg c hc
    have := deg d hd
    split <;> omega
  have total := sum_congr (s₁ := S) rfl (fun c hc => sum_congr rfl (value c hc))
  simp only [sum_add_distrib] at total
  have swap : (∑ c ∈ S, ∑ d ∈ S, F d c) = ∑ c ∈ S, ∑ d ∈ S, F c d := sum_comm
  rw [swap] at total
  rw [sum_congr rfl count, sum_add_distrib, sum_const_nat (m := 10 - u) (fun _ _ => rfl),
    total]
  have endpoint (c : V) (hc : c ∈ S) :
      (∑ d ∈ S, F c d) = (3 - (N c).card) * (10 - u + (3 - (N c).card)) := by
    unfold F
    rw [← sum_filter, sum_const_nat (m := 3 - (N c).card) (fun _ _ => rfl),
      row_count hu size sub off deg c hc, Nat.mul_comm]
  rw [sum_congr rfl endpoint]
  rcases hu with rfl | rfl
  · have twelve : S.card = 12 := by omega
    simp only [twelve, ite_true, show 10 - 2 = 8 by rfl]
    by_cases small : mass S N ≤ 6
    · have bound := rainbow_small_pair twelve sub off sym deg small
      unfold shared
      omega
    have nine (c : V) (hc : c ∈ S) :
        9 * (3 - (N c).card) ≤ (3 - (N c).card) * (8 + (3 - (N c).card)) := by
      have := deg c hc
      have : (N c).card = 0 ∨ (N c).card = 1 ∨ (N c).card = 2 ∨ (N c).card = 3 := by omega
      rcases this with h | h | h | h <;> rw [h] <;> decide
    have enough := sum_le_sum nine
    rw [← mul_sum] at enough
    unfold mass at small
    omega
  have eleven : S.card = 11 := by omega
  simp only [eleven, ite_eq_right (show (3 : ℕ) ≠ 2 by decide), show 10 - 3 = 7 by rfl]
  by_cases small : mass S N ≤ 9
  · have bound := small_deficit eleven sub off sym deg small
    have shift (c : V) (_hc : c ∈ S) :
        (3 - (N c).card) * (8 + (3 - (N c).card)) =
          (3 - (N c).card) * (7 + (3 - (N c).card)) + (3 - (N c).card) := by
      rw [← Nat.mul_succ, show 8 + (3 - (N c).card) = (7 + (3 - (N c).card)).succ by omega]
    unfold mass weight at bound
    rw [sum_congr rfl shift, sum_add_distrib] at bound
    unfold shared
    omega
  have eight (c : V) (hc : c ∈ S) :
      8 * (3 - (N c).card) ≤ (3 - (N c).card) * (7 + (3 - (N c).card)) := by
    have := deg c hc
    have : (N c).card = 0 ∨ (N c).card = 1 ∨ (N c).card = 2 ∨ (N c).card = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> decide
  have enough := sum_le_sum eight
  rw [show (∑ c ∈ S, 8 * (3 - (N c).card)) = 8 * ∑ c ∈ S, (3 - (N c).card) from
    sum_nsmul S 8 (fun c => 3 - (N c).card)] at enough
  unfold mass at small
  omega

end WildFour
