import StarFirstAnyMixed

/-!
# The upper bound for a suffix shorter than the second split position

An eligible point x has exactly b−c+1 targets under the two bounds on K.
Outside x and those targets, exact-size selection supplies a free set of
c−1 further points at threshold B.
-/

namespace Stars.FirstAny
open Finset Stars.Nested

variable {r n b c A B : ℕ} {R : Finset (Fin r → Fin n)}

/-- Split at n = A²B. Since both c−1 and b−c are positive, one
factor of A can be absorbed on either side of this threshold. -/
theorem mixed_compare (low : 2 ≤ c) (lt : c < b) :
    n^c * (A*B)^(b-c+1) * B^(c-1) ≤
      max (n^(c-1) * (A*B)^(b+1)) (n^b * B^c) := by
  let u := b-c
  let v := c-1
  let D := A*B
  have cv : c = v+1 := by unfold v; omega
  have bu : b = c+u := by unfold u; omega
  change n^c * D^(u+1) * B^v ≤ max (n^v * D^(b+1)) (n^b * B^c)
  rcases le_total n (D*A) with small | large
  · refine le_trans ?_ (le_max_left _ _)
    have av : A ≤ A^v := Nat.le_self_pow (by unfold v; omega) A
    have pay : n * B^v ≤ D * D^v := by
      calc
        _ ≤ (D*A) * B^v := Nat.mul_le_mul_right _ small
        _ ≤ (D*A^v) * B^v := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ av)
        _ = _ := by rw [Nat.mul_assoc, ← mul_pow]
    calc
      _ = n^v * D^(u+1) * (n * B^v) := by rw [cv, pow_succ n]; ring
      _ ≤ n^v * D^(u+1) * (D * D^v) := Nat.mul_le_mul_left _ pay
      _ = _ := by
        rw [Nat.mul_assoc, ← pow_succ' D v, ← pow_add, show u+1+(v+1)=b+1 by omega]
  refine le_trans ?_ (le_max_right _ _)
  have au : A ≤ A^u := Nat.le_self_pow (by unfold u; omega) A
  have pay : D^(u+1) ≤ n^u * B := by
    calc
      _ = D^u * A * B := by rw [pow_succ, Nat.mul_assoc]
      _ ≤ D^u * A^u * B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ au)
      _ ≤ _ := by rw [← mul_pow]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left large _)
  calc
    _ ≤ n^c * (n^u * B) * B^v := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ pay)
    _ = n^b * B^c := by
      rw [← Nat.mul_assoc, ← pow_add, ← bu, Nat.mul_assoc, ← pow_succ' B v, ← cv]

/-- Outside x and its targets there are 2c−2 points. If every (c−1)-set
there contained a nonempty safe part, we would find a safe c-set there. -/
private theorem residual_free (h : Hyp R b c A B) (f : Facts R b c A B)
    {x : Fin r} (start : Eligible R A x) (count : (K R (A*B) x).card = b-c+1) :
    ∃ T ⊆ (insert x (K R (A*B) x))ᶜ, T.card = c-1 ∧ Free R B T := by
  let W := (insert x (K R (A*B) x))ᶜ
  have rank := h.size
  have low := h.two
  have cb := h.cb
  have size : W.card = 2*c-2 := by
    rw [show W = (insert x (K R (A*B) x))ᶜ from rfl, card_compl, Fintype.card_fin,
      card_insert_of_notMem (by simp), count]
    omega
  by_contra none
  have pieces (P : Finset (Fin r)) (sub : P ⊆ W) (card : P.card = min (W.card-c+1) c) :
      ∃ S ⊆ P, S.Nonempty ∧ safe R B S := by
    by_contra! bad
    exact none ⟨P, sub, by omega, bad⟩
  obtain ⟨S, sub, card, good⟩ := select_exact W c (by omega) (safe R B) (by simp [safe])
    Nested.safe_union pieces
  have out : x ∉ S := fun hx => mem_compl.mp (sub hx) (mem_insert_self _ _)
  obtain ⟨y, hy, target⟩ := f.hit x start S card out good
  exact mem_compl.mp (sub hy) (mem_insert_of_mem target)

/-- The mixed count excludes a counterexample when 2 ≤ c < b. -/
theorem late_bound (h : Hyp R b c A B) (f : Facts R b c A B) (lt : c < b)
    (hi : ∀ x, (K R (A*B) x).card ≤ b-c+1) : False := by
  obtain ⟨x, start⟩ := f.start
  have count := le_antisymm (hi x) (f.lower x start)
  obtain ⟨T, sub, card, free⟩ := residual_free h f start count
  have apart : Disjoint (K R (A*B) x) T :=
    disjoint_left.mpr fun _ hk ht => mem_compl.mp (sub ht) (mem_insert_of_mem hk)
  have known : {x} ⊆ (K R (A*B) x ∪ T)ᶜ := by
    have out : x ∉ T := fun hx => mem_compl.mp (sub hx) (mem_insert_self _ _)
    simp [out]
  have early : ∀ y ∈ K R (A*B) x, peak R (K R (A*B) x ∪ T)ᶜ y ≤ A*B :=
    fun y hy => (peak_mono R known y).trans (mem_K.mp hy).2
  have total := mixed_bound apart early free
  have rank := h.size
  have low := h.two
  rw [count, card, show r-(b-c+1)-(c-1) = c by omega] at total
  have first := h.ld
  rw [show r-b-1 = c-1 by omega] at first
  exact (max_lt first h.lb).not_ge (total.trans (mixed_compare low lt))

end Stars.FirstAny
