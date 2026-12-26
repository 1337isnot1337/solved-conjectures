import GrekosShortDefs

/-! # Finding a common replacement in a dense set of rows

At a fixed coordinate, exchanging the current entry with a proposed
replacement is an involution. This counts both the first and second
moments of the number of replacements that stay inside a slice. -/

namespace GrekosScalar
open Finset

private theorem populous {n a : ℕ} (hn : 0 < n) (f : Fin n → ℕ)
    (h : a ≤ ∑ i, f i) : ∃ i, a ≤ n * f i := by
  have ne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  obtain ⟨i, _, hi⟩ := exists_le_of_sum_le (f := fun _ => a) (g := fun i => n * f i) ne
    (by simpa [← mul_sum] using Nat.mul_le_mul_left n h)
  exact ⟨i, hi⟩

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {m n : ℕ}

private def choices (S : Finset (Row Λ m n)) (i : Fin m) (t : Row Λ m n) :=
  univ.filter fun b => swapIn t i b ∈ S

private theorem moment (S : Finset (Row Λ m n)) (i : Fin m)
    (f : Row Λ m n → ℕ) (same : ∀ t b, f (swapIn t i b) = f t) :
    ∑ t, (choices S i t).card * f t = n * ∑ t ∈ S, f t := by
  let flip (p : Row Λ m n × Fin n) := (swapIn p.1 i p.2, p.1.2 i)
  have invol : Function.Involutive flip := by
    rintro ⟨⟨l, u⟩, b⟩
    simp [flip, swapIn]
  calc
    _ = ∑ t, ∑ b, if swapIn t i b ∈ S then f (swapIn t i b) else 0 := by
      simp only [choices, same, ← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id]
    _ = ∑ t, ∑ _ : Fin n, if t ∈ S then f t else 0 := by
      have h := Equiv.sum_comp (invol.toPerm flip) (fun p => if p.1 ∈ S then f p.1 else 0)
      simp only [Fintype.sum_prod_type (α₁ := Row Λ m n) (α₂ := Fin n)] at h
      exact h
    _ = _ := by rw [sum_comm]; simp

private theorem many_pairs (S : Finset (Row Λ m n)) (i : Fin m) (hn : 0 < n) :
    n * S.card ^ 2 ≤ Fintype.card (Row Λ m n) * ∑ t ∈ S, (choices S i t).card := by
  let c (t : Row Λ m n) := (choices S i t).card
  have first : ∑ t, c t = n * S.card := by
    simpa [c] using moment S i (fun _ => 1) (fun _ _ => rfl)
  have second : ∑ t, c t ^ 2 = n * ∑ t ∈ S, c t := by
    simp only [sq]
    exact moment S i c (fun t b => by
      unfold c
      congr 1
      ext b'
      unfold choices
      rw [mem_filter, mem_filter]
      simp [swapIn])
  have cs : (∑ t, c t) ^ 2 ≤ Fintype.card (Row Λ m n) * ∑ t, c t ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => 1) c
  rw [first, second, mul_pow, sq n, mul_assoc, mul_left_comm (Fintype.card (Row Λ m n))] at cs
  exact Nat.le_of_mul_le_mul_left cs hn

private theorem density {a s v d k : ℕ} (pos : 0 < n)
    (hn : 2*(m+1)*k ≤ n) (size : a ≤ k*s)
    (cs : n*s^2 ≤ a*d) (drop : d ≤ (m+1)*s + n*v) :
    a ≤ 2*k^2*v := by
  by_cases hs : s = 0
  · exact size.trans (by simp [hs])
  have base : n*s ≤ k*((m+1)*s + n*v) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hs)
    rw [show s*(n*s) = n*s^2 by ring, ← mul_assoc s, mul_comm s]
    exact cs.trans (Nat.mul_le_mul size drop)
  have many : s ≤ 2*k*v := by
    apply Nat.le_of_mul_le_mul_left _ pos
    nlinarith only [base, Nat.mul_le_mul_right s hn]
  exact size.trans ((Nat.mul_le_mul_left k many).trans_eq (by ring))

variable {H : Type*} [DecidableEq H]

/-- The density hypothesis counts rows avoiding their own entry at i.
This also covers the one-coordinate case after cancellation. -/
theorem pairs_at {K : ℕ} (hk : 0 < K) (hn : 2*(m+1)*K ≤ n)
    (x : Fin m → Fin n → H) (inj : ∀ i, Function.Injective (x i))
    (U : Finset (Row Λ m n)) (F : Row Λ m n → Finset H)
    (small : ∀ t ∈ U, (F t).card ≤ m)
    (i : Fin m) (size : Fintype.card (Row Λ m n) ≤ K*(U.filter fun t => x i (t.2 i) ∉ F t).card) :
    ∃ (b : Fin n) (V : Finset (Row Λ m n)), V ⊆ U ∧
      Fintype.card (Row Λ m n) ≤ 2*K^2*V.card ∧
      ∀ t ∈ V, x i b ≠ x i (t.2 i) ∧ x i b ∉ F t ∧
        swapIn t i b ∈ U ∧ x i b ∉ F (swapIn t i b) := by
  classical
  have np : 0 < n := lt_of_lt_of_le (by positivity) hn
  let S := U.filter fun t => x i (t.2 i) ∉ F t
  let bad (t : Row Λ m n) := insert (x i (t.2 i)) (F t)
  let ok (t : Row Λ m n) (b : Fin n) := swapIn t i b ∈ S ∧ x i b ∉ bad t
  let V (b : Fin n) := S.filter fun t => ok t b
  have each (t) (ht : t ∈ S) :
      (choices S i t).card ≤ (m+1) + (univ.filter (ok t)).card := by
    let B := univ.filter fun b => x i b ∈ bad t
    have few : B.card ≤ (bad t).card :=
      card_le_card_of_injOn (x i) (fun _ h => (mem_filter.mp h).2) (inj i).injOn
    have hb := few.trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right (small t (mem_filter.mp ht).1) 1))
    refine le_trans ?_ (Nat.add_le_add_right hb _)
    refine le_trans ?_ (card_union_le B (univ.filter (ok t)))
    apply card_le_card
    intro b he
    by_cases h : x i b ∈ bad t
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2, h⟩)
  have all : ∑ t ∈ S, (choices S i t).card ≤ (m+1)*S.card + ∑ b, (V b).card := by
    refine (sum_le_sum each).trans_eq ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm S.card]
    simp only [V, card_filter]
    rw [sum_comm (s := S)]
  obtain ⟨b, hb⟩ := populous np (fun b => (V b).card) le_rfl
  refine ⟨b, V b, (filter_subset _ _).trans (filter_subset _ _),
    density np hn size (many_pairs S i np) (all.trans (Nat.add_le_add_left hb _)), ?_⟩
  intro t ht
  obtain ⟨hs, no⟩ := (mem_filter.mp ht).2
  obtain ⟨hu, avoid⟩ := mem_filter.mp hs
  simp only [bad, mem_insert, not_or] at no
  exact ⟨no.1, no.2, hu, by simpa [swapIn] using avoid⟩

/-- Choose one coordinate and one replacement value. Each retained row
avoids the replacement in its forbidden set, as does the new row. -/
theorem pairs {k : ℕ} (hm : 2 ≤ m) (hk : 0 < k)
    (hn : 2*(m+1)*m*k ≤ n)
    (x : Fin m → Fin n → H) (inj : ∀ i, Function.Injective (x i))
    (U : Finset (Row Λ m n)) (F : Row Λ m n → Finset H)
    (size : Fintype.card (Row Λ m n) ≤ k*U.card)
    (small : ∀ t ∈ U, (F t).card ≤ m)
    (own : ∀ t ∈ U, ∃ i, x i (t.2 i) ∉ F t) :
    ∃ (i : Fin m) (b : Fin n) (V : Finset (Row Λ m n)), V ⊆ U ∧
      Fintype.card (Row Λ m n) ≤ 2*m^2*k^2*V.card ∧
      ∀ t ∈ V, x i b ≠ x i (t.2 i) ∧ x i b ∉ F t ∧
        swapIn t i b ∈ U ∧ x i b ∉ F (swapIn t i b) := by
  classical
  have mp : 0 < m := by omega
  let S (j : Fin m) := U.filter fun t => x j (t.2 j) ∉ F t
  have cover : U ⊆ univ.biUnion S := by
    intro t ht
    obtain ⟨j, hj⟩ := own t ht
    exact mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨ht, hj⟩⟩
  obtain ⟨i, hi⟩ := populous mp (fun j => (S j).card)
    ((card_le_card cover).trans card_biUnion_le)
  have dense : Fintype.card (Row Λ m n) ≤ m*k*(S i).card :=
    (size.trans (Nat.mul_le_mul_left k hi)).trans_eq (by ring)
  obtain ⟨b, V, sub, bound, rest⟩ := pairs_at (Nat.mul_pos mp hk) (by rwa [← mul_assoc])
    x inj U F small i dense
  exact ⟨i, b, V, sub, bound.trans_eq (by ring), rest⟩

omit [DecidableEq Λ] in
/-- Count absent entries by rows and by coordinates. Either a fixed
coordinate is frequently absent, or many rows have few absences. -/
theorem broad_or_few {b K : ℕ} (hm : 2 ≤ m) (hb : 0 < b)
    (x : Fin m → Fin n → H) (U : Finset (Row Λ m n)) (F : Row Λ m n → Finset H)
    (size : Fintype.card (Row Λ m n) ≤ K*U.card) :
    (∃ i, Fintype.card (Row Λ m n) ≤ (2*b*K)*(U.filter fun t => x i (t.2 i) ∉ F t).card) ∨
    Fintype.card (Row Λ m n) ≤ 2*K*(U.filter fun t => b*(absent x t.2 (F t)).card ≤ m).card := by
  let S (i : Fin m) := U.filter fun t => x i (t.2 i) ∉ F t
  let a (t : Row Λ m n) := (absent x t.2 (F t)).card
  let R := U.filter fun t => b*a t ≤ m
  have sum : ∑ t ∈ U, a t = ∑ i, (S i).card := by
    simp only [a, absent, S, card_filter]
    rw [sum_comm]
  have avg : m*U.card ≤ m*R.card + b*∑ i, (S i).card := by
    calc
      _ = ∑ _ ∈ U, m := by simp [mul_comm]
      _ ≤ ∑ t ∈ U, ((if b*a t ≤ m then m else 0) + b*a t) := by
        apply sum_le_sum
        intro t _
        split <;> omega
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, ← mul_sum, sum, mul_comm R.card]
  have mp : 0 < m := by omega
  obtain ⟨i, hi⟩ := populous mp (fun i => (S i).card) le_rfl
  have rows : U.card ≤ R.card + b*(S i).card := by
    apply Nat.le_of_mul_le_mul_left _ mp
    nlinarith only [avg, (mul_le_mul_iff_right₀ hb).mpr hi]
  rcases le_total R.card (b*(S i).card) with many | few
  · left
    refine ⟨i, size.trans ?_⟩
    exact (Nat.mul_le_mul_left K (rows.trans (Nat.add_le_add_right many _))).trans_eq (by
      change _ = 2*b*K*(S i).card
      ring)
  right
  exact size.trans ((Nat.mul_le_mul_left K (rows.trans (Nat.add_le_add_left few _))).trans_eq (by
    change _ = 2*K*R.card
    ring))

end GrekosScalar
