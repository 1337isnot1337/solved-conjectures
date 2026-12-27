import TriangleResidualDegrees

/-! # A finite chain of lower bounds on the edge count

Delete each closed neighbourhood and sum the induced edge bound for
independence number one less. A table of affine bounds for independence
numbers 11 through 29 suffices for the order application.
-/

open Finset SimpleGraph
open scoped Classical

namespace TriangleFreeIndependenceRatio.Moves
open Edge
noncomputable section

universe u
variable {V : Type u} {G : SimpleGraph V} {S : Finset V}

private lemma cap (ht : G.CliqueFree 3) (S : Finset V) (v : V) :
    d G S v ≤ alpha G S :=
  alpha_le (show nb G S v ⊆ S from filter_subset ..)
    (indep_iff.mpr fun _ hx _ hy => no_tri ht (mem_nb.mp hx).2 (mem_nb.mp hy).2)

private lemma edge_cap (ht : G.CliqueFree 3) {a : ℕ} (ha : alpha G S ≤ a) :
    2 * e G S ≤ S.card * a := by
  rw [← sum_d]
  exact sum_le_card_nsmul S (d G S) a fun v _ => (cap ht S v).trans ha

/-- Elementary Ramsey bound, used only to limit the table checks. -/
private lemma order_cap (ht : G.CliqueFree 3) {a : ℕ} (ha : alpha G S ≤ a) :
    2 * S.card ≤ a * (a + 3) := by
  induction a generalizing S with
  | zero =>
    rcases S.eq_empty_or_nonempty with h | ⟨v, hv⟩
    · simp [h]
    have := step_alpha G hv
    omega
  | succ a ih =>
    rcases S.eq_empty_or_nonempty with h | ⟨v, hv⟩
    · simp [h]
    have prev := ih (S := rest G S v) (by have := step_alpha G hv; omega)
    have dv := (cap ht S v).trans ha
    have size := step_size G hv
    nlinarith only [prev, dv, size]

private lemma sum_weight (G : SimpleGraph V) (S : Finset V) :
    (∑ v ∈ S, weight G S v) = ∑ v ∈ S, d G S v * d G S v := by
  unfold weight
  have flip : (∑ v ∈ S, ∑ x ∈ nb G S v, d G S x) =
      ∑ x ∈ S, ∑ _v ∈ nb G S x, d G S x :=
    sum_comm' (by intro x y; simp only [mem_nb, adj_comm (v := x)]; tauto)
  rw [flip]
  simp only [sum_const, smul_eq_mul, d]

private lemma tangent (t x : ℕ) : (2*t+1)*x ≤ x*x + t*(t+1) := by
  by_cases h : t ≤ x
  · rcases Nat.eq_or_lt_of_le h with rfl | h
    · exact le_of_eq (by ring)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show t+1 ≤ x by omega)
    nlinarith only [Nat.zero_le k, Nat.zero_le (k*k)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show x ≤ t by omega)
  nlinarith only [Nat.zero_le k, Nat.zero_le (k*k)]

private def Line (G : SimpleGraph V) (a L M : ℕ) :=
  ∀ S : Finset V, alpha G S ≤ a → L * S.card ≤ 5 * e G S + M

/-- Sum the a-bound over all closed-neighbourhood deletions.
The second moment is bounded below by the chord through t and t+1. -/
private lemma recurrence (ht : G.CliqueFree 3) {a L M : ℕ} (prev : Line G a L M)
    (ha : alpha G S ≤ a+1) (t : ℕ) :
    S.card * (L*S.card) + 10*(2*t+1)*e G S ≤
      S.card * (M+L+5*t*(t+1)) + (5*S.card+2*L)*e G S := by
  have at_v (v : V) (hv : v ∈ S) :
      L*S.card + 5*weight G S v ≤ 5*e G S + M + L + L*d G S v := by
    have l := prev (rest G S v) (by have := step_alpha G hv; omega)
    rw [← step_size G hv, ← step_edges ht hv]
    linarith only [l]
  have upper := sum_le_sum at_v
  have lower := sum_le_sum (s := S) fun v _ => tangent t (d G S v)
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, sum_weight, sum_d] at upper lower
  linarith only [upper, lower]

/-- Test the largest possible edge count u violating the new line.
The coefficient check ensures every smaller count fails too. -/
private def checkAt (a L M l m n : ℕ) : Bool :=
  let u := min ((l*n-m-1)/5) (n*a/2)
  let t := 2*u/n
  decide (l*n ≤ m ∨ (10*(2*t+1) ≤ 5*n+2*L ∧
    n * (M+L+5*t*(t+1)) + (5*n+2*L)*u < n * (L*n) + 10*(2*t+1)*u))

private def checkLine (a L M l m : ℕ) : Bool :=
  (List.range (a*(a+3)/2+1)).all (checkAt a L M l m)

private lemma advance (ht : G.CliqueFree 3) {a L M l m : ℕ}
    (prev : Line G a L M) (ok : checkLine (a+1) L M l m = true) : Line G (a+1) l m := by
  intro S ha
  have limit := order_cap ht ha
  have h := List.all_eq_true.mp ok S.card (List.mem_range.mpr (by omega))
  unfold checkAt at h
  let u := min ((l*S.card-m-1)/5) (S.card*(a+1)/2)
  let t := 2*u/S.card
  by_contra! fail
  have he : e G S ≤ u := by
    have := edge_cap ht ha
    unfold u
    omega
  rcases of_decide_eq_true h with tr | ⟨le, bad⟩
  · omega
  have cmp := Nat.mul_le_mul_right (u - e G S) le
  rw [Nat.mul_sub, Nat.mul_sub] at cmp
  have lo := Nat.mul_le_mul_left (10*(2*t+1)) he
  have hi := Nat.mul_le_mul_left (5*S.card+2*L) he
  have at_e := recurrence ht prev ha t
  change S.card * (M+L+5*t*(t+1)) + (5*S.card+2*L)*u <
    S.card * (L*S.card) + 10*(2*t+1)*u at bad
  change 10*(2*t+1)*u - 10*(2*t+1)*e G S ≤
    (5*S.card+2*L)*u - (5*S.card+2*L)*e G S at cmp
  omega

set_option maxRecDepth 4096 in
private lemma stage (ht : G.CliqueFree 3) : Line G 29 208 40459 := by
  have l11 : Line G 11 30 715 := by
    intro S ha
    have h := (all_sets ht S).1
    unfold score at h
    omega
  have l12 : Line G 12 33 902 := advance ht l11 (by decide +kernel)
  have l13 : Line G 13 37 1164 := advance ht l12 (by decide +kernel)
  have l14 : Line G 14 40 1410 := advance ht l13 (by decide +kernel)
  have l15 : Line G 15 44 1750 := advance ht l14 (by decide +kernel)
  have l16 : Line G 16 49 2208 := advance ht l15 (by decide +kernel)
  have l17 : Line G 17 54 2730 := advance ht l16 (by decide +kernel)
  have l18 : Line G 18 59 3320 := advance ht l17 (by decide +kernel)
  have l19 : Line G 19 65 4080 := advance ht l18 (by decide +kernel)
  have l20 : Line G 20 72 5048 := advance ht l19 (by decide +kernel)
  have l21 : Line G 21 80 6265 := advance ht l20 (by decide +kernel)
  have l22 : Line G 22 89 7781 := advance ht l21 (by decide +kernel)
  have l23 : Line G 23 99 9648 := advance ht l22 (by decide +kernel)
  have l24 : Line G 24 110 11925 := advance ht l23 (by decide +kernel)
  have l25 : Line G 25 122 14684 := advance ht l24 (by decide +kernel)
  have l26 : Line G 26 135 17995 := advance ht l25 (by decide +kernel)
  have l27 : Line G 27 150 22185 := advance ht l26 (by decide +kernel)
  have l28 : Line G 28 167 27425 := advance ht l27 (by decide +kernel)
  have l29 : Line G 29 208 40459 := advance ht l28 (by decide +kernel)
  exact l29
variable [Fintype V]

private lemma indep_cap (G : SimpleGraph V) : alpha G univ ≤ G.indepNum := by
  obtain ⟨I, _, hI, eq⟩ := attain G univ
  exact eq.trans_le hI.card_le_indepNum

/-- A finite order estimate sufficient for the mean-size application. -/
theorem order_at_29 (ht : G.CliqueFree 3) (ha : G.indepNum ≤ 29) :
    Fintype.card V ≤ 298 := by
  have h := (indep_cap G).trans ha
  have lo := stage ht univ h
  have hi := edge_cap ht h
  rw [card_univ] at lo hi
  omega

/-- For orders 300 to 309 the only remaining independence number is 30.
All neighbourhoods have at most 30 vertices, so there is no excess at 30. -/
theorem four_thirds_of_order_309 [DecidableEq V] [Nonempty V] (ht : G.CliqueFree 3)
    (hn : Fintype.card V ≤ 309) :
    4 * meanIndepSize G / 3 < (G.indepNum : ℚ) := by
  by_cases small : G.indepNum ≤ 29
  · exact four_thirds_of_order ht ((order_at_29 ht small).trans (by decide))
  by_cases large : 31 ≤ G.indepNum
  · exact Thinning.four_thirds_of_size ht (by omega)
  have zero : excess G 30 = 0 := by
    apply sum_eq_zero
    intro v _
    apply Nat.sub_eq_zero_of_le
    exact (cap ht univ v).trans ((indep_cap G).trans (by omega))
  have h := linear_30 ht
  rw [zero, Nat.cast_zero] at h
  have a : G.indepNum = 30 := by omega
  rw [a] at h ⊢
  norm_num at h ⊢
  have le : (Fintype.card V : ℚ) ≤ 309 := by exact_mod_cast hn
  linarith only [h, le]

end
end TriangleFreeIndependenceRatio.Moves
