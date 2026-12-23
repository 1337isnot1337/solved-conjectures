import TriangleEdgeTight

/-! The Radziszowski–Kreher bound for every finite triangle-free simple graph. -/

open Finset SimpleGraph
open scoped Classical
namespace TriangleFreeIndependenceRatio.Edge
noncomputable section

universe u
variable {V : Type u} {G : SimpleGraph V} {S T A B : Finset V} {v w x y z : V}

/-- The extra assertions close the induction for minimum degree three. -/
def Bound (G : SimpleGraph V) (S : Finset V) : Prop :=
  0 ≤ score G 6 S ∧ (score G 6 S ≤ 0 → MinDegreeAtLeast G S 3) ∧
    (MaxDegreeAtMost G S 3 → score G 6 S ≤ 1 → deficit G 3 S ≤ 5)

theorem cubic_deficit (ht : G.CliqueFree 3) (ih : ∀ T ⊂ S, Bound G T)
    (hi : MaxDegreeAtMost G S 3) (p : score G 6 S ≤ 1) : deficit G 3 S ≤ 5 := by
  have pr : Prior G 6 S := fun T t => (ih T t).1
  have low := min_two ht (b := 6) (by decide) pr (by omega)
  by_cases ex : ∃ v ∈ S, d G S v = 2
  · obtain ⟨v, hv, dv⟩ := ex
    by_cases all : ∀ x ∈ nb G S v, d G S x = 2
    · obtain ⟨T, t, n, m, k⟩ := (three_twos ht (by decide) pr low hv dv all).2 (by omega)
      have l := (ih T t).2.1 k
      have h := regular_count (G := G) (S := T) (k := 3)
        (fun x hx => le_antisymm (hi.down t.1 x hx) (l x hx))
      unfold deficit
      omega
    · push Not at all
      obtain ⟨x, hx, dx⟩ := all
      obtain ⟨hx, vx⟩ := mem_nb.mp hx
      obtain ⟨y, hy, _, _, _, w⟩ := two dv hx vx
      have := low x hx
      have := low y hy
      have a := step ht hv (b := 6) (by decide)
      have t := smaller G hv
      have h := (ih _ t).2.2 (hi.down t.1) (by omega)
      have := deficit_step ht hv 3
      omega
  · have reg : ∀ x ∈ S, d G S x = 3 := by
      intro x hx
      have a : d G S x ≠ 2 := fun e => ex ⟨x, hx, e⟩
      have := hi x hx
      have := low x hx
      omega
    have := regular_count reg
    unfold deficit
    omega

theorem cubic_case (ht : G.CliqueFree 3) (ih : ∀ T ⊂ S, Bound G T)
    (low : MinDegreeAtLeast G S 3) (neg : score G 6 S < 0) : MinDegreeAtLeast G S 4 := by
  have pr : Prior G 6 S := fun T t => (ih T t).1
  have cap : ∀ v ∈ S, d G S v = 3 → weight G S v ≤ 10 := by
    intro v hv dv
    have := step ht hv (b := 6) (by decide)
    have := pr _ (smaller G hv)
    omega
  have closed : ∀ v ∈ S, d G S v = 3 → ∀ x ∈ nb G S v, d G S x = 3 := by
    intro v hv dv x hx
    by_contra ne
    obtain ⟨w, y, hy, dy⟩ := mixed low dv (cap _ hv dv) hx ne
    have k := step ht hv (b := 6) (by decide)
    exact mixed_child ht cap hv dv hy dy ((ih _ (smaller G hv)).2.1 (by omega))
  intro v hv
  by_contra! hn
  have := low v hv
  have dv : d G S v = 3 := by omega
  have reg := regular_whole (k := 3) pr ⟨v, hv, dv⟩ closed neg
  have w := wt_regular reg v
  have p := step ht hv (b := 6) (by decide)
  have high : MaxDegreeAtMost G S 3 := fun x hx => (reg x hx).le
  have t := smaller G hv
  have dc := (ih _ t).2.2 (high.down t.1) (by omega)
  have ds := deficit_step ht hv 3
  have e₁ := regular_count reg
  unfold deficit at dc ds
  omega

/-- In a negative four-regular example a square would leave a degree
at most two in a remainder of nonpositive surplus. -/
theorem four_case (ht : G.CliqueFree 3) (ih : ∀ T ⊂ S, Bound G T)
    (low : MinDegreeAtLeast G S 4) (neg : score G 6 S < 0) : False := by
  have pr : Prior G 6 S := fun T t => (ih T t).1
  rcases S.eq_empty_or_nonempty with e|ne
  · rw [e, empty_score] at neg
    omega
  obtain ⟨v, hv, min⟩ := exists_min_image _ (d G S) ne
  have M : MinDegreeAtLeast G S (d G S v) := min
  have w : d G S v * d G S v ≤ weight G S v := sum_bound M
  have m := low _ hv
  have p := step ht hv (b := 6) (by decide)
  have c := pr _ (smaller G hv)
  have dv : d G S v = 4 := by
    by_contra h
    have j : 5 ≤ d G S v := by omega
    have r : 6 * d G S v ≤ d G S v * d G S v + 7 := by
      nlinarith [Nat.mul_le_mul_left (d G S v) j]
    omega
  have closed : ∀ x ∈ S, d G S x = 4 → ∀ y ∈ nb G S x, d G S y = 4 := by
    intro x hx dx
    have a := step ht hx (b := 6) (by decide)
    have f := pr _ (smaller G hx)
    have eq : (∑ _ ∈ nb G S x, (4 : ℕ)) = ∑ y ∈ nb G S x, d G S y := by
      have lo : d G S x * 4 ≤ weight G S x := sum_bound low
      rw [sum_const, smul_eq_mul]
      change d G S x * 4 = weight G S x
      omega
    have h := (sum_eq_sum_iff_of_le (fun y hy => low y (mem_nb.mp hy).1)).mp eq
    exact fun y hy => (h y hy).symm
  have reg := regular_whole (k := 4) pr ⟨v, hv, dv⟩ closed neg
  have sq : NoSquare G S := by
    intro a ha b hb ab x hx y hy ax ay bx by'
    have k := step ht ha (b := 6) (by decide)
    have := reg a ha
    have := wt_regular reg a
    have r := (ih _ (smaller G ha)).2.1 (by omega)
    have br := outside ht ax bx.symm hb ab.symm
    have j := r _ br
    have := d_rest G br
    have := reg b hb
    have one : d G (nb G S a) b ≤ 1 := by omega
    exact card_le_one.mp one x (mem_nb.mpr ⟨mem_nb.mpr ⟨hx, ax⟩, bx⟩)
      y (mem_nb.mpr ⟨mem_nb.mpr ⟨hy, ay⟩, by'⟩)
  exact neg.not_ge (tight ht S sq (fun x hx => (reg x hx).le)).1

theorem all_sets (ht : G.CliqueFree 3) (S : Finset V) : Bound G S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have pr : Prior G 6 S := fun T t => (ih T t).1
    have lo := min_three ht pr (fun T t => (ih T t).2.1)
    refine ⟨?_, lo, cubic_deficit ht ih⟩
    by_contra! neg
    exact four_case ht ih (cubic_case ht ih (lo neg.le) neg) neg

theorem edge_count (G : SimpleGraph V) [Fintype V] : e G univ = Nat.card G.edgeSet := by
  classical
  have h : ∀ x, d G univ x = G.degree x := by
    intro x
    rw [← card_neighborFinset_eq_degree]
    apply congrArg Finset.card
    ext y
    simp
  have t := sum_d G univ
  simp_rw [h] at t
  rw [sum_degrees_eq_twice_card_edges, edgeFinset_card] at t
  rw [Nat.card_eq_fintype_card]
  omega

/-- Discharge the precise hypothesis in the original independence-ratio proof. -/
theorem radziszowskiKreher : RadziszowskiKreherBound.{u} := by
  intro W f H k ht hk
  let _ := Fintype.ofFinite W
  have p := (all_sets ht univ).1
  obtain ⟨I, _, ind, a⟩ := attain H univ
  have hi := ind.card_le_indepNum
  unfold score at p
  rw [edge_count, card_univ] at p
  rw [Nat.card_eq_fintype_card]
  omega

end
end TriangleFreeIndependenceRatio.Edge
