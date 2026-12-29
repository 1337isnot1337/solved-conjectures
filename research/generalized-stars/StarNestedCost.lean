import StarGreedy

/-!
# One improved cost on a free set of coordinates

Count projections with the support bounds from StarGreedy.lean. The
last unknown coordinate of a specified set Z can be charged at its
smaller cost given the others in Z. This is the cost replacement from
the two-split argument in trailing.md.
-/

namespace Stars.Nested
open Finset

variable {r n A D : ℕ} {R : Finset (Fin r → Fin n)} {I Z S T : Finset (Fin r)}

/-- Here safety uses the maximum conditional support. -/
def safe (R : Finset (Fin r → Fin n)) (D : ℕ) (T : Finset (Fin r)) : Prop :=
  ∀ x ∈ T, D < peak R Tᶜ x

theorem safe_union (left : safe R D S) (right : safe R D T) :
    safe R D (S ∪ T) := by
  intro x hx
  rcases mem_union.mp hx with xs | xt
  · exact (left x xs).trans_le (peak_mono R (compl_le_compl subset_union_left) _)
  exact (right x xt).trans_le (peak_mono R (compl_le_compl subset_union_right) _)

/-- Count full words from a known prefix, with an allowance f(T) for
the remaining set T. The next point can depend on T. -/
private theorem continue_count (R : Finset (Fin r → Fin n)) (f : Finset (Fin r) → ℕ)
    (one : f ∅ = 1) (I : Finset (Fin r))
    (step : ∀ T ⊆ I, T.Nonempty → ∃ x ∈ T, peak R Tᶜ x * f (T.erase x) ≤ f T)
    (l : List (Fin r)) (known : l.toFinset = Iᶜ) :
    R.card ≤ (words R l).card * f I := by
  induction I using Finset.strongInductionOn generalizing l with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl | ne
    · rw [one, mul_one]
      simp only [compl_empty] at known
      apply le_of_eq
      symm
      apply card_image_of_injective
      intro x z eq
      exact funext fun i => List.map_eq_map_iff.mp eq i
        (List.mem_toFinset.mp (by rw [known]; exact mem_univ _))
    obtain ⟨x, hx, cost⟩ := step _ (Subset.refl _) ne
    have sub : I.erase x ⊆ I := erase_subset _ _
    have bound := ih _ (erase_ssubset hx)
      (fun T h => step T (h.trans sub)) (l ++ [x]) (by simp [known])
    have ext := words_step R l x (show peak R l.toFinset x ≤ peak R Iᶜ x by rw [known])
    refine bound.trans ((Nat.mul_le_mul_right _ ext).trans ?_)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ cost

private theorem count (R : Finset (Fin r → Fin n)) (f : Finset (Fin r) → ℕ)
    (one : f ∅ = 1) (I : Finset (Fin r))
    (step : ∀ T ⊆ I, T.Nonempty → ∃ x ∈ T, peak R Tᶜ x * f (T.erase x) ≤ f T) :
    R.card ≤ n^(r-I.card) * f I := by
  have start : (words R []).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨_, _, rfl⟩ := mem_image.mp hp
    obtain ⟨_, _, rfl⟩ := mem_image.mp hq
    rfl
  have alphabet (S : Finset (Fin r)) (x : Fin r) : peak R S x ≤ n :=
    Finset.sup_le fun _ _ => (card_le_univ _).trans_eq (Fintype.card_fin n)
  have bound := words_interval R Iᶜ.toList (Nat.zero_le _) le_rfl
    (fun _ _ _ z _ => alphabet _ z)
  rw [List.take_length, List.take_zero, Nat.sub_zero, length_toList, card_compl,
    Fintype.card_fin] at bound
  apply (continue_count R f one I step Iᶜ.toList (toList_toFinset _)).trans
  exact Nat.mul_le_mul_right _ (bound.trans ((Nat.mul_le_mul_right _ start).trans_eq (one_mul _)))

/-- If every step costs at most D, then the projection count has one
factor of D per unknown coordinate. State this by contraposition. -/
theorem safe_piece (large : n^(r-I.card) * D^I.card < R.card) :
    ∃ T ⊆ I, T.Nonempty ∧ safe R D T := by
  by_contra! fail
  apply large.not_ge
  refine count R (fun T => D^T.card) (by simp) I ?_
  intro T sub ne
  obtain ⟨x, hx⟩ := not_forall.mp (fail T sub ne)
  obtain ⟨xt, low⟩ := not_imp.mp hx
  refine ⟨x, xt, (Nat.mul_le_mul_right _ (not_lt.mp low)).trans_eq ?_⟩
  rw [← pow_succ', card_erase_add_one xt]

/-- The last unknown point of Z gives one cost A in place of D. -/
theorem replacement (free : ∀ T ⊆ I, T.Nonempty → ¬ safe R D T)
    (meet : ¬ Disjoint I Z) (cheap : ∀ x ∈ Z, peak R (Z.erase x) x ≤ A) :
    R.card ≤ n^(r-I.card) * D^(I.card-1) * A := by
  classical
  let f (T : Finset (Fin r)) := if Disjoint T Z then D^T.card else D^(T.card-1) * A
  suffices R.card ≤ n^(r-I.card) * f I by
    simpa only [f, ite_eq_right meet, Nat.mul_assoc] using this
  refine count R f (by simp [f]) I ?_
  intro T sub ne
  obtain ⟨x, hx⟩ := not_forall.mp (free T sub ne)
  obtain ⟨xt, low⟩ := not_imp.mp hx
  refine ⟨x, xt, ?_⟩
  have size := card_erase_add_one xt
  by_cases none : Disjoint T Z
  · have still := disjoint_of_subset_left (erase_subset x T) none
    simp only [f, ite_eq_left none, ite_eq_left still]
    exact (Nat.mul_le_mul_right _ (not_lt.mp low)).trans_eq (by rw [← pow_succ', size])
  by_cases last : Disjoint (T.erase x) Z
  · have xz : x ∈ Z := by
      obtain ⟨y, yt, yz⟩ := not_disjoint_iff.mp none
      by_cases eq : y = x
      · exact eq ▸ yz
      exact (disjoint_left.mp last (mem_erase.mpr ⟨eq, yt⟩) yz).elim
    have known : Z.erase x ⊆ Tᶜ := by
      intro y hy
      obtain ⟨yx, yz⟩ := mem_erase.mp hy
      exact mem_compl.mpr fun yt => disjoint_left.mp last (mem_erase.mpr ⟨yx, yt⟩) yz
    simp only [f, ite_eq_right none, ite_eq_left last, card_erase_of_mem xt]
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ ((peak_mono R known x).trans (cheap x xz))
  have nonempty := (not_disjoint_iff.mp last).choose_spec.1
  have pos := card_pos.mpr (show (T.erase x).Nonempty from ⟨_, nonempty⟩)
  simp only [f, ite_eq_right none, ite_eq_right last]
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  exact (Nat.mul_le_mul_right _ (not_lt.mp low)).trans_eq
    (by rw [← pow_succ', show (T.erase x).card - 1 + 1 = T.card - 1 by omega])

end Stars.Nested
