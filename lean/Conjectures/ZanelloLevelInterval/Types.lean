import Conjectures.ZanelloLevelInterval.AddVariable

/-!
# Intervals of types when there are more variables than derivatives

Numerical data for the constructions with a common space of quadrics, and the interval of types
that they give.
-/

namespace ZanelloLevelInterval

open MvPolynomial Module

variable {K : Type*} [Field K]

/-- The number of quadrics in the common space. -/
def quadrics (κ u : ℕ) : ℕ := Nat.multichoose κ 2 + u

/-- The number of additional cubics with all derivatives in the common space that are used. -/
def extras (κ u : ℕ) : ℕ := Nat.multichoose κ 3 + Nat.multichoose u 2

/-- Numerical data for `m + 1` cubics with a common space of quadrics in `κ + 1` variables. The
list `c` contains the numbers of variables of the lists of quadrics of the last `m` cubics, `z` is
the number of additional variables, `a` is the number of derivatives, and there are at least
`a + Δ` variables. -/
def Adm (a Δ κ u m z : ℕ) : Prop :=
  1 ≤ u ∧ u ≤ κ + 1 ∧ 3 ≤ quadrics κ u ∧ ∃ c : List ℕ, c.length = m ∧
    (∀ x ∈ c, 2 ≤ x ∧ x ≤ κ + 1) ∧ quadrics κ u + (κ + 1) + c.sum + z = a ∧
    Δ ≤ (c.map fun x => min (quadrics κ u) (Nat.multichoose x 2) - x).sum

open Classical in
/-- Quadrics in few variables inside the common space. -/
theorem exists_sublist {κ u x : ℕ} {E : Finset (Fin (κ + 1) →₀ ℕ)} {S : Finset (Fin (κ + 1))}
    (hc : E.card = quadrics κ u) (hu : 1 ≤ u) (huk : u ≤ κ + 1)
    (hS : S.card = κ) (hSE : ∀ m : Fin (κ + 1) →₀ ℕ, m.degree = 2 → (∀ v, m v ≠ 0 → v ∈ S) → m ∈ E)
    (hx : 1 ≤ x) (hxk : x ≤ κ + 1) :
    ∃ (Q : Finset (Fin (κ + 1) →₀ ℕ)) (C : Finset (Fin (κ + 1))), Q ⊆ E ∧ Q.Nonempty ∧
      Q.card = min (quadrics κ u) (Nat.multichoose x 2) ∧ C.card = x ∧
      ∀ q ∈ Q, ∀ v, q v ≠ 0 → v ∈ C := by
  have s1 : Nat.multichoose (κ + 1) 2 = Nat.multichoose κ 2 + (κ + 1) := by
    rw [Nat.multichoose_succ_succ, Nat.multichoose_one_right]
  rcases Nat.lt_or_ge κ x with h | h
  · obtain rfl : x = κ + 1 := by omega
    refine ⟨E, Finset.univ, subset_rfl, Finset.card_pos.1 ?_, ?_, by simp, fun _ _ v _ =>
      Finset.mem_univ v⟩
    · rw [hc, quadrics]; omega
    · rw [hc, quadrics, s1]; omega
  · obtain ⟨C, hCS, hC⟩ := Finset.exists_subset_card_eq (s := S) (n := x) (by omega)
    let Q : Finset (Fin (κ + 1) →₀ ℕ) := C.finsuppAntidiag 2
    have hQ : Q.card = Nat.multichoose x 2 := by
      rw [← hC, Finset.card_finsuppAntidiag_nat_eq_multichoose]
    have hQm : ∀ m ∈ Q, m.degree = 2 ∧ ∀ v, m v ≠ 0 → v ∈ C := fun m hm => by
      obtain ⟨h3, h4⟩ := Finset.mem_finsuppAntidiag.1 hm
      refine ⟨?_, fun v hv => h4 (Finsupp.mem_support_iff.2 hv)⟩
      rw [← h3, Finsupp.degree_eq_sum]
      exact (Finset.sum_subset (Finset.subset_univ C) fun v _ hv => by
        by_contra h0
        exact hv (h4 (Finsupp.mem_support_iff.2 h0))).symm
    have h1 : Nat.multichoose x 2 ≤ Nat.multichoose κ 2 := multichoose_mono h 2
    have h2 : 0 < Nat.multichoose x 2 := by
      have := two_mul_multichoose x
      have : 0 < x * (x + 1) := by positivity
      omega
    refine ⟨Q, C, fun m hm => ?_, Finset.card_pos.1 (by omega), ?_, hC, fun q hq =>
      (hQm q hq).2⟩
    · obtain ⟨h3, h4⟩ := hQm m hm
      exact hSE m h3 fun v hv => hCS (h4 v hv)
    · rw [hQ, quadrics]; omega

/-- **The interval of types given by the numerical data.** -/
theorem Adm.att [Infinite K] (h2 : (2 : K) ≠ 0) {r a κ u m z t : ℕ} (har : a < r)
    (h : Adm a (r - a) κ u m z) (h1 : m + 1 ≤ t) (h3 : t ≤ m + 1 + extras κ u + z) :
    Att K r a t := by
  obtain ⟨hu, huk, -, c, rfl, hc, ha, hΔ⟩ := h
  refine ⟨by omega, ?_⟩
  obtain ⟨E, hE, hEc, hcub, ⟨S, -, hS, hSE⟩, hv⟩ := exists_quadric_set
    (S' := (Finset.univ : Finset (Fin (κ + 1)))) (by simp) hu huk
  choose Q C hQE hne hQc hCc hQC using fun i : Fin c.length =>
    exists_sublist (x := c[i]) hEc hu huk hS hSE
      (by have := (hc c[i] (List.getElem_mem _)).1; omega) (hc c[i] (List.getElem_mem _)).2
  let Q' : Option (Fin c.length) → Finset (Fin (κ + 1) →₀ ℕ) := fun i => i.elim E Q
  let C' : Option (Fin c.length) → Finset (Fin (κ + 1)) := fun i => i.elim Finset.univ C
  have hQ' : ∀ i, Q' i ⊆ E := by rintro (_ | i); exacts [subset_rfl, hQE i]
  have hsQ : ∑ i, (Q' i).card = quadrics κ u +
      (c.map fun x => min (quadrics κ u) (Nat.multichoose x 2)).sum := by
    rw [Fintype.sum_option, ← Fin.sum_univ_fun_getElem]
    exact congrArg₂ _ hEc (Finset.sum_congr rfl fun i _ => hQc i)
  have hsC : ∑ i, (C' i).card = κ + 1 + c.sum := by
    rw [Fintype.sum_option, ← Fin.sum_univ_getElem]
    exact congrArg₂ _ (by simp [C']) (Finset.sum_congr rfl fun i _ => hCc i)
  have hsub : (c.map fun x => min (quadrics κ u) (Nat.multichoose x 2) - x).sum + c.sum ≤
      (c.map fun x => min (quadrics κ u) (Nat.multichoose x 2)).sum := by
    have key : ∀ l : List ℕ, (∀ x ∈ l, x ≤ min (quadrics κ u) (Nat.multichoose x 2)) →
        (l.map fun x => min (quadrics κ u) (Nat.multichoose x 2) - x).sum + l.sum ≤
          (l.map fun x => min (quadrics κ u) (Nat.multichoose x 2)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons x l ih =>
        intro hl
        have h4 := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
        have h5 := hl x List.mem_cons_self
        simp only [List.map_cons, List.sum_cons]
        omega
    refine key c fun x hx => ?_
    obtain ⟨h4, h5⟩ := hc x hx
    have h6 := two_mul_multichoose x
    have h7 := two_mul_multichoose κ
    have h8 : x ≤ Nat.multichoose x 2 := by nlinarith
    refine le_min ?_ h8
    rw [quadrics]
    rcases Nat.lt_or_ge κ 2 with h9 | h9
    · have : κ = 1 := by omega
      subst this
      simp
      omega
    · nlinarith
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (s := cubics E)
    (n := min (t - (c.length + 1)) (extras κ u)) ((min_le_right _ _).trans hcub)
  obtain ⟨a₁, h4, W, hW⟩ := full_qspace (K := K) (Q := Q') (i₀ := none) (T := T) (C := C')
    (fun i q hq => (hE q (hQ' i hq)).1) (by
      rintro (_ | i)
      · refine Finset.card_pos.1 ?_
        change 0 < E.card
        omega
      · exact hne i) hQ' hT
    (by rintro (_ | i) q hq v hv; exacts [Finset.mem_univ v, hQC i q hq v hv])
    fun v => hv v (Finset.mem_univ v)
  rw [hsC] at h4
  rw [Fintype.card_option, Fintype.card_fin, hTc] at hW
  obtain ⟨a₂, h5, W₂, hW₂⟩ := hW.add_vars (by omega) z
    (t - (c.length + 1) - min (t - (c.length + 1)) (extras κ u)) (by omega)
  have h6 : c.length + 1 + min (t - (c.length + 1)) (extras κ u) +
      (t - (c.length + 1) - min (t - (c.length + 1)) (extras κ u)) = t := by omega
  rw [h6] at hW₂
  change a₁ ≤ E.card + _ at h4
  rw [hEc] at h4
  change a₁ ≤ quadrics κ u + _ at h4
  refine hW₂.descend_small h2 (by omega) (by omega) har ?_
  rw [hsQ]
  omega

end ZanelloLevelInterval
