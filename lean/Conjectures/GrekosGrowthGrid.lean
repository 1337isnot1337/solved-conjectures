import Conjectures.GrekosGrowthUniform

/-! Adapt the grid contradiction of GrekosGroupOrders to relative
omissions. The grid terms avoid a prescribed finite set. The final
omission belongs to T, so its translate has the required representation. -/

namespace GrekosOrderGrowth.Uniform
open GrekosGroupOrders (Sums aeq mem_sums_diff)
open Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
open GrekosGroupOrders (gval gval_update gF avoid_offsets sums_finite card_filter_le_of_not_mem)

theorem grid_contra {T A : Set G} {m : ℕ} {pool : Finset G}
    (H : Hyp T A m pool) {d : ℕ} (a : Fin d → G)
    (ha : Function.Injective a) (haC : ∀ i, Bad T A m (a i)) (e : G) (heA : e ∈ A)
    (hea : ∀ i, e ≠ a i) (hd : (m + 1) * (m - 1) < d)
    (hgrid : ∀ F : Set G, F.Finite → ∃ z ∉ F, ∀ t : Fin d → Fin (m + 1),
      z + gval m a e t ∈ Sums A m) :
    False := by
  set U := Finset.univ.image a with hU
  obtain ⟨F0, hF0, hF0z⟩ := avoid_offsets (sums_finite U m) (Finset.univ.image (gval m a e))
  obtain ⟨z, hzF, hz⟩ := hgrid F0 hF0
  choose ρ hρ using hz
  -- at most `m - 1` marks occur in each chosen representation
  have hused : ∀ t, (Finset.univ.filter (fun i => a i ∈ ρ t)).card ≤ m - 1 := by
    intro t
    obtain ⟨hc, -, hs⟩ := hρ t
    have hsmall := card_filter_le_of_not_mem (U := U) hc (by
      rw [hs]; exact hF0z z hzF _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)))
    have hsub : (Finset.univ.filter (fun i => a i ∈ ρ t)).image a ⊆
        ((ρ t).filter (· ∈ U)).toFinset := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      exact Multiset.mem_toFinset.2 (Multiset.mem_filter.2
        ⟨(Finset.mem_filter.1 hi).2, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ ha] at this
    exact this.trans ((Multiset.toFinset_card_le _).trans hsmall)
  -- some line is free of its own mark
  have hline : ∃ i t, ∀ r : Fin (m + 1), a i ∉ ρ (Function.update t i r) := by
    by_contra hno
    push Not at hno
    have hcount : ∀ i, (m + 1) ^ d ≤ (m + 1) *
        (Finset.univ.filter (fun t : Fin d → Fin (m + 1) => a i ∈ ρ t)).card := by
      intro i
      have hsurj : Set.SurjOn (fun p : (Fin d → Fin (m + 1)) × Fin (m + 1) =>
          Function.update p.1 i p.2)
          ↑((Finset.univ.filter (fun t : Fin d → Fin (m + 1) => a i ∈ ρ t)) ×ˢ
            (Finset.univ : Finset (Fin (m + 1))))
          ↑(Finset.univ : Finset (Fin d → Fin (m + 1))) := by
        intro u _
        obtain ⟨r, hr⟩ := hno i u
        refine ⟨(Function.update u i r, u i), ?_, ?_⟩
        · simp [hr]
        · simp
      have := Finset.card_le_card_of_surjOn _ hsurj
      rw [Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin] at this
      linarith
    have hsum : ∑ i, (Finset.univ.filter (fun t : Fin d → Fin (m + 1) => a i ∈ ρ t)).card =
        ∑ t, (Finset.univ.filter (fun i => a i ∈ ρ t)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have h1 : d * (m + 1) ^ d ≤ (m + 1) * ∑ t : Fin d → Fin (m + 1),
        (Finset.univ.filter (fun i => a i ∈ ρ t)).card := by
      rw [← hsum, Finset.mul_sum]
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) fun i _ => hcount i
      simpa using this
    have h2 : ∑ t : Fin d → Fin (m + 1), (Finset.univ.filter (fun i => a i ∈ ρ t)).card ≤
        (m + 1) ^ d * (m - 1) := by
      have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin d → Fin (m + 1))) _ (m - 1)
        (fun t _ => hused t)
      simpa [Fintype.card_fun] using this
    have h3 : d * (m + 1) ^ d ≤ ((m + 1) * (m - 1)) * (m + 1) ^ d := by
      calc d * (m + 1) ^ d ≤ (m + 1) * ((m + 1) ^ d * (m - 1)) :=
            h1.trans (Nat.mul_le_mul_left _ h2)
        _ = ((m + 1) * (m - 1)) * (m + 1) ^ d := by ring
    have := Nat.le_of_mul_le_mul_right h3 (by positivity)
    omega
  obtain ⟨i, t, hfree⟩ := hline
  set s := z + gval m a e (Function.update t i (Fin.last m)) with hs
  -- the repair data at `a i`
  have hrep : ∀ j : ℕ, j ≤ m → s + j • a i ∈ Sums (A \ {a i}) (m + j) := by
    intro j hj
    set r : Fin (m + 1) := ⟨m - j, by omega⟩ with hr
    obtain ⟨hc, hA, hsum⟩ := hρ (Function.update t i r)
    have := mem_sums_diff (A := A) (c := a i) (k := m + j)
      (s := ρ (Function.update t i r) + Multiset.replicate j e)
      (by rw [Multiset.card_add, hc, Multiset.card_replicate])
      (fun x hx => (Multiset.mem_add.1 hx).elim (hA x)
        (fun h => (Multiset.eq_of_mem_replicate h) ▸ heA))
      (fun x hx => (Multiset.mem_add.1 hx).elim (fun h => by rintro rfl; exact hfree r h)
        (fun h => (Multiset.eq_of_mem_replicate h) ▸ hea i))
    rw [Multiset.sum_add, hsum, Multiset.sum_replicate] at this
    convert this using 1
    rw [hs, gval_update, gval_update]
    simp only [gF, Fin.val_last, hr]
    have h1 : m - (m - j) = j := by omega
    rw [h1, Nat.sub_self, zero_smul, add_zero]
    have h2 : m = (m - j) + j := by omega
    conv_lhs => rw [show m • a i = ((m - j) + j) • a i by rw [← h2]]
    rw [add_nsmul]
    abel
  -- the final omission
  obtain ⟨X, hX, hXn⟩ := H.base_avoid {()} (fun _ => s)
  obtain ⟨n, hT, hn, hnot⟩ := (haC i).omit (hX.union (Set.finite_singleton (s + (m + 1) • a i)))
  obtain ⟨r, hrc, hrA, hrs⟩ := hXn n hT (fun h => hn (Or.inl h)) () (Finset.mem_singleton_self _)
  set j := Multiset.count (a i) r with hj
  have hjm : j ≤ m := by
    by_contra hlt
    have hj1 : j = Multiset.card r := le_antisymm (Multiset.count_le_card _ _) (by omega)
    have hrep' : r = Multiset.replicate (Multiset.card r) (a i) :=
      Multiset.eq_replicate_card.2 fun b hb =>
        (Multiset.count_eq_card.1 (show Multiset.count (a i) r = Multiset.card r from hj1) b hb).symm
    rw [hrep', Multiset.sum_replicate, hrc] at hrs
    apply hn
    right
    rw [Set.mem_singleton_iff, hrs]
    abel
  apply hnot
  have hsplit := Multiset.filter_add_not (· = a i) r
  rw [Multiset.filter_eq' r (a i)] at hsplit
  have hcard : Multiset.card (r.filter (fun x => ¬ x = a i)) = m + 1 - j := by
    have := congrArg Multiset.card hsplit
    rw [Multiset.card_add, Multiset.card_replicate, hrc] at this
    omega
  have hsum' : (r.filter (fun x => ¬ x = a i)).sum = n - s - j • a i := by
    have := congrArg Multiset.sum hsplit
    rw [Multiset.sum_add, Multiset.sum_replicate, hrs, ← hj] at this
    exact aeq this (by abel)
  obtain ⟨q, hqc, hqA, hqs⟩ := hrep j hjm
  have := mem_sums_diff (A := A) (c := a i) (k := 2 * m + 1)
    (s := r.filter (fun x => ¬ x = a i) + q)
    (by rw [Multiset.card_add, hcard, hqc]; omega)
    (fun x hx => (Multiset.mem_add.1 hx).elim (fun h => hrA x (Multiset.mem_of_mem_filter h))
      (fun h => (hqA x h).1))
    (fun x hx => (Multiset.mem_add.1 hx).elim (fun h => (Multiset.mem_filter.1 h).2)
      (fun h => (hqA x h).2))
  rw [Multiset.sum_add, hsum', hqs] at this
  convert this using 1
  abel

end GrekosOrderGrowth.Uniform
