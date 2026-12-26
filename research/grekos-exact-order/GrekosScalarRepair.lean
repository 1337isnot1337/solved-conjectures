import GrekosScalarAxes

/-! # Repair on a finite box

A representable value has at most m marks unavoidable in every representation
of length m. Count these marks at the source and, after one step of the
permutation, at the target of each prospective repair.
-/

namespace GrekosScalar
open Finset
open GrekosGroupOrders (Sums mem_sums_diff)

variable {H : Type*} [AddCommGroup H] [DecidableEq H] {m d : ℕ}
    {A : Set H} {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

omit [DecidableEq Λ] in
/-- At each represented label the unavoidable marks must all occur in any
one representation. Unrepresented labels contribute no exclusions. -/
private theorem exclusions {a : Fin d → H} (inj : Function.Injective a)
    (A : Set H) (m : ℕ) (f : Λ → H) :
    ∃ B : Fin d → Finset Λ, (∑ i, (B i).card) ≤ m * Fintype.card Λ ∧
      ∀ i w, w ∉ B i → f w ∈ Sums A m → f w ∈ Sums (A \ {a i}) m := by
  classical
  let bad (i : Fin d) (w : Λ) := f w ∈ Sums A m ∧ f w ∉ Sums (A \ {a i}) m
  have bound (w : Λ) : (univ.filter (fun i => bad i w)).card ≤ m := by
    by_cases hw : f w ∈ Sums A m
    · obtain ⟨r,hc,ha,hs⟩ := hw
      have sub : (univ.filter (fun i => bad i w)).image a ⊆ r.toFinset := by
        intro x hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        apply Multiset.mem_toFinset.mpr
        by_contra miss
        apply (mem_filter.mp hi).2.2
        rw [← hs]
        exact mem_sums_diff hc ha (by rintro _ h rfl; exact miss h)
      have count := card_le_card sub
      rw [card_image_of_injective _ inj] at count
      exact count.trans ((Multiset.toFinset_card_le r).trans_eq hc)
    · simp [bad, hw]
  refine ⟨fun i => univ.filter (bad i), ?_, ?_⟩
  · have count := sum_le_card_nsmul (univ : Finset Λ)
      (fun w => (univ.filter (fun i => bad i w)).card) m (fun w _ => bound w)
    rw [card_univ, smul_eq_mul, Nat.mul_comm] at count
    simp only [card_filter] at count ⊢
    rw [sum_comm]
    exact count
  · intro i w h hw
    by_contra miss
    exact h (mem_filter.mpr ⟨mem_univ w,hw,miss⟩)

omit [Fintype Λ] in
/-- Remove the exclusions in a direction with the fewest of them. -/
private theorem prune {L : ℕ} (hd : 0 < d) (W : Finset Λ) (B : Fin d → Finset Λ)
    (total : (∑ i, (B i).card) ≤ L) :
    ∃ (i : Fin d) (V : Finset Λ), V ⊆ W ∧
      d * (W.card - V.card) ≤ L ∧ ∀ w ∈ V, w ∉ B i := by
  obtain ⟨i,_,least⟩ := exists_min_image univ (fun i => (B i).card)
    ⟨⟨0,hd⟩,mem_univ _⟩
  refine ⟨i,W \ B i,sdiff_subset,?_,fun _ hw => (mem_sdiff.mp hw).2⟩
  have loss : W.card - (W \ B i).card ≤ (B i).card := by
    have := card_le_card_sdiff_add_card (s := W) (t := B i)
    omega
  have few : d * (B i).card ≤ L := by
    have h := (sum_le_sum least).trans total
    rwa [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  exact (Nat.mul_le_mul_left d loss).trans few

/-- Each direction excludes the source obstructions, the inverse image of
the target obstructions, and the face where the shift equation can fail.
The permutation preserves the target count even when several label values
in the group are equal. -/
theorem repair {a : Fin d → H} {e : H} {u : Λ → H}
    (hd : 0 < d) (inj : Function.Injective a) (ha : ∀ i, a i ∈ A)
    (ax : Axes a e u) (z : H) (W : Finset Λ)
    (rep : ∀ w ∈ W, z + u w ∈ Sums A m) :
    ∃ (i : Fin d) (V : Finset Λ), V ⊆ W ∧
      d * (W.card - V.card) ≤ (2*m+2) * Fintype.card Λ ∧
      ∀ w ∈ V, Good A m (z + u w) (a i) := by
  obtain ⟨B,hB,source⟩ := exclusions inj A m (fun w => z + u w)
  obtain ⟨D,hD,target⟩ := exclusions inj A (m+1) (fun w => z + u w + e)
  have faces : (∑ i, (ax.face i).card) ≤ Fintype.card Λ := by
    have h := sum_le_sum (s := univ) (fun i _ => ax.small i)
    rw [← mul_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
    exact Nat.le_of_mul_le_mul_left h hd
  let U (i : Fin d) := B i ∪ (D i).map (ax.step i).symm.toEmbedding ∪ ax.face i
  have total : (∑ i, (U i).card) ≤ (2*m+2) * Fintype.card Λ := by
    calc
      _ ≤ ∑ i, ((B i).card + (D i).card + (ax.face i).card) := by
        apply sum_le_sum
        intro i _
        refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
        exact (card_union_le _ _).trans_eq (by rw [card_map])
      _ = _ := by rw [sum_add_distrib, sum_add_distrib]
      _ ≤ m * Fintype.card Λ + (m+1) * Fintype.card Λ + Fintype.card Λ :=
        Nat.add_le_add (Nat.add_le_add hB hD) faces
      _ = _ := by ring
  obtain ⟨i,V,hV,loss,clear⟩ := prune hd W U total
  refine ⟨i,V,hV,loss,?_⟩
  intro w hw
  have free := clear w hw
  simp only [U, mem_union, mem_map_equiv, Equiv.symm_symm, not_or] at free
  have hz := rep w (hV hw)
  refine ⟨source i w free.1.1 hz, ?_⟩
  have eq : z + u (ax.step i w) + e = z + u w + a i := by
    rw [ax.shift i w free.2]
    abel
  rw [← eq]
  apply target i _ free.1.2
  rw [eq]
  obtain ⟨r,hc,hr,hs⟩ := hz
  refine ⟨a i ::ₘ r, by rw [Multiset.card_cons, hc], ?_, ?_⟩
  · intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact ha i
    · exact hr x hx
  · rw [Multiset.sum_cons, hs, add_comm]

end GrekosScalar
