import GrekosScalarRepair
import GrekosScalarReflect

/-!
# Runs along a coordinate permutation

The omission argument adapts GrekosDensityGrid.lean. A run now starts at
any retained label. Its first exit or exceptional face and the elapsed
time determine its start, without any assumption on the cycle lengths.
-/

namespace GrekosScalar

open GrekosOrderGrowth.Uniform Finset
open GrekosGroupOrders (Sums mem_sums_diff nsmul_eq_sums)
open Pointwise

variable {H : Type*} [AddCommGroup H] [DecidableEq H] {m d : ℕ}
    {T A : Set H} {pool : Finset H} {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

omit [Fintype Λ] [DecidableEq Λ] in
/-- If every run of m steps from W encounters an obstruction before
its last step, the time and place of the obstruction recover the start. -/
private theorem count_runs (p : Equiv.Perm Λ) (W B : Finset Λ)
    (hit : ∀ w ∈ W, ∃ j < m, p^[j] w ∈ B) :
    W.card ≤ m * B.card := by
  let back (z : ℕ × Λ) := p.symm^[z.1] z.2
  have cover : Set.SurjOn back ↑(range m ×ˢ B) ↑W := by
    intro w hw
    obtain ⟨j, hj, block⟩ := hit w hw
    exact ⟨(j, p^[j] w), mem_product.mpr ⟨mem_range.mpr hj, block⟩, p.left_inv.iterate j w⟩
  simpa only [card_product, card_range] using card_le_card_of_surjOn _ cover

/-- The final omission cannot persist if all multiplicities through `m` can be repaired. -/
private theorem impossible_repair (hyp : Hyp T A m pool) {c : H} (hc : Bad T A m c)
    (s : H) (hrepair : ∀ j ≤ m, s + j • c ∈ Sums (A \ {c}) (m+j)) : False := by
  obtain ⟨n, hn, hout, hmiss⟩ := hc.omit
    ((hyp.translate s).union (Set.finite_singleton (s + (m+1) • c)))
  have hns : n - s ∈ Sums A (m+1) := by
    by_contra h
    exact hout (Or.inl ⟨hn, h⟩)
  obtain ⟨r, hcard, hrA, hsum⟩ := hns
  let j := Multiset.count c r
  let q := r.filter (fun x => x ≠ c)
  have hsplit : Multiset.replicate j c + q = r := by
    rw [← Multiset.filter_eq' r c]
    exact Multiset.filter_add_not (· = c) r
  have hcq : j + q.card = m+1 := by
    have h := congrArg Multiset.card hsplit
    rwa [Multiset.card_add, Multiset.card_replicate, hcard] at h
  have hsq : j • c + q.sum = n - s := by
    have h := congrArg Multiset.sum hsplit
    rwa [Multiset.sum_add, Multiset.sum_replicate, hsum] at h
  have hj : j ≤ m := by
    by_contra! h
    have hz : q = 0 := Multiset.card_eq_zero.mp (by omega)
    rw [hz, Multiset.sum_zero, add_zero, show j = m+1 by omega] at hsq
    apply hout
    right
    rw [Set.mem_singleton_iff, hsq]
    abel
  have hq : q.sum ∈ Sums (A \ {c}) q.card :=
    mem_sums_diff rfl (fun x hx => hrA x (Multiset.mem_of_mem_filter hx))
      (fun _ hx => (Multiset.mem_filter.mp hx).2)
  have hp := hrepair j hj
  rw [← GrekosGroupOrders.nsmul_eq_sums] at hq hp
  have hall := Set.add_mem_add hq hp
  rw [← add_smul, show q.card + (m+j) = 2*m+1 by omega, GrekosGroupOrders.nsmul_eq_sums,
    show q.sum + (s + j • c) = n by rw [← sub_add_cancel n s, ← hsq]; abel] at hall
  exact hmiss hall

omit [Fintype Λ] in
/-- Each start in V meets an exit or an exceptional face during its
first m steps. Otherwise the avoiding representations along that run
would repair every possible multiplicity of c. -/
private theorem run_bound (hyp : Hyp T A m pool) {c e : H} (hc : Bad T A m c)
    (he : e ∈ A \ {c}) (p : Equiv.Perm Λ) (face V : Finset Λ) (f : Λ → H)
    (shift : ∀ w, w ∉ face → f (p w) = f w + c - e)
    (avoid : ∀ w ∈ V, f w ∈ Sums (A \ {c}) m) :
    V.card ≤ m * (face.card + (V.filter fun w => w ∉ face ∧ p w ∉ V).card) := by
  let B := face ∪ (V.filter fun w => w ∉ face ∧ p w ∉ V)
  refine le_trans (count_runs p V B ?_) (Nat.mul_le_mul_left _ (card_union_le ..))
  intro w hw
  by_contra! free
  have walk (j : ℕ) (hj : j ≤ m) :
      p^[j] w ∈ V ∧ f (p^[j] w) + j • e = f w + j • c := by
    induction j with
    | zero => simp [hw]
    | succ j ih =>
      obtain ⟨inside, eq⟩ := ih (by omega)
      have clear := free j (by omega)
      have away : p^[j] w ∉ face := fun h => clear (mem_union_left _ h)
      rw [Function.iterate_succ_apply']
      refine ⟨by_contradiction fun out => clear (mem_union_right _ (mem_filter.mpr
        ⟨inside, away, out⟩)), ?_⟩
      rw [shift _ away, succ_nsmul, succ_nsmul, ← add_assoc (f w), ← eq]
      abel
  apply impossible_repair hyp hc (f w)
  intro j hj
  obtain ⟨mem, eq⟩ := walk j hj
  rw [← eq, ← nsmul_eq_sums, add_smul]
  have good := avoid _ mem
  rw [← nsmul_eq_sums] at good
  exact Set.add_mem_add good (Set.nsmul_mem_nsmul he)

/-- A positive translate that dominates all negative translates has
small density in the full box of labels. -/
theorem sparse {a : Fin d → H} {e : H} {u : Λ → H}
    (hm : 2 ≤ m) (hyp : Hyp T A m pool) (hd : 0 < d)
    (inj : Function.Injective a) (ha : ∀ i, Bad T A m (a i))
    (he : e ∈ A) (hne : ∀ i, e ≠ a i)
    (ax : Axes a e u) (z : H) (W : Finset Λ)
    (rep : ∀ w ∈ W, z + u w ∈ Sums A m)
    (maximal : ∀ (y : H) (V : Finset Λ), (∀ v ∈ V, y - u v ∈ Sums A m) → V.card ≤ W.card) :
    d * W.card ≤ 5*m^2 * Fintype.card Λ := by
  obtain ⟨i, V, vw, loss, good⟩ :=
    repair hd inj (fun i => (ha i).1) ax z W rep
  obtain ⟨t, add⟩ := shrink hm hyp (ha i) V (fun w => z + u w) good
  -- The same direction i also gives avoidance along every surviving run.
  -- Each genuine exit adds a new label to the same negative translate.
  let p := ax.step i
  let exit := V.filter fun w => w ∉ ax.face i ∧ p w ∉ V
  have exits : exit.card + V.card ≤ W.card := by
    have dis : Disjoint (exit.image p) V := by
      apply disjoint_left.mpr
      intro w hw
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
      exact (mem_filter.mp hv).2.2
    rw [← card_image_of_injective exit p.injective, ← card_union_of_disjoint dis]
    apply maximal (t - z + a i)
    intro w hw
    rcases mem_union.mp hw with out | inside
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp out
      obtain ⟨mem, away, _⟩ := mem_filter.mp hv
      convert add v mem e he using 1
      dsimp only [p]
      rw [ax.shift i v away]
      abel
    convert add w inside (a i) (ha i).1 using 1
    abel
  have runs : V.card ≤ m * ((ax.face i).card + exit.card) := by
    apply run_bound hyp (ha i) (show e ∈ A \ {a i} from ⟨he, hne i⟩)
      p (ax.face i) V (fun w => z + u w) _ (fun w hw => (good w hw).1)
    intro w away
    dsimp only [p]
    rw [ax.shift i w away]
    abel
  let M := Fintype.card Λ
  have total : d * V.card ≤ m * (M + (2*m+2) * M) := by
    refine (Nat.mul_le_mul_left d runs).trans ?_
    rw [Nat.mul_left_comm d m, Nat.mul_add]
    exact Nat.mul_le_mul_left m (Nat.add_le_add (ax.small i)
      ((Nat.mul_le_mul_left d (show exit.card ≤ W.card - V.card by omega)).trans loss))
  calc
    _ = d * V.card + d * (W.card - V.card) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (card_le_card vw)]
    _ ≤ m * (M + (2*m+2) * M) + (2*m+2) * M := Nat.add_le_add total loss
    _ = (2*m^2 + 5*m + 2) * M := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by nlinarith)

end GrekosScalar
