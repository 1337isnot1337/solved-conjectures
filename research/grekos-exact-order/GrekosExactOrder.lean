import Conjectures.GrekosOrderGrowth
import GrekosExactLimit
import GrekosExactMark

/-!
# The exact value of S(h) from a natural-number witness

The limsup argument of GrekosOrderGrowth.le_S_of_basis applies one
order higher when the marked deletions omit arbitrarily large values
in their (2h−2)-fold sums. The result from the stage construction
remains conditional on the extension producing those gaps.
-/

namespace GrekosExact
open Pointwise Filter GrekosOrderGrowth

/-- Embed the natural-number witness into the integers. Infinitely many
marked deletions attain at least the upper bound on typical order. -/
theorem order_of_witness {h : ℕ} (hh : 3 ≤ h) (wit : Witness h) :
    GrekosOrderGrowth.S h = ((2 * h - 1 : ℕ) : ℕ∞) := by
  obtain ⟨A, full, marks⟩ := wit
  let f := Nat.castAddMonoidHom ℤ
  have inj : Function.Injective f := Nat.cast_injective
  have lower : BddBelow (f '' A) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨a, _, rfl⟩
    exact Int.natCast_nonneg a
  have basis : order (f '' A) ≤ (h : ℕ∞) := by
    apply order_le_of_cof (by omega)
    rw [← Set.image_nsmul, full]
    exact ⟨0, fun z hz => ⟨z.toNat, Set.mem_univ _, Int.toNat_of_nonneg hz⟩⟩
  refine le_antisymm (S_le h (by omega)) ?_
  refine le_iSup_of_le (f '' A) (le_iSup_of_le lower (le_iSup_of_le basis ?_))
  unfold typicalOrder
  refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
  rw [frequently_inf_principal, frequently_atTop]
  intro M
  obtain ⟨b, hb, large⟩ := marks.exists_gt M.toNat
  refine ⟨f b, ?_, ⟨b, hb.1, rfl⟩, ?_⟩
  · change M ≤ (b : ℤ)
    omega
  obtain ⟨c, hc, later⟩ := marks.exists_gt b
  have nonempty : (f '' A \ {f b}).Nonempty :=
    ⟨f c, ⟨c, hc.1, rfl⟩, fun eq => later.ne' (inj eq)⟩
  rw [show 2 * h - 1 = 2 * h - 2 + 1 by omega]
  apply le_order_of_not_cof nonempty
  have deletion : f '' (A \ {b}) = f '' A \ {f b} := by
    rw [Set.image_sdiff inj, Set.image_singleton]
  rw [← deletion, ← Set.image_nsmul]
  rintro ⟨N, cover⟩
  obtain ⟨t, omitted, big⟩ := hb.2.exists_gt N.toNat
  obtain ⟨u, hu, eq⟩ := cover (f t) (by change N ≤ (t : ℤ); omega)
  exact omitted (inj eq ▸ hu)

/-- The single remaining stage hypothesis suffices for exact order. -/
theorem order_of_gap_extension {h : ℕ} (hh : 3 ≤ h) (gap : GapExtension h) :
    GrekosOrderGrowth.S h = ((2 * h - 1 : ℕ) : ℕ∞) :=
  order_of_witness hh (limit hh (mark_extension hh) gap)

example (gap : GapExtension 4) : GrekosOrderGrowth.S 4 = 7 :=
  order_of_gap_extension (by decide) gap

example (gap : GapExtension 5) : GrekosOrderGrowth.S 5 = 9 :=
  order_of_gap_extension (by decide) gap

end GrekosExact
