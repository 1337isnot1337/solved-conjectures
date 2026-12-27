import Conjectures.GrekosOrderGrowth
import GrekosFourLimit
import GrekosFourMark

/-!
# From a natural-number witness to the exact value of S(4)

Embed the witness into the integers by the additive inclusion. The
limsup argument from GrekosOrderGrowth.le_S_of_basis applies at order
seven here because the marked deletions have gaps in their sixfold sums.
-/

namespace GrekosFour
open Pointwise Filter GrekosOrderGrowth

/-- Full fourfold coverage and infinitely many marked deletions with
infinitely many sixfold omissions attain the existing upper bound. -/
theorem order_four_of_witness (wit : Witness) : GrekosOrderGrowth.S 4 = 7 := by
  obtain ⟨A, full, marks⟩ := wit
  let f := Nat.castAddMonoidHom ℤ
  have inj : Function.Injective f := Nat.cast_injective
  have lower : BddBelow (f '' A) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨a, _, rfl⟩
    exact Int.natCast_nonneg a
  have basis : order (f '' A) ≤ ((4 : ℕ) : ℕ∞) := by
    apply order_le_of_cof (by decide)
    rw [← Set.image_nsmul, full]
    exact ⟨0, fun z hz => ⟨z.toNat, Set.mem_univ _, Int.toNat_of_nonneg hz⟩⟩
  refine le_antisymm (S_le 4 (by decide)) ?_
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
  apply le_order_of_not_cof (k := 6) nonempty
  have deletion : f '' (A \ {b}) = f '' A \ {f b} := by
    rw [Set.image_sdiff inj, Set.image_singleton]
  rw [← deletion, ← Set.image_nsmul]
  rintro ⟨N, cover⟩
  obtain ⟨t, omitted, big⟩ := hb.2.exists_gt N.toNat
  obtain ⟨u, hu, eq⟩ := cover (f t) (by change N ≤ (t : ℤ); omega)
  exact omitted (inj eq ▸ hu)

/-- The only hypothesis left is the construction of a new omission
for one mark while keeping the earlier prefix and stage conditions. -/
theorem order_four_of_gap_extension (gap : GapExtension) : GrekosOrderGrowth.S 4 = 7 :=
  order_four_of_witness (limit mark_extension gap)

end GrekosFour
