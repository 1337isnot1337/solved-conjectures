import Conjectures.ZakSelfEmbedding.Lists

/-!
# Certificates for the finite check, part 13

Each theorem is one evaluation of the checker by the kernel.
-/

namespace ZakSelfEmbedding

theorem cU12D4_19 : gens
    ⟨12, los12, [], listL12⟩
    ⟨(leafRule 12), false, 5, 3, 2⟩
    [[(1, 2), (4, 1), (3, 6), (2, 3), (0, 0)]] = true := by
  decide +kernel

theorem cU12D4_20 : gens
    ⟨12, los12, [], listL12⟩
    ⟨(leafRule 12), false, 99, 1, 0⟩
    [[(1, 1), (4, 1), (3, 5), (2, 5), (0, 0)]] = true := by
  decide +kernel

theorem cU12D4_21 : gens
    ⟨12, los12, [], listL12⟩
    ⟨(leafRule 12), false, 4, 11, 0⟩
    [[(1, 0), (4, 1), (3, 4), (2, 7), (0, 0)]] = true := by
  decide +kernel

theorem cU12D4_22 : gens
    ⟨12, los12, [], listL12⟩
    ⟨(leafRule 12), false, 4, 11, 1⟩
    [[(1, 0), (4, 1), (3, 4), (2, 7), (0, 0)]] = true := by
  decide +kernel

theorem cU12D4_23 : gens
    ⟨12, los12, [], listL12⟩
    ⟨(leafRule 12), false, 4, 11, 2⟩
    [[(1, 0), (4, 1), (3, 4), (2, 7), (0, 0)]] = true := by
  decide +kernel

theorem cU12D4_24 : gens
    ⟨12, los12, [], listL12⟩
    ⟨(leafRule 12), false, 4, 11, 3⟩
    [[(1, 0), (4, 1), (3, 4), (2, 7), (0, 0)]] = true := by
  decide +kernel

theorem cU12D4_25 : gens
    ⟨12, los12, [], listL12⟩
    ⟨(leafRule 12), false, 4, 11, 4⟩
    [[(1, 0), (4, 1), (3, 4), (2, 7), (0, 0)]] = true := by
  decide +kernel

theorem cU12D4_26 : gens
    ⟨12, los12, [], listL12⟩
    ⟨(leafRule 12), false, 4, 11, 5⟩
    [[(1, 0), (4, 1), (3, 4), (2, 7), (0, 0)]] = true := by
  decide +kernel

end ZakSelfEmbedding
