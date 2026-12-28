import Conjectures.ZakSelfEmbedding.Lists

/-!
# Certificates for the finite check, part 14

Each theorem is one evaluation of the checker by the kernel.
-/

namespace ZakSelfEmbedding

theorem cU12D4_27 : gens
    ⟨12, los12, [], listL12⟩
    ⟨(leafRule 12), false, 4, 11, 6⟩
    [[(1, 0), (4, 1), (3, 4), (2, 7), (0, 0)]] = true := by
  decide +kernel

theorem cU12D4_28 : gens
    ⟨12, los12, [], listL12⟩
    ⟨(leafRule 12), false, 4, 11, 7⟩
    [[(1, 0), (4, 1), (3, 4), (2, 7), (0, 0)]] = true := by
  decide +kernel

theorem cU12D4_29 : gens
    ⟨12, los12, [0x40001000002020000080800002000100001008000040040], listL12⟩
    ⟨(leafRule 12), false, 4, 11, 8⟩
    [[(1, 0), (4, 1), (3, 4), (2, 7), (0, 0)]] = true := by
  decide +kernel

theorem cU12D4_30 : gens
    ⟨12, los12, [], listL12⟩
    ⟨(leafRule 12), false, 4, 11, 9⟩
    [[(1, 0), (4, 1), (3, 4), (2, 7), (0, 0)]] = true := by
  decide +kernel

theorem cU12D4_31 : gens
    ⟨12, los12, [], listL12⟩
    ⟨(leafRule 12), false, 4, 11, 10⟩
    [[(1, 0), (4, 1), (3, 4), (2, 7), (0, 0)]] = true := by
  decide +kernel

end ZakSelfEmbedding
