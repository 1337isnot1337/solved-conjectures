import Conjectures.ZakSelfEmbedding.Lists

/-!
# Certificates for the finite check, part 12

Each theorem is one evaluation of the checker by the kernel.
-/

namespace ZakSelfEmbedding

theorem cU12D4_12 : gens
    ⟨12, los12, [], listL12⟩
    ⟨(leafRule 12), false, 3, 4, 0⟩
    [[(1, 0), (4, 2), (3, 2), (2, 8), (0, 0)]] = true := by
  decide +kernel

theorem cU12D4_13 : gens
    ⟨12, los12, [0x4000080001040001000002001002000800002000800004], listL12⟩
    ⟨(leafRule 12), false, 3, 4, 1⟩
    [[(1, 0), (4, 2), (3, 2), (2, 8), (0, 0)]] = true := by
  decide +kernel

theorem cU12D4_14 : gens
    ⟨12, los12, [0x80000100008000200010200008000200400000401000040], listL12⟩
    ⟨(leafRule 12), false, 3, 4, 2⟩
    [[(1, 0), (4, 2), (3, 2), (2, 8), (0, 0)]] = true := by
  decide +kernel

theorem cU12D4_15 : gens
    ⟨12, los12, [], listL12⟩
    ⟨(leafRule 12), false, 3, 4, 3⟩
    [[(1, 0), (4, 2), (3, 2), (2, 8), (0, 0)]] = true := by
  decide +kernel

theorem cU12D4_16 : gens
    ⟨12, los12, [], listL12⟩
    ⟨(leafRule 12), false, 99, 1, 0⟩
    [[(1, 3), (4, 1), (3, 7), (2, 1), (0, 0)]] = true := by
  decide +kernel

theorem cU12D4_17 : gens
    ⟨12, los12, [], listL12⟩
    ⟨(leafRule 12), false, 5, 3, 0⟩
    [[(1, 2), (4, 1), (3, 6), (2, 3), (0, 0)]] = true := by
  decide +kernel

theorem cU12D4_18 : gens
    ⟨12, los12, [], listL12⟩
    ⟨(leafRule 12), false, 5, 3, 1⟩
    [[(1, 2), (4, 1), (3, 6), (2, 3), (0, 0)]] = true := by
  decide +kernel

end ZakSelfEmbedding
