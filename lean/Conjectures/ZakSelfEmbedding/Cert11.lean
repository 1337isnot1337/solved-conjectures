import Conjectures.ZakSelfEmbedding.Lists

/-!
# Certificates for the finite check, part 11

Each theorem is one evaluation of the checker by the kernel.
-/

namespace ZakSelfEmbedding

theorem cU12D4_5 : gens
    ⟨12, los12, [], listL12⟩
    ⟨(leafRule 12), false, 99, 1, 0⟩
    [[(1, 1), (4, 3), (3, 1), (2, 7), (0, 0)],
    [(1, 0), (4, 3), (3, 0), (2, 9), (0, 0)],
    [(1, 4), (4, 2), (3, 6), (2, 0), (0, 0)],
    [(1, 3), (4, 2), (3, 5), (2, 2), (0, 0)]] = true := by
  decide +kernel

theorem cU12D4_6 : gens
    ⟨12, los12, [], listL12⟩
    ⟨(leafRule 12), false, 5, 5, 0⟩
    [[(1, 2), (4, 2), (3, 4), (2, 4), (0, 0)]] = true := by
  decide +kernel

theorem cU12D4_7 : gens
    ⟨12, los12, [], listL12⟩
    ⟨(leafRule 12), false, 5, 5, 1⟩
    [[(1, 2), (4, 2), (3, 4), (2, 4), (0, 0)]] = true := by
  decide +kernel

theorem cU12D4_8 : gens
    ⟨12, los12, [], listL12⟩
    ⟨(leafRule 12), false, 5, 5, 2⟩
    [[(1, 2), (4, 2), (3, 4), (2, 4), (0, 0)]] = true := by
  decide +kernel

theorem cU12D4_9 : gens
    ⟨12, los12, [0x40000200010000200400100020000010008080000800004], listL12⟩
    ⟨(leafRule 12), false, 5, 5, 3⟩
    [[(1, 2), (4, 2), (3, 4), (2, 4), (0, 0)]] = true := by
  decide +kernel

theorem cU12D4_10 : gens
    ⟨12, los12, [], listL12⟩
    ⟨(leafRule 12), false, 5, 5, 4⟩
    [[(1, 2), (4, 2), (3, 4), (2, 4), (0, 0)]] = true := by
  decide +kernel

theorem cU12D4_11 : gens
    ⟨12, los12, [], listL12⟩
    ⟨(leafRule 12), false, 99, 1, 0⟩
    [[(1, 1), (4, 2), (3, 3), (2, 6), (0, 0)]] = true := by
  decide +kernel

end ZakSelfEmbedding
