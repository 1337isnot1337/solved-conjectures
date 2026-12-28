import Conjectures.ZakSelfEmbedding.Lists

/-!
# Certificates for the finite check, part 17

Each theorem is one evaluation of the checker by the kernel.
-/

namespace ZakSelfEmbedding

theorem cU13D4_2 : gens
    ⟨13, los13, [], []⟩
    ⟨(leafRule 13), true, 99, 1, 0⟩
    [[(1, 0), (4, 2), (3, 2), (2, 9), (0, 0)]] = true := by
  decide +kernel

theorem cU13D4_3 : gens
    ⟨13, los13, [], []⟩
    ⟨(leafRule 13), true, 3, 12, 0⟩
    [[(1, 0), (4, 1), (3, 4), (2, 8), (0, 0)]] = true := by
  decide +kernel

theorem cU13D4_4 : gens
    ⟨13, los13, [0x80000400400001010004000010002000081000080002000002], []⟩
    ⟨(leafRule 13), true, 3, 12, 1⟩
    [[(1, 0), (4, 1), (3, 4), (2, 8), (0, 0)]] = true := by
  decide +kernel

theorem cU13D4_5 : gens
    ⟨13, los13, [], []⟩
    ⟨(leafRule 13), true, 3, 12, 2⟩
    [[(1, 0), (4, 1), (3, 4), (2, 8), (0, 0)]] = true := by
  decide +kernel

theorem cU13D4_6 : gens
    ⟨13, los13, [], []⟩
    ⟨(leafRule 13), true, 3, 12, 3⟩
    [[(1, 0), (4, 1), (3, 4), (2, 8), (0, 0)]] = true := by
  decide +kernel

theorem cU13D4_7 : gens
    ⟨13, los13, [], []⟩
    ⟨(leafRule 13), true, 3, 12, 4⟩
    [[(1, 0), (4, 1), (3, 4), (2, 8), (0, 0)]] = true := by
  decide +kernel

theorem cU13D4_8 : gens
    ⟨13, los13, [], []⟩
    ⟨(leafRule 13), true, 3, 12, 5⟩
    [[(1, 0), (4, 1), (3, 4), (2, 8), (0, 0)]] = true := by
  decide +kernel

theorem cU13D4_9 : gens
    ⟨13, los13, [], []⟩
    ⟨(leafRule 13), true, 3, 12, 6⟩
    [[(1, 0), (4, 1), (3, 4), (2, 8), (0, 0)]] = true := by
  decide +kernel

theorem cU13D4_10 : gens
    ⟨13, los13, [], []⟩
    ⟨(leafRule 13), true, 3, 12, 7⟩
    [[(1, 0), (4, 1), (3, 4), (2, 8), (0, 0)]] = true := by
  decide +kernel

end ZakSelfEmbedding
