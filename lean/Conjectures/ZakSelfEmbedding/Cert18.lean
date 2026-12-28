import Conjectures.ZakSelfEmbedding.Lists

/-!
# Certificates for the finite check, part 18

Each theorem is one evaluation of the checker by the kernel.
-/

namespace ZakSelfEmbedding

theorem cU13D4_11 : gens
    ⟨13, los13, [], []⟩
    ⟨(leafRule 13), true, 3, 12, 8⟩
    [[(1, 0), (4, 1), (3, 4), (2, 8), (0, 0)]] = true := by
  decide +kernel

theorem cU13D4_12 : gens
    ⟨13, los13, [], []⟩
    ⟨(leafRule 13), true, 3, 12, 9⟩
    [[(1, 0), (4, 1), (3, 4), (2, 8), (0, 0)]] = true := by
  decide +kernel

theorem cU13D4_13 : gens
    ⟨13, los13, [], []⟩
    ⟨(leafRule 13), true, 3, 12, 10⟩
    [[(1, 0), (4, 1), (3, 4), (2, 8), (0, 0)]] = true := by
  decide +kernel

theorem cU13D4_14 : gens
    ⟨13, los13, [], []⟩
    ⟨(leafRule 13), true, 3, 12, 11⟩
    [[(1, 0), (4, 1), (3, 4), (2, 8), (0, 0)]] = true := by
  decide +kernel

theorem cU13D5_1 : gens
    ⟨13, los13, [], []⟩
    ⟨(leafRule 13), false, 99, 1, 0⟩
    [[(1, 0), (5, 1), (4, 0), (3, 1), (2, 11), (0, 0)]] = true := by
  decide +kernel

theorem cU14D4_1 : gens
    ⟨14, los14, [], []⟩
    ⟨(leafRule 14), true, 99, 1, 0⟩
    [[(1, 0), (4, 3), (3, 0), (2, 11), (0, 0)]] = true := by
  decide +kernel

theorem cU14D4_2 : gens
    ⟨14, los14, [], []⟩
    ⟨(leafRule 14), true, 3, 2, 0⟩
    [[(1, 0), (4, 2), (3, 2), (2, 10), (0, 0)]] = true := by
  decide +kernel

theorem cU14D4_3 : gens
    ⟨14, los14, [], []⟩
    ⟨(leafRule 14), true, 3, 2, 1⟩
    [[(1, 0), (4, 2), (3, 2), (2, 10), (0, 0)]] = true := by
  decide +kernel

end ZakSelfEmbedding
