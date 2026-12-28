import Conjectures.ZakSelfEmbedding.Lists

/-!
# Certificates for the finite check, part 19

Each theorem is one evaluation of the checker by the kernel.
-/

namespace ZakSelfEmbedding

theorem cU14D4_4 : gens
    ⟨14, los14, [], []⟩
    ⟨(leafRule 14), true, 4, 23, 0⟩
    [[(1, 0), (4, 1), (3, 4), (2, 9), (0, 0)]] = true := by
  decide +kernel

theorem cU14D4_5 : gens
    ⟨14, los14, [], []⟩
    ⟨(leafRule 14), true, 4, 23, 1⟩
    [[(1, 0), (4, 1), (3, 4), (2, 9), (0, 0)]] = true := by
  decide +kernel

theorem cU14D4_6 : gens
    ⟨14, los14, [], []⟩
    ⟨(leafRule 14), true, 4, 23, 2⟩
    [[(1, 0), (4, 1), (3, 4), (2, 9), (0, 0)]] = true := by
  decide +kernel

theorem cU14D4_7 : gens
    ⟨14, los14, [], []⟩
    ⟨(leafRule 14), true, 4, 23, 3⟩
    [[(1, 0), (4, 1), (3, 4), (2, 9), (0, 0)]] = true := by
  decide +kernel

theorem cU14D4_8 : gens
    ⟨14, los14, [], []⟩
    ⟨(leafRule 14), true, 4, 23, 4⟩
    [[(1, 0), (4, 1), (3, 4), (2, 9), (0, 0)]] = true := by
  decide +kernel

theorem cU14D4_9 : gens
    ⟨14, los14, [], []⟩
    ⟨(leafRule 14), true, 4, 23, 5⟩
    [[(1, 0), (4, 1), (3, 4), (2, 9), (0, 0)]] = true := by
  decide +kernel

end ZakSelfEmbedding
