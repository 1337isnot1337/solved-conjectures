import Conjectures.GyarfasNearlyBipartite.PartitionCheck

/-!
# Noncrossing partitions of ten points: the remaining cases of the finite check
-/

namespace GyarfasNearlyBipartite

theorem central_272 : walk hasCentral 6 4 272 = true := by decide +kernel

theorem central_4368 : walk hasCentral 6 4 4368 = true := by decide +kernel

theorem central_12560 : walk hasCentral 6 4 12560 = true := by decide +kernel

theorem central_528 : walk hasCentral 6 4 528 = true := by decide +kernel

theorem central_4624 : walk hasCentral 6 4 4624 = true := by decide +kernel

theorem central_8720 : walk hasCentral 6 4 8720 = true := by decide +kernel

theorem central_12816 : walk hasCentral 6 4 12816 = true := by decide +kernel

theorem central_of_mem : ∀ L ∈ prefixes, walk hasCentral 6 4 L = true := by
  simp only [prefixes, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨central_0, central_12288, central_512, central_8704, central_12800, central_16, central_12304, central_272, central_4368, central_12560, central_528, central_4624, central_8720, central_12816⟩

end GyarfasNearlyBipartite
