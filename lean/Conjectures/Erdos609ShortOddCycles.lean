import Conjectures.Erdos609ShortOddCycles.Tensor
import Conjectures.Erdos609ShortOddCycles.Dimension
import Conjectures.Erdos609ShortOddCycles.Prob
import Conjectures.Erdos609ShortOddCycles.Clifford
import Conjectures.Erdos609ShortOddCycles.Graph
import Conjectures.Erdos609ShortOddCycles.Cauchy
import Conjectures.Erdos609ShortOddCycles.Blocks
import Conjectures.Erdos609ShortOddCycles.Labels
import Conjectures.Erdos609ShortOddCycles.Consts
import Conjectures.Erdos609ShortOddCycles.Construction
import Conjectures.Erdos609ShortOddCycles.Main

/-!
# Erdős 609, upper estimate (partial result): a quadratic bound for a shortest monochromatic odd cycle

Formalization of `results/erdos-609-short-odd-cycles/PROOF.md`.  The main theorem is
`Erdos609ShortOddCycles.erdos609_short_odd_cycle`: for every `k ≥ 1`, every `k`-colouring of
the edges of the complete graph on `2^k + 1` vertices contains a monochromatic odd cycle of
length at most `16384 k²`.

This is an upper estimate only. It does not determine the true order of growth asked about in
Erdős Problem 609, which remains open; see `results/erdos-609-short-odd-cycles/README.md`.
-/

