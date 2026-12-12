# Sources and checks for the run and rotation bounds

**12 December 2026.** [Issue and reservation](https://github.com/1337isnot1337/solved-conjectures/issues/1230#issuecomment-7649341295) · [run bounds](runs.md) · [rotation proof](rotations.md) · [arithmetic checks](check_rotations.py)

## Target and scope

[Alon and Erdős, printed p. 203](https://web.math.princeton.edu/~nalon/PDFS/Publications2/An%20application%20of%20graph%20theory%20to%20additive%20number%20theory.pdf#page=3) ask whether the exponent can be taken arbitrarily close to one. They require distinct summands. [Erdős 773](https://www.erdosproblems.com/773) asks for the largest Sidon subset of the first $`N`$ squares, allowing a summand to be repeated. The exponents are equivalent. In a weak Sidon set each midpoint gives at most one conflict between its double and a distinct pair. Sampling with probability $`1/2`$ and deleting one point per surviving conflict retains at least $`3/8`$ of the original size in expectation. [Bosio, Lemma 2.1](https://arxiv.org/abs/2607.02728) gives the better fraction $`1/2`$ as used in the [window argument](window-collisions.md).

The [earlier screening](prior-art.md) and [December 12 refresh](https://github.com/1337isnot1337/solved-conjectures/issues/1230#issuecomment-7643939345) distinguish the quadratic host from other powers and general norm forms. The new [run estimates](runs.md) do not improve the unrestricted exponent. In particular, the one-shift consequence uses the [Croot–Mao–Pohoata–Sheffer–Yip upper bound](https://arxiv.org/abs/2606.17487v2). The logarithmic collision theorem counts collisions internally with four distinct roots, whereas [Hanson, Theorem 1.2](https://arxiv.org/abs/1706.06958) concerns mixed energy with the whole square set.

I checked the primary source, the current [discussion](https://www.erdosproblems.com/forum/thread/773) and [proof claims](https://www.erdosproblems.com/forum/thread/773/proof-claims), [OEIS A390813](https://oeis.org/A390813), and the Croot et al., Bosio and [short-interval](https://arxiv.org/abs/2602.08807) papers. The SHA-256 hashes for Alon–Erdős, Croot et al., Bosio and Garaev–Garayev–Konyagin in that order were

```text
8ada837b3dceedc7ca7c6d084302928a4d50693ffeea04b63a87a523c05076de
d3b802a834ee24ef2fd30d53fb40d08768cf1076d2b110ab6776a811c2cf381e
243ee5b9e3cd86e91f00ac0652391ad6d6421bdf62a68417014b6d0a66b06f81
d4c9699fa213b9ea78ba3973f4d591fd4e68e5f2476e1bfefe6d104265537214
```

Searches included the number, authors, sequence and paper identifiers, Sidon subsets of squares, norm forms, bounded representations, periodic masks, Gaussian rotations and additive energy. The earlier venue checks were supplemented with paper, citation and registry searches including Semantic Scholar, DataCite, Hexagon, Palomar, aiXiv, OpenAI, public GitHub indexes and formal repositories. The [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/773.lean) is open. The three matching Open Math Agents files concern reduction hypotheses. I found neither a full resolution nor an earlier proof of these run bounds. This was a bounded search. Some results were capped, OpenAlex rate limited the direct requests, and some direct URLs including Ulam and Wikipedia were unavailable. The branch and claim checks identify the existing tracking issue as the same target.

## Author checks

- For (5) in the run argument, the larger upper endpoint is strict. The equality inside the other pair can cost at most one choice per smaller multiplier. This matters when counting four-element sets.
- The local determinant cancels exactly the part of the squared norm supported on primes of the period. The two local integrality conditions are imposed together before taking the average over residue pairs.
- The signed exponent vectors specify rotations without unit ambiguity. The two directions at a prime each get weight $`1/(2p)`$. Using $`1/p`$ for each would give a growing factor for the same rotation.
- The volume computation at a zero norm residue includes all possible positive valuations. The Fourier inequality uses weights on the zero frequency and the nonzero frequencies separately. No independence of the residue mask across primes enters.
- The gap and the middle half of each run are applied **before** averaging, and the inequality at the norm residue uses exchange of the coordinates. Both are needed for the ordered integer lifts.

Run `python3 -I -O -B check_rotations.py` here. Exact counts at 435,436 local samples reproduce the volumes at every norm residue for four small prime and width choices. At modulus 65 the weighted inequality passed 2,660 probability laws on triples of square residues. For each of three selections the checker compares 148 rational rotations against direct enumeration of ordered pairs on circles. The counts agree at 2,288, 288 and 1,208 ordered collisions. The earlier `check_periodic.py` and `check_window.py` checks also passed, covering 104,444 masks and 1,040 intervals respectively.

These checks test identities and examples. The asymptotic estimates depend on the written proof. There is no independent mathematical review, external refereeing or Lean verification.
