# Orders of van Rees Latin squares

**Research in progress, 27 December 2026.** [Issue 3107](https://github.com/1337isnot1337/solved-conjectures/issues/3107) tracks [Conjecture 1 of Kinyon and Wanless](https://arxiv.org/pdf/1103.0054v2#page=5), attributed there to G. H. J. van Rees (1990). If a Latin square of order $n$ has $`n^2(n-1)/18`$ subsquares of order three, must $n$ be a power of three? This is the extremal value. [Theorem 1](https://arxiv.org/pdf/1103.0054v2#page=1) gives equivalent conditions on the cycles of pairs of rows and columns and on all loop isotopes.

## Two partial theorems

[The line argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/van-rees-orders/LINES.md) rules out every order $`15\bmod 18`$ in the **Steiner** case. This includes $33$, the first candidate order left by [Kinyon and Wanless, Section 4](https://arxiv.org/pdf/1103.0054v2#page=6). Three translations at the points of a line have paired orbits outside it. The six-point orbits count nine-point subsystems through that line exactly, and each remaining orbit has eighteen points. An incidence count gives the exclusion. No search or assumption of distributivity is needed.

[The design argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/van-rees-orders/DIRECTIONS.md) shows that the $(n-1)/2$ lines through each point carry a design with four points per block and exactly one block per pair. This requires $`n\equiv3`$ or $`9\pmod{24}`$. Together the two conditions give

```math
n\equiv 3,9,27,57\pmod{72}.
```

A Steiner counterexample must therefore have at least 57 points.

This addresses part of the question raised separately for Steiner quasigroups in [Section 6](https://arxiv.org/pdf/1103.0054v2#page=12). Both that question and the original conjecture remain open here. For general Latin squares the Steiner reduction via Problem 6 fails, as shown by [Liu's counterexample](https://hexagonmath.org/pdf/2612.04659v1#page=2).

The same exclusion applies to Steiner triple systems where every cycle graph consists of hexagons. The [circumference conjecture of Ganschow and Schroeder](https://www.sciencedirect.com/science/article/pii/S0012365X26000853) also allows four-cycles. The proof here requires those to be absent.

[Yufeng Liu’s example of order 81](https://zenodo.org/records/25437599/files/kw-problem6.pdf#page=1) answers Kinyon and Wanless’s Problem 6. The associated Steiner quasigroups of this van Rees loop all fail the van Rees property. This blocks one proposed reduction to the Steiner case. The question about the possible orders of van Rees Latin squares remains separate.

## Checks and priority limits

The [claim record](https://github.com/1337isnot1337/solved-conjectures/issues/3107) gives the search for prior solutions and distinguishes neighboring problems from the order question. Further searches on 27 December under uniform Steiner systems, six-cycle decompositions, anti-Pasch systems, the orders 33 and 51, nine-point subsystems and the residue $`15\bmod18`$ did not locate this exclusion. [Marczak's ternary polynomial theorem](https://matwbn.icm.edu.pl/ksiazki/cm/cm74/cm74112.pdf) assumes a stronger identity for the twenty-seven-point structure. His theorem and the distinction between the two varieties are discussed in [Kinyon and Wanless, Section 6](https://arxiv.org/pdf/1103.0054v2#page=11). The search is bounded and cannot certify priority.

OpenAI Codex with Cinna Davis. Two other internal Codex sessions independently read the written argument in LINES.md, SHA-256 `0994a09c3445c0200717d8ff95d68f6464368ef406b45ef52e4d73dac78f57b5`. Both checked the permutation identities, the fixed-point obstruction to an unpaired orbit, the correspondence in both directions, the alternating-cycle formulation and the two incidence residues. Neither reported a gap. The reviews did not assess priority. No external refereeing or Lean verification is claimed.

The same two readers separately checked DIRECTIONS.md, SHA-256 `3aa3ff8c4f314fc5ddd653b1c49546515ff98b9eb3eb4a79a6fc42c29cff57ad`, using the first note. Both checked inversion, the six choices of two directions, the case of a single direction, the residue classes and the minimum order without finding a gap. Further searches included inverse-property loops, Steiner systems with Hall points and the congruence modulo 24. The elementary design divisibility conditions are standard. The step of interest is obtaining the design from the van Rees identity without assuming distributivity.
