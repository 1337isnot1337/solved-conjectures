# A spanning hypercube under a constant minimum-degree condition

**Written candidate under audit, 12 December 2026.** [Proof](proof.md) · [Erdős problem 1035](https://www.erdosproblems.com/1035) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1151) · [Earlier packing result](../packing/README.md).

The proposed result is that some absolute $`c>0`$ works in every dimension $`d`$. A graph on exactly $`2^d`$ vertices of minimum degree greater than $`(1-c)2^d`$ then contains the $`d`$-dimensional cube as a spanning subgraph. The proof treats balanced bipartite hosts of sufficiently large order with at most a $`10^{-200}`$ fraction missing at each vertex across the partition. The all-dimensions constant is smaller and is not optimized.

The proof uses Hamming balls and provisional labels, following ideas from the [OpenAI hypercube Ramsey paper](https://github.com/openai/math/tree/main/preprints/The-hypercube-Ramsey-number-has-linear-order-September-23-2026). The spanning problem requires every label to be used. The proposed argument combines variable list sizes, conditional distributions on both sides of the graph, a cycle switch for exact permutations and a fixed point for the distribution of the second entry of each provisional pair.

The original problem is attributed to [Erdős (1993), p. 345](https://doi.org/10.1080/16073606.1993.9631741). See the [initial source screen](https://github.com/1337isnot1337/solved-conjectures/issues/1151#issuecomment-7647784744). Source, novelty, probability and matching checks are in progress. No independent review or Lean verification is claimed.
