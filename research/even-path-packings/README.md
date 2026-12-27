# Maximal packings of even paths with few ends at every vertex

Tracking issue: https://github.com/1337isnot1337/solved-conjectures/issues/3515

Füredi, Riet and Tyomkyn conjectured in 2011 that for every $`k`$ there is a constant $`c_k`$ such that every graph of degeneracy $`d`$ has a maximal collection of edge-disjoint paths of length $`2k`$ in which every vertex is an end of at most $`c_kd`$ paths.

- [PROOF.md](PROOF.md) shows that the conjecture is false for every $`k\ge6`$, already for graphs of degeneracy $`2`$, and true for $`k\le4`$. The case $`k=5`$ is not decided.
- [SOURCES.md](SOURCES.md) gives the exact target and the search for earlier work.
- [check.py](check.py) is a small optional check. The proof does not depend on it.

The graphs in the counterexample are bipartite: every cycle lies in one block and has length $`4`$ or $`6`$.

Status: written proof, passed by three independent readers, see [REVIEW.md](REVIEW.md). No Lean proof.
