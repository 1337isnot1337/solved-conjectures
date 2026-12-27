# Independence degeneracy of fractionally tree-α-fragile graph classes

The independence degeneracy of a graph $`G`$ is the least $`d`$ such that every nonempty induced subgraph has a vertex with no $`d+1`$ pairwise non-adjacent neighbors. Clément Dallard, Martin Milanič, Andrea Munaro and Shizhou Yang ([arXiv 2506.12424](https://arxiv.org/abs/2506.12424), 14 June 2025) conjectured:

- **Conjecture 1.4.** Every fractionally tree-α-fragile graph class has bounded independence degeneracy.
- **Question 7.3.** Do $`g`$-map graphs have bounded clique cover degeneracy?

**The conjecture is true.** Suppose $`\beta\gt\frac12`$ and $`G`$ has a family of vertex sets that contains each vertex with frequency at least $`\beta`$ and whose members induce graphs of tree-independence number at most $`k`$. Then the independence degeneracy of $`G`$ is at most $`2k(k+1)/(2\beta-1)`$. For $`\beta=\frac12`$ no bound holds. **The answer to the question is yes.** The largest clique cover degeneracy of a $`g`$-map graph lies between $`2+\lfloor\sqrt{2g}\rfloor`$ and $`8+\sqrt{8g}`$. The proof has not been read independently yet. Tracked in [issue 3481](https://github.com/1337isnot1337/solved-conjectures/issues/3481).

**Idea.** In a graph of small tree-independence number, an independent set whose vertices all have many independent neighbors is far from maximum. Apply this to a maximum independent set of $`G`$ inside a member of the cover that keeps most of its neighbors.

* [Proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tree-alpha-fragile-independence-degeneracy/PROOF.md)
* [Program](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tree-alpha-fragile-independence-degeneracy/check.py) that tests every counting step of the main lemma on random graphs with a tree decomposition. The proof does not depend on it. Run `python3 check.py 25`.

It is open whether the bound must grow faster than linearly in $`k`$. There is no Lean verification.
