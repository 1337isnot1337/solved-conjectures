# Minimal spanning forests of tree-like graphs can have infinitely many trees

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3490)

**Status: consequence of known results.** This page does not claim a new resolution. The short proof below combines a theorem of Thom with a theorem of Gaboriau.

Give the edges of an infinite graph independent random labels. Delete every edge that has the largest label on some finite cycle. What remains is the *free minimal spanning forest*.

[Question 11.37 of Lyons and Peres](https://rdlyons.pages.iu.edu/prbtree/book_pb.pdf) asks whether this forest is almost surely a single tree when the graph is roughly isometric to a tree. [Yitzchak Shmalo](https://zenodo.org/records/24884840) answered the question with no on 6 December 2026, by graphs of unbounded degree. The paper leaves graphs of bounded degree open, and also Cayley graphs of virtually free groups. The answer is no in both cases.

## Short proof

Let $`F_2`$ be the free group on two generators, and let $`S`$ be the set of its 4372 nontrivial words of length at most 7. The Cayley graph $`G`$ of $`F_2`$ for $`S`$ has degree 4372 and is roughly isometric to the 4-regular tree.

1. The spectral radius of the simple random walk on $`G`$ is

   ```math
   \rho=\frac1{4372}\sum_{j=1}^{7}\frac43\Bigl(1+\frac j2\Bigr)3^{j/2}\lt0.1286 .
   ```

   This is the known norm of the sum over a sphere in the free group (Cohen).
2. On a transitive graph without loops the expected degree of the forest is at least $`\frac1\rho-\log(1+\frac1\rho)`$ (Thom, see Exercise 11.16 of the book). Here this is more than $`5.6`$.
3. Every random spanning tree of $`G`$ with a law invariant under $`F_2`$ has expected degree exactly 4. This is Gaboriau's theorem that a treeing attains the cost, together with the fact that $`F_2`$ has cost 2.

So the forest is not almost surely a single tree. By ergodicity it is almost surely disconnected, and by a [theorem of Timár](https://arxiv.org/abs/1506.01370) it has infinitely many trees. For the two free generators the graph is a tree and the forest is the whole graph. So the answer depends on the generating set of the group. ∎

Part (b) of Exercise 11.17 of the book, also due to Thom, already gives Cayley graphs with arbitrarily large expected degree for every nonamenable group.

## The other file

[PROOF.md](PROOF.md) contains two longer proofs that do not use these theorems. They were written before the short proof was found.

- **Theorem A.** A graph of maximum degree 34, roughly isometric to a tree, whose forest has infinitely many trees.
- **Theorem B.** The same for a Cayley graph of $`\mathbb Z_2\times(\mathbb Z_N*\dots*\mathbb Z_N)`$ with 100 factors, for all large $`N`$.

They show a mechanism. The probability that two neighbouring vertices are joined by edges with label at most $`p`$ jumps at some $`p^*`$. One other AI session read these proofs and found no gap. See the [review record](REVIEW.md). A small program tests the inequalities:

```sh
python3 -I -B check.py
```

## Sources

- A. Thom, [The expected degree of minimal spanning forests](https://arxiv.org/abs/1306.0303), Combinatorica 36 (2016).
- D. Gaboriau, Coût des relations d'équivalence et des groupes, Invent. Math. 139 (2000).
- J. M. Cohen, Operator norms on free groups, Boll. Un. Mat. Ital. B 1 (1982).
- Y. Shmalo, [second version](https://zenodo.org/records/25076999), 11 December 2026.
