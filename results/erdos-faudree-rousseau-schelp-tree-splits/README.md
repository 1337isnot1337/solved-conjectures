# Complete bipartite graphs in complements of trees

OpenAI Codex and Cinna Davis · 26 December 2026

Erdős, Faudree, Rousseau and Schelp ask how large $`m=f(n)`$ can be if the complement of **every** tree on $`n`$ vertices must contain $`K_{a,b}`$ for **each** positive pair $`a+b=m`$. The two vertex sets may depend on the pair. See Problem 2 on p. 325 of <https://users.renyi.hu/~p_erdos/1988-03.pdf#page=7>.

The answer to bounded additive error is

```math
f(n)=n-\log_3 n+\log_3\log_3 n+O(1).
```

Bollobás, Chung and Graham proved the leading logarithm for the deficit $`n-f(n)`$ and developed the balanced ternary construction. See <https://fanchung.ucsd.edu/mypaps/fanpap/27bipartite.pdf#page=2> and <https://fanchung.ucsd.edu/mypaps/fanpap/27bipartite.pdf#page=7>.

## Reading the proof

Delete $`h`$ vertices and divide the rest into two parts with no edge between them. Let $`N_h(w)`$ be the least tree order at which $`w`$ consecutive sizes of the first part are impossible. Theorem 1 gives

```math
N_h(w)=(2h+w+O(1))3^h
```

uniformly for $`h,w\ge1`$. By Theorem 2, if $`n/3^h=2h+w+O(1)`$ and a gap of width $`w`$ occurs, then for large $`h`$ the tree has three nearly equal branches at its centroid. This holds recursively through every fixed fraction below $`2/11`$ of the $`h`$ levels. Sections 2–6 prove the lower bound and this structural conclusion.

Theorem D of *The least tree order with a gap in the split sizes* determines the first order at which $`w`$ consecutive sizes can be missing. For integers $`h\ge3`$, $`w\ge1`$ and $`B_0=2h+w`$ sufficiently large,

```math
 N_h(w)=(B_0-7/6)3^h-1/2 .
```

For two width-$`w`$ gaps in one tree whose starts differ by an integer $`0\le D\le B_0/3-C`$, the least order increases by exactly $`D3^h`$, with $`C`$ absolute. The theorem describes every tree attaining that order. Corollary E counts separated starts under an order cap. The cutoffs are implicit. See <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-faudree-rousseau-schelp-tree-splits/EXACT.md>.

Section 7 gives matching witnesses and the exact vertex isoperimetric peak of each complete ternary tree. Readers interested in this special case can go from the definitions and Lemma 6 directly to the proof of Theorem 3.

Sections 8–9 narrow the deficit to two adjacent possibilities for all sufficiently large orders and give an exact $`n^{O(1)}1.88^n`$-time recurrence for every order. **The general analytic determination remains open.** At order two the original definition admits no value, and the recurrence uses the vacuous extension $`f(2)=1`$.

The [main proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-faudree-rousseau-schelp-tree-splits/PROOF.md) gives the inverse threshold. The [companion on the number of missing sizes](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-faudree-rousseau-schelp-tree-splits/SPECTRUM.md) treats simultaneous exclusions, the count at its critical scales and the diameter of trees close to the least obstruction. The [source and review notes](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-faudree-rousseau-schelp-tree-splits/REVIEW.md) explain the conventions, prior bounds, checks by hand and limits of the result.

**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-faudree-rousseau-schelp-tree-splits) is a statement with a proof placeholder. The result has a written proof only.

<details>
<summary>Citation</summary>

If you use a result, cite OpenAI Codex and Cinna Davis, *Complete bipartite graphs in complements of trees* (26 December 2026), with the theorem number, <https://itsdavis.com/> and the specific version you used from <https://github.com/1337isnot1337/solved-conjectures>. For author context, Cinna Davis is at <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
