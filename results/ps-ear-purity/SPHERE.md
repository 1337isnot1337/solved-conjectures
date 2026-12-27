# PS ears whose boundaries already lie in the initial sphere

OpenAI Codex and Cinna Davis

**Theorem.** Suppose a PS ear decomposition starts with a sphere $`S`$ and the boundary of every subsequent ball is contained in $`S`$. Then the h-vector is a pure O-sequence. In particular a counterexample to [Klee and Nugent, Conjecture 10](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v27i3p17/pdf/#page=6) requires at least two balls after the initial sphere. The [two-ball example](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ps-ear-purity/PROOF.md) attains that bound.

## Blocks of vertices

Use [Definitions 1.1 and 1.2 in the preprint](https://arxiv.org/pdf/1811.04059v1#page=2). Write $`\Delta U`$ for a simplex, $`\partial U`$ for its boundary, and $`\ast`$ for join. If the complexes have dimension $`r-1`$, express $`S`$ as a join of boundaries $`\partial B_i`$ on disjoint blocks of size at least two. A boundary on one vertex has just the empty face, so we omit these factors initially.

Write one of the balls as

```math
 D=\Delta U\ast \partial C_1\ast\cdots\ast\partial C_k
```

with $`U`$ nonempty. Its boundary replaces $`\Delta U`$ by $`\partial U`$. In particular every proper subset of $`U`$ is in $`S`$, whereas $`U`$ is new by the ear intersection condition. Thus $`U`$ is either one of the $`B_i`$ or a singleton outside the vertex set of $`S`$. Indeed, if $`|U|\ge 2`$, all its vertices belong to the sphere, whose minimal nonfaces on its own vertices are precisely the $`B_i`$. Every vertex of $`D`$ outside $`U`$ lies on its boundary and hence already belongs to $`S`$.

Use the full vertex set $`V`$ of the final complex throughout. Pad the blocks of the sphere by a singleton for every vertex of $`V`$ absent from $`S`$. This gives a partition of $`V`$ into $`m=|V|-r`$ blocks, since the sum of the block sizes less one per block equals $`r`$. Every ball has $`U`$ equal to one of these blocks. Two balls cannot use the same $`U`$, since the later one would meet the earlier union in the interior face $`U`$.

For this ball, omit any singleton boundary factors and then add singleton boundary factors on all vertices of $`V`$ absent from $`D`$. The sets $`U,C_1,\ldots,C_k`$ now partition $`V`$, and

```math
 r=|U|+\sum_{j=1}^k(|C_j|-1)=|V|-k,
 \qquad k=m.
```

For every sphere block $`B_i\ne U`$, some $`C_j`$ is contained in $`B_i`$. Otherwise $`B_i`$, being disjoint from $`U`$ and containing no entire $`C_j`$, would belong to the boundary of $`D`$, contradicting $`B_i\notin S`$. The choices are distinct because the sphere blocks are disjoint. Denote the corresponding sizes by $`c_i`$ and the size of the one remaining $`C_j`$ by $`c_*`$. In particular $`c_i\le |B_i|`$.

## The pure order ideal

Use one monomial variable per sphere block. For positive integer lengths $`b_i`$, a box consists of the monomials with exponents from $`0`$ through $`b_i-1`$ on each variable. Its degree enumerator is $`\prod_i[b_i]`$, where $`[b]=1+t+\cdots+t^{b-1}`$.

Begin with the box of lengths $`b_i=|B_i|`$ and for each ball add a box of lengths $`c_i`$ off the axis of $`U`$ and length $`|U|+c_*`$ on that axis. The top monomial of each box has degree $`r`$ since the lengths sum to $`|V|`$. Each new box exceeds the initial one only along its own distinguished axis. These axes are distinct, so the portions outside the initial box are pairwise disjoint. For the ball $`D`$ that portion contributes

```math
 t^{|U|}[c_*]\prod_{B_i\ne U}[c_i]
   =t^{|U|}\prod_{j=1}^{m}[|C_j|].
```

This is exactly the contribution of the new faces of $`D`$ to the h-polynomial. Indeed, in the sum of $`t^{|I|}(1-t)^{r-|I|}`$ over faces $`I`$, a boundary factor on $`b`$ vertices gives $`[b]`$, and every new face contains $`U`$ in full. The initial box likewise gives the h-polynomial of $`S`$. The union of the boxes is closed under divisibility and all its maximal monomials have degree $`r`$, proving the assertion.
