# Bounded choices of earlier points at singular cardinality

**Update, 29 December 2026.** [Ziyu Neroli’s preprint](https://doi.org/10.5281/zenodo.25158089) gives a forcing extension with a singular continuum where the conclusion fails, even for a symmetric sum-free set. Together with the positive case for regular continuum, this gives independence relative to consistency of ZFC. The 15 December update at [Erdős Problem a Day](https://www.erdosproblemaday.com/day/949-sum-free-reals-yes-under-ch-lean-proof-checked) reports a rebuild of `E949.independence949`. The comparison of the encoded sentence with the informal question was done by hand.

For [Erdős 949](https://www.erdosproblems.com/949) assume a counterexample $`S`$ in a rational vector space $`V`$ of singular size $`\kappa`$. Thus $`S`$ is sum-free and every set $`A`$ with $`(A\cup(A+A))\cap S=\varnothing`$ has size below $`\kappa`$. Call such sets admissible. Write $`\mu=\mathop{\mathrm{cf}}(\kappa)`$.

This note isolates a uniform conclusion from the [earlier gluing method](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/bounty-continuation-2026-11-21/erdos949/singular-gluing.md) and the [level argument of Dominik-O22, Lemma 3.5](https://github.com/Dominik-O22/erdos949-regular/blob/5af72c5/docs/zfc.md). It also gives an application with several successive choices. The [singular case](SINGULAR-AUDIT.md) remains open here.

## A uniform hitting set

Let $`T\subseteq V`$, and prescribe a function $`r:T\to\kappa`$. There are an admissible set $`C\subseteq T`$ and an infinite cardinal $`\rho\lt\kappa`$ with

```math
\lvert C\rvert\le\rho,\qquad \sup_{c\in C}r(c)\le\rho,\qquad
\bigl\lvert B\setminus(S-C)\bigr\rvert\le\rho
\quad\text{for every admissible } B\subseteq T.
```

Here $`S-C`$ consists of points whose sum with some member of $`C`$ is forbidden. The same $`C`$ works for all the sets $`B`$. One may also require that $`C`$ contain any given admissible subset of $`T`$ on which $`r`$ is bounded below $`\kappa`$.

**Proof.** Start with that subset, or with the empty set. Take an increasing cofinal sequence of cardinals $`\kappa_i`$, $`i\lt\mu`$. At step $`i`$, let $`C_i`$ be the set built so far. Its cardinality and its ranks are bounded below $`\kappa`$ since fewer than $`\mu`$ blocks have been used. Take an infinite cardinal $`\rho_i\lt\kappa`$ bounding both, $`\mu`$ and $`\kappa_i`$.

If the last inequality holds for $`C_i,\rho_i`$, stop. Otherwise take $`\rho_i^+`$ points from a violating $`B`$ outside $`S-C_i`$ and outside $`C_i`$. This is possible even after subtracting $`C_i`$, which has size at most $`\rho_i`$. Since $`\kappa`$ is singular, $`\rho_i^+\lt\kappa`$. Partition the new points by the first term of the cofinal sequence above their rank. As $`\rho_i^+`$ is regular and exceeds $`\mu`$, some part still has size $`\rho_i^+`$. Add that part. Its internal sums avoid $`S`$ by admissibility of $`B`$. All sums with old points avoid $`S`$ by the deletion. At limit stages take unions. If every step succeeds, the final union is admissible of size $`\kappa`$, a contradiction. This proves the assertion.

## Several successive conflicts

Let $`\mathcal B`$ be any family of admissible subsets of $`T`$ of sizes unbounded in $`\kappa`$. Say that a finite set $`F`$ persists if

```math
\sup_{B\in\mathcal B}\left\lvert B\cap\bigcap_{x\in F}(S-x)\right\rvert=\kappa.
```

For the empty set the intersection is $`V`$. If $`F`$ persists, put $`T_F=T\cap\bigcap_{x\in F}(S-x)`$. I claim that some $`c\in T_F`$ makes $`F\cup\{c\}`$ persist. If each $`c`$ accounts for at most $`b_c\lt\kappa`$ points in every such intersection, a direct union estimate could fail because the $`b_c`$ need not be bounded together. Instead, **choose the ranks first**. For $`c\in T_F`$ take

```math
r(c)=\sup_{B\in\mathcal B}\lvert B\cap T_F\cap(S-c)\rvert
```

if no extension persists. Then each $`r(c)\lt\kappa`$. Apply the hitting result to $`T_F`$ with these ranks. Its conclusion for $`B\cap T_F`$ gives $`\lvert B\cap T_F\rvert\le\rho+\rho^2=\rho`$, a contradiction. The new point cannot be one of the previous points if those points are individually admissible, since their doubles avoid $`S`$. We may assume this from the start by replacing $`T`$ with the union of $`\mathcal B`$.

In fact the set of possible next points contains admissible subsets of unbounded sizes. Otherwise remove it from $`T_F`$. Each $`B\cap T_F`$ loses at most a common bound below $`\kappa`$, and the rank argument on what remains gives another possible next point.

## Consequence for missing midpoints

For $`d\in V`$ let $`B_d=\{y\notin S:y-d,y+d\in S\}`$. Each $`B_d`$ is admissible because $`y+z=(y-d)+(z+d)`$. Suppose that $`D`$ is any set of directions with $`\sup_{d\in D}\lvert B_d\rvert=\kappa`$. For instance, from an unbounded family one can always take a subfamily of size $`\mu`$ with this property.

There is a sequence $`x_0,x_1,\ldots`$ of distinct points in $`\bigcup_{d\in D} B_d`$ with $`x_i+x_j\in S`$ for all $`i\lt j`$. For uncountable cofinality, for each finite initial segment and every bound $`b\lt\kappa`$, one **single** $`d\in D`$ has more than $`b`$ centers $`y\in B_d`$ satisfying

```math
y+v\in S \quad\text{for every dyadic convex combination }v
\text{ of the points of that segment}.
```

Indeed, choose the sequence recursively by persistence with $`\mathcal B=\{B_d:d\in D\}`$. Each new point belongs to $`T_F`$. To pass from the finite list to its dyadic convex hull when $`\mu\gt\aleph_0`$, exclude all centers $`y`$ such that $`y+(u+v)/2\in B_{(u-v)/2}`$ for some $`u,v`$ in that hull. There are countably many pairs and each excludes fewer than $`\kappa`$ centers. Persistence beats the size of their union and $`b`$ at once. On the remaining centers midpoint induction gives the assertion. This last step uses uncountable cofinality, which holds for the continuum by König's theorem. For countable cofinality the argument still works for each fixed finite depth of midpoint iteration.

One can require in addition that each new $`x_n`$ itself gives sums in $`S`$ with the entire dyadic convex hull of its predecessors at uncountable cofinality. The set of possible extensions has size $`\kappa`$, and the same countable deletion costs fewer than $`\kappa`$ points. At each step there are still $`\kappa`$ choices, even after excluding any prescribed set of size below $`\kappa`$.

The choice of $`d`$ can depend on the initial segment and on the bound. Neither an infinite intersection nor an unbounded family for every single fixed direction follows. The main obstruction is to preserve enough common incidences while passing from these finite segments to a set of size $`\kappa`$.
