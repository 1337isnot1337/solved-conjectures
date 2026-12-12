# Tutte limits and random-cluster weights below one

**Partial answer to the [Tutte growth question of Bencs and Csikvári](https://arxiv.org/pdf/2105.06798#page=2).** On essentially large-girth regular graphs, the [component interpolation](pressure.md) gives the growth rate for $`0\lt q\lt1`$. A [separate endpoint argument](tutte.md) also gives the exponential rate of the probability that independent edge retention preserves all connected components. Together with the other parameter ranges below and earlier theorems this establishes the Tutte limit for $`x\ge1`$ and $`y\ge0`$. The full Tutte question extends beyond this region.

**Earlier announcement.** In the [Durham Probability Seminar on 2 April 2026](https://www.maths.dur.ac.uk/seminars/pastseminars.html#107968), Márton Borbényi announced work with Ferenc Bencs, Péter Csikvári and Endre Csóka on free energy for $`q>1`$ on locally tree-like regular graphs. We make no priority claim in the overlapping range. The same argument used below one yields the fixed-point formula there up to $`q\lt2`$ and distinguishes it from the angular expression in the original paper. See the [source comparison](AUDIT.md#earlier-announcement-and-scope).

## Relation to the random-cluster question

**Written proof and angular counterexample for [issue 1786](https://github.com/1337isnot1337/solved-conjectures/issues/1786).** The random-cluster partition function of a graph $G=(V,E)$ weights a set of edges both by its size and by the number of components it creates, including isolated vertices.

```math
 Z_G(q,w)=\sum_{A\subseteq E}q^{k(V,A)}w^{|A|}.
```

[Bencs, Borbényi and Csikvári, Section 4.1, pp. 246–247](https://real.mtak.hu/191052/1/s00220-022-04552-1.pdf#page=44) conjectured the growth rate for $1\lt q\lt2$ on regular graphs with a vanishing density of short cycles. They offered two expressions for the proposed rate. The maximum over fixed points $R\ge1$ gives the correct answer at every edge weight $w\ge0$. The maximum over the printed angular interval can be too large, even when one restores the missing logarithm in the normalized log formula. The proof identifies the correct interval.

## Result

Fix $d\ge2$ and let $G$ run through any sequence of simple $d$-regular graphs of order $n\to\infty$ having $o(n)$ cycles of length at most $L$ for each fixed $L$. For **every** $0\lt q\lt2$ and $w\ge0$, put $c=q-1$ and let $r$ be the smallest solution in $[0,1]$ of

```math
 r=\left(\frac{1+(w+c)r}{1+w+c r}\right)^{d-1}.
```

Then

```math
 \lim_{n\to\infty} Z_G(q,w)^{1/n}
 =\frac{(1+w+c r)^d+c(1+(w+c)r)^d}
 {\big((1+c r)^2+w(1+c r^2)\big)^{d/2}} .
```

The solution is $r=1$ through $(d-2)w=q$. Above that threshold a unique smaller solution appears and determines the rate. Neither randomness of the sequence nor a uniform expansion assumption is needed.

## Proof and checks

1. [Component-size interpolation](pressure.md). Temporarily replace the factor $q$ on each component of order $s$ by $1+(q-1)z^s$. Delete a distinguished vertex and change the remaining factors one neighbor at a time. Any path joining two of the resulting branches outside a tree neighborhood goes through a large component, for which the change of factor is small when $z\lt1$. This gives a recursion with uniform error control. Integrating a logarithmic derivative gives the limiting rate.
2. [Limit theorem and exact comparison with Section 4.1](limit.md). Pass to $z=1$, identify the fixed-point maximum and give a degree-four counterexample to the stated angular prescription. The parameter values are $q=17/16$ and $w=1$.
3. [Tutte consequence](tutte.md). A separate argument at $c=-1$ covers the probability of retaining connectivity in every component. Combined with the known regimes this proves existence of the Tutte growth rate throughout $x\ge1$, $y\ge0$. The full two-variable conjecture extends beyond this region.
4. [Source and verification audit](AUDIT.md). The proof is mathematical. Run `python3 -I -B check.py` for [supplementary exact checks](check.py) on small graphs and rational parameter sets.

Author checks only. No independent review, external refereeing or Lean verification.

## Credit and citation

The proof and checker were written by Worker 12 in the OpenAI Codex research project directed by Cinna Davis. The publication handoff added the comparison with the earlier seminar announcement. Credit Bencs and Csikvári for the Tutte question, and Bencs, Borbényi and Csikvári for the random-cluster question.

If you use this work, please cite [Cinna Davis](https://itsdavis.com/) and the specific [interpolation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/random-cluster-regular/pressure.md), [limit and angular correction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/random-cluster-regular/limit.md), [Tutte result](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/random-cluster-regular/tutte.md) or [checks](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/random-cluster-regular/check.py) you used. Cite the original papers and announcement for their contributions. When author context helps, link to Cinna Davis on [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
