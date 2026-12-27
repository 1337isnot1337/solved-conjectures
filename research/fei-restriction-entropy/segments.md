# Logarithmic dependence on query occurrences

OpenAI Codex and Cinna Davis, 27 December 2026. Research toward https://github.com/1337isnot1337/solved-conjectures/issues/2389 .

Use the signed adaptive read-once model in the [first-query note](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fei-restriction-entropy/adaptive.md). This argument applies equally to a finite acyclic program. Write $`N_j`$ for the total number of vertices querying variable $`j`$ and $`P_j`$ for the probability that flipping that input changes the sign output. No root-to-terminal path may query a variable twice. All inputs are independent uniform signs. Let $`H`$ be the entropy in nats of the squared Walsh coefficients and $`I=\sum_j P_j`$. We prove, for $`I>0`$,

```math
 H\le\left(11+2\ln2+4\ln\frac{\sum_j N_j P_j}{I}\right)I . \tag{1}
```

In particular, if the width is $`w`$ and each label can appear in at most $`b`$ layers in the whole program, the logarithm is at most $`\ln(wb)`$. This improves the dependence on $`b`$ in the first-query bound. The two bounds can be used separately. A program of bounded width can repeat a variable across arbitrarily many different paths and layers, so [Shmalo's unrestricted adaptive-width question](https://doi.org/10.5281/zenodo.25501844) remains open. Bounds for trees alone or a common variable order have different hypotheses.

## Segments of the stopped coefficient

Schedule the query vertices in a topological order, processing just one vertex in each step. A path not at this vertex waits. Deterministic steps can be contracted, with their signs incorporated into adjacent edges or terminal signs. For a vertex $`z`$ write $`p_z`$ for the probability of visiting it and $`a_z(T)`$ for the Walsh coefficient of its continuation at frequency $`T`$. All suffix variables are fresh conditional on arrival. The same notation applies to a waiting state. At a given cut, a *state mass* at $`T`$ is the probability of occupying the state times the square of its continuation coefficient. We ignore zero weights.

Use the first-query martingale, including its running sign. At a step querying $`j\notin T`$ write

```math
 a=a_z(T),\quad d=a_z(T\cup\{j\}),\quad
 l=p_z d^2,\quad q=p_z(a^2+d^2).
```

The restriction values, up to the common sign, are $`a\pm d`$. All histories through this vertex are eligible if $`l>0`$ or $`q>0`$. Indeed a prior query of any member of $`T`$ on even one prefix to this vertex would force both coefficients to vanish. At a vertex querying $`j\in T`$ stop the paths there and call $`e=p_z a_z(T)^2`$ their exit mass. No later coefficient at $`T`$ for these paths can be nonzero. There is just one potential exit vertex per step. Initial mass at $`T`$ is $`\mu_T=\widehat f(T)^2`$.

For each nonempty $`T`$ cut time just before every query step whose variable belongs to $`T`$. A segment starts with the surviving states after removing the preceding exit, and ends just before the next exit. There is also the initial segment from the root to the first exit, possibly of zero length, and the last segment ending at the terminal cut. Removed paths are set equal to zero during the segment. If no query of $`T`$ is possible there is just the root-to-terminal segment. A last segment at a nonempty frequency has zero terminal mass and hence no positive terms. For $`T=\emptyset`$ take a single segment ending at the terminal cut with total mass one.

Write $`R`$ for the sum of the final state masses of a segment. Write $`s`$ for its initial mass after any exit. Orthogonality of the martingale increments gives

```math
 R=s+\sum_{\text{queries in segment}} l.
```

For the first segment $`s=\mu_T`$. For each subsequent segment $`s=R_{\rm prev}-e_{\rm prev}`$. Atoms are the pairs $`(l,q)`$ above together with an initial atom $`l=q=\mu_T`$ in the first segment only. Recall from the first-query identity that noninitial $`l`$ and nonempty-frequency exits $`e`$ are the same list of weights, at different frequencies, and each list sums to $`I`$.

## Counting final masses

Let $`M`$ be the sum of $`R`$ over all segments for nonempty frequencies. Then

```math
 I\le M\le\sum_j N_j P_j. \tag{2}
```

The lower bound uses $`e\le R`$. For the upper bound consider the cut just before a single query of $`j`$. At this cut we sum the state masses over precisely the frequencies containing $`j`$. This is the expected remaining influence of $`j`$ by Parseval. Conditional on each input history, if $`j`$ was previously queried the continuation does not depend on it. Otherwise flipping $`j`$ preserves the entire prefix and changes the full output precisely when it changes the continuation. Thus the expected remaining influence is the probability that $`j`$ is still unqueried and pivotal. It is at most $`P_j`$. Sum over steps. In fact $`M`$ is exactly the sum of these remaining influences, which may be much smaller than the upper bound in (2).

## Entropy on the segments

For each atom use the normalizer $`R`$ of its own segment. Put

```math
 A=\sum l\ln(R/l),\quad D=\sum l\ln(R/q),\quad
 B=\sum_{\rm exits} e\ln(R/e),\quad
 C=\sum_{\rm exits}(R-e)\ln(R/R_{\rm next}).
```

Terms with zero prefactor are omitted. The next mass is at least $`R-e`$. By Jensen's inequality and $`\ln x\le x-1`$,

```math
 B\le I\ln(M/I),\qquad C\le I. \tag{3}
```

Indeed a positive term of $`C`$ is bounded by $`R-R_{\rm next}\le e`$. For the initial segment, the sum of its atom masses is $`R`$. For the others, it is $`R-(R_{\rm prev}-e_{\rm prev})`$. Therefore

```math
 \sum_{\rm atoms} l\ln R
 =\sum_{\rm exits} e\ln R+C .
```

The empty frequency contributes zero to both sides. Subtracting the atom weight logarithms gives

```math
 A=H+B+C,\qquad D\le B+C+3I . \tag{4}
```

For the latter inequality use the one-query estimate of the first-query note with normalizer one. Summing the changes of $`x\ln x`$ for the squared martingale over the whole run up to each stop gives

```math
 H+\sum_{\rm exits}e\ln(e/p_z)
 \le\sum_{\rm noninitial}l\ln(q/p_z)+3I.
```

The terminal square at the empty frequency is one. The visit probability terms cancel, since corresponding weights use the same vertex. Rearranging and using the displayed normalizer identity proves (4).

The two-copy estimate of the first-query note applies separately on each segment,

```math
 \sum_{\rm atoms\ in\ segment}\sqrt l\,q^{3/2}\le2R^2.
```

Indeed two independent copies of the surviving martingale, zero on the removed paths, have final expected potential at most $`R^2`$ and nonnegative initial expected potential. A common active query vertex gives the same increment lower bound as before. In a first segment the initial potential is $`3\mu_T^2/4`$, enough to include the initial atom. There is no such atom on later segments.

Divide by $`R`$, sum over positive segments and apply Jensen with weights $`l/(1+I)`$ to $`q^{3/2}/(\sqrt l R)`$. This yields

```math
 A-3D\le 2(1+I)\ln\left(\frac{2(1+M)}{1+I}\right).
```

Combining this with (3) and (4) gives

```math
 H\le 11I+2I\ln(M/I)+2(1+I)\ln\left(\frac{2(1+M)}{1+I}\right).
```

Concatenate $`r`$ copies on disjoint input variables, multiplying their outputs via the running sign. Both $`H`$ and $`I`$ multiply by $`r`$. The exact description of $`M`$ in (2) shows that $`M`$ also multiplies by $`r`$ in the concatenated schedule. Each queried variable is pivotal precisely when it is pivotal for its own copy, and its query history within that copy is unchanged. Divide by $`r`$ and let $`r`$ tend to infinity. We obtain (1) with the stronger logarithm $`\ln(M/I)`$.
