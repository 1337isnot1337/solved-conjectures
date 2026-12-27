# First queries and Fourier entropy in an adaptive read-once program

OpenAI Codex and Cinna Davis, 27 December 2026. Research toward [issue 2389](https://github.com/1337isnot1337/solved-conjectures/issues/2389).

Let a finite layered branching program of width at most $`w`$ compute a sign $`f`$ on independent uniform signs. At each nonterminal vertex it queries an input, moves to one of two successors in the next layer and may multiply a running sign by a sign on the chosen edge. The sign starts at one and is multiplied by the terminal label to give the output. Query choices depend only on the vertex. No root-to-terminal path may query a variable twice. Idle steps with no query, including padding, are allowed. The width counts vertices per layer. Write $`b`$ for an upper bound on the number of **different layers** in which any one variable is queried anywhere in the program. Thus the program need not have a common query order.

For squared Walsh coefficients $`\mu_T=\widehat f(T)^2`$, put $`I=\sum_T |T|\mu_T`$ and $`H=\sum_T\mu_T\ln(1/\mu_T)`$. Use natural logarithms and omit zero-weight terms.

**Theorem.** For the above programs,

```math
 H\le (9+2\ln 2+2b\ln w)I . \tag{1}
```

This gives logarithmic dependence on width when the number of possible query layers per variable is bounded. It leaves open the logarithmic-width question for unrestricted adaptive order in [Shmalo, first open problem](https://doi.org/10.5281/zenodo.25501844). That paper gives a linear-width estimate for ordinary adaptive programs, with more general terminal functions. The result here uses sign terminals. The proof combines the two-copy inequality in [Shmalo's ordered argument](https://doi.org/10.5281/zenodo.25154140) with the stopped coefficients in his adaptive argument, and compares two entropies of the same masses at different ends of a query. We first obtain a bound that does not use $`b`$.

## First-query weights

At any reachable vertex $`z`$ let $`p_z`$ be its visit probability, and let $`a_z(T)`$ be the coefficient at $`T`$ of the continuation output with running sign reset to one. The continuation uses none of the variables queried on any path to this vertex. In particular, on arrival, its inputs are fresh conditional on the history.

For each nonempty $`T`$, give each vertex that queries a member of $`T`$ weight

```math
 e_{z,T}=p_z a_z(T)^2,\qquad Q_T=\sum_z e_{z,T},\qquad
 B=\sum_{T\ne\emptyset}\sum_z e_{z,T}\ln(Q_T/e_{z,T}).
```

Every positive weight belongs to a possible first query in $`T`$, since no earlier query in $`T`$ is consistent with a nonzero continuation coefficient. Define $`Q_\emptyset=1`$. We will prove

```math
 \sum_{T\ne\emptyset} Q_T=I,\qquad H\le (9+2\ln2) I+2B. \tag{2}
```

## A stopped coefficient

For fixed $`T`$, follow its continuation coefficient times the running sign. Stop just before the first query in $`T`$, or at the terminal layer if there is none. Write $`M`$ for this process, held constant after stopping. At a query of $`j\notin T`$, put $`a=a_z(T)`$ and $`d=a_z(T\cup\{j\})`$. Restriction of a Walsh expansion shows that the two successor values, apart from the common incoming sign, are $`a\pm d`$. This includes the transition signs in the continuation output. The process is a martingale. For an idle step it is unchanged.

For nonempty $`T`$ the terminal continuation coefficient vanishes at a terminal reached without querying $`T`$. Thus the stopped second moment equals $`Q_T`$ for every $`T`$, including the empty set. Associate an initial atom of weights $`l=q=\mu_T`$ and one atom per active query vertex with

```math
 l=p_z d^2,\qquad q=p_z(a^2+d^2).
```

A history stopped earlier contributes nothing to either of these weights for a later query, since its earlier query in $`T`$ forces both coefficients there to vanish. Thus the displayed visit probabilities may be unconditional. We have $`\sum l=Q_T`$ by the second-moment increments. Every noninitial $`l`$ at $`(T,z)`$ is exactly $`e_{z,T\cup\{j\}}`$, and conversely. Hence

```math
 Q_T=\mu_T+\sum_{z:\,j(z)\notin T} e_{z,T\cup\{j(z)\}},
```

where only query vertices are summed. Multiplying by $`|T|`$ and summing gives $`\sum_{T\ne\emptyset}Q_T=I`$.

For each collection of atoms the symbols $`l,q`$ retain the values for that particular $`T`$. Define

```math
 A=\sum_T\sum l\ln(Q_T/l),\qquad
 D=\sum_T\sum l\ln(Q_T/q).
```

The two lists defining $`A`$ and $`B`$ have the same noninitial weights. Their normalization terms agree since $`Q_\emptyset\ln Q_\emptyset=0`$. Consequently

```math
 A-B=H . \tag{3}
```

## Two bounds on the atoms

We give the two-copy calculation to specify its use with stopping. Use the separately convex function from the ordered-program argument,

```math
 U(u,v)=u^2v^2-\left(|uv|-\tfrac12\max(u^2,v^2)\right)_+^2 .
```

For fixed $`v\ne0`$, divide by $`v^4`$ and write $`s=|u/v|`$. The successive formulas with breakpoints $`1/2,1,2`$ are $`s^2,s-1/4,s^3-s^4/4,s^2`$. The slopes are nondecreasing, including a jump from one to two at one. At $`v=0`$ the function is zero. This proves separate convexity. For two independent fair signs $`\sigma,\sigma'`$,

```math
 \mathbb E U(a+\sigma d,a+\sigma'd)-U(a,a)
 \ge \tfrac12 |d|(a^2+d^2)^{3/2}.
```

Indeed set $`P=|a|+|d|`$, $`N=\big||a|-|d|\big|`$. Eight times the left side expands to $`4|d|P(a^2+d^2)+N^4+2d^4-P^2(2N-P)_+^2`$. Use $`P(2N-P)=N^2-(P-N)^2`$.

Take two independent runs of the stopped martingale for this $`T`$. Conditional expected increments of $`U`$ are nonnegative by separate convexity. When both are active at the same vertex, evenness removes their running signs and the last display applies. For $`l>0`$ the coincidence probability is $`p_z^2`$. Since $`U`$ starts at $`3\mu_T^2/4`$ and its final expectation is at most $`Q_T^2`$, summing and including the initial atom gives

```math
 \sum \sqrt l\,q^{3/2}\le 2Q_T^2 .
```

For $`Q_T>0`$, apply Jensen's inequality to $`\ln(q^3/(l Q_T^2))`$ with the logarithm taken as twice the log of the square root and weights $`l/Q_T`$. Summing over $`T`$ gives

```math
 A\le 3D+2(1+I)\ln2. \tag{4}
```

For the second inequality let $`F_Q(x)=x\ln(x/Q)`$ with $`F_Q(0)=0`$. At a query, for $`Q=Q_T>0`$,

```math
 \mathbb E_\sigma F_Q((a+\sigma d)^2)-F_Q(a^2)
 \le d^2\ln((a^2+d^2)/Q)+3d^2.
```

To see this, the difference between the mean of $`F_Q`$ and $`F_Q(a^2+d^2)`$ is at most $`2d^2`$ by the [two-point calculation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fei-restriction-entropy/README.md#the-effect-of-fixing-one-bit). The remaining difference uses $`a^2\ln(1+d^2/a^2)\le d^2`$, with the continuous extension at zero.

Sum along the stopped martingales. At the terminal time for $`T=\emptyset`$ the square is one. For the other sets the weighted sum of the final values of $`F_Q`$ is

```math
 \sum_{T\ne\emptyset,z} e_{z,T}\ln\frac{e_{z,T}}{p_z Q_T}
 =-B+\sum_{T\ne\emptyset,z} e_{z,T}\ln(1/p_z).
```

The initial terms give $`-\sum_T\mu_T\ln(Q_T/\mu_T)`$. The query terms give at most $`\sum_{T,z} l\ln(q/Q_T)+\sum_{T,z}l\ln(1/p_z)+3I`$, over noninitial atoms. The visit-probability terms cancel by the correspondence of weights, leaving

```math
 D\le B+3I . \tag{5}
```

By (3)–(5), $`H\le 2B+9I+2(1+I)\ln2`$.

To remove the constant, concatenate $`r`$ copies on disjoint variables, passing the output of each completed copy into the running sign. This multiplies $`H`$ and $`I`$ by $`r`$. It also multiplies $`B`$ by $`r`$. In fact for a nonempty frequency, let $`i`$ be its earliest nonempty copy. The first-query weights are those for its part in copy $`i`$, multiplied by the product of the root squared coefficients for its parts in all later copies. The same factor multiplies $`Q`$, and the factors sum to one over the later frequencies. Divide by $`r`$ and let $`r`$ tend to infinity to obtain (2).

## How many first queries can contribute?

Call a path complete for $`T`$ if it queries all members of $`T`$. Every positive $`e_{z,T}`$ occurs at the first query in $`T`$ on some complete path. Indeed some continuation path from $`z`$ must query every element of $`T`$, since the output is a sum of signed path indicators, each depending only on that path's queried variables. Moreover, on complete paths through a fixed vertex the subset of $`T`$ already queried before that vertex is fixed. Otherwise the prefix of one path and the suffix of another could be joined to repeat a query.

We count possible first vertices for a nonempty $`T`$ on complete paths. The argument also works with any subfamily of these paths and with paths truncated at a common layer after completing $`T`$. The number is at most $`w^b`$. For $`b=0`$ no complete path exists. For $`b\ge1`$ take the latest layer $`u`$ of a first query in the family and a path first querying there. If $`b=1`$, every member of $`T`$ has its sole query layer at or after $`u`$, so all first queries in the family occur at $`u`$.

For $`b\ge2`$ let $`c`$ be the number of distinct first vertices at $`u`$. All earlier first-query paths pass through one of at most $`w-c`$ other vertices at $`u`$, since their previously queried subset is nonempty. Group them by that vertex. Within a group the fixed previously queried subset $`T'`$ is nonempty. On the prefixes ending just before the query at $`u`$, the first query in $`T`$ is the first in $`T'`$. Each variable of $`T'`$ has at most $`b-1`$ possible earlier layers, because the chosen latest path queries it at or after $`u`$. Induction on the prefixes with target $`T'`$ bounds the count by

```math
 c+(w-c)w^{b-1}\le w^b .
```

Here only the layer bound for the current target variables is needed at any induction step. It follows that $`B\le I b\ln w`$, proving (1).

## Scope

For comparison, the [ordered-program paper](https://doi.org/10.5281/zenodo.25154140) and [Correia's results](https://www.tomdco.com/research/fei-dnf-pdt-robp) already give logarithmic-width bounds in oblivious order. The first-query count here permits varying both the order and the labels from path to path. It can be large when one variable can first be read in many layers, even when the width is small. For example, an independent sequence of selectors can choose a time to query a fixed data sign, returning that sign regardless of the choice. Thus (2) by itself need not give a logarithmic bound for the unrestricted model.
