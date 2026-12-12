# A small initial embedding and the relations it supplies

[Spare-vertex theorem](SPARE.md) · [Next step](SLOTS.md)

We use the constants, sets and distributions in [the theorem](SPARE.md). Take $`\alpha=(\log t)^{-100}`$. Independently at each position, mark it with probability $`\alpha`$ and, if marked, give it a uniform color in $`X_0`$.

For a partial tuple $`T`$ of colors let $`p_W(T)`$ be the probability of a missing tuple with independent uniform choices in $`W`$ elsewhere. In particular it is zero if there are repeated colors, and an indicator for a full tuple. Simultaneously remove all marks involved in either of the following, evaluated on the original marks.

* A color occurs more than once.
* A set of at least two marked positions on a common pattern edge has color tuple $`T`$ with $`p_W(T)>\sqrt{\alpha}`$.

The remaining marked positions $`S`$ are embedded by their assigned colors $`f`$. Write $`U=V(F)\setminus S`$ and $`X=X_0\setminus f(S)`$.

## 1. Small losses on the reserve

With probability tending to one $`|S|\le 2\alpha t`$ and for every $`v\in U`$,

```math
\sum_{\substack{e\ni v\\e\cap S\ne\varnothing}}
p_W(f(e\cap S))\le\alpha^{1/4}.
\qquad (1)
```

The size bound follows from the initial sample. For the sum at $`v`$, use as an upper bound all nonempty subsets of initially marked positions of $`e\setminus\{v\}`$ with $`p_W\le\sqrt{\alpha}`$, adding the corresponding probabilities. Singletons also satisfy this cutoff for large $`t`$. A block contributes at most $`2^r\sqrt{\alpha}`$. Its expectation is $`O(\alpha/t)`$ using the one-color bound on the reserve and domination of the uniform law on $`X_0`$ by twice $`U_0`$. These block contributions are independent by linearity. For independent variables in $`[0,c]`$ of total mean $`\mu`$, the exponential moment of their sum at parameter $`1/c`$ is at most $`\exp((\exp(1)-1)\mu/c)`$ by convexity. Here it gives a tail smaller than every power of $`t^{-1}`$.

## 2. Compatibility for a difficult pair

For a difficult pair $`x,y\in X_0`$ put

```math
d_{xy}=\alpha^{r-2}\frac{\#\{\text{ordered edge completions of }x,y\text{ in }X_0\}}{|X_0|^{r-2}} .
```

This is between $`c\alpha^{r-2}`$ and $`\alpha^{r-2}`$ for fixed $`c>0`$. On distinct positions $`u,v`$ with a common edge, let $`R_{xy}(u,v)`$ require that **all** remaining positions in their unique edge be in $`S`$ with their colors completing $`x,y`$ to an edge. For an uncovered unordered pair of positions use an independent Bernoulli variable of mean $`d_{xy}`$, one per unordered pair of positions and difficult unordered color pair. We need these relations only on $`U`$ but define the tests even for positions that later prove to be outside $`U`$.

For any fixed integer $`J_0`$, simultaneously for $`j\le J_0`$, all distinct anchors $`v_1,\ldots,v_j\in U`$, and any list of difficult pairs $`x_i,y_i`$ (repetitions allowed), the number of $`u\in U`$ related to every $`v_i`$ by the prescribed relations is

```math
(1+o(1))\,t\prod_i d_{x_i y_i}
\qquad (2)
```

with probability tending to one, with uniform errors. We shall use $`J_0=(3\Delta+10)q`$.

**Expectation.** Fix the data without requiring the anchors to stay in $`U`$. Apart from $`O_r((j+1)^2)`$ possible $`u`$, the edges requested at $`u`$ are different and all their other witnesses, the $`r-2`$ additional positions per covered pair, are distinct and outside the anchors. Indeed two anchors determine at most one block, and two different edges through $`u`$ meet only there. Before deletion the probability of passing these tests is exactly $`P=\prod_i d_{x_i y_i}`$.

Given success, witness colors have a joint law dominated by a constant times the product uniform law on $`X_0`$, by the lower bound on edge completions. The outside variables are unaffected. The candidate $`u`$ is unmarked with probability $`1-\alpha`$. A witness loses its mark by equality with probability $`O(\alpha+1/t)`$. For the probability cutoff on a subset containing a witness and no other witness, a further mark is required. For a fixed such subset the probability is $`O(\alpha/(t\sqrt\alpha))`$ by the one-color bound, averaging the other colors and using Markov. There are $`O(t)`$ subsets per witness. Subsets with two or more witnesses occur in only $`O_{r,j}(1)`$ blocks. For each, domination and the one-color bound give probability $`O_{r,j}(1/(t\sqrt\alpha))`$. The relative loss is therefore $`o(1)`$. Since $`P=t^{-o(1)}`$, the exceptional candidates are negligible.

**Concentration.** With failure probability smaller than every power of $`1/t`$, every initial color multiplicity is at most $`(\log t)^2`$, and each initially marked position belongs to at most $`(\log t)^2`$ blocks containing a cutoff violation involving it. For the latter, condition on its color. The block events are independent and their probabilities sum to $`O(\sqrt\alpha)`$ by the same one-color estimate. The claims follow by binomial or independent Bernoulli tails.

Between two such typical inputs differing in $`m`$ independent coordinates, at most $`O_r(m(\log t)^2)`$ surviving marks or surviving colors differ. Every change away from the changed inputs requires a violation involving a changed input in one of the two original configurations. A witness at one position can influence only $`O_r(1)`$ candidates per anchor by linearity. An artificial Bernoulli variable affects at most two candidates. Thus on typical inputs the count for fixed data is $`O_{r,j}((\log t)^2)`$-Lipschitz in Hamming distance. It needs only $`O_j(t)`$ coordinates. Extend from typical inputs by minimizing the typical value plus this Lipschitz constant times distance, clipping to $`[0,t]`$. The expectation changes by a negligible amount. Bounded differences gives deviation at most $`t^{9/10}`$ outside a superpolynomially small event. The data count is polynomial since $`J_0`$ is fixed. This proves (2).

We use the event on which all these estimates hold, but will also average over the seed. The count estimates may be taken with deterministic relative errors tending to zero. When bounding joint probabilities we count intersections with this successful event. The initial marks have their original independent law.
