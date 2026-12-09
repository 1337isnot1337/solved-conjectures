# A common binary library for odd dilations of one return

Fix a degree-preserving square of a nontorsion algebraic unit $`\beta`$. Let $`y=\beta^2`$, $`O=\mathbb Z[y]`$ and $`S=O\cap\beta O`$. Both $`\beta`$ and $`y`$ act bijectively on $`S`$. Let $`\mu`$ be the endpoint law of the sum of $`r\ge1`$ independent fair binary words on $`1,y,\ldots,y^{w-1}`$. Write $`\nu=\mu*\widetilde\mu`$, $`N=\sum_{z\in S}\nu(z)^2`$ and $`p(z)=1_S(z)\nu(z)^2/N`$. Thus $`\nu`$ has the independent $`\mathrm{Bin}(2r,1/2)-r`$ digits used in the conditional parity split. Write $`B_w`$ for the support of a single fair binary lane. [The loss after conditioning on the common lattice](how-much-entropy-the-complete-parity-rings-can-supply.md#the-loss-after-conditioning-on-the-common-lattice)

Suppose $`A\subset S`$ excludes zero, $`p(A)\ge1-\varepsilon`$, and $`A\cap\beta^t A=\varnothing`$ for every $`t`$ in a finite set $`T`$ of positive odd integers. For $`0\lt\varepsilon\lt1/8`$ there is a label of probability at least $`N/4`$, a probability law $`\lambda`$ on its original endpoint fiber, and one subset $`B`$ of that fiber such that

```math
 \begin{gathered}
 |B|\ge 1/(8\varepsilon),\qquad (B-B)\setminus\{0\}\subset A\cap(-A),
\\ (b,b')\longmapsto b+\beta^t b'\text{ is injective on }B\times B
       \quad(t\in T).
 \end{gathered}                                                       \tag{1}
```

The same library and fiber work for every $`t`$. Some $`c\in O`$ and $`s\in O/S`$ are fixed on the fiber. Each $`b`$ satisfies $`b,b-c\in rB_w`$ and $`b\bmod S=s`$, where $`rB_w`$ denotes the $`r`$-fold sumset. For independent $`X,Y`$ of law $`\lambda`$, the collision probability of $`X+\beta^tY`$ is at most $`32\varepsilon^2`$ for every $`t\in T`$.

## Conditioning on the original words

Start with two independent $`\mu`$ endpoints $`X,Y`$ and record the label $`l=(X-Y,X\bmod S)`$. Write $`m_l=\Pr(l)`$ and let $`\lambda_l`$ be the law of $`X`$ given this label. Condition two independent copies on their labels agreeing. This occurs with probability $`N`$, since agreement requires $`X-X'=Y-Y'=z\in S`$, an event of probability $`\nu(z)^2`$ at each $`z`$. Under agreement the label weights are $`m_l^2/N`$. Given the common label, $`X,X'`$ are independent with law $`\lambda_l`$. Thus $`p`$ is exactly the mixture of the difference laws $`\lambda_l*\widetilde\lambda_l`$ with these label weights.

The symmetric set $`A_0=A\cap(-A)`$ has $`p`$-mass at least $`1-2\varepsilon`$. The probabilities $`D_l=\Pr[X-X'\notin A_0\mid l\text{ is the common label}]`$ have weighted mean at most $`2\varepsilon`$. The probability under the squared label weights of $`m_l\lt N/4`$ is at most $`1/4`$, since $`\sum m_l=1`$. The probability of $`D_l\gt4\varepsilon`$ is at most $`1/2`$. Fix a surviving label, and put $`\lambda=\lambda_l`$ and $`D=\lambda*\widetilde\lambda`$. Then $`D(A_0^{\mathrm c})\le4\varepsilon`$. Also $`D(z)\le D(0)\le4\varepsilon`$ by Cauchy–Schwarz and $`0\notin A_0`$.

Join two distinct points of the finite support of $`\lambda`$ when their difference belongs to $`A_0`$. The probability of an ordered edge is at least $`1-4\varepsilon`$. If two nonadjacent points have positive weights, move their total weight to the one whose neighbors have greater total weight, choosing either at a tie. The ordered edge probability cannot decrease. The old contributions were linear in the separate weights and there is no edge between the two points. Repeating leaves weight on a clique $`B`$, where the ordered edge probability is $`1-\sum_{b\in B}w_b^2\le1-1/|B|`$. Thus $`|B|\ge1/(4\varepsilon)`$. Equality of $`b_1+\beta^t b_2`$ and $`b_3+\beta^t b_4`$ would give either both corresponding entries equal or a nonzero difference in both $`A_0`$ and $`\beta^t A_0`$. This proves (1).

For the $`\lambda`$ law the parent collision probability equals $`\sum_z D(z)D(\beta^{-t}z)`$, extending $`D`$ by zero off its support. Terms for $`z`$ outside $`A_0`$ contribute at most $`D(0)D(A_0^{\mathrm c})`$. At the other sites $`\beta^{-t}z`$ is outside $`A_0`$ and the same bound applies. This gives at most $`2(4\varepsilon)^2`$ for the actual conditional sampler.

## The physical sites

At $`r=1`$ fix a binary representative for each $`b\in B`$. For $`t=2k+1`$ the first input uses the even sites $`0,2,\ldots,2w-2`$ and the second uses the odd sites $`2k+1,2k+3,\ldots,2k+2w-1`$. These disjoint sets fit in the first $`2(w+k)`$ sites, with zeros elsewhere. For $`T=\{1,3,\ldots,2K-1\}`$ the conditional-support bound with input width $`w+K`$ makes all pairs fit the same $`2(w+K)`$-site word. It permits $`\varepsilon=(K+1)\exp(2Kb(r))a_1(w+K)`$, where $`a_1`$ is the conditional affinity. The same binary library works even when $`K`$ grows proportionally to $`w`$. For $`r\gt1`$ choose a fixed $`r`$-tuple of binary representatives for each $`b`$. Every pair of inputs then has a distinct output in the stack of $`r`$ copies on the same sites. The single-word support on these sites has size at least $`|B|^{2/r}`$ by the sumset cardinality bound. The same-width single-copy library is asserted at $`r=1`$. [Simultaneous separation on the conditional support](what-a-small-conditional-parity-affinity-forces-in-the-support.md)

A prime reduction transfers the native library whenever it preserves the endpoint equalities in the tested words. For a fixed source $`\beta`$ and fixed $`r`$ it suffices that $`(2rW)^{\deg\beta}\exp[(W-1)H(\beta)]\lt p`$, where $`W`$ is the full physical width and $`H(\beta)`$ the logarithmic Mahler measure. A difference of stacked words has coefficient one-norm at most $`2rW`$, so the displayed expression bounds its absolute integer norm when its native value is nonzero.

For a prescribed list of multipliers $`v_i`$, joint injectivity across all inputs requires that $`\sum_i v_i(b_i-b_i')=0`$ with entries in $`B`$ forces every difference to vanish. The conditional pair bound tests tuples with two nonzero differences. Even for a single split the numerical inequality $`a_1\ge|rB_{2w}(\beta)|^{-1/2}`$ alone already follows without choosing the library. Indeed, the numerator of $`a_1`$ is the parent collision probability and is at least $`\nu(0)^2\ge N^2`$, since $`\nu\le\nu(0)`$ and $`N\le\nu(0)`$. Here $`B_{2w}(\beta)`$ denotes the single-word support at $`\beta`$. The library gives actual choices in one fiber for every tested odd shift. [Keeping those choices in consecutive physical blocks](keeping-a-common-parity-library-under-all-concatenations.md)
