# Short hooks in a uniform partition

The goal is to apply the [deterministic shape test](PROOF.md). Use $`M=\lfloor\sqrt n\rfloor`$, let $`H`$ be the largest hook length, and let $`m_d`$ count hooks of length $`d`$.

**Lemma.** There is an absolute $`a\gt0`$ such that for each fixed $`\eta\gt0`$, except on a set of probability at most $`\exp(-c_\eta\sqrt n)`$ among the uniformly distributed partitions of $`n`$, one has

```math
 H\le\eta n,\qquad m_d\ge aM\quad(1\le d\le M).
```

Here and below $`c_\eta\gt0`$ and the assertion is for sufficiently large $`n`$. No random tableau is needed for this step.

## Encoding

Index sites by the half-integers $`\mathbb Z+\tfrac12`$. For a partition $`\lambda`$, mark as occupied the sites

```math
 x_i=\lambda_i-i+\tfrac12,\qquad i\ge1.
```

All other sites are vacant. In fact they are $`y_j=j-\lambda'_j-\tfrac12`$ for $`j\ge1`$, where $`\lambda'`$ is the conjugate partition. To check this, the empty partition occupies the negative sites. Adding an outer corner $`(i,j)`$ interchanges the adjacent sites $`x_i,y_j`$ in these two lists, moving the particle one step to the right. This proves the description by induction. Moreover

```math
 x_i-y_j=\lambda_i-j+\lambda'_j-i+1
```

is the hook length when $`(i,j)`$ is a cell and is strictly negative otherwise. Thus $`m_d`$ counts the occupied sites $`x`$ for which $`x-d`$ is vacant.

A configuration with finitely many deviations from the empty partition has charge equal to the number of particles on positive sites minus the number of vacancies on negative sites. It has energy equal to the sum of the absolute positions of these deviations. The configurations of charge zero are exactly the partitions. Indeed, listing the occupied sites in decreasing order, eventually $`x_i=-i+\tfrac12`$ when the charge is zero. The integers $`x_i+i-\tfrac12`$ then form a weakly decreasing, eventually zero sequence. The energy equals the size of the partition, since each adjacent move adding a cell increases the energy by one, including a move across zero.

## Conditioning

Put $`s=\pi/\sqrt{6n}`$. Take independent sites with occupation probabilities $`1/(1+e^{sx})`$ at site $`x`$. The sum of the probabilities of deviations is finite, so there are almost surely only finitely many. Each configuration of energy $`E`$ has probability $`e^{-sE}/Z`$, where

```math
 Z=\prod_{j\ge0}(1+e^{-s(j+1/2)})^2.
```

Consequently, conditioning on charge zero and energy $`n`$ gives the uniform distribution on partitions of $`n`$. This costs at most a polynomial factor in probability. Indeed, by comparison with the integral of a decreasing function,

```math
 \log Z=\frac2s\int_0^\infty\log(1+e^{-u})\,du+O(1)
       =\frac{\pi^2}{6s}+O(1).
```

In the integral, integrating the logarithm series termwise gives $`\sum_{\ell\ge1}(-1)^{\ell-1}/\ell^2=\pi^2/12`$. By the [Hardy–Ramanujan asymptotic](https://dlmf.nist.gov/27.14.E8),

```math
 p(n)\sim\frac{\exp(\pi\sqrt{2n/3})}{4\sqrt3\,n},
 \qquad
 \Pr(\text{charge }0,\ E=n)=p(n)e^{-sn}/Z\asymp n^{-1}.
```

## Events before conditioning

If there is no deviation beyond absolute position $`\eta n/2`$, every occupied site is at most $`\eta n/2`$ and every vacant site is at least $`-\eta n/2`$. The maximum positive difference is at most $`\eta n`$. The union bound on deviations outside this interval is $`O(\sqrt n\,e^{-s\eta n/2})`$ by geometric summation.

Fix $`1\le d\le M`$. Consider the $`M`$ pairs $`(x-d,x)`$ for $`x=\tfrac12,\tfrac32,\ldots,M-\tfrac12`$. They form a union of disjoint paths, since they are edges of step $`d`$ along the line. Taking alternate edges in each path supplies at least $`M/2`$ pairs with disjoint sites. On all sites used, both occupation and vacancy have probability at least $`b=(1+e^{\pi/\sqrt6})^{-1}`$. For the chosen pairs the events “left vacant and right occupied” are independent, each of probability at least $`b^2`$. Their count has mean at least $`b^2M/2`$, so a Chernoff bound gives probability at most $`\exp(-b^2M/16)`$ of a count below $`b^2M/4`$.

Take $`a=b^2/4`$. Union over $`d`$, then divide the two error bounds by the conditioning probability. Polynomial factors are absorbed by decreasing $`c_\eta`$. This proves the lemma.
