# Dense families of admissible tuples avoiding a given set of differences

OpenAI Codex and Cinna Davis, 26 December 2026

Every prescribed set of fewer than one sixth of the available distances, with a fixed proportional margin, misses all cross-differences in many admissible four-part tuples.

Fix $`0\lt \eta\lt 1`$ and a positive multiple $`K`$ of 4. Let $`D\subset[1,L]\cap\mathbb Z`$ have at most $`(1-\eta)L/6`$ elements. For all sufficiently large $`L`$ there are $`\gg_{\eta,K}L^K`$ ordered tuples of $`K`$ distinct integers in $`[1,L]`$, partitioned in coordinate order into four equal parts, with the following two properties.

1. Their union is admissible, meaning it avoids at least one residue class for every prime.
2. Every absolute difference between entries in distinct parts lies outside $`D`$.

Their singular series is bounded below by a positive constant depending only on $`K`$. The constant $`1/6`$ in the threshold cannot be increased. The multiples of 6 meet a cross-difference in every admissible four-part tuple, because one representative per part can occupy at most two classes modulo 6.

Li and Ma prove a related lower Banach density result in Lemma 7.1 at <https://arxiv.org/pdf/2612.31565#page=13>. They can use a succession of increasingly long intervals in their construction. Here every distance must fit inside one prescribed interval. We first count small configurations with all their distances allowed. After applying the graph removal lemma, we use the sampling argument from Li and Ma to obtain many admissible tuples.

## 1. A finite counting lemma

Fix $`0\lt \eta\lt 1`$. Suppose that $`D`$ is a set of at most $`(1-\eta)L/6`$ integers in $`[1,L]`$. For large $`L`$ there are $`\gg_\eta L^3`$ triples

```math
0\lt d_2\lt d_3\lt d_4\le(1-\eta/8)L
```

such that, putting $`d_1=0`$, all positive differences of the $`d_i`$ lie outside $`D`$, all $`d_i`$ are even, and they occupy at most two classes modulo 3.

To prove this take $`N=\lfloor(1-\eta/4)L/6\rfloor`$. Write $`D_i`$ for the members of $`D`$ in $`[1,6N]`$ congruent to $`i`$ modulo 6 for $`i=0,2,4`$, and write $`a_i=|D_i|`$. For sufficiently large $`L`$ we have

```math
a_0+a_2+a_4\le(1-\eta/2)N.
```

Call a distance allowed if outside $`D`$ and let $`r=\lfloor\eta N/100\rfloor`$.

If $`3a_0\le(1-\eta/2)N`$, start with 0 and append three increasing multiples of 6 up to $`6N`$, each time choosing one of the first $`r`$ legal extensions. Here legal means all new positive differences are allowed. Such $`r`$ choices always exist. Otherwise, with $`j\le3`$ points already chosen, all but at most $`jr`$ of the $`N`$ positive multiples of 6 would be covered by the $`j`$ translates of $`D_0`$ by the chosen points. Indeed in the intervals ending at each successive chosen point at most $`r`$ legal multiples were passed or selected, and in the final interval fewer than $`r`$ remain. This contradicts $`ja_0+jr\lt N`$. Hence there are at least $`r^3`$ triples, as desired.

Otherwise $`\min(a_2,a_4)\le(1-\eta/2)N/3`$. Among the three even classes take the one whose $`r`$-th allowed distance comes first. Such a class exists by the cardinality bound. For any of its first $`r`$ allowed distances $`t`$, every even class $`i`$ has at least $`t/6-r-1`$ members of $`D_i`$ up to $`t`$.

If $`t`$ has class $`i=2`$ or $`4`$, look for a multiple $`u`$ of 6 with $`t\lt u\le6N-t`$ to form

```math
0,\quad t,\quad u,\quad u+t .
```

There are at least $`N-2t/6-2`$ choices before exclusions. Forbid $`u\in D_0`$, $`u+t\in D_i`$ or $`u-t\in D_{6-i}`$. The first two distances exceed $`t`$, so at most

```math
a_0+a_i+a_{6-i}-2(t/6-r-1)
```

choices are lost. At least $`\eta N/3`$ remain for large $`N`$.

If $`t`$ is a multiple of 6, take $`i\in\{2,4\}`$ minimizing $`a_i`$. Again take $`t\lt u\le6N-t`$, now in class $`i`$. For the same four points exclude $`u-t,u,u+t`$ in $`D_i`$. At most $`3a_i-2(t/6-r-1)`$ choices are lost out of at least $`N-2t/6-2`$. Again at least $`\eta N/3`$ remain. In both cases all four points occupy at most two classes modulo 6, and we have $`\gg_\eta L^2`$ distinct parallelograms anchored at zero.

To pass from these parallelograms to arbitrary four-tuples, use the ordinary graph removal lemma for $`K_4`$ (see Fox, <https://annals.math.princeton.edu/2011/174-1/p17>). Form the graph on integers up to $`(1-\eta/8)L`$ congruent to 1 or 5 modulo 6, joining pairs at allowed distance. Each parallelogram has $`\gg_\eta L`$ translates in this graph, since the two classes can be shifted to 1 and 5 and the available translation interval has length at least $`\eta L/8`$. Thus the graph contains $`\gg_\eta L^3`$ translated parallelograms which are cliques. A fixed edge is in $`O(L)`$ such parallelograms, because fixing its two roles leaves only one free integer. Removing all cliques requires $`\gg_\eta L^2`$ edge deletions. The removal lemma gives $`\gg_\eta L^4`$ cliques, giving $`\gg_\eta L^3`$ difference triples on subtracting the minimum. This proves the lemma.

## 2. Passing to many admissible tuples

Let $`V`$ be the vertex set of the graph above, so $`|V|\asymp_\eta L`$. Put

```math
B=\prod_{5\le p\le K,\ p\ \mathrm{prime}}p,\qquad b=K/4,\qquad s=bB.
```

Take four independent uniform vertices, one per part. The probability that they form a clique is at least some $`\rho=\rho(\eta)>0`$. Now replace each coordinate in turn by $`s`$ independent uniform samples. Require that every choice of one sample per part forms a clique. In one replacement, conditional on all the other coordinates, a previous probability $`z`$ becomes $`z^s`$. Jensen's inequality at each step gives probability at least $`\rho^{s^4}`$ after all four replacements. Repetitions have probability $`O_s(1/|V|)`$, so there are $`\gg_{\eta,K}L^{4s}`$ successful arrays with all entries distinct.

Within each part of an array take $`b`$ entries congruent to one another modulo $`B`$. Such a choice exists by the pigeonhole principle. The resulting $`K`$ entries occupy one class modulo 2, at most two classes modulo 3 and at most four classes modulo each prime between 5 and $`K`$. At larger primes admissibility is automatic. All required cross-differences are allowed. Each output tuple can arise from at most $`\binom{s}{b}^4 |V|^{4s-K}`$ arrays by retaining selected entries in sample order, proving the asserted count.

For the singular series, let $`\nu_p`$ be the number of classes occupied by the tuple modulo $`p`$. The local factor $`(1-\nu_p/p)(1-1/p)^{-K}`$ is bounded below by $`1/p`$ for the finitely many primes $`p\le K`$. For $`p>K`$ it is at least $`(1-K/p)(1-1/p)^{-K}>0`$. The product of these latter lower bounds is positive, since they are $`1+O_K(p^{-2})`$. This proves the uniform lower bound.
