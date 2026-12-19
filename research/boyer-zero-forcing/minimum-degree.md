# An alteration bound for the path-extremal conjecture

**Partial theorem for [issue 323](https://github.com/1337isnot1337/solved-conjectures/issues/323), 12 December 2026.** Let $`G`$ be a finite simple graph of order $`n`$. The following ranges satisfy [Boyer et al., Conjecture 2](https://arxiv.org/pdf/1801.08910#page=20), namely $`z(G;k)\le z(P_n;k)`$.

| Minimum degree at least | Sizes covered |
|---|---|
| 3 | $`10k\le n`$ |
| 4 | $`5k\le n`$ |
| 5 | $`3k\le n`$ |
| 6 | $`7k\le 3n`$ |
| 7 | All |

No regularity, spanning factor or connectivity assumption is used. For any of the first four rows the result also holds at every size if there is a nonempty fort of size at most two more than the largest integer covered by the row. A fort is a nonempty vertex set such that every vertex outside it has zero or at least two neighbors inside it.

A set of initially blue vertices with at least two white neighbors at every blue vertex cannot start a force. Call such a set safe. Its complement is a 2-dominating set. We seek at least $`f_k=\binom{n-k-1}{k}`$ nonforcing sets at each size $`0\le 2k\lt n`$, the [exact path count](README.md). For $`2k\ge n`$ the path has no nonforcing sets. The fort assertion follows because a force cannot be the first to enter a fort from a set disjoint from it. At every size beyond the indicated row, a fort $`F`$ as in the assertion gives $`\binom{n-|F|}{k}\ge f_k`$ such sets, in the range where the path count is positive.

## Counting subsets of a random larger set

Take $`1\le k\le l\le n`$ with $`2k\lt n`$. Choose a uniformly random $`l`$-set $`L`$. Remove from $`L`$ every vertex having fewer than two neighbors outside $`L`$, and denote the number removed by $`Z`$. What remains is safe, as is every subset of it. A sufficient condition for the desired bound is

```math
 \mathbb E Z \le \frac{(k+1)(l-k+1)}{n-k+1}.
 \tag{1}
```

Indeed, write $`b=\mathbb E Z`$. On the real line use the function which equals $`\binom{x}{k}`$ for $`x\ge k-1`$ and zero below. It is convex, since above the junction its polynomial is a product of nonnegative increasing linear factors divided by $`k!`$, with nonnegative second derivative, and the right derivative at the junction is positive. Every fixed $`k`$-set lies in exactly $`\binom{n-k}{l-k}`$ possible larger sets. Thus Jensen's inequality and double counting give at least

```math
 \frac{\binom nl}{\binom{n-k}{l-k}}\binom{l-b}{k}
 = \binom nk \prod_{i=0}^{k-1}\left(1-\frac{b}{l-i}\right)
```

safe $`k`$-sets. Here $`l-b\gt k-1`$ by (1). The ratio $`(l-i)/(n-i)`$ is nonincreasing, so (1) makes every factor at least $`1-(k+1)/(n-i)`$. Multiplying gives $`f_k`$ as required.

## A bound for the number removed

Assume minimum degree at least $`d`$, with $`4\le d\le7`$. Fix any $`d`$ neighbors at each vertex. Counting just those neighbors gives an upper bound on removals. For $`k\lt d`$ all $`k`$-sets are safe, so assume $`n\ge2k+1\ge2d+1`$. Write $`x=l/n`$, $`h=n-l`$ and $`(s)_d=s(s-1)\cdots(s-d+1)`$.

The probability that a fixed vertex belongs to $`L`$ and has at most one of its designated neighbors outside $`L`$ is

```math
 \frac{(l)_d}{(n)_d}\left(1+\frac{(d-1)h}{n-d}\right).
```

Indeed, the cases with zero and one designated neighbors outside have respective multipliers $`(l-d)/(n-d)`$ and $`dh/(n-d)`$ on the falling-factorial ratio. If

```math
 (n-d)\big(n+(d-1)h\big)\ \ge\ 2nl,
 \tag{2}
```

this probability is at most $`x^d(d-(d-1)x)`$. To see this, the correction from sampling without replacement satisfies

```math
 \frac{x^d(n)_d}{(l)_d}
 =\prod_{i=1}^{d-1}\left(1+\frac{ih}{n(l-i)}\right)
 \ge 1+\frac{d(d-1)h}{2nl}
 \ge \frac{1+(d-1)h/(n-d)}{1+(d-1)h/n}.
```

The last inequality is (2). This accounts for the dependence of the sampled vertices.

## Parameters for degrees four through seven

Put $`p=k/n`$ and $`l=\lfloor a k\rfloor`$. Use the following constants at $`p\le p_0`$. The last column evaluates $`g(p_0)`$ for

```math
 g(p)=a^d p^{d-2}(1-p)\big(d-(d-1)ap\big).
```

| $`d`$ | $`p_0`$ | $`a`$ | $`g(p_0)`$ |
|---|---|---|---|
| 4 | $`1/5`$ | $`4/3`$ | $`16384/50625`$ |
| 5 | $`1/3`$ | $`9/7`$ | $`33534/117649`$ |
| 6 | $`3/7`$ | $`5/4`$ | $`117703125/481890304`$ |
| 7 | $`1/2`$ | $`6/5`$ | $`74358/390625`$ |

In each row $`x\le ap\le3/5`$ and $`(1+(d-1)(1-ap_0))/2\ge 2ap_0`$. Thus $`n-d\ge n/2`$ implies (2). The function $`x^d(d-(d-1)x)`$ increases on $`[0,1]`$. Also $`g`$ increases up to $`p_0`$, since

```math
 \frac{p g'(p)}{g(p)}=d-2-\frac{p}{1-p}-\frac{(d-1)ap}{d-(d-1)ap}
```

decreases and is positive at each listed endpoint. Each last entry is less than $`a-1`$. Consequently

```math
 \mathbb E Z
 \le n(ap)^d(d-(d-1)ap)
 \le \frac{(a-1)k^2}{n-k}
 \le \frac{(k+1)(l-k+1)}{n-k+1}.
```

The rounding in the final inequality uses $`l-k+1\ge (a-1)k`$ and $`k/(n-k)\le(k+1)/(n-k+1)`$. This proves all four rows.

## Minimum degree three

Choose three neighbors at each vertex and forbid the three triples consisting of that vertex and two of the chosen neighbors. Write $`s_i`$ for the number of $`i`$-sets avoiding all the forbidden triples. Every such set is safe. For $`j\ge2`$,

```math
 (j+1)s_{j+1}\ge(n-j)s_j-9n s_{j-2}.
```

Indeed a failed extension specifies some forbidden triple, the newly added member of the triple and an allowed $`(j-2)`$-set. These data reconstruct the extension, and overcounting failures is harmless.

We show $`s_{j+1}/s_j\ge f_{j+1}/f_j`$ for $`10(j+1)\le n`$. This holds for $`j=0,1`$ directly. For larger $`j`$, the preceding ratios give

```math
 \frac{s_{j-2}}{s_j}\le\frac{f_{j-2}}{f_j}
 \le \left(\frac{j(n-j)}{(n-2j)^2}\right)^2 .
```

Indeed $`f_{i-1}/f_i=i(n-i)/((n-2i)(n-2i+1))`$, and the displayed upper bound on a single ratio increases with $`i`$ below half the order. For $`r=j/n\le1/10`$,

```math
 \frac{9n}{j}\frac{s_{j-2}}{s_j}
 \le \frac{9r(1-r)^2}{(1-2r)^4}
 \le \frac{3645}{2048}\lt \frac{17}{9}
 \le \frac{2n-3j-2}{n-j-1}.
```

The middle function increases in this range. For the last inequality use $`2-j/(n-j-1)\ge 2-1/9`$ by $`10(j+1)\le n`$. This suffices since

```math
 n-j-(j+1)f_{j+1}/f_j
 = (j+1)\frac{2n-3j-2}{n-j-1}.
```

The extension inequality therefore proves the next ratio and positivity. Multiplication from $`s_0=f_0=1`$ proves the first row.

## Checks and scope

The [regression script](check_min_degree.py) uses exact rational arithmetic for the parameter table, compares the finite-sampling formula to direct enumeration, and checks the degree-three estimates. No finite graph census is needed for the proof. The use of sparse forbidden triples and of forts is related to [earlier low-degree work](https://github.com/FlareZ123/sniper/blob/843644d4201616e4149f3a13d91303b2f308ac50/problems/path-extremal-zero-forcing/im-results/degree-two-and-low-coefficients-agent11.md). The complement viewpoint is related to [Bujtás and Jaskó on 2-domination](https://arxiv.org/abs/1612.08301). The bounds here count sets of prescribed sizes. This is unrefereed work with no Lean verification. The unrestricted conjecture remains open.
