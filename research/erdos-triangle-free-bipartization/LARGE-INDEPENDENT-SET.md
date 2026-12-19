# An independent set of at least half the weight suffices

**Theorem.** Let $G$ be a triangle-free graph with nonnegative vertex weights totalling $M$. If an independent set weighs at least $M/2$, then some bipartition misses edges of total weight at most $M^2/25$, charging each edge the product of its endpoint weights.

In particular, for $N$ ordinary vertices, this gives the Erdős bound of $`\lfloor N^2/25\rfloor`$ deletions whenever at least half the vertices form an independent set. It also applies if a vertex has degree at least $N/2$, since its neighbourhood is independent. There is no restriction on the chromatic number of the complement of the independent set. The full [Erdős problem](https://www.erdosproblems.com/23) remains open.

[Certificate](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/erdos-triangle-free-bipartization/large_independent_set.json) · [Checker](check_large.py) · [Source and audit record](INDEPENDENCE-AUDIT.md)

## Why there is a parameter at the boundary

The case $M=0$ is immediate. Otherwise normalize to $M=1$. Suppose the conclusion fails. Maximize the minimum unordered loss $\beta$ on this fixed graph over all weights for which *some* independent set has mass at least $1/2$. This domain is compact since the graph is finite. Drop zero masses. As in the [independence cap](INDEPENDENCE.md), scale adjacency by $`1/(25\beta)`$ to get a kernel $W$, with ordered loss $m=2/25$ at the optimum and ordered density at most $8/25$. Only the original hypothesis $`\beta\gt 1/25`$ is needed for the density bound.

A largest independent set $A$ has mass exactly $1/2$. Indeed, a strictly larger set would allow every small weight perturbation on the support. The unconstrained first variation would then give an optimum-cut law with expected same-side degree $m$ at every vertex. Its expected unordered loss incident to $A$ would exceed $m/2$.

Put $`D=V\setminus A`$. There is a probability law on optimal cuts giving expected same-side degrees
```math
 u\ \text{on }A,\qquad v=2m-u\ \text{on }D,\qquad 0\le u\le m. \tag{1}
```
In fact, project the gradients of the active cut costs onto the subspace of vectors with coordinate sum zero. Let $b$ be the projection of the indicator of $A$. Their convex hull meets the ray $`\{-t b:t\ge0\}`$. Otherwise strict separation of the compact hull and the closed ray gives a direction of coordinate sum zero, with nonnegative sum on $A$ and strictly positive inner product with each active gradient. A small step preserves nonnegativity and keeps $A$ of mass at least one half, while increasing all the active costs. This contradicts maximality. Intersection with the ray gives a convex combination with its common value on $A$ at most its common value on $D$. After scaling, the two values have mean $m$, proving (1).

Use the same five draws and labels as in the [marked-set argument](INDEPENDENCE.md#five-independent-draws). In particular $F_{ij}$ records a sampled edge missed **inside** $D$. Its unconditional expectation now equals $m-u$, since missed edges incident to $A$ have expected unordered cost $u/2$. This remains the expectation on a fresh pair given any unsigned information on the roots.

## Changes to the tests

Apply the tests of the [independence cap](INDEPENDENCE.md) with the following changes. The quantities $u,v,m$ are in units of actual mass. Each listed inequality has nonnegative conditional expectation.

- Replace `al` and `ah` by the equality `mass`, with test $I_4-1/2$ with four fully labelled roots, fixing index zero in root permutations.
- Use $F_{34}+u-m$ for the equality `stat`, with three roots and signs hidden.
- In `min` use $E_{i4}-2u$ for a root in $A$ and $E_{i4}-2v$ for a root in $D$. Indeed a single-vertex switch still gives the optimum-cut degree bound. The degree upper bound in `max` still holds since $A$ is largest.
- The conditions `mono`, `side`, `high` and `core` are unchanged.

The upper estimate on the zero parts of a cut now requires care. They need not have half their mass in an independent set. Use [Balogh, Clemen and Lidický, Theorem 2(a)](https://arxiv.org/pdf/2103.14179#page=2), the general bound $2/47$ on unordered loss. The same rational blow-up argument transfers it to arbitrary product weights, and scaling adjacency down preserves the bound. In the ordered test for a cut, use
```math
  \begin{cases}
   E_{xy}(1+s_xs_y)-2m,& (s_x,s_y)\ne(0,0),
   \\ 8/47-2m,&(s_x,s_y)=(0,0).
  \end{cases} \tag{2}
```
This follows by the same randomized reversal as before. A residual mass $z$ contributes at most $4z^2/47$ to the ordered cost, and the test takes twice that cost.

## Two more tests from the optimal cuts

First fix a root $x$ in $D$ and hide its sign. The expected same-side degree coming from $D$ is between $v-d_A(x)$ and $v$, where $d_A$ denotes scaled degree into $A$. Indeed the full expectation is $v$ by (1) and the remaining contribution is between zero and $d_A(x)$. For root zero, use

| Tag | Test |
| --- | --- |
| `sl` | $v-F_{04}$ |
| `sh` | $F_{04}+E_{04}I_4-v$ |

Multiply each by two copies of the same function, using unsigned extensions at positions 1 and 2. Conditional on $x$, these extensions are independent of each other, of $f$ and of the test draw. Their product has expectation a square. The unsigned root code is $1$ and the extension code for position $i$ is $2E_{0i}+I_i$.

Now fix $x$ in $A$. Give $D$ the signs $f_y$ of the chosen optimal cut and write $`Y_f(x)=\int_D W(x,y)f_y`$, integrating with the vertex masses. Since $A$ is independent and flipping $x$ cannot improve the cut, its lost degree equals $`(d(x)-\lvert Y_f(x)\rvert)/2`$. Thus $`\mathbb E_f\lvert Y_f(x)\rvert=d(x)-2u`$. For $h=4/100$ Jensen's inequality gives
```math
 \mathbb E_f Y_f(x)^2-d(x)^2+4ud(x)+4h^2-8hu
 \ \ge\ 4(u-h)^2\ \ge\ 0. \tag{3}
```

The linear entry `square` uses three roots with their signs hidden, fixing index zero at $x$ under permutations. Its parameter is $100h$. The other roots give no information about $f$. Substitute $E_{03}$ for $d$, $E_{03}E_{04}$ for $d^2$ and
```math
  E_{03}E_{04}\big(2\mathbf 1_{\{c_3=c_4\}}-1\big)
```
for $Y_f(x)^2$ on the left in (3), where $c_j$ denotes the label at $j$. These are unbiased because the last two draws are independent given $x,f$ and every neighbour of $x$ lies in $D$. The test is zero when index zero is outside $A$.

## Interpolating two exact scores

Write $t=u/m$. All tests depending on the unknown $u$ are affine in $t$. Their coefficients are fixed. For tests independent of $u$, including (2), we may use coefficients times $1-t$ or $t$. These factors are nonnegative. The same rule applies to an entire square term after taking the product of its two extension functions. In particular, we do not interpolate the entries of the functions before multiplying.

Each term has a selector. A selector $-1$ means use the test with its parameter, and selectors $0,1$ mean multiply by $1-t,t$ respectively. The full score on any one state is therefore affine on the entire interval. There is no need for the sampling law to be the same at different values of $u$. For the actual law and the actual $u$ the score has nonnegative expectation. For each orbit separately, it suffices to check strict negativity of the orbit average at both endpoints.

The [data](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/erdos-triangle-free-bipartization/large_independent_set.json) use the [same encodings](INDEPENDENCE.md#reading-the-certificate), with the selector preceding each linear or cut entry and preceding the tag inside each square descriptor. The [checker](check_large.py) multiplies the scores by $470000$ for integer arithmetic and shares the state enumeration with [the first checker](check_independence.py). Run `python3 check_large.py`. With exact integers and rational averages, it reports

```text
orbits 469 labelled states 67017
largest averages -33680206808977762/3125 -33680191819511894/3125
```

Both maxima are strictly negative. This contradicts the nonnegative expectation at the actual value of $u$ and proves the theorem.
