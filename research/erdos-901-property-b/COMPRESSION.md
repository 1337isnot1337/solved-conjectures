# Smaller vertex sets for nearly minimal obstructions to Property B

**Research draft, 25 December 2026.** This argument concerns the number of vertices needed to approximate the minimum number of edges. The asymptotic order of the minimum itself remains open here. Independent review and a priority check for the improvement are outstanding.

Let $`m(n,N)`$ be the minimum number of edges of an $`n`$-uniform hypergraph on $`N`$ vertices with no proper two-coloring. Allow isolated vertices. Put $`m=m(n)=\min_N m(n,N)`$. For $`n\ge2`$ an edge-minimal obstruction has chromatic number three. After deleting one edge, color properly with two colors, then give one vertex of that edge a third color. This connects the formulation to https://www.erdosproblems.com/901 and the question on page 610 of https://users.renyi.hu/~p_erdos/1975-34.pdf#page=2.

The construction of asieke with GPT-6.3 Astra at https://github.com/lefttosolve2/open-math-agents/pull/263101 maps vertices to random cells and extends the images of edges using rows of extra vertices. A whole row is itself an edge, so both colors occur in every row of a proper coloring. Their board has $`(r+1)n^3+n^2`$ positions and the edge bound is $`(1+1/r)m+n`$. We keep the random map. The change is to force both colors into much shorter rows using a common set of cells.

## Proposed bounds

Fix $`D>0`$ and take $`n^{-D}\le\epsilon\le1`$. Put

```math
 L=\frac{n^2 2^n}{m},\qquad
 r=\left\lceil 2\log_2(L/\epsilon)+6\right\rceil,\qquad
 r_j=r+\lceil 2\log_2 j\rceil,\qquad
 P=\sum_{j=1}^{n-1} r_j .
```

For all sufficiently large $`n`$ depending on $`D`$, the proposed compression is

```math
 m\left(n,\left\lceil 3n^2r/\epsilon\right\rceil+P\right)
 \le (1+\epsilon)m. \tag{1}
```

Here $`1\le L\le2n^2`$, as justified below, so $`P=O_D(n\log n)`$. In particular the number of vertices in (1) is $`O_D(n^2\log n/\epsilon)`$, including when $`\epsilon=1/n`$. One can replace $`L`$ by its upper bound throughout the choice of row sizes if a board independent of $`m`$ is wanted.

For $`\epsilon=1`$ in the definitions of $`r,P`$ and any integer $`q\ge n^2`$ the second estimate is

```math
 m(n,q+P)\le 2\exp\left(\frac{0.58 n^2(r+4)}{q}\right)m. \tag{2}
```

As $`r=O(\log n)`$, taking $`q=\lceil C_\eta n^2\rceil`$ for a sufficiently large constant gives at most $`n^\eta m`$ edges for each fixed $`\eta>0`$. This permits a small polynomial loss at quadratic size. It leaves open a bounded loss on a quadratic number of vertices for arbitrary $`m(n)`$.

## Forcing the colors in the rows

Use $`q\ge n^2`$ cells and choose a fixed subset $`W`$ of $`w=\lfloor n^2/2\rfloor`$ of them. The additional rows $`R_j`$, of sizes $`r_j`$, are disjoint from the cells and each other. First we record a sampling estimate. Uniformly for $`0\le k\le n`$ and $`a=1/2+O_D((\log n)/n)`$,

```math
 \frac{\binom{\lceil aw\rceil}{k}}{\binom{w}{k}}
 \ge a^k\prod_{i=0}^{k-1}
 \left(1-\frac{i(1-a)}{a(w-i)}\right)
 \ge a^k\exp(-1-o(1)).
```

The sum of the subtracted fractions is at most $`1+o(1)`$ and the sum of their squares is $`O(1/n)`$. The same estimate holds for $`\lfloor w/2\rfloor`$ by taking $`a=\lfloor w/2\rfloor/w`$. Thus in any two-coloring a uniform $`n`$-subset is monochromatic with probability at least $`2^{-n}/3`$ for large $`n`$, by sampling the larger class alone. Taking $`\lfloor3w2^n\ln 2\rfloor+1`$ independent samples leaves fewer than one proper coloring in expectation. This gives $`m\le n^2 2^n`$ for large $`n`$. A uniform random coloring of any hypergraph gives $`m\ge 2^{n-1}`$ by the union bound. These facts justify the range of $`L`$ and ensure $`r_j\le n/2`$ for large $`n`$.

Set $`\delta=\ln(6L/\epsilon)/(2n)`$. Call a coloring of $`W`$ unbalanced if some color has at least $`\lceil(1/2+\delta)w\rceil`$ vertices. Otherwise each color has at least $`\lceil(1/2-\delta)w\rceil`$ vertices. Since $`n\delta^2=o(1)`$, the preceding estimate gives the following two lower bounds for the sampling probabilities.

* In an unbalanced coloring a uniform $`n`$-set lies in the larger color class with probability at least $`p_+=2^{-n}e^{2\delta n}/3`$.
* For either specified color in a balanced coloring a uniform $`(n-r_j)`$-set lies in it with probability at least $`p_j=2^{-(n-r_j)}e^{-2\delta n}/3`$.

Take $`\lfloor w\ln 2/p_+\rfloor+1`$ independent $`n`$-sets. Each unbalanced coloring survives with probability less than $`2^{-w}`$. Some family $`\mathcal B`$ therefore rules out all unbalanced colorings. In the same way, $`\lfloor(w+1)\ln 2/p_j\rfloor+1`$ samples give a family $`\mathcal A_j`$ of $`(n-r_j)`$-sets containing an all-red and an all-blue member in every balanced coloring. The extra factor two in the union bound accounts for specifying the color.

Use as edges all of $`\mathcal B`$ and all sets $`R_j\cup A`$ with $`A\in\mathcal A_j`$. Every proper coloring must now use both colors on every row. For sufficiently large $`n`$ the sizes including the integer roundings satisfy

```math
 \begin{aligned}
 |\mathcal B|&\le 2n^2 2^n e^{-2\delta n}=\epsilon m/3,
 \\ \sum_j|\mathcal A_j|
 &\le 2n^2 2^n e^{2\delta n}2^{-r}\sum_{j\ge1}j^{-2}
 \\ &\le \frac{12}{64}\frac{\pi^2}{6}\epsilon m\lt\epsilon m/3.
 \end{aligned}
```

## Images of the edges

Choose a minimum obstruction $`H`$. Map each vertex independently to a uniform cell. If an edge has image $`S`$ with $`d=n-|S|`$, include all extensions of $`S`$ obtained by taking one vertex from each of the first $`d`$ rows. This costs at most $`a_d=\prod_{j=1}^d r_j`$ edges, where $`a_0=1`$. A proper coloring would pull back to a coloring of $`H`$ having a monochromatic edge. Its image could be extended with vertices of that color from the rows. This is impossible.

For a fixed edge expose its vertices in order. Conditional on any past, vertex $`i`$ collides with an earlier cell with probability at most $`(i-1)/q`$. For any specified set of collision times multiply these bounds by successive conditioning. Summing over sets of size $`k`$ gives

```math
 \Pr(d\ge k)\le\frac{\lambda^k}{k!},\qquad
 \lambda=\binom n2/q,\qquad
 \mathbb E a_d\le 1+\sum_{k=1}^{n-1} a_k\frac{\lambda^k}{k!}.
```

For (1) use $`r_j\le jr`$. Then $`\lambda r\lt\epsilon/6`$ and the series after the initial one is at most $`(\epsilon/6)/(1-\epsilon/6)\le\epsilon/5`$. Add the two families of forcing edges. Some map has at most the expected total cost.

For (2) put $`A=r+4`$. For every integer $`j\ge1`$, $`\lceil2\log_2 j\rceil\le4+j/2`$, by maximizing $`2\log_2 x-x/2`$ for real $`x>0`$. Since $`\lambda\le1/2`$,

```math
 a_k\frac{\lambda^k}{k!}
 \le \prod_{j=1}^k\left(\frac{\lambda A}{j}+\frac14\right)
 =4^{-k}\binom{4\lambda A+k}{k}.
```

The binomial series bounds the expectation by $`(4/3)^{4\lambda A+1}`$. Use $`2\ln(4/3)\lt0.58`$ and add at most $`2m/3`$ forcing edges. This proves the proposed bound.

## Limits of the argument

For an integer $`v\ge2n`$ put $`v'=2\lceil v/2\rceil`$. In a uniformly chosen coloring with $`\lfloor v/2\rfloor`$ red vertices the probability that a fixed edge is monochromatic is

```math
 p=\frac{\binom{\lfloor v/2\rfloor}{n}+\binom{\lceil v/2\rceil}{n}}{\binom vn}
 =2^{1-n}\prod_{i=0}^{n-1}\left(1-\frac{i}{v'-i}\right).
```

For odd $`v`$ the middle expression equals its value at $`v+1`$ by the adjacent binomial identities. Both color classes matter here. The union bound gives $`m(n,v)\ge1/p\ge 2^{n-1}\exp(n(n-1)/(2v'))`$. Thus even a constant-factor compression must have $`v'\ge n(n-1)/(4\ln n+O(1))`$ by the upper bound on $`m`$.

There is also a limitation on first-moment arguments with independent edges. Write $`p_i(C)`$ for the chance that edge $`i`$ is monochromatic in the balanced coloring $`C`$, and $`Z`$ for the number of surviving balanced colorings. The mean of $`p_i(C)`$ over $`C`$ is always $`p`$. For $`M`$ independent identically distributed edges, convexity of $`(1-x)^M`$ gives

```math
 \mathbb E Z\ge\binom v{\lfloor v/2\rfloor}(1-p)^M .
```

For independent edges with different laws suppose $`e_i=\max_C p_i(C)\lt1`$. Concavity bounds $`\ln(1-x)`$ below by its chord on $`[0,e_i]`$. Jensen's inequality applied to the exponential then gives

```math
 \mathbb E Z\ge\binom v{\lfloor v/2\rfloor}
 \exp\left(-p\sum_i \frac{-\ln(1-e_i)}{e_i}\right).
```

These are bounds on an expectation. They do not rule out special deterministic constructions.

Finally, suppose a separate $`n`$-uniform gadget with $`g`$ edges forces a designated row of size $`s\ge2`$ to contain both colors. Take an obstruction with $`m(s)`$ edges and substitute each edge for the row in a copy of the gadget, keeping the other vertices disjoint from the obstruction. The resulting family has no proper coloring, hence $`g\,m(s)\ge m(n)`$. This explains the difficulty in making the rows very short at low cost.

**Record.** Gemini Neon proposed the compression and the independent-edge estimates in separate runs. OpenAI Codex prepared the argument for Cinna Davis, restricted the error range to its uniform regime, used a positive majorant in the binomial series, and corrected the odd-board calculation using the second run. Only the displayed part of the independent-edge argument survived interruption. No general upper or lower bound on the order of $`m(n)`$ is claimed. The tracking issue is https://github.com/1337isnot1337/solved-conjectures/issues/1607.
