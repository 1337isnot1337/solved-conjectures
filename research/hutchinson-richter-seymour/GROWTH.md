# Chromatic number as a function of width and genus

For $`g\ge 6`$, $`r\ge 3`$, write $`M(g,r)`$ for the largest chromatic number of a simple triangulation of the closed orientable surface of genus g with width at least r and every degree divisible by six. Put $`x=g^{1/r}`$. Then

```math
\max\left(3,\frac{x}{320\log(2+x)}\right)
\le M(g,r)\le
\max\left(13,6(4g)^{1/\lfloor r/2\rfloor}\right).
```

In particular, uniformly in these two parameters,

```math
\log M(g,r)=\Theta\left(1+\frac{\log g}{r}\right).
```

The order estimate holds also on allowing arbitrary even degrees and even on dropping the degree condition completely. For any **fixed** chromatic number at least six, the maximum attainable width is of order $`\log g`$ as g increases, even when every degree must be divisible by six.

## Lower bound

To see the family is nonempty for every pair of parameters, begin the [hexagonal construction](README.md) directly with $`g-6`$ chained torus graphs, all cycles of length r, and attach the final six torus graphs at the initial basepoint as before. When $`g=6`$ start with a single vertex and put $`M=0`$ in the side-length formula of that construction. The same proof gives width r and degrees divisible by six. A triangle requires three colors.

Set $`k=\lfloor x/(128\log(2+x))\rfloor`$. When $`k\ge7`$, we have $`2ek\le x`$ and

```math
\lceil 16k\log(2ek)\rceil\le x/8+1\le x/4.
```

The theorem applies since $`9(x/4)^r\le g`$. For a number at least seven, its floor is at least half that number. When the floor is below seven, the fraction in the claimed lower bound is less than 7 times 128/320, hence less than three. For large x its logarithm is at least $`\log x-\log\log(2+x)-\log 256`$, while for bounded x we use $`\log 3`$.

## Upper bound

Let a simple triangulation as above have chromatic number q at least eight. Take an inclusion-minimal q-chromatic subgraph H. Its minimum degree is at least $`q-1`$, so the usual Euler bound for a simple graph drawn on the surface gives

```math
(q-1)|V(H)|\le 2|E(H)|\le 6|V(H)|-12+12g.
```

This bound also holds for noncellular drawings. Thicken the connected graph and cap all boundary components. The genus can only decrease and each boundary walk has length at least three, by simplicity and the minimum degree.

Fix a vertex of H. Let $`B_i`$ be the vertices within distance i in H, with $`b_i=|B_i|`$, and put $`t=\lfloor(r-2)/2\rfloor`$. The graph induced on $`B_t`$ is planar. Indeed a shortest-path tree on that ball gives fundamental cycles of length at most $`2t+1\lt r`$. They are null-homotopic. Lifting the tree to the universal cover of the surface therefore lifts the remaining edges to join precisely the chosen copies of their endpoints. The cover is a plane and the lifted drawing is injective since the original drawing is.

Write $`e_i`$ for the number of edges induced on $`B_i`$. For $`1\le i\le t`$, all neighbors of $`B_{i-1}`$ are in $`B_i`$. Counting the internal edges of the smaller ball twice in the degree sum gives

```math
3b_i\ge e_i\ge (q-1)b_{i-1}-e_{i-1}\ge(q-4)b_{i-1}.
```

Thus

```math
\left(\frac{q-4}{3}\right)^t\le |V(H)|\le\frac{12(g-1)}{q-7}.
```

For $`q\ge14`$ both $`q-4`$ and $`q-7`$ are at least $`q/2`$, which gives $`(q/6)^{t+1}\le4g`$ as claimed. Since $`\lfloor r/2\rfloor\ge r/3`$, taking logarithms gives the uniform upper estimate. For each fixed $`q\ge8`$ the base $`(q-4)/3`$ exceeds one, giving the asserted logarithmic upper bound on r.

## Fixed chromatic number

For any fixed integer $`q\ge6`$, the maximum possible width at chromatic number exactly q is $`\Theta_q(\log g)`$. This remains true when we impose both the divisibility by six and the constant maximum-degree bound from the construction for $`k=q`$.

The lower bound follows by choosing $`r=\lfloor \log(g/9)/\log d\rfloor`$ in the construction, which now includes $`q=6`$. For the upper bound use [Postle and Thomas, *Hyperbolic families and coloring graphs on surfaces*, Theorem 3.9](https://arxiv.org/pdf/1609.06749v2#page=15). With the same five colors available at every vertex this theorem gives a five-coloring whenever the shortest noncontractible cycle has length greater than $`\gamma(1+\log(2g))`$, since the Euler genus here is $`2g`$. It requires no parity condition. The explicit ball count above gives an elementary alternative when $`q\ge8`$.

At $`q=5`$ the same construction gives the logarithmic lower bound, but the five-color theorem gives no upper bound. The [separate argument for four colors](UPPER.md) gives a polynomial upper bound. The sharp order at five is open here.
