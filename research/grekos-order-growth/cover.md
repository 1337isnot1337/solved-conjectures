# A cyclic covering with a bound on repetitions

Fix positive integers $`t,h`$ with $`7t\le h\le 7t^2+6t`$. Write

```math
d=5t,\qquad w=h-5t,\qquad v=h-2t,\qquad M=7t^2+4t.
```

Then $`w\ge 2t`$ and $`5t\le v\le M`$. For a sufficiently large prime $`q`$ put

```math
L=\left\lceil q/v\right\rceil+2,\qquad I_q=\{0,1,\ldots,L\},\qquad
B_q=\left\lfloor -7tq/M\right\rfloor\bmod q.
```

We use least nonnegative residues. The following properties hold in the cyclic group modulo $`q`$.

* $`vI_q`$ covers the group, while $`(v-1)I_q`$ misses $`-1`$.
* $`B_q\notin I_q`$.
* Every residue has a representation by $`d`$ terms consisting of $`j`$ copies of $`B_q`$ and $`d-j`$ terms from $`I_q`$, for some $`0\le j\le 2t`$.

The first assertion follows from $`vL\ge q`$ and $`(v-1)L\lt q-1`$ for large $`q`$. For the second, $`B_q/q`$ tends to $`1-7t/M\ge 4/11`$, whereas $`L/q`$ tends to $`1/v\le 1/5`$.

## A small integer calculation

Every $`k\in\{0,\ldots,M-1\}`$ is congruent to $`i-7tj`$ modulo $`M`$ for some nonnegative pair $`(i,j)`$ with

```math
j\le 2t,\qquad i+j\le 5t-1.
```

Start with $`(k,0)`$ and subtract any of the vectors

```math
(4t,-t),\qquad(-t,2t+1),\qquad(3t,t+1)
```

that leave both coordinates nonnegative. Their images under $`(i,j)\mapsto i-7tj`$ are $`M,-2M,-M`$, respectively. Each subtraction strictly decreases the sum of coordinates. At termination $`i\lt 4t`$ and $`j\le 2t`$, and either $`i\lt 3t`$ or $`j\le t`$. In both cases the required inequalities hold.

## Transfer to arbitrarily large primes

Given $`0\le r\lt q`$, write $`Mr/q=k+\theta`$ with $`k`$ integral and $`0\le\theta\lt 1`$. Use the preceding pair for $`k`$ and write

```math
\varepsilon=-7tq/M-\left\lfloor -7tq/M\right\rfloor\in[0,1).
```

Then $`r-jB_q`$ differs by an integer multiple of $`q`$ from

```math
s=(i+\theta)q/M+j\varepsilon.
```

In particular $`s`$ is an integer. Since $`i+\theta\le d-j`$, $`v\le M`$ and $`j\le 2t\le d-j`$,

```math
0\le s\le(d-j)q/M+j\le (d-j)L.
```

Every integer in this last interval is a sum of exactly $`d-j`$ integers between zero and $`L`$. This proves the third property. In the [construction](construction.md) the bound $`j\le 2t`$ ensures that at least $`v`$ of the $`h`$ positions remain free to handle the other primes.
