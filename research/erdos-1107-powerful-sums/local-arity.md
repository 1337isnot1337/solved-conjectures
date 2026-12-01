# How few variables can already give local universality?

**Partial theorem and limitation.** Fix $r\ge3$ and set $s=\lceil\log_2 r\rceil+3$. There exist positive $r$-full coefficients $c_i=b_i^{r+1}$ for which the single degree-$`r`$ form

```math
F(x_1,\ldots,x_s)=\sum_{i=1}^s c_i x_i^r
```

represents every $p$-adic integer at every prime. Each target has a solution with at least one unit coordinate with unit coefficient. For $r=2^e$, $e\ge2$, the minimum arity among locally universal diagonal forms with positive $r$-full coefficients is **exactly $e+3$**.

For $s<r$, positive tuples of this form produce at most $O_r(X^{s/r})$ distinct integers up to $X$. Nevertheless, the form has $\gg_r q^{s-1}$ solutions in every target class modulo every $q$. Thus even uniformly large local counts for a fixed homogeneous form of exactly the target degree can coexist with global density zero. Yu's sparse congruence-covering examples instead use fixed mixed exponents, which can be taken very large. [Yu](https://doi.org/10.5281/zenodo.24701292) · [Uniform local counting argument](uniform-count.md)

### Choosing weights modulo an odd prime power

Put $e_p=v_p(r)$ and $m=p^{e_p+1}$ at an odd prime $p$. Write $d=\gcd(r,p-1)$. Choose one unit $`r`$th power modulo $m$ lifting each nonzero $`r`$th power modulo $p$, and adjoin zero to form a set $U$. Its elements are pairwise distinct modulo $p$. In particular, each difference of distinct elements is a unit modulo $m$. Its size $h=1+(p-1)/d$ satisfies $m\le rh$, since $d p^{e_p}$ divides $r$.

We seek unit weights $u_1,\ldots,u_s$ such that every class is a sum of $u_i y_i$ with $y_i\in U$ and at least one unit $y_i$. Choose the representative 1 in $U$ over the residue 1. If $m<2^s$, use weights $1,2,4,\ldots,2^{s-1}$ and binary expansions of the integers from 1 through $m$, using $m$ for the zero class.

Suppose $m\ge2^s$. Then $m\ge8r$, so $h\ge8$ and $p\ge 8$: indeed $p^{e_p}$ divides $r$ and $m/r\le p$. In particular $p\ge11$. Put $l=\lfloor s/2\rfloor$. We have

```math
h^{l-1}\ge 8^{\lceil\log_2 r\rceil/2}\ge r^{3/2},
\qquad h^l\ge2m\quad(r\ge4).
```

The first inequality uses $l-1=\lfloor(\lceil\log_2 r\rceil+1)/2\rfloor$. For $r=3$, $l=2$ and $h\ge8>2r$, so the last conclusion also holds.

Pick $l$ weights independently and uniformly from the units modulo $m$. Distinct vectors in $U^l$ differ by a unit in at least one coordinate. Once all the other weights are fixed, at most one choice in that coordinate makes their two weighted sums equal. The expected number of ordered collisions, including the diagonal, is at most

```math
h^l+\frac{h^{2l}}{\phi(m)} .
```

Choose weights attaining this bound or better. Cauchy–Schwarz gives the following size bound for their weighted sumset $S$:

```math
|S|\ge \frac{m}{m/h^l+p/(p-1)}\ge\frac{5m}{8}.
```

Use a second block with the same weights. Every $a$ lies in $S+S$ since $|S\cap(a-S)|\ge m/4$. For $a=0$ we can choose a nonzero element of the intersection, so the tuple uses a unit term in that case too. Any leftover coordinate can be set to zero.

### The prime 2 and simultaneous coefficients

For odd $r$, every odd 2-adic unit is an $`r`$th power, and two weights equal to 1 suffice for residues modulo 2 with a unit term, including $1+1$ for zero. Lift by adjusting one odd coordinate. For even $r$ use $m=2^{v_2(r)+2}$. Take the odd weights $1,1,3,5,11,\ldots$ from the [fixed form construction](local-form.md). After $j$ terms their subset sums fill $[0,A_j]$, where $A_j=\lfloor 2^{j+1}/3\rfloor$. This follows by induction from taking the largest odd next weight at most $A_j+1$. At $j=s$ the interval contains $[1,m]$. Each nonempty subset gives a unit coordinate.

At every prime up to $B=(2r)^6$, impose $b_i\equiv u_i$ modulo its prescribed modulus by CRT, choosing each $b_i$ coprime to the preceding ones. All prescribed residues are units. Multiplying a variable by $b_i^{-1}$ converts the term $b_i^{r+1}x_i^r$ into $b_i$ times an $`r`$th power. Errors divisible by the prescribed prime power can be corrected by scaling the chosen unit coordinate, using the principal-unit power maps in the [local proof](local-form.md). At 2 for odd $r$ use the full unit group as above.

At each prime $p>B$ at most one coefficient vanishes. Take any three unit coefficients and set the remaining variables to zero. Orthogonality and the complete Gauss-sum bound give at least $p^2-(r-1)^3p^{3/2}>1$ solutions modulo $p$, uniformly in the target. A nonzero solution lifts. This completes the construction. For large primes dividing no coefficient one can instead count using all $s\ge5$ variables. The resulting relative deficit $O_r(p^{1-s/2})$ is summable, so the [multiplication argument](uniform-count.md) gives the stated uniform lower count.

### Sharp obstruction at powers of two

Let $r=2^e$ with $e\ge2$ and put $m=2^{e+2}$. An even input has $`r`$th power zero modulo $m$, and an odd input has $`r`$th power one modulo $m$ by the exponent of the unit group. An $r$-full coefficient is either odd or zero modulo $m$, since $r\ge e+2$. Thus $s$ variables can give at most $2^s$ subset sums. If $s=e+2$ were sufficient, every residue would occur exactly once. For a primitive $`m`$th root of unity $z$ this would imply

```math
\prod_{i=1}^s (1+z^{c_i}) = \sum_{j=0}^{m-1} z^j =0 .
```

One coefficient must therefore be congruent to $m/2$ modulo $m$. Such a coefficient is neither odd nor zero modulo $m$, a contradiction. This excludes every arity below $e+3$, which the construction attains.
