# Most persistent contacts have a short common direction

Let $Z\ge2$, let $s=r+1$ with $r\ge3$, and define the height of a vector of nonzero integers by $`\mathop{\mathrm{ht}}(H)=\max_i |H_i|/\gcd_i |H_i|`$. For the integer frequencies admitting a [minimal exact radical relation](persistent-contacts.md), the following upper bound counts those with $`\mathop{\mathrm{ht}}(H)>B`$, $1\le B\le Z$, even without global primitivity:

```math
\ll_r Z^{1+r/2}\left(B^{-(k-1)/r}
      + Z^{-1/2+1/r}\log(2Z)\right),\qquad
k=\left\lfloor\frac{r+1}{2}\right\rfloor .
```

The same estimate with $B=1$ bounds the total, including height one, after increasing its constant. In particular the count of all primitive exceptional vectors is $\asymp_r Z^{1+r/2}$ by the lower construction in the earlier note. For any fixed positive power $B$ of $Z$, the remaining vectors have a power saving. This describes the frequencies that matter when summing over common scalar multiples of the first coordinates.

### Separating the square classes

Use $a=r+1$, $d=2r$ and let $S$ be the primes dividing $d$. Write $g=\gcd_i|H_i|$. The common valuation condition away from $S$ gives $|H_i|=g c_i x_i^r$, where $c_i$ is supported on $S$ with every exponent less than $r$, and $\gcd_i x_i=1$. Indeed, outside $S$ the least of the valuations of the normalized coordinates is zero, and all the others are equal to it modulo $r$. Let $X\le\max_i x_i<2X$ be a dyadic range. There are $O_r(X^s)$ choices of the $x_i$ and $O_r(Z/X^r)$ choices of $g$. The latter range is empty for $X>Z^{1/r}$. Large height forces $X\gg_r B^{1/r}$ since the $c_i$ are bounded.

The squarefree parts of $x_i^a |L_i|$ coincide outside $S$. Write these squarefree parts as $e f_i$, with $e$ squarefree and prime to $S$ and $f_i$ squarefree and supported on $S$. For fixed $x_i,f_i,e$ put

```math
l_i=\mathop{\mathrm{sf}}(x_i^a e f_i),\qquad
|L_i|=l_i y_i^2,\qquad k_i^2=x_i^a l_i/(e f_i).
```

Here $`\mathop{\mathrm{sf}}`$ keeps the primes of odd valuation. For any prime with $v=v_p(x_i)$ and $`t=v_p(ef_i)\in\{0,1\}`$ the valuation of $k_i$ is $\lfloor(av+1-t)/2\rfloor$. Thus $k_i$ is an integer, $k_i\ge x_i^k$, and $\gcd_i k_i=1$.

After removing a common radical factor, a relation among the chosen roots reads $\sum_i\beta_i k_i y_i=0$. The $\beta_i$ belong to a fixed finite list, since they consist of choices of a $d$-th root of $\pm c_i^a$, roots of unity and $\sqrt{f_i}$. Apply a rational linear functional to their number field that is nonzero on every member of the list. Such a functional exists by avoiding finitely many proper rational hyperplanes. After clearing fixed denominators this gives a necessary integer relation $\sum_i b_i k_i y_i=0$ with all $b_i$ from a bounded list of nonzero integers. The gcd of its coefficients is bounded by $\prod_i|b_i|$, since $\gcd_i k_i=1$. The largest absolute coefficient is $\gg_r X^k$.

### Lattice count for a fixed first block

Fix an index $j$ of largest absolute coefficient. Omitting $y_j$, the other coordinates must lie on the kernel of the linear congruence modulo $|b_j k_j|$. This sublattice of $\mathbb Z^{s-1}$ has index $|b_j k_j|/\gcd_i(b_i k_i)\gg_r X^k$. The omitted $y_j$ is then determined. With $D_i=(Z/l_i)^{1/2}$, discard choices with any $D_i<1$. A triangular integer basis for the sublattice, with positive diagonal entries $d_i$ of product equal to its index, bounds the box count by $\prod_{i\ne j}(1+D_i/d_i)$. Indeed the coordinates can be counted in triangular order, each in one residue class after fixing the preceding ones. Expanding this gives

```math
\ll_r X^{-k}\prod_{i\ne j}D_i
  +\sum_{|I|=s-2}\prod_{i\in I}D_i .
```

The index $j$ is allowed to depend on $e$. Sum over its boundedly many possibilities. For any fixed $I$ of cardinality $t\ge2$, Hölder in the square-class group gives

```math
\sum_{e:\ l_i\le Z\ (i\in I)}\ \prod_{i\in I}D_i
 \le Z^{t/2}\sum_{l\le Z} l^{-t/2}.
```

Indeed $l_i$ is the squarefree representative of the class of $e$ translated by the fixed class of $x_i^a f_i$. Extending the sum to the full square-class group only increases it. The displayed sum on the right may run over all positive integers. It is bounded after the factor $Z^{t/2}$ for $t\ge3$, and costs at most $O(\log(2Z))$ for $t=2$.

The resulting bound for fixed $x_i,g,c_i,f_i$ is $O_r(Z^{r/2}X^{-k}+Z^{(r-1)/2}\log(2Z))$. Multiplying by the preceding counts of $x_i,g$ costs $O_r(ZX)$ on each dyadic range since $s=r+1$. The first geometric sum above $X\gg_r B^{1/r}$ costs $O_r(B^{-(k-1)/r})$ after factoring out $Z^{1+r/2}$. The second is bounded by its largest range $X\le Z^{1/r}$. Signs and the finite lists of coefficients affect only the constant. This proves the estimate.
