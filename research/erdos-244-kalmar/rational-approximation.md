# A necessary approximation property for rational counterexamples

Fix a nonintegral rational base $C=a/b>1$ in lowest terms, write $u_i=\lfloor C^i\rfloor$ and $f_i=C^i-u_i$. For $K$ as in the [prime-sumset inverse lemma](inverse-cover.md), set $Q_K=a^{\lceil(1+\log(2K))^2\rceil}$. Fix $0<\kappa<1$ and $\tau>1$. At this cutoff call an index separated if

```math
 |f_i-v/q|\ge\kappa q^{-\tau}
 \quad\text{for all integers }v,\quad 1\le q\le Q_K .
```

**Research lemma.** Along every subsequence where the prime-sumset proportion tends to zero, the proportion of separated indices among the first $K$ tends to zero. In particular a positive lower proportion of separated indices guarantees positive lower density for this base. The proof leaves open whether any given rational base satisfies this hypothesis.

**Reduction to prime moduli.** Suppose at least $\eta K$ indices are separated, for a fixed $\eta>0$. Discard a bounded initial segment to make the shifts distinct. Put uniform probability $w$ on the remaining separated indices, increasing the constants if needed. For $0<h\le\exp(O_C(K))$ one has

```math
 \prod_{p\mid h}(1+1/p)
 \ll_C 1+\sum_{\substack{p\mid h\\p\le K}}\frac{\log(2p)}p .
```

Primes greater than $K$ cost a bounded factor by counting the prime divisors of $h$. For the rest, telescope in increasing order of $p$. The product before $p$ is at most the product over all primes below $p$, which is $O(\log(2p))$ by Mertens' theorem. Thus the prime-pair second moment from the inverse lemma gives a positive lower bound depending only on $C,\eta,\kappa,\tau$ provided the following quantity is bounded uniformly:

```math
 \sum_{p\le K}\frac{\log(2p)}p \sum_{r\bmod p} w(p,r)^2 ,
```

where $w(p,r)$ is the mass of that residue. The diagonal in the actual representation count is bounded using $\max_i w_i\ll_\eta 1/K$.

**Counting repeated residues.** For a dyadic interval $P\le p<2P$ use consecutive blocks of length $L=\lceil(1+\log(2P))^2\rceil$, shortening the last one when needed. We may assume $K$ large enough that $L\le K$. For each pair of distinct indices $i,i+g$ in one block record

```math
 \Delta_g=a^g-b^g,\qquad e_{i,g}=b^g u_{i+g}-a^g u_i .
```

There are $O(L^2)$ records and $|e_{i,g}|<a^g$. For each two records take the determinant $\Delta_h e_{i,g}-\Delta_g e_{j,h}$. Exclude from this block the primes in the dyadic interval dividing a **nonzero** determinant. Each such determinant has absolute value at most $2a^{2L}$, so the block excludes $O_a(L^5/\log(2P))$ primes. This bound is independent of the block's starting index.

Fix a nonexcluded prime. If $m\ge2$ separated indices in the block occupy one residue, every pair of these occurrences satisfies $e_{i,g}\equiv-\Delta_g r\bmod p$. The determinant between any two of their records is therefore zero as an integer. The [short-return argument](rational-returns.md) now applies regardless of whether the modulus exceeds $2a^{2L}$. Let $i$ be the first occurrence and $h$ the span to the last. There is a common rational center $z$ with denominator $q<a^{h/(m-1)}\le Q_K$ and

```math
 \kappa q^{-\tau}\le |f_i+z|\le (1+a/(a-b))C^{-h}.
```

The denominator bound uses the shortest successive gap, and the error bound uses the whole span. If $m-1\ge 2\tau\log a/\log C$, the inequality bounds $h$ above by $2\log((1+a/(a-b))/\kappa)/\log C$. Since $m-1\le h$, in either case $m$ is bounded in terms of $C,\kappa,\tau$ only.

**Summation.** Write $n_{B,p,r}$ for the selected count in a block $B$ and residue $r$. For a nonexcluded prime the sum of its squared counts over $r$ is $O_{C,\kappa,\tau}(L)$. For an excluded prime the bound is $L^2$. Cauchy–Schwarz over $O(K/L)$ blocks bounds the global sum of squared counts by that number of blocks times the sum of the local squared counts. Divide by the square of the selected count. Using $\sum_{P\le p<2P}\log(2p)/p=O(1)$ and the exclusion count for each block, the contribution of the whole dyadic interval is

```math
 O_{C,\eta,\kappa,\tau}\bigl(L^{-1}+L^5/P\bigr).
```

Both terms are summable over dyadic $P$. This proves the uniform second-moment bound and hence the lemma. No distribution estimate for the fractional parts of rational powers was assumed in deriving the necessary condition. The missing step for the full conjecture is to rule out zero density at every real base.
