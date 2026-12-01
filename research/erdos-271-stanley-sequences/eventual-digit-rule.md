# A lower bound for an eventual digit rule

The [exact block theorem](blocks.md) covers identical patterns from the first row. Here the entire initial segment may be exceptional. This matters because a single early term may serve as the first summand of infinitely many subsequent covers.

**Theorem.** Suppose a finite-seed Stanley sequence $`S`$ satisfies, for an integer base $`b\ge2`$, a digit set $`D\subseteq[0,b)\cap\mathbb Z`$ and a cutoff $`M\ge1`$,

```math
bt+r\in S\quad\Longleftrightarrow\quad t\in S\text{ and }r\in D
\qquad (t\ge M,\ 0\le r\lt b).
```

Then $`m=\#D`$ satisfies $`m^2>b`$. In particular the counting function of $`S`$ grows at least as a power strictly larger than the square root. This statement allows the rule to fail on every row below $`M`$.

**Persistent residues.** Write $`B=b^k`$ and let $`D_k`$ be the integers represented by $`k`$ digits in $`D`$, including leading zero digits when zero belongs to $`D`$. Iteration gives the same equivalence at width $`B`$ for every $`t\ge M`$. Each member of $`D_k`$ occurs infinitely often as a residue of $`S`$, and all other residues occur finitely often. The set $`D`$ is nonempty since $`S`$ is infinite. It is proper, since otherwise the descendants of any large selected term would include an interval of at least three consecutive integers.

The map $`(u,v)\mapsto 2u-v\pmod B`$ on $`D_k^2`$ is onto. Indeed $`S`$ has density zero by Roth's theorem. A residue missed by this map would contain only finitely many members of $`S`$, except possibly if its digit were in $`D_k`$; all such digits are already images of diagonal pairs. Every sufficiently large integer in the missed residue would have to be covered using an exceptional summand below $`BM`$. For an ordered cover of a target at most $`X`$, the number of such targets is at most a constant depending on $`B,M`$ times $`1+\#(S\cap[0,X])`$: either the lower term is exceptional or both are. This is $`o(X)`$, too small to cover the residue class. In particular $`m^2\ge b`$.

**The equality obstruction.** Assume $`m^2=b`$. Surjectivity and equal cardinalities imply that the residue map is bijective for every $`k`$. In this case, for every fixed $`K`$, infinitely many $`t\in S`$ satisfy

```math
\lvert t-2s\rvert>K\qquad(s\in S).
```

To see this, choose $`k`$ with $`m^k>2K+1`$. In the congruence $`2s-t=e\pmod{b^k}`$ each of the $`2K+1`$ possible offsets has just one pair of residues from $`D_k`$. Choose a residue for $`t`$ outside that list. It occurs infinitely often, and the finitely many $`s`$ in exceptional residue classes cannot affect the assertion for large $`t`$.

Fix digits $`p<q`$ in $`D`$ and a nonzero digit $`d\in D`$. At width $`B=b^2`$, put $`u=bd+p`$, $`v=bd+q`$ and $`r=2u-v`$. Then $`0\le r<B`$ and $`u<v`$. The unique pair producing $`r`$ modulo $`B`$ is $`(u,v)`$, so $`r\notin D_2`$ by injectivity and the diagonal images. Choose an arbitrarily large $`t\in S`$ with distance from $`2S`$ greater than $`M+3`$. The integer $`z=Bt+r`$ is outside $`S`$ and must have an ordered cover $`z=2y-x`$ with $`x<y`$.

If $`x<BM`$, then $`y`$ is large. Write $`y=Bj+w`$ with $`j\in S`$ and $`0\le w<B`$. The equality gives $`\lvert 2j-t\rvert=\lvert x+r-2w\rvert/B<M+3`$, contrary to the choice of $`t`$. Otherwise both covering points have high indices in $`S`$ and digits in $`D_2`$. Uniqueness of the residue pair forces $`y=Bj+u`$ and $`x=Bi+v`$. Since $`2u-v=r`$ as integers, $`2j-i=t`$. Three-freeness gives $`i=j=t`$. This contradicts $`u<v`$ and $`x<y`$. Thus equality is impossible.

Finally, above the cutoff the cardinality in each interval $`[Mb^j,Mb^{j+1})`$ is $`m^j`$ times the number of terms in $`[M,Mb)`$. This number is positive, since every sufficiently large selected integer reduces to one in this interval. Summing these intervals gives a counting function of order $`X^{\log_b m}`$. The theorem proves $`\log_b m>1/2`$. ∎

[Dai and Chen](https://doi.org/10.5486/pmd.2013.5286) prove a lower bound for the limsup of the counting function divided by the square root for arbitrary finite seeds. The power gain here uses the eventual digit rule. The argument excludes the exact square-root exponent in this class. It leaves possible exponents strictly between $`1/2`$ and $`\log_3 2`$, which would contradict the growth dichotomy if realized.
