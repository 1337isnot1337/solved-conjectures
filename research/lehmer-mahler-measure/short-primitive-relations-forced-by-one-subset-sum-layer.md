# Short primitive relations forced by one subset-sum layer

Take any list of $`n`$ elements of an abelian group. Write $`K_k`$ for the number of distinct sums of exactly $`k`$ sites and $`K`$ for the number of sums of arbitrary subsets. An oriented signed relation assigns a sign to each of its occupied sites, uses each site once, and sums to zero. Call it primitive if no proper nonempty subsum with the assigned signs is zero. Let $`N_s`$ count the primitive relations on $`s`$ sites, counting the two orientations separately.

For $`1\le k\le n`$, $`t>0`$, and $`z=t/(1+t^2)`$, the following lower bound uses counts through size $`2k`$ only.

```math
 \ln K_k\ \ge\ 2\ln\binom nk+2k\ln t-n\ln(1+t^2)
       -\sum_{s=1}^{\min(2k,n)}N_s\ln(1+z^s).                    \tag{1}
```

For example, suppose there are no relations on one or two sites. Let $`1\le k\le n/8`$. If $`N_s\le n(n/(8k))^{s-1}`$ for $`3\le s\le2k`$, then $`K_k\ge2^k`$. Take $`t=2k/n`$ in (1). The first two terms are at least $`2k\ln2`$, using $`\binom nk\ge(n/k)^k`$. The third costs at most $`4k^2/n\le k/2`$. The sum costs at most $`2k\sum_{s\ge3}4^{1-s}=k/6`$. This proves the claim since $`\ln2>2/3`$.

## Counting pairs on the same layer

Write $`E_k`$ for the number of ordered pairs of $`k`$-subsets with the same sum. Cauchy–Schwarz gives $`\binom nk^2\le K_k E_k`$. In a pair with equal sums, subtract the second incidence vector from the first. The difference has at most $`2k`$ occupied sites. For each signed difference of size $`s`$, the sum of the weights $`t^{|A|+|B|}`$ over **all** pairs realizing that difference is $`t^s(1+t^2)^{n-s}`$. On an unoccupied site the two bits are either both absent or both present.

Every signed return decomposes into primitive relations on disjoint supports by repeatedly removing a minimal zero subsum. Choose one decomposition for each return. Its collection of oriented parts determines the return, and the product of the weights $`z^{|P|}`$ of its parts is $`z^s`$. Allow every collection of distinct oriented parts of size at most $`2k`$. Positivity gives

```math
 E_k t^{2k}\le (1+t^2)^n
    \sum_{\substack{w\text{ a signed return}\\|\mathop{\mathrm{supp}} w|\le 2k}}z^{|\mathop{\mathrm{supp}}w|}
 \le (1+t^2)^n\prod_{s\le\min(2k,n)}(1+z^s)^{N_s}.
```

The zero word contributes one. Taking logarithms proves (1). The argument applies verbatim after restricting to any chosen set of sites.

## The arities and multiplicities required at a slow prime multiplier

Take the original list $`1,y,\ldots,y^{n-1}`$ in $`C_p`$, where $`n=\lfloor\log_2 p\rfloor`$ and $`\mathop{\mathrm{ord}}_p(y)>p^{1/3}`$. On any sequence with $`h=(\ln K)/n\to0`$, write $`L=\ln K`$ and $`D=\ln(1/h)`$. Fix a total order of the sites, which may vary from prime to prime. Count an oriented relation at its last site in this order.

Fix $`\lambda\ge1`$ and $`\epsilon>0`$, and let $`b`$ be any sequence of nonnegative integers with $`b=o(D)`$. At all but $`o(n)`$ sites $`v`$ the following holds. Delete any $`b`$ other sites, with a separate choice permitted for each $`v`$. Among the remaining sites there is some size

```math
       3\le s\le 2\left\lceil\lambda\frac{L}{D}\right\rceil
```

at which the number of oriented primitive relations counted at $`v`$ is at least

```math
       (1/h)^{(1-1/(2\lambda)-\epsilon)(s-1)}.                   \tag{2}
```

For $`0<\epsilon<1-1/(2\lambda)`$ the witnessing arities tend to infinity uniformly. At $`\lambda=1`$ the upper bound on arity is smaller than $`\ln K`$ by a factor asymptotic to $`D/2`$. At the cost of greater arity the exponent in (2) approaches one. Everything counted in (2) is a relation among the original powers at the original prime.

The arithmetic input is the uniform fixed-arity bound. For each fixed $`s`$, a prescribed signed site has $`O_s(1)`$ completions to a primitive signed relation on the logarithmic interval. This is the finite-field completion bound obtained from the characteristic-zero unit equation. The order condition rules out relations on one or two sites for all sufficiently large primes. The fixed-arity completion proof appears below.

Put $`k=\lceil\lambda L/D\rceil`$, $`f=\sqrt{(b+1)D}`$, and $`m=\lfloor n/f\rfloor`$. We have $`f=o(D)`$ and $`(b+1)/f\to0`$. Since the list contains $`n`$ distinct singleton sums and zero, $`L>D`$ eventually and $`k\ge2`$. In particular $`k=O(L/D)`$ and $`k/m=O(hf/D)`$. Apply (1) to any $`m`$ sites, using

```math
       t=(k/m)\exp(L/(2k)),\qquad z=t/(1+t^2).
```

Here $`mt^2/k=(k/m)\exp(L/k)=O((f/D)h^{1-1/\lambda})=o(1)`$. The first three terms on the right of (1), with $`m`$ in place of $`n`$, equal

```math
       L+2(k\ln k-\ln(k!))+O(k^2/m+mt^2).
```

The error is $`o(k)`$, and $`k\ln k-\ln(k!)\ge\lfloor k/2\rfloor\ln2`$. The restricted $`k`$-layer has at most $`K`$ endpoints, so its primitive relations must satisfy $`\sum_{s\le 2k}N_s z^s\gg k`$.

Suppose first that an $`m`$-set has at every site fewer than $`a^{s-1}`$ relations ending there for every $`3\le s\le2k`$, where $`a=h^{-(1-1/(2\lambda)-\epsilon)}`$. Summing by last site gives $`N_s\le ma^{s-1}`$. For $`s<J`$ with $`J`$ fixed, the completion bound makes the total contribution $`O_J(mz^2)=o(k)`$. For $`s\ge J`$ it is at most

```math
       mz\frac{(az)^{J-1}}{1-az}.
```

Since $`mz\le k h^{-1/(2\lambda)}`$ and $`az=O((f/D)h^\epsilon)`$, this too is $`o(k)`$ upon choosing $`\epsilon(J-1)>1/(2\lambda)`$. This contradicts the lower bound from the layer. Thus every $`m`$-set contains a witnessing site in its induced relations. Fixed arities cannot witness (2) indefinitely when its exponent is positive, by the same completion bound.

For each site violating the deletion claim, choose one witnessing forbidden set of at most $`b`$ sites. On the violating sites join each site to those it forbids, forgetting directions. Every induced subgraph on $`v'`$ vertices has at most $`bv'`$ edges. Successively removing vertices of degree at most $`2b`$ gives a coloring with at most $`2b+1`$ colors. A color class of size $`m`$ would avoid all the corresponding forbidden sets, contradicting the preceding paragraph. There are fewer than $`(2b+1)m=o(n)`$ violating sites. For $`b=0`$, successive removal of any vertex failing the bound inside the remaining set also gives an induced set of at least $`n-m+1`$ sites in which every vertex has the required number of incident relations. Use the reverse order of removal, with survivors first, to apply the last-site bound.

## The count through size $`\lfloor\ln K\rfloor`$

On the same sequence, for every fixed $`0<\eta<1`$ and all sufficiently large $`n`$, there is a size $`3\le s\le\lfloor L\rfloor`$ with

```math
          N_s\ \ge\ n\left(\frac{2(1-\eta)}{h}\right)^{s-1}.    \tag{3}
```

Indeed $`L\ge\ln(n+1)\to\infty`$. Take $`k=\lfloor L/2\rfloor`$, $`t=(1+\eta/2)k/n`$. Stirling's formula gives $`2\ln\binom nk+2k\ln t-n\ln(1+t^2)=L+2k\ln(1+\eta/2)+o(k)`$. Thus the weighted relation count exceeds $`c_\eta k`$. Each fixed initial range of arities contributes $`o(k)`$ by the completion bound. If (3) failed at every remaining size, its contribution above $`J`$ would be at most

```math
        nz\sum_{s>J}\left(\frac{2(1-\eta)z}{h}\right)^{s-1}.
```

Here $`nz=O(k)`$ and the ratio is at most $`(1-\eta)(1+\eta/2)<1`$. A sufficiently large fixed $`J`$ gives a contradiction. These estimates identify how many primitive relations a failure of exponential growth would require. An upper bound ruling out those counts at every eligible multiplier on a density-one prime set remains open.

## The fixed-arity completion bound at the original prime

Prescribe one signed site in a primitive relation of size $`s`$ and transfer it to the other side. Index the remaining $`j=s-1`$ terms and fix their signs. Their exponents satisfy an equation $`\sum_{i=1}^j a_i y^{v_i}=b`$ with $`a_i=\pm1`$, $`b\ne0`$ and no nonempty zero subsum. For each fixed $`j`$ there are $`O_j(1)`$ solutions. We give the transfer for this logarithmic window.

Put $`r=j+1`$, $`U=r!`$ and $`m=\lfloor \ln p/(4r\ln(2U))\rfloor`$. For sufficiently large $`p`$ this is positive. Split each exponent interval into cells of length at most $`m`$. There are $`O_j(1)`$ choices of the cells because $`n\le\log_2 p`$. Fix one choice with cell starts $`h_i`$. For every solution form the polynomial row $`(T^{v_1-h_1},\ldots,T^{v_j-h_j},-1)`$. If there are no solutions there is nothing to count. At $`T=y`$ the rows annihilate the column $`(a_1 y^{h_1},\ldots,a_j y^{h_j},b)`$, so their rank is some $`\ell<r`$. Fix a pivot minor $`D_0`$ of order $`\ell`$ nonzero at $`y`$. Each minor of order $`\ell+1`$ has degree at most $`rm`$ and coefficient one-norm at most $`U`$.

If such a minor $`P`$ is a nonzero integer polynomial, it vanishes at $`y`$ modulo $`p`$. Since $`U<p`$, its content is nonzero modulo $`p`$, so one of its primitive irreducible factors $`A`$ over the integers also vanishes there. This same $`A`$ divides every minor $`Q`$ of order $`\ell+1`$. Otherwise the nonzero integer resultant $`\mathop{\mathrm{Res}}(A,Q)`$ would be divisible by $`p`$. Its absolute value is at most $`U^{2rm}<p`$: in the product over the roots of $`A`$ use $`|Q(z)|\le U\max(1,|z|)^{\deg Q}`$ and $`M(A)\le M(P)\le U`$, where $`M`$ is Mahler measure. Choose a complex root $`\alpha`$ of $`A`$. If all the minors vanish identically, choose $`\alpha`$ transcendental instead.

Evaluation $`\alpha\mapsto y`$ defines a reduction from $`\mathbb Z[\alpha,1/D_0(\alpha)]`$ to $`\mathbb F_p`$. For algebraic $`\alpha`$ this uses Gauss's lemma for its primitive polynomial $`A`$. The pivot minor is invertible and all larger minors vanish at $`\alpha`$. Lift the free coordinates of the displayed kernel column to integers and solve the pivot equations by Cramer's rule. The resulting column annihilates every row at $`\alpha`$ and specializes to the original column. All its coordinates are nonzero. After division by its last coordinate, the resulting equation is a unit equation in the group $`\langle\alpha\rangle^j`$ of rank at most $`j`$. It is nondegenerate for each row because any vanishing proper subsum would reduce to a vanishing subsum of the original solution. The powers in a cell distinguish its possible offsets: equality at $`\alpha`$ implies equality at $`y`$, whose order exceeds $`n`$. In particular $`\alpha\ne0`$ since its image is nonzero.

For $`j=1`$ the equation determines at most one power. For $`j\ge2`$ the characteristic-zero unit-equation theorem bounds the number of these nondegenerate power tuples by a constant depending only on $`j`$. Summing over cells and signs proves the fixed-arity bound used above. [Amoroso and Viada, Theorem 6.2](https://doi.org/10.1215/00127094-2009-056)
