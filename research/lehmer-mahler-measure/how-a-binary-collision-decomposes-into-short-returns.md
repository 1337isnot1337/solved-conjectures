# How a binary collision decomposes into short returns

Take two independent fair binary words on $`n`$ positions and let $`F_i=U_i-V_i`$. Fix elements $`v_0,\ldots,v_{n-1}`$ of an odd-order finite abelian group and condition on the actual collision $`\sum_i F_i v_i=0`$. Denote this conditional law by $`\mathbb P_0`$, the unconditioned collision probability by $`J`$, and put $`E=-\ln J`$. For geometric powers take $`v_i=x^i`$ in $`\mathbb F_p`$ at an odd prime. The estimates hold for each multiplier at the original width $`n=\lceil\log_2 p\rceil`$.

A **subreturn** is a subset of the nonzero positions of the observed $`F`$ whose original signed terms sum to zero. The empty subset counts as one. If $`E=o(n)`$, then with probability tending to one, almost all the nonzero positions of $`F`$ can be covered by subreturns in disjoint intervals of sublinear width. Their complement is itself a zero sum of small Hamming weight. There is also a sharp bound for how many sites an adversary must erase to destroy the local subreturns.

## Subreturns after adversarial erasures

For any specified block $`B`$ of $`m`$ sites, let $`K_B(F)`$ be its number of subreturns. For integers $`0\le r\le m`$ and $`L\ge1`$,
```math
 \mathbb P_0\!\left(\min_{\substack{I\subseteq B\\|I|\le r}}
              K_{B\setminus I}(F)\le L\right)
 \le \frac{L}{J}\Pr\!\left(\mathrm{Bin}(m,1/4)\le r\right).              \tag{1}
```
The erased set can depend on the entire observed pair. A union bound permits arbitrary prescribed families of blocks.

Condition first on the coefficients outside $`B`$ and on $`S=\{i\in B:F_i\ne0\}`$. Before imposing the collision, the signs on $`S`$ are independent fair signs. To complete the collision they must belong to one subset $`A\subseteq\{-1,1\}^S`$, consisting of all sign patterns giving a specified sum. For an actual completion $`f\in A`$, another $`g\in A`$ agrees on $`I`$ exactly when it flips a subreturn in $`S\setminus I`$: the change in the total is twice the sum of the flipped signed terms, and doubling is injective. Thus $`K_{B\setminus I}(F)`$ counts the members of $`A`$ agreeing with $`f`$ on $`I\cap S`$.

For any subset $`A`$ of the sign cube on $`s`$ sites, the number of its members that have at most $`L`$ such completions for some choice of at most $`r`$ frozen sites is at most $`L\sum_{j\le r}\binom sj`$, taking $`j\ge0`$ throughout. In fact choose a witnessing restriction for each of the $`N`$ members with this property. On those $`N`$ members its indicator is a row with diagonal entry one and at most $`L`$ ones. Each row is the restriction of a multilinear polynomial of degree at most $`r`$, so the resulting matrix has rank at most $`\sum_{j\le r}\binom sj`$. Its squared Frobenius norm is at most $`NL`$, and its trace is $`N`$. The trace is at most the sum of singular values, hence its square is at most the rank times the squared Frobenius norm.

Accordingly the joint unconditioned probability of a collision and a bad completion, given the exterior and $`S`$, is bounded by $`L2^{-|S|}\sum_{j\le r}\binom{|S|}{j}`$. Before conditioning on a collision $`|S|`$ has law $`\mathrm{Bin}(m,1/2)`$. The identity
```math
 \mathbb E\!\left[2^{-|S|}\sum_{j\le r}\binom{|S|}{j}\right]
 = (3/4)^m\sum_{j\le r}\binom mj3^{-j}
 = \Pr\!\left(\mathrm{Bin}(m,1/4)\le r\right)
```
gives (1) after division by $`J`$. This argument also allows conditioning on a **nonidentical** collision in every upper probability bound below: replace the denominator $`J`$ by $`J-2^{-n}>0`$.

At $`r=0`$, the probability that a specified block contains only the empty subreturn is at most $`(3/4)^m/J`$. Thus every contiguous interval of a specified length $`m`$ contains a nonempty subreturn except on a set of conditional probability at most $`n(3/4)^m/J`$. More generally, if $`m\gg E+\ln n`$ in the sense that $`(E+\ln n)/m\to0`$, then for fixed $`\delta>0`$ with $`\delta<1/4`$, all these intervals still have exponentially many subreturns after any $`(1/4-\delta)m`$ erasures, with probability tending to one. Indeed the binomial tail in (1) is at most $`\exp(-2\delta^2m)`$, so one can take $`L=\lfloor\exp(\delta^2 m)\rfloor`$.

The erasure fraction $`1/4`$ is sharp without a multiplier-order assumption. Take all $`v_i=1`$ in $`\mathbb F_p`$ with $`p>n`$, and take $`B`$ to be the full window. A collision then has equal numbers of positive and negative coefficients. Each count has unconditioned distribution $`\mathrm{Bin}(n,1/4)`$, and $`J=4^{-n}\binom{2n}{n}\asymp n^{-1/2}`$. Exponential binomial tails therefore imply that the equal counts are $`(1/4+o(1))n`$ with conditional probability tending to one. Erasing all positions of either sign leaves no nonempty subreturn. Erasing fewer than the common count retains both signs, and hence a cancelling pair.

## Covering almost every nonzero site of the collision

For a block $`B`$ let $`R_B(F)`$ be the least number of its nonzero positions omitted by a single subreturn. Uniformly in the group, the sites and the block, for $`t\ge0`$ one has
```math
                    \mathbb P_0(R_B(F)>t)
                     \le \exp\!\left(E-\frac{t^2}{2m}\right).            \tag{2}
```
Use the same sign cube and fiber $`A`$ as above. For $`f\in A`$, the number of positions not flipped in going from $`f`$ to the most distant $`g\in A`$ is exactly its Hamming distance to the antipodal set $`-A`$. Thus $`R_B(F)=\mathrm{dist}(f,-A)`$. In the full uniform cube set $`D=\{f\in A:\mathrm{dist}(f,-A)>t\}`$. The sets $`D`$ and $`-A`$ have Hamming distance greater than $`t`$, and $`-A`$ has at least the probability of $`D`$.

For completeness, if $`s=|S|>0`$ and $`D`$ has probability $`u>0`$, put $`W=\mathrm{dist}(f,D)`$ for a uniform cube point. Changing one coordinate changes $`W`$ by at most one. The bounded-differences tails are $`\Pr(W-\mathbb EW\ge z),\Pr(W-\mathbb EW\le-z)\le\exp(-2z^2/s)`$ for $`z\ge0`$, by exposing the independent coordinates and applying the exponential moment bound for a mean-zero increment of range one. Since $`\Pr(W=0)=u`$, one has $`\mathbb EW\le\sqrt{(s/2)\ln(1/u)}`$. Since $`W>t`$ on a set of probability at least $`u`$, the other tail gives $`t\le\mathbb EW+\sqrt{(s/2)\ln(1/u)}`$. Hence $`u\le\exp(-t^2/(2s))`$. Empty bad sets and empty supports satisfy the bound directly. Averaging the joint probability of a collision and a bad orientation, using $`s\le m`$, proves (2).

Partition the full window into $`b=\lceil n/m\rceil`$ consecutive blocks of width at most $`m`$. For any $`0<\epsilon<1`$, (2) gives, with conditional probability at least $`1-\epsilon`$, a decomposition of the observed signed polynomial into subwords on disjoint supports,
```math
 F=\sum_{j=1}^b F_j+R,\qquad
 F_j(x)=R(x)=0,\qquad
 \mathrm{wt}(R)\le b\sqrt{\,2m(E+\ln(b/\epsilon))\,}.                   \tag{3}
```
Here $`F_j`$ lies in the $`j`$-th block with all its signs inherited from $`F`$, and $`\mathrm{wt}`$ counts nonzero coefficients. Block membership specifies the corresponding sum for general lists $`v_i`$. The residual is a return because the whole word and every removed piece are returns. Each $`F_j`$ can in turn be partitioned into minimal vanishing subsums by successive deletion. Given $`E=o(n)`$, choose any $`m=o(n)`$ with $`m/(E+\ln n)\to\infty`$, and use $`\epsilon=1/n`$. Then $`\mathrm{wt}(R)=o(n)`$. Also $`|\mathrm{supp}(F)|=(1/2+o(1))n`$ in conditional probability: before conditioning the support is $`\mathrm{Bin}(n,1/2)`$, and division by $`J=\exp(-o(n))`$ preserves exponential tail bounds at every fixed fractional displacement.

A return test can use this decomposition at the **same** mark. For example, suppose a second multiplier rejects a fraction at least $`\delta>0`$ of the nonidentical collisions at $`x`$, where rejection means that the signed difference does not vanish there. Apply (3) using $`E=-\ln(J-2^{-n})`$ and $`\epsilon=\delta/2`$. With positive conditional probability a rejected difference has a decomposition satisfying (3). At least one of its pieces is a distinguishing return. Thus there is either a distinguishing signed word in a single width-$`m`$ block, or one of Hamming weight at most the bound in (3). The same implication holds for any additive evaluation of the coefficient vector. It requires no integral lift. In particular a transfer of both the short-block returns and the sparse residuals transfers all but the prescribed fraction of the original collisions.
