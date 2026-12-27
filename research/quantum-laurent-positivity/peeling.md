# A return followed by one more mutation

This partial result for [issue 3042](https://github.com/1337isnot1337/solved-conjectures/issues/3042) uses the [return theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/returns.md) and the [slice transfer proposition](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/slices.md). We use the same normalized quantum tori. Positive coefficients are in $\mathbb N[v^{\pm1}]$.

**Theorem.** Let $i\ne k$ and let $U$ be any mutation word avoiding $i$. Immediately after mutating at $i$, freeze $i$. Suppose the paths $U$ and $Uk$ from that seed are positive. Then the original word $iUi k$ is positive.

In particular, for every word $i k L i k$ with $L$ avoiding $i,k$, positivity of $L$ with $i,k$ frozen after the prefix $i k$ suffices. No inequality between the starting and ending exchange entries is needed. Indeed $kL$ is positive by disjoint concatenation, and $kLk$ by the return theorem. Both are used with $i$ frozen.

## A bound for five consecutive seeds

Write $T[j]$ for mutation of seed $T$ at $j$. Use the five seeds in their order on the rank-two chain
```math
 D=A[i],\quad A=V[k],\quad V,\quad W=V[i],\quad B=W[k].
```
The four successive edges have labels $i,k,i,k$. Let $c=|b_{ki}(V)|>0$. Suppose $f\ne0$ is Laurent at all five seeds and positive at $D,A,W$. Suppose every $i$-exponent of $f$ in $A$ is at least $-d$, where $d\ge0$ is an integer.

**Lemma.** A negative coefficient in $B$ must have $k$-exponent $h$ satisfying
```math
 1\le h\lt c(d-1).
```
In particular $d\le1$ suffices for positivity at $B$.

**Proof.** Regard every label outside $i,k$ as frozen. This permits arbitrary integer exponents there. A based monomial with nonnegative $i,k$ exponents at $A$ is positive in $B$, by the return $k i k$. The same is true for such a monomial at $D$, by the interlacing corollary of slice transfer applied to $i k i k$. For that corollary the middle word is empty and the two couplings agree, since mutation at either endpoint just negates the exchange entry. Both types of monomial are Laurent throughout the five seeds by the quantum Laurent phenomenon.

The change $D\to A$ negates the $i$-degree of every homogeneous part. Indeed the changed generator has $i$-degree $-1$ and the exchange is invertible on fraction fields. The same argument works for negative powers over the division ring of the remaining variables. Thus every $i$-exponent in $D$ is at most $d$.

From $f$ subtract the following two sums, each with the coefficients of its indicated expansion.

1. In $D$ take all terms with $i$-exponent strictly positive and $k$-exponent nonnegative.
2. In $A$ take all terms with both $i,k$ exponents nonnegative.

In $A$ the first sum contributes only to strictly negative $i$-degrees, so the sums are disjoint there. More precisely the whole part of negative $i$-degree at $A$ is the expansion of the part of positive $i$-degree at $D$. Those terms use only nonnegative powers of the exchange binomial. Therefore the remainder $g$ is positive at $A$, even if some monomials coincide after expansion. The two sums subtracted are positive in $B$, as just proved.

Every remaining term of $g$ at $A$ has $k$-exponent at most $cd-1$. Indeed the terms with nonnegative $i$-degree have negative $k$-exponent. The others come from $D$ with $k$-exponent at most $-1$ and $i$-exponent between $1$ and $d$. Each exchanged factor contributes at most $|b_{ki}(A)|=c$ to the $k$-exponent.

If $g\ne0$, its least $k$-exponent $m$ at $V$ is therefore at least $1-cd$, by degree reversal across $A,V$. Apply slice transfer to $g$ at $V,W,V[k],W[k]$. The slice at $B$ of $k$-exponent $h$ is positive whenever $-h<m+c$. This holds for every $h\ge c(d-1)$. Adding the two sums back preserves positivity in those slices. If $g=0$ the same conclusion is immediate.

Finally, the $h\le0$ part of the original $f$ at $B$ comes from the terms at $W$ with nonnegative $k$-exponents, by the same degree reversal. Those terms are positive and require no division. We do not need positivity of the remainder at $W$. This proves the lemma.

## Proof of the theorem

Take $V$ to be the seed reached by $iU$. For any starting mutable variable $f$, positivity at $W$ follows by the return theorem applied to $iUi$. Positivity at $A$ follows by disjoint concatenation applied to $i$ and $Uk$. Positivity at $D$ follows by the return theorem applied to $i(Uk)i$. Each use of the shorter paths has exactly the frozen label required in the hypotheses.

Immediately after the first mutation the least $i$-exponent of $f$ is either $-1$ or $0$. The path $Uk$ avoids $i$, so the fixed-variable valuation gives the same minimum at $A$. If $c>0$, the lemma with $d=1$ gives positivity at $B$. If $c=0$, the last two mutations commute and $B=D$. This proves the assertion for every starting variable and hence for cluster monomials.

Consequently a shortest counterexample cannot have first label $i$ occurring exactly twice with its second occurrence in the penultimate position. The two shorter paths in the theorem would automatically be positive by minimality over all compatible seeds. Longer tails after the second occurrence and further repetitions of $i$ remain to be controlled.
