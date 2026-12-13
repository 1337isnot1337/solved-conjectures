# Changing the prime powers in a signed representation

We prove the local lemma of [Theorem B](bounded-period.md) with its notation. For a prime $p$ the heights are $`0=k_0,k_1,\ldots,k_l\le M`$, with $M$ the largest one. Set $r_0=0$. All finite sets below have uniform measure unless a conditional measure is specified.

## 1. From intersections to exact patterns

Suppose we have at most $N$ tests, each a coset condition in a finite abelian $p$-group, possibly with the ambient space itself a coset. An empty test is allowed. The probability of any consistent intersection is an inverse power of $p$. The same holds conditionally on any nonempty intersection of tests. Write $e$ for the exponent in a positive conditional probability $p^{-e}$.

Consider two systems at the same prime having the same empty intersections and, for each positive conditional probability as above, either the same exponent or exponents both greater than $H=(N+1)2^N$. They realize the same exact truth patterns.

Indeed, condition on all required positive tests. If this is possible, we must avoid at most $N$ further events. Discard events which are now empty. Order the others by increasing conditional exponent in the first system. Starting with $s=0$, retain successive events as long as the next exponent $e$ satisfies $`e\le s+N+1`$, replacing $s$ by $s+e$ each time. Stop at the first failure. After $h$ retained events,

```math
 s\le(N+1)(2^h-1).
```

Thus every retained exponent is preserved, and if there are discarded events their exponents in both systems exceed $s+N+1$. For the latter observation use $h\lt N$ when stopping early. The probability of any nonempty intersection of retained events, conditional on the positive tests, has exponent at most $s$, since the index of an intersection of subgroups is at most the product of their indices. Inclusion-exclusion therefore gives the same probability of avoiding all retained events in both systems. It is zero or at least $p^{-s}$. The discarded events have total probability at most $`N p^{-s-N-1}\lt p^{-s}`$. They cannot affect positivity.

For two primes both greater than $N$, the simpler condition of preserving empty intersections and which conditional exponents are zero suffices. In either system a union of at most $N$ proper cosets has relative measure less than one.

## 2. Which tests on the residues suffice?

First regard the residues as fixed. Consider any set of positive membership requirements in one slot, or in $t$ slots under the equation. In each slot, consistency requires and suffices for the selected congruences to agree in pairs modulo the smaller prime power. The deepest required label $j_i$ then represents all requirements in slot $i$. Use $j_i=0$ for an unrestricted slot and put $u_i=k_{j_i}$. In one slot the resulting probability is $p^{-u_1}$.

In the equation case write $`w_i=v_p(a_i)`$ and $`d=\min_i(u_i+w_i)`$. Primitivity gives $d\le M$. The additional necessary and sufficient test is

```math
 \sum_i a_i r_{j_i}\equiv b\pmod{p^d}.
 \tag{7}
```

Indeed the possible changes from the prescribed residues give exactly the subgroup of multiples of $p^d$. If consistent, the probability of all the requirements among solving tuples is

```math
 p^{-\sum_i u_i+d}.
 \tag{8}
```

The unconstrained requirements have probability $`p^{-\sum_i u_i}`$, and conditional on them the equation has probability $p^{-M+d}$ instead of $p^{-M}$.

Consequently all consistency flags are determined by at most $J$ affine congruences on the vector $`r=(r_1,\ldots,r_l)`$. Use the pairwise agreement tests

```math
 r_j-r_{j'}\equiv0\pmod{p^{\min(k_j,k_{j'})}}
```

and all tests (7) with labels in $`\{0,\ldots,l\}`$. We will arrange for this entire truth pattern to be preserved. We work with $`r\in G_{p^M}^l`$. Only its reductions to the appropriate heights affect the tests, since $d\le k_{j_i}+w_i$.

## 3. Computing the intersections of residue tests

For any selection of these affine tests, let $V$ have the selected left side rows, $z$ the right sides and $h_i$ the congruence heights of these rows. For a matrix $U$ with these row indices put

```math
 E(U)=\max_{I,K}
 \left(\sum_{i\in I}h_i-v_p(\det U_{I,K})\right),
 \tag{9}
```

over square nonsingular minors, including the empty minor with value zero. The probability of satisfying all the selected tests is

```math
 \begin{cases}
 p^{-E(V)} &\text{if } E([V\ z])=E(V),
 \\ 0 &\text{otherwise}.
 \end{cases}
 \tag{10}
```

To see this, take the image of the columns of $V$ in $`\prod_i G_{p^{h_i}}`$. Its inverse image in the integer lattice is the column lattice of $`[V\ \mathrm{diag}(p^{h_i})]`$. The lattice index is the gcd of the full row-size minors, by Smith normal form. It divides $`p^{\sum_i h_i}`$. Expanding along the diagonal columns gives index $`p^{\sum_i h_i-E(V)}`$. Hence the image has size $p^{E(V)}$, and membership of $z$ amounts to adjoining it without enlarging the image. This proves (10), since the input is uniform and $h_i\le M$.

## 4. A long gap

Vary just the gap $g$ being changed. A height $k_j$ below it is fixed and one above it has slope one as a function of $g$. For $g\ge g_0=D+A+2$, every height in the pair tests or (7) is affine of slope zero or one, since $`0\le w_i\le A`$. Call these heights low or high respectively. Whenever both kinds occur the high heights exceed every low one by more than $D$.

For each matrix in (9) all nonzero minors have absolute value at most $D$, by expansion of a determinant. Hence each valuation in (9) is between zero and $D$. We claim $E(U)$ is affine in $g$ throughout $g\ge g_0$. Indeed, any maximizing minor must use as many high rows as possible, namely the rank of all high rows over $\mathbb Q$. Otherwise there is a high row outside the span of the chosen high rows. If it is independent of the whole selection, add it. If it is dependent, exchange it for a low row with nonzero coefficient in its expansion. In either case there is some nonzero minor on the new rows and the height gain exceeds any possible valuation loss. For the addition, a high row by itself has height at least $g\gt D$. The claim follows since all remaining candidates have the same slope.

The necessary differences are nonnegative integer affine functions on this range.

* In (10), $`E([V\ z])-E(V)`$ determines consistency.
* For nested selections of residue tests, the later $E(V)$ minus the earlier one is nonnegative because the later image projects onto the earlier one. For consistent selections this difference is the conditional exponent.

Such a function is constant or has slope at least one, so beyond $`g\ge G=g_0+H+1`$ it is constant or greater than $H$. Section 1 applied to the affine tests on $r$ now realizes the same truth pattern at the new gap. Use that vector of residues.

The positive membership requirements from Section 2 thus have the same consistency flags. Their exponents $u_1$ or $`\sum_i u_i-d`$ are affine throughout $g\ge g_0$. Differences of exponents for nested requirements are nonnegative throughout this range as well. This can be seen without any consistency assumption by taking the equation with right side zero and all residues zero, where the same exponents apply and all intersections exist. Therefore conditional exponents up to $H$ are preserved and larger ones stay larger. Apply Section 1 once more to the membership tests, of which there are at most $tL$. This proves the long-gap assertion.

## 5. Changing a large prime

For $p\gt P_0$ all $w_i=0$ and every nonzero minor in (9) has valuation zero. The matrices of integer coefficients and right sides are independent of the prime. Thus all exponents and consistency tests in (9)–(10) transfer to any other such prime with the same heights. For a gap variation the preceding affine argument works throughout $g\ge0$. In detail, the order of the heights stays weakly the same even at $g=0$, and every minimum of heights chosen on the positive range still gives its value at zero. For $g\gt0$ the high-row exchange works with no valuation loss, and at $g=0$ the same maximizing affine formula holds by continuity of a finite maximum. The resulting nonnegative affine differences are either identically zero or positive for every $g\ge1$.

Use the large-prime assertion of Section 1 first for the residue tests and then for the membership tests. Both primes exceed $N$. This proves the remaining assertion of the local lemma, completing the proof of [Theorem B](bounded-period.md).
