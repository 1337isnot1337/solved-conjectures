# A limit on dyadic intervals

This proves the scale-limit lemma used in the [proof of the single-equation theorem](proof.md). All compact groups are metrizable abelian groups in additive notation, with probability Haar measure. Write $`e(t)=\exp(2\pi i t)`$ and $`\mathbb T=\mathbb R/\mathbb Z`$.

Fix nonzero integer coefficients $`c_1,\ldots,c_k`$, $`k\ge3`$. Call a set free if it contains no solution of $`\sum_{\ell=1}^k c_\ell n_\ell=0`$, allowing repetitions. Use the probability measure $`d\lambda(u)=du/(u\log 2)`$ on $`I=[1,2]`$. Let

```math
 C=\limsup_{m\to\infty}\ \max_{\substack{A\subset[1,2^m)\\A\ \mathrm{free}}}
 \frac{1}{m\log 2}\sum_{n\in A}\frac1n .
```

## Lemma

There are compact groups $K,K_0$, a continuous surjective homomorphism $`\pi:K\to K_0`$, and measurable functions $`0\le F_j(u,g)\le 1`$ on $`I\times K`$, for all $`j\in\mathbb Z`$, with the properties below.

1. On either group, multiplication by a nonzero integer $d$ is injective and its image is open of index $`|d|`$. On $`\ker\pi`$ it is bijective. Every finite set of characters of $K$ generates a discrete group isomorphic to a free abelian group of finite rank times a finite cyclic group.
2. Write $`G=\mathbb R\times K`$ with measure $`dx\,dg`$. Put $`f_j(x,g)=F_j(2^{-j}x,g)`$ for $`2^j\le x\lt 2^{j+1}`$, extending by zero elsewhere. For an integrable function $f$ let $f^{[d]}$ be the density of its pushforward by multiplication by $d$. Thus $`f^{[d]}(dt)=f(t)`$ and the density is zero off $dG$, since the real expansion cancels the group index. For **all** choices of $`j_1,\ldots,j_k`$, the continuous convolution satisfies

```math
   (f_{j_1}^{[c_1]}*\cdots*f_{j_k}^{[c_k]})(0)=0.
   \tag{1}
```

3. Let $`P_j(u,w)`$ be the mean of $`F_j(u,\cdot)`$ over the coset $`\pi^{-1}(w)`$. The sequence $P_j$ is a typical realization of a stationary ergodic process of functions in $`L^1(I\times K_0)`$. In particular we may require the averages over $`-J\le j\lt0`$ of any prescribed countable list of bounded measurable tests of $P_j$ to converge to their expectations. The list can be chosen after the law of this process and $K_0$ are known.
4. Define $`\rho(w)=\mathbb E\int_I P_0(u,w)\,d\lambda(u)`$. Then $`\int_{K_0}\rho=C'\ge C`$ and, as measures on $K$,

```math
 \frac1J\sum_{j=-J}^{-1}\left(\int_I F_j(u,g)\,d\lambda(u)\right)dg
 \ \longrightarrow\ \rho(\pi g)\,dg
 \quad\text{weakly}.
 \tag{2}
```

The expectation in part 4 is taken in the stationary law of part 3. We first construct this law and $K_0$. After choosing the countably many tests we select a single trajectory. The larger group $K$ and the functions $F_j$ are constructed for that trajectory. The distinction between $K$ and $K_0$ matters. Frequencies visible only on individual intervals are needed for (1). To use the ergodic theorem in (3) we will fix, across intervals, enough frequencies to describe the whole measure in (2).

## 1. Recording all relevant frequencies

Start with a finite free set $A$ and a reference length $`N=2^m`$. For each integer $j$ put $`M_j=2^j N`$. When $`M_j\ge 1`$, list the $M_j$ frequencies $`l/M_j`$, $`0\le l\lt M_j`$, in decreasing order of

```math
 \left|M_j^{-1}\sum_{n\in A\cap[M_j,2M_j)}e(-nl/M_j)\right|,
```

breaking ties by $l$. Denote them by $`\alpha_{j,r}`$ with $`r=1,2,\ldots`$, padding with zeros. When $`M_j\lt1`$ the list is all zeros. Also allow $s$ extra frequencies $`\beta_1,\dots,\beta_s`$, chosen freely and kept the same on all intervals. The case $s=0$ comes first.

Use the countable group $`\mathcal D_s`$ consisting of a constant in $`\mathbb Q/\mathbb Z`$ plus a finite rational linear combination of these formal symbols. To evaluate $`h\in \mathcal D_s`$ take representatives in $`[0,1)`$ of the symbols, form the combination in the reals and reduce modulo one. Denote the evaluated frequency by $`\theta(h)`$. This defines a group homomorphism. We record, for all $j,h$, the numbers and complex measures

```math
 \begin{split}
 D_j(h)&=M_j\langle\theta(h)\rangle,
 \\ B_{j,h}&=M_j^{-1}\sum_{n\in A\cap[M_j,2M_j)}
                    e(-n\theta(h))\,\delta_{n/M_j}.
 \end{split}
```

Here $`\langle t\rangle`$ is the signed representative in $`[-1/2,1/2)`$. Use the one-point compactification of the reals for $D_j(h)$ and the weak topology on complex measures of total variation at most one on $I$. Thus the countable array lies in a compact metric space.

Let $X_s$ consist of all limits of such arrays with $m$ tending to infinity, allowing different $A$ and extra frequencies at every step. It is compact by a diagonal argument. The shift $T$ raises all interval indices by one, both on the coordinates and in formal expressions involving the $`\alpha_{j,r}`$. It fixes the names of the extra frequencies. It takes the array at $N$ to that at $2N$ and acts by a homeomorphism on $X_s$. Forgetting the last extra frequency commutes with the shift.

There is an invariant probability law on $X_0$ for which

```math
 \mathbb E\, B_{0,0}(1/(u\log 2))= C .
 \tag{3}
```

Here the notation means evaluation of the measure against the displayed test function. Use finite maximizers along a subsequence approaching $C$. Average their arrays over reference exponents $`0,\dots,m-1`$. Every weak limit of these probability measures is invariant by telescoping. It is supported on $X_0$ because the proportion of bounded exponents tends to zero. At exponent $m'$ the test against $`1/(u\log 2)`$ is the mass of $A$ on $`[2^{m'},2^{m'+1})`$ with weights $`1/(n\log 2)`$. Adding these masses gives the stated mean. By ergodic decomposition choose an ergodic component whose mean $C'$ is at least $C$. We prove the lemma with this $C'$. Only the inequality $`C'\ge C`$ is needed.

## 2. Choosing the fixed frequencies

Call an expression fixed if it involves only rational constants and the extra frequencies. Under any invariant ergodic law, for each fixed $h$, either $`D_0(h)=0`$ almost surely or $`D_0(h)=\infty`$ almost surely. Indeed $`D_0(h)\circ T=2D_0(h)`$, with infinity fixed. Every annulus $`2^a\le |t|\lt 2^{a+1}`$, for integer $a$, has the same probability under a doubling-invariant distribution, hence probability zero. Ergodicity decides between the two remaining possibilities. We may make this decision simultaneously for the countably many expressions.

From a current ergodic law on $X_s$ consider all invariant ergodic laws on $X_{s+1}$ projecting to it and satisfying

```math
 D_0(\beta_{s+1}-h)=\infty\quad\text{almost surely for every old fixed }h.
 \tag{4}
```

Take the supremum of

```math
 \left| \mathbb E\,B_{0,\beta_{s+1}}(1/(u\log 2))\right|
```

over these extensions, taking zero for the empty family. If it is zero stop. Otherwise choose an extension achieving at least half the supremum and continue. For an infinite chain take the consistent inverse limit of the laws. It is ergodic since invariant functions have constant conditional expectation on each finite stage and the stages generate the full sigma algebra. Each point in this inverse limit is realized by a sequence of finite arrays with all the extra symbols, by diagonal approximation. In the finite or infinite case write $`\mathcal D`$ for the resulting formal group.

The successive suprema tend to zero if the chain is infinite. In fact, for any finite initial list of the new symbols, (4) says their evaluated frequencies are pairwise separated by distances much larger than $1/N$ on a sequence realizing almost any point. In the inner product using the weights $`1/(n\log 2)`$ on $`[N,2N)`$, the corresponding exponentials have Gram matrix tending to the identity. This follows from the geometric sum estimate and partial summation. The indicator of $A$ has squared norm at most $`1+o(1)`$. Bessel's inequality in the limit gives a sum of squared absolute values of the recorded tests at most one. Taking expectations and using Jensen gives the same bound on the sum of squared means. This proves the assertion.

Take a point typical for this final law. Require its empirical measures under the shifts $`T^j`$, $`-J\le j\lt0`$, to converge to the law, by the pointwise ergodic theorem on a countable dense set of continuous functions. Further countably many almost sure conditions may also be imposed below.

**Consequence.** For every expression $h$ such that

```math
 D_0(h-h_0)=\infty\quad\text{for all fixed }h_0,
 \tag{5}
```

we have

```math
 \lim_{J\to\infty}\frac1J\sum_{j=-J}^{-1}
        B_{j,h}(1/(u\log 2))=0 .
 \tag{6}
```

Here the same expression $h$ is used at every $j$, even when it names a frequency from some particular interval. To prove (6), suppose a subsequence has nonzero limit $z$. At any stage $s$ of the chosen chain, add a new fixed symbol to the projection of this point by giving it the value $`\theta(h)`$ on the realizing sequence of finite arrays. Pass to a subsequence so all the enlarged coordinates converge. This gives a point of $X_{s+1}$, without requiring its new symbol to agree with the one chosen in the chain. Its test at interval $j$ equals the test for $h$, and (4) holds pointwise at every shift because infinity is unchanged by any fixed scaling.

Average the enlarged point over the negative shifts along the subsequence witnessing $z$ and take a weak limit. The result projects to the chosen stage law, has new mean $z$, and satisfies (4) since the conditions are closed. Almost every ergodic component still projects to the chosen law by extremality, and still satisfies all of (4). Thus the supremum at that stage is at least $`|z|`$. This contradicts either the stopping condition or the decay just proved. This argument is deterministic for every typical point, with no advance choice of $h$.

## 3. Constructing the compact groups and densities

Fix such a point. The expressions $h$ for which $`D_0(h)`$ is finite form a subgroup $L$ of $`\mathcal D`$, and $D_0$ is additive there, by taking limits of signed representatives tending to zero. In particular, $`D_j(h)=2^j D_0(h)`$ for every $h$, with the same convention at infinity. Set

```math
 H=\mathcal D/L,\qquad H_0=\text{image of the fixed expressions in }H,\qquad
 K=\widehat H,\qquad K_0=\widehat {H_0}.
```

Use the discrete topology on the countable character groups $H,H_0$. Both are divisible, and the torsion subgroup of either is precisely the copy of $`\mathbb Q/\mathbb Z`$. Indeed nonzero rational constants have infinite scaled distance from zero. If $`dh\in L`$, the evaluated $h$ is within $`O(1/N)`$ of a rational with denominator dividing $`|d|`$. One such rational works on a subsequence, hence its difference from $h$ belongs to $L$ by convergence of that coordinate. This also proves the claim on finitely generated subgroups. Moreover $`H/H_0`$ is torsion free since $H_0$ is divisible and contains all torsion. It is divisible as well. By compact abelian duality the restriction $`\pi:K\to K_0`$ is onto and all multiplication assertions of part 1 follow. In particular the annihilator of $dK$ has exactly $`|d|`$ elements and the kernel of multiplication by $d$ on $K$ is trivial. The same conclusions hold for $K_0$.

By the almost sure zero-or-infinity alternative of Section 2, the fixed relations in $L$ have $`D_0=0`$ and are predetermined by the law. Extend $`D_0:L\to\mathbb R`$ to a homomorphism $`r:\mathcal D\to\mathbb R`$ zero on all fixed expressions. It is well-defined first on their sum with $L$. For example, to extend to an additional generator, if some positive multiple belongs to the domain then its specified value divided by the multiplier determines the new value, consistently by additivity. Otherwise use zero. Repeat through a countable enumeration. Write $[h]$ for the class of $h$ in $H$ and $`\chi_{[h]}`$ for its character on $K$.

On a realizing sequence of finite arrays assign to $n$ the phase for $h$ given by

```math
  e\big(n(\theta(h)-r(h)/N)\big).
  \tag{7}
```

For $`h\in L`$ it tends uniformly to one on any fixed dyadic interval in the scaled variable. For $`h\notin L`$ its mean there against any continuous function of $`n/M_j`$ tends to zero, by the geometric sum estimate and approximation by step functions. Products of phases obey the formal group law. Consequently the limits on tests $`\varphi(u)\overline{\chi_{[h]}(g)}`$ with $`\varphi`$ continuous are given by product Lebesgue and Haar measure if all integers are used, and by a density $`F_j`$ between zero and one if only elements of $A$ are used. Explicitly,

```math
 \int_I\!\int_K F_j(u,g)\varphi(u)\overline{\chi_{[h]}(g)}\,dg\,du
     = B_{j,h}\big(\varphi(u)e(2^ju r(h))\big).
 \tag{8}
```

For clarity, the phase at a finite stage need not be a character of the quotient. It defines a point of the compact dual of $`\mathcal D`$. Take weak limits there together with the coordinate $`n/M_j`$, weighting the points by $`1/M_j`$. The unrestricted limit is supported on the annihilator of $L$ and equals the stated product measure there by its Fourier coefficients. The restricted measure is dominated by it. Its Fourier coefficients are (8), so every subsequential limit agrees. Use Borel versions of the densities.

For fixed expressions (8) uses no correction $r$. It follows that the projected densities $P_j$ are a stationary ergodic process on the fixed space $`I\times K_0`$. Indeed $P_0$ is determined by countably many test integrals from the array, and $P_j$ is the same function applied after $T^j$. Measurability in $`L^1`$ follows, for example, by testing against a countable dense family of continuous functions in the unit ball for the uniform norm. These tests recover distances in the separable $`L^1`$ space by duality. Thus the typicality requirements of part 3 can be imposed on the same full-measure set as the earlier countably many requirements. The extension $r$ outside the fixed symbols never enters the law of these tests.

For (2) test a character $[h]$. If it belongs to $H_0$, use a fixed representative in (8) and the ergodic theorem. The resulting coefficient is the corresponding one of $`\rho`$, of total mass $C'$ by the choice after (3). If it is outside $H_0$, the right side in (8) with $`\varphi=1/(u\log 2)`$ differs from the summand of (6) by $`O_h(2^j)`$ as $`j\to-\infty`$. Its average therefore vanishes, as does the coefficient of $`\rho\circ\pi`$, by Haar averaging over $`\ker\pi`$. Finite linear combinations of characters are uniformly dense in the continuous functions. This proves (2).

## 4. Counting one equation

Fix $`j_1,\dots,j_k`$. Write

```math
 Q_{j,N}(t)=N^{-1}\sum_{n\in A\cap[M_j,2M_j)} e(-nt).
```

The sets of the realizing sequence are free. By orthogonality,

```math
 N\int_{\mathbb T}\prod_{\ell=1}^k Q_{j_\ell,N}(c_\ell t)\,dt=0 .
 \tag{9}
```

The Fourier transform on $G$ uses $`e(-\xi x)\overline{\chi_v(g)}`$, $`(\xi,v)\in\mathbb R\times H`$. By (8), for fixed $h,\xi$ we have

```math
 Q_{j,N}\big(\theta(h)+(\xi-r(h))/N\big)
       \ \longrightarrow\ \widehat f_j(\xi,[h]).
 \tag{10}
```

The factor $`M_j/N=2^j`$ in this formula comes from $`dx=2^j\,du`$. Replacing the argument by its $d$-fold multiple gives the limit $`\widehat f_j(d\xi,d[h])`$ since $r$ is additive.

For a finite subset $`V\subset H`$, choose a representative $h_v$ of each $v$. Use the arcs

```math
 t=\theta(h_v)+(\xi-r(h_v))/N,\qquad |\xi|\le R,\quad v\in V .
```

For fixed $V,R$ these arcs are eventually disjoint, since distinct classes have scaled distances tending to infinity. By (10) and dominated convergence the part of (9) on these arcs tends to

```math
 \sum_{v\in V}\int_{-R}^R \prod_{\ell=1}^k
      \widehat f_{j_\ell}(c_\ell \xi,c_\ell v)\,d\xi .
 \tag{11}
```

We justify that the remainder can be made arbitrarily small. For a fixed interval with $`M=M_j`$, use the discrete Fourier expansion of its indicator on the $M$ consecutive integers. Put $`q_l=2^{-j} Q_{j,N}(l/M)`$ and $`U_M(t)=M^{-1}\sum_{M\le n\lt2M}e(-nt)`$. We have

```math
 2^{-j} Q_{j,N}(t)=\sum_{l=0}^{M-1}q_l\, U_M(t-l/M),\qquad
 \sum_l|q_l|^2\le1,\qquad \sum_l|U_M(t-l/M)|^2=1 .
```

Also $`|U_M(s)|\le\min(1,1/(2M\|s\|))`$, with $`\|s\|`$ distance to the nearest integer. The contribution with $`M\|t-l/M\|\gt B`$ is $`O(B^{-1/2})`$ by Cauchy–Schwarz and summation of the inverse squares, for $B\ge1$. If no nearer grid point is among the first $L$ in the ordering, every nearer coefficient is at most $`L^{-1/2}`$ in absolute value. There are at most $`2B+2`$ such grid points, so their contribution is at most $`\sqrt{(2B+2)/L}`$.

Apply this to the first factor of (9) at $c_1 t$, choosing $B$ and then $L$ large. The preimages of the first $L$ grid points under multiplication by $c_1$ are values of the following finite list of expressions

```math
  (\alpha_{j_1,r}+a)/c_1,
  \qquad 1\le r\le L,\qquad 0\le a\lt |c_1|.
```

This notation means a rational multiple of the symbol plus the rational constant $`a/c_1`$. Include all their classes in $V$ and take $R$ sufficiently large. Two expressions in one class have bounded scaled distance on this sequence, so all arcs within distance $`B/(|c_1|M_{j_1})`$ of these preimages are covered eventually. The first factor is as small as desired off the arcs. Two other factors have bounded squared integrals against $`N\,dt`$ by Parseval and preservation of Haar probability on the circle under integer multiplication. All remaining factors are bounded by $`2^{j_\ell}`$. Thus Cauchy–Schwarz makes the contribution off the arcs as small as desired. This use of two other factors is the reason for $`k\ge3`$.

Finally, $`\widehat f_j(d\xi,dv)`$ is the Fourier transform of $`f_j^{[d]}`$, which is bounded, integrable and square integrable. The product in (11) is absolutely integrable on the full dual by Plancherel and Cauchy–Schwarz. We may therefore enlarge $V,R$ to make its omitted integral arbitrarily small as well. Equations (9)–(11) show that the full integral is zero. Fourier inversion gives (1). The convolution is continuous because the convolution of two square integrable functions is continuous and bounded and all further factors are integrable. This completes the lemma.
