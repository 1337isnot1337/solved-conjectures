# The final digit in case 3 of Theorem 6

Use the [table](multiples-of-four.md) and [projection bounds](projections.md). We now have $u=8n+1\ge17$, since $u\gt1$ is odd and all its prime factors are 1 modulo 8. Put $m=(3u+1)/2=12n+2$. Suppose throughout that $S\gt\tau$.

## 7. A parity fact about critical sums

For a subset $D$ of an even cyclic group let $\Delta(D)$ be its number of even elements minus its number of odd elements.

**Lemma 9.** If $`|T+T|=2|T|-1`$ and $T+T$ is aperiodic or has an element with a unique ordered representation, then $`\Delta(T+T)\gt0`$.

*Proof.* Use [Kemperman's theorem, in Lev's formulation, Theorem C and types I–IV on pp. 6–7](https://arxiv.org/pdf/math/0508179#page=6). We give the details of the sign argument because the distinguishing shift in the table is one.

First consider an elementary pair $(T,T)$. For type I the only sum is even. For type II we have an arithmetic progression of sums starting at an even element and of odd length, so the excess is positive. For type III the sumset is a translate of a subgroup of odd order $2|T|-1$, hence consists of even elements since it contains a double. For type IV, $T$ occupies half a coset $x+H$, and its sums miss just one point of $2x+H$. If $H$ has only even elements the assertion follows. Otherwise its generator is odd. An omitted even point would have two preimages under doubling on $x+H$. Reflection in this point would exclude these two fixed points and allow at most one from every remaining pair, contradicting $`|T|=|H|/2`$. Thus the omitted point is odd, as required.

In the non-elementary case the theorem gives a nontrivial proper subgroup $H$. Outside one exceptional coset, $T$ is a union of full $H$-cosets. The two exceptional cosets in the theorem must be identical because their sum in the quotient has a unique representation and the two sets are the same. The exceptional part paired with itself is elementary. All other occupied sum cosets are full. If $H$ contains an odd element, only the exceptional sum contributes to $\Delta$, and the elementary argument applies to it. If $H$ contains only even elements the quotient is even cyclic. The quotient pair satisfies the same size equality and has a uniquely represented sum, so by induction its sumset has excess at least one. Lifting it in full gives excess at least $|H|$, and fewer than $|H|$ elements have to be removed. $\square$

In particular two shifted critical sums of the same size, one shifted by an even number and the other by an odd number, cannot coincide under these hypotheses.

## 8. The last row of the table

Section 6 reduced this row to $X,Y$ full modulo $2u$, of total density greater than $3/4$. Each shifted self-sum misses $C$. By (18) each projection modulo $k$ has size at most $m$, and the sizes are even. Thus both sizes are $m$, since $2m=3u+1$. Each self-sum has stabilizer index $2u$ by Section 5, because the index must divide $2u$ and the density exceeds $3/8$. In $G_{2u}$ each of the two shifted sumsets therefore has size at least $m-1$ and misses $\pi_{2u} E$ of size at least $(u+1)/2$. Equality holds, so both are precisely the complement of that projection. This contradicts Lemma 9 for the two unshifted sums, as the shifts are 0 and 1.

## 9. Two useful descriptions of $E$ in the adjacent case

In the first row the sums $0,2u$ in $P+P$ have unique representations, by (14) and adjacency. The Kemperman–Scherk inequality ([Lev, Theorem B](https://arxiv.org/pdf/math/0508179#page=5)) gives $`|P+P|\ge 2|P|-1=2u+1`$. Thus $P+P=V$.

Here is a projection observation that we will use twice. Suppose $D\mid u$, write $u=Dv$, and suppose $V$ is full over $(D-1)/2$ nonzero residues modulo $D$ and has its other $2v+1$ elements over 0. Then $E$ is full over $(D-1)/4$ residues modulo $D$ with exactly $v$ elements over one further residue. The sums of the last part with itself, shifted by one, lie over 0.

Indeed $`|\pi_D E|\ge(D+3)/4`$ by size and its shifted sumset has at most $(D+1)/2$ elements. If that sumset has stabilizer index $g\mid D$, then $`|\pi_g E|\ge(g+3)/4`$, so its size modulo $D$ is at least $`(D/g)(g+1)/2`$. This forces $g=D$, $`|\pi_D E|=(D+3)/4`$, and every allowed sum residue is hit. Two distinct positions giving 0 would contain at least $8v-3v=5v$ elements between them, filling the whole coset of size $4v$, which is forbidden. The diagonal over 0 is unique since $D$ is odd. Its input position has at least $v$ members. To prove it has exactly $v$, apply Kneser's theorem inside the kernel of order $4v$. Its shifted sums have size at most $2v-1$, since they avoid $0,2u$. They are skew by (14). Thus the skew size bound of Section 1 gives at most $v$ members.

**A sign forced by the endpoints.** We claim that in the adjacent case

```math
 \Delta(E)=
 \begin{cases}
 (-1)^f &\text{if }a=0,
 \\ -(-1)^f &\text{if }a=2u,
 \end{cases}
 \qquad f=(b-u)/(2u).
 \tag{21}
```

Apply Kemperman's theorem as in Lemma 9 to $(P,P)$. We allow $H=G_k$ for an elementary pair. Both $a,b$ lie in the elementary exceptional part, since a diagonal from a full coset of a nontrivial subgroup has multiple ordered representations. Thus the exceptional coset contains $b-a$ as a difference, of order four. Since $a,b$ lie in the subgroup generated by this difference, the coset is $H$ itself. Write $|H|=4v$, $D=u/v$. The exceptional part has two uniquely represented sums, so types I, III, IV are impossible. It is an arithmetic progression, and its size is congruent to $u+1$ modulo $4v$. As $`D\equiv1\pmod4`$, the size is $v+1$. Its endpoints are $a,b$ in some order, and we write the progression from $a$ to $b$ with difference $\delta$. The order of $\delta$ is at least $2v+1$, hence $4v$. In particular

```math
 b-a=v\delta,\qquad
 V\cap H=2a+\delta\cdot[0,2v].
```

All other occupied cosets of $V$ are full, so the preceding observation applies. The exceptional $v$ elements of $E$ have shifted sums in $`2a+\delta\cdot[1,2v-1]`$. They form a progression of difference $\delta$ starting at $c$ with $2c+1=2a+\delta$ in $G_k$. To check this, work in $H$ with $\delta$ as generator after choosing an origin in the exceptional coset. The sumset is in an interval of length $2v-1$ in $G_{4v}$. Fixing one summand first puts the input in a translate of such an interval. If its integer span there is $l$, the sums of its extreme points give three terms with step $`l\le2v-2`$ in the output interval. They cannot cross the complementary gap, so $`2l\le2v-2`$. The $v$ points therefore fill the progression, including when $v=1$.

Each full coset of $E$ contributes zero to $\Delta$ since $D$ is odd. The remaining progression has odd length and odd difference, contributing $(-1)^c$. This is positive exactly when $`\delta\equiv1\pmod4`$. Since $`v\equiv u\equiv1\pmod4`$, this gives (21). Moreover $`\Delta(\pi_{2u} E)=\Delta(E)`$ as the full cosets still have equally many of each parity and the exceptional progression remains injective upon reduction. Its step has order $2v$ after reduction.

## 10. When $R$ is full modulo $u$

Here and below only the first two rows remain. First consider the possibility that $R$ is full over $2n$ positions modulo $u$. These are nonzero positions. We will show that the second row is impossible and in the first row $X$ has $m$ occupied positions modulo $k$, with a single diagonal giving all hits on $P$ in $X+X+e$ modulo $k$.

For the first row we may apply the projection observation in Section 9 with $D=u$. Indeed $V=P+P$ is full on every nonzero class it hits modulo $u$, because any such representation uses $R$. Over 0 the only possible sums are from $a,b$ since a full class there is forbidden. Thus exactly three positions occur over 0. It follows that $E$ contains $2n$ full positions modulo $u$. In either row, each of $T=X,Y$ has its shifted self-sum avoiding $2n$ full classes modulo $u$.

By (20), $`|\pi_u T|\ge3n+1`$. If the self-sum modulo $u$ has stabilizer index $g$, its size is at least

```math
 \frac ug(2|\pi_g T|-1)
 \ge\frac ug\left(2\frac{3g+5}8-1\right)
 =\frac{3u+u/g}4.
```

Here $`|\pi_g T|\gt3g/8`$ follows by projecting more than $3u/8$ positions, and $`g\equiv1\pmod8`$. The sumset size is at most $6n+1=(3u+1)/4$. Thus $g=u$, $`|\pi_u T|=3n+1`$, and the shifted sumset covers every allowed position.

We need a quantitative bound on conflicts at the next digit. If $M,N$ are nonempty periodic sets and $M+N+l$ misses $T=X$ or $Y$, then

```math
 d(M)+d(N)\le 13/20.
 \tag{22}
```

In fact by Kneser's theorem the left side is at most $`(j+1-|\pi_j T|)/j`$ for the least period $j\ge2$ of $M+N$. Put $`g=\gcd(j,u)`$.

* If $g=1$, (20) shows that the $3n+1$ classes over $u$ have total deficit less than $3/4$ in relative densities. A class of greatest density therefore occupies a fraction greater than $`1-3/(4(3n+1))`$ of the positions modulo $j$, by coprimality. Since $n\ge2$ and $j\ge2$, this suffices.
* If $j=g\gt1$, use $`|\pi_j T|\ge(3j+5)/8`$ and $j\ge17$. This gives at most $`5/8+3/(8j)\le11/17`$.
* In the remaining cases $g\ge17$ and $j\ge2g$. By (20) and $`z_*\gt5/16`$ we have $`d(T)\gt3/8-3/(16k)\gt 37/100`$. For $j\ge50$ this suffices. Below 50 the only possibility is $g=17$, $j=34$ since $`g\equiv1\pmod8`$. Then $`|\pi_j T|\ge13`$ suffices.

Now $X+X+e$ hits 0 modulo $u$, with $e=0$ in the second row. This must be a unique diagonal, since a distinct pair would cost one in the relative densities over $u$, more than their entire deficit. Consider the four positions of $X$ modulo $k$ over this diagonal input. By (20) their relative densities sum to more than $`1+z_*\gt13/10`$. If two occupied positions there give $a$ or $b$ in the shifted sum modulo $k$, the sum of their relative densities is at most $13/20$, by (22) applied to the corresponding fibers, whose sum after an integer shift must avoid $X$ or $Y$. This counts a diagonal twice.

In the second row the diagonal input modulo $u$ is 0 and each of its four lifts doubles to $0$ or $2u$. Thus all four densities are at most $13/40$, a contradiction.

In the first row the two forbidden sums among the four lifts correspond in $G_4$ to two consecutive target residues, since $a-b=\pm u$ modulo $k$. The pairs form a path on four vertices, with a loop at each endpoint. Indeed the two reflections generate a translation by one, so the graph is connected, and one reflection has two fixed points while the other has none. If both interior positions are occupied they contribute at most $13/20$ in total, and the two endpoints together contribute at most $13/20$. If exactly one interior position and its adjacent endpoint are occupied, their combined contribution is at most $13/20$. These bounds force just one interior position and the endpoint far from it to be occupied. Thus there is one diagonal hit. There are at most $`4(3n)+2=m`$ occupied positions modulo $k$, hence exactly $m$ by (20), as claimed.

## 11. When $R$ is not full modulo $u$

For either $T$ whose shifted self-sum misses $B$, reconsider (16). Except for index $k$, the only possibility under (20) is index $2u$ with $P$ full modulo $2u$. We detail the rounding to justify this assertion.

* For odd $j$ all divisors are 1 modulo 8, and $`r\ge(j+3)/4`$ even when $j=u$, by our present assumption on $R$. The bound $`|\pi_j T|\le3(j-1)/8`$ gives $`kd(T)\le3u/2-3L/8`$, too small since $L\ge4$.
* For $j$ twice an odd number, if $`t\ge(j+2)/4+1`$ then $`kd(T)\le3u/2-L/4`$ by (16), too small. Otherwise Lemma 7 applies.
* For $4\mid j$ and $L\gt1$, we have $`j\equiv4\pmod{32}`$ and $L$ is an odd divisor of $u$, at least 17. Here $`r\ge j/4`$. If $`r\ge j/4+1`$, the rounding in (16) gives $`|\pi_j T|\le3j/8-1/2`$, too small. If $r=j/4$, then $R$ is missing just one position over its projection. Since $L\gt2$, every sum of projected positions lifts to a full coset in $R+R$. This makes the projected sumset skew, contradicting the strict skew bound of Section 1 for unshifted sums in $G_j$.

For the second row at least one of $X,Y$ has density above $3/8$. Index $k$ is impossible for that set by (16), so $P$ is full modulo $2u$. Also $R$ is full modulo $2u$, since the two special positions are $0,2u$. Apply (16) to **both** sets starting at modulus $2u$, as permitted after (17). By the preceding exclusions both indices are $2u$. Each support there has at most $`(3u+1)/4=m/2`$ positions by the first inequality of (16), since $`|\pi_{2u} R|=(u-1)/2`$. Both must have exactly this size by (20). Neither shifted sum can hit $\pi_{2u} P$, since even one hit costs at least half a relative unit modulo $2u$, hence at least one unit in $kd(T)$ compared with $m$. Thus both shifted sums are exactly the complement of $\pi_{2u} P$, of critical size $m-1$. This again contradicts Lemma 9.

For the first row, $P$ cannot be full modulo $2u$, so $T=X$ must have index $k$. By (16), $`|\pi_k X|\le m`$. By (20) equality holds. The shifted sum must hit $P$, since it has size at least $2m-1=3u$ and $|P|=u+1$. The total relative deficit from these $m$ positions is less than one. Thus only one diagonal can give a hit, as any distinct pair or two diagonals would cost at least one.

## 12. Direction of the last conflict

We are left with the first row. In both Sections 10 and 11, a single diagonal of $X$ gives every hit on $P$ modulo $k$. It costs at least $1/2$, so $d(X)\le3/8$. Thus $d(Y)\gt3/8$ and (18) forces $`|\pi_k Y|=m`$. Its shifted self-sum has index $J=k$ or $J=2u$. In either case its image modulo $J$ is the complement of $\pi_J E$ and is of critical size. Indeed for $J=k$ it has at least $2m-1=3u$ elements. For $J=2u$ its size is at least $m-1$, and $`|\pi_{2u} E|\ge(u+1)/2`$.

By Lemma 9 the complement of $\pi_J E$ has parity excess of sign $(-1)^f$. Since reduction modulo $2u$ preserves the excess of $E$ by Section 9, (21) gives $a=2u$. Hence $e=1$. The single diagonal of $X$ hits an odd residue, which must be $b$. In particular it constrains only $Y$.

Let $x$ be the input position of the diagonal, $Z=X[x]$ and $`l=(2x+1-b)/k`$. We need just

```math
 (Z+Z+l)\cap Y=\varnothing
```

in addition to the conditions on positions modulo $k$. We may fill all $m$ positions of $Y$. Indeed a missing fraction $\delta$ in one position can be made up by deleting from $Z$ one side of every occupied pair giving that shifted sum position modulo $k$. As in Lemma 1, this costs at most $`(k/2+1)\delta/k`$ in $d(Z)$, hence at most $\delta/k$ in $d(X)$. This is paid for by the increase $\delta/k$ in $d(Y)$. Take the union of the deletions. The constraints still hold, and by (20) and $S\gt\tau$ the diagonal position remains occupied. We now have

```math
 S\le\frac{2m-1+d(Z)}{k}=\frac34+\frac{d(Z)}k.
```

It remains to bound $d(Z)$. Let $j$ be the index of the stabilizer of $\pi_k(Z+Z)$, and put $t=|\pi_j Y|$. Since $Y$ is full modulo $k$ and $d(Y)\gt3/8$, Kneser's theorem gives

```math
 d(Z)\le\frac1j\left\lfloor\frac{j+1-t}{2}\right\rfloor,
 \qquad t\ge\lfloor3j/8\rfloor+1.
```

Write $g$ for the odd part of $j$. We have $`g\equiv1\pmod8`$. Substitution gives the following bounds.

| Index | Upper bound for $d(Z)$ |
| --- | --- |
| $j=4g$ | $`5/16-1/(4j)`$ |
| $j=g$, $`g\equiv1\pmod{16}`$ | $`5/16-5/(16g)`$ |
| $j=g$, $`g\equiv9\pmod{16}`$ | $`5/16+3/(16g)`$ |
| $j=2g$ | $`5/16+3/(16g)`$ |

In the third row a prime factor congruent to 9 modulo 16 is required, so $g\ge w$ in the notation of Theorem 6. In the last row excess over $5/16$ requires $t=(3g+1)/4$. In this case the total relative deficit of $Y$ above its projection modulo $2g$ is $`t-2g\,d(Y)\lt1/4`$. Thus $Y+Y$ is full above its image modulo $2g$, so its stabilizer index $J$ divides $2g$. Since $J=k$ or $2u$, this forces $g=u\ge w$. We have in all cases $`d(Z)\le5/16+3/(16w)=z_*`$, a contradiction. This completes [Theorem 6](multiples-of-four.md). $\square$
