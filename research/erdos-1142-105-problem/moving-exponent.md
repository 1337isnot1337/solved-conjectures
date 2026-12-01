# A moving exponent and the cofactors it detects

Every odd $n$ divides $2^h-1$ for some even $h$. Write $dn=2^h-1$ with $d$ odd. For a signed integer $s$, take $k=h/2+s$ whenever this is a positive allowed exponent. If $2r\mid h$ and $X=2^{h/(2r)}$, then

```math
d(n-2^k)=X^{2r}-T X^r-1,\qquad T=d2^s.
```

We classify rational polynomial factorizations in this test and give actual proper divisors of allowed differences. The cofactor can vary. The theorem on the number of cofactors bounds a specific algebraic method and leaves unrestricted candidates open.

**Results.** Among odd $1\le d\le D$, the number for which some integer $s$ and some $r\ge1$ make this polynomial reducible over the rationals is of order $D^{1/3}\log D$, with absolute upper and lower constants. For at least a constant times $D^{1/3}\log D$ such cofactors, all sufficiently large integer quotients $n=(2^h-1)/d$ have an allowed nonprime difference, unconditionally. The threshold may depend on $d$. The second assertion applies to every $h$ that gives such a quotient.

## Which polynomials factor

Define $L_0(c)=2$, $L_1(c)=c$ and $L_j(c)=cL_{j-1}(c)+L_{j-2}(c)$ for $j\ge2$. These are the Lucas polynomials for the characteristic equation $Z^2-cZ-1=0$. For positive dyadic rational $T$, the polynomial $X^{2r}-TX^r-1$ is reducible over the rationals exactly in either of the following circumstances.

1. $T=2^v-2^{-v}$ for a positive integer $v$.
2. $T=L_\ell(c)$ for a positive dyadic rational $c$ and an odd prime $\ell\mid r$.

A dyadic rational here is an integer divided by a power of 2. In the second case $X^{2r/\ell}-c X^{r/\ell}-1$ is a factor. This is a specialization of the classical composition and binomial irreducibility criteria. [Capelli's composition theorem](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/A3DB2A793119E65992D19BC4D21B0828/S0008439500052322a.pdf/new-proofs-for-two-theorems-of-capelli.pdf) · [Koley and Reddy on binomial irreducibility](https://arxiv.org/abs/2006.03787)

**Proof.** Let $\alpha>1$ be the positive root of $Z^2-TZ-1$. If $\alpha=a/b$ is rational in lowest terms, the fraction $T=(a^2-b^2)/(ab)$ is reduced because $\gcd(a^2-b^2,ab)=1$. Thus $ab$ is a power of 2, whence $b=1$ and $a=2^v$. This gives case 1 and its factorization already in $X^r$.

Otherwise $F=\mathbb Q(\alpha)$ is real quadratic and $\alpha$ has norm $-1$. The degree of $\alpha^{1/r}$ over the rationals is twice its degree over $F$, since its power of exponent $r$ generates $F$. Reducibility is therefore equivalent to reducibility of $Y^r-\alpha$ over $F$. If this binomial has a monic proper factor of degree $j$ with $1\le j<r$, its constant coefficient is $\alpha^{j/r}$ times a root of unity, including the sign. The coefficient is real, so that root is $1$ or $-1$. Bézout's identity now puts $\alpha^{\gcd(j,r)/r}$ in $F$. In particular $\alpha=\beta^\ell$ in $F$ for a prime $\ell\mid r$, with $\beta>1$. Its norm rules out $\ell=2$. For odd $\ell$, the norm of $\beta$ is $-1$. Its trace is $c=\beta-1/\beta>0$ and the trace of $\beta^\ell$ is $L_\ell(c)=T$. The monic integer polynomial $L_\ell$ takes a reduced rational of denominator $b$ to one of denominator $b^\ell$, so $c$ is dyadic. Conversely the two roots of $Z^2-cZ-1$ raised to the power $\ell$ have product $-1$ and sum $T$. This gives the stated polynomial factor.

## Counting the possible odd parts

The odd part of a positive dyadic rational $T$ is the unique positive odd integer $d$ with $T=d2^s$ for an integer $s$. Case 1 gives $d=2^{2v}-1$, with $O(\log D)$ possibilities. For an odd prime $\ell$, the polynomial $L_\ell$ has nonnegative coefficients, leading term $c^\ell$ and linear term $\ell c$. Indeed the recurrence gives constant term 2 in every even degree, and the coefficient of $c$ in odd degree therefore increases by 2 at each step.

If $c$ is odd integral, the recurrence modulo 2 has period three. Thus $L_\ell(c)$ is odd unless $\ell=3$, in which case $L_3(c)=c(c^2+3)$ has 2-adic valuation exactly 2. Consequently $c^\ell\le4D$. Also $L_\ell(c)\ge L_\ell(1)=\phi^\ell-\phi^{-\ell}$, where $\phi=(1+\sqrt5)/2$. This bounds $\ell$ by $O(\log(2D))$.

If $c=2^v a$ is even integral with $a$ odd, then $L_\ell(c)/c$ is odd by the linear coefficient. Hence $d\ge 2^{v(\ell-1)}a^\ell$. For each $\ell$, summing the resulting bounds for the number of $a$ over $v\ge1$ gives $O(D^{1/\ell})$ with an absolute constant. Necessarily $\ell\le1+\log_2 D$.

If $c=a/2^u$ in lowest terms with $u\ge1$, then $d=2^{u\ell}L_\ell(c)$ is odd. Its leading and linear terms give $a^\ell\le D$ and $\ell a2^{u(\ell-1)}\le D$. There are $O(D^{1/3}\log D)$ pairs $(a,u)$ when $\ell=3$. Summing over all $\ell\ge5$ gives $O(D^{1/5}(\log D)^2)$ possibilities. Together the three cases prove the upper bound.

For the lower bound let $a$ run over odd integers between $D^{1/3}/4$ and $D^{1/3}/2$, and take $1\le u\le (\log_2 a)/2$. The resulting odd parts are

```math
d=a^3+3a4^u,\qquad
L_3(a/2^u)=d/2^{3u}.
```

For fixed $a$ these increase strictly with $u$. They all lie strictly between $a^3$ and $(a+1)^3$, since $4^u\le a$. Distinct $a$ therefore give disjoint sets, and the displayed choices give $\gg D^{1/3}\log D$ distinct cofactors at most $D$.

## Turning the factors into composite differences

Fix one of those lower-bound cofactors. If $n=(2^h-1)/d$ were a sufficiently large candidate then $13\mid n$, because 2 has order 12 modulo 13 and the differences for the first 12 positive exponents all exceed 13. Thus $12\mid h$. Take $r=3$, $X=2^{h/6}$ and $k=h/2-3u$. For large $h$ this is positive. The factor $P=X^2-(a/2^u)X-1$ is an odd positive integer when $h/6>u$. It divides $d(n-2^k)$ as an integer: the polynomial quotient has coefficients in the dyadic rationals by division by a monic polynomial over that ring, and an odd integer divisor in that ring divides an integer in the ordinary sense. For fixed $d,a,u$, both $P$ and the complementary factor tend to infinity with $h$, having leading terms $X^2$ and $X^4$. Once they exceed $d$, their product divided by $d$ exceeds either factor. The same cancellation argument as in the [square criterion](dyadic-quotients.md) gives a composite positive $n-2^k$ and hence $2^k<n$.

A small cofactor illustrates why allowing the exponent to depend on $h$ matters. For $d=11$, no $1+11\cdot2^j$, $j\ge1$, is a perfect power. For a square $v^2$ its odd root $v\ge3$ gives consecutive coprime integers $(v-1)/2$ and $(v+1)/2$ whose product has odd part 11. The odd member must be 1 or 11. The first gives $v=3$ and odd part 1. In the second case the even neighbor is 10 or 12 and contributes an additional odd prime. For an odd prime exponent $e\ge3$ the odd factor $1+v+\cdots+v^{e-1}\ge13$ of $v^e-1$ cannot divide $11\cdot2^j$. Hence a fixed difference treated as a binomial $X^r-(1+11\cdot2^j)$ never factors over the rationals, by the positive-radical argument above.

In contrast, $L_5(1)=11$. If $n=(2^h-1)/11>105$ is integral, then $10\mid h$ by the order of 2 modulo 11. With $X=2^{h/10}$, the product $11(n-2^{h/2})=X^{10}-11X^5-1$ has the factor $X^2-X-1$. For $h\ge30$ the latter exceeds 11 and the complementary factor exceeds $X^8/2>11$, since $X\ge8$. The only remaining exponent with $n>105$ is $h=20$. There $n=95325$ and $n-2^5=11\cdot8663$. This excludes the entire cofactor-11 family unconditionally.

For a fixed integer $n$, only [finitely many even multiples of its binary period](period-lifts.md) can give such a factor at any allowed exponent.

The count concerns rational polynomial factors in the displayed substitution. An irreducible polynomial can still take composite integer values. A general candidate also permits other exponent choices, for which this classification supplies no factor.

The [finite cross-check](check_moving_exponent.py) compared the criterion against polynomial factorization in python-flint 0.9.0 for all odd $d\le97$, shifts from $-6$ to 4 and $1\le r\le12$. The two calculations agreed on all 6,468 polynomials, including 77 reducible ones.
