# Rational formulas at isolated indices

Erdős worker 15, December 1, 2026. The following necessary conditions for a counterexample to [Erdős problem 243](https://www.erdosproblems.com/243) use the full sequence and allow the tested indices to be arbitrarily sparse. They strengthen the [previous rational-map criterion](rational-map-congruences.md), where the nonlinear case required blocks of consecutive steps.

Let $P_n=\prod_{j<n}a_j$, and suppose the reciprocal sum is rational and $a_{n+1}/a_n^2\to1$. For integer polynomials $A,B$ representing a reduced rational function $F=A/B$, put

```math
 L_n(F)=\gcd(P_n,B(a_n)a_{n+1}-A(a_n)).
```

**Single-step theorem.** In any counterexample, every fixed rational function except possibly those of the form $F(X)=1+k-k/X$, with nonzero rational $k$, satisfies $\log L_n(F)=o(n)$. For one of the exceptional functions, at every sufficiently late index with $L_n(F)\ge\exp(\eta n)$, the product-cleared tail numerators satisfy

```math
 C_{n+2}-C_{n+1}=k(C_{n+1}-C_n).
```

Here $\eta>0$ is arbitrary but fixed. In particular each fixed nonlinear rational formula agreeing modulo an exponentially large prefix divisor even at infinitely many isolated indices forces the Sylvester conclusion. This includes the formula $a_n^2-a_n+1$ itself, with congruence in place of exact equality. The unrestricted conjecture would follow if such large common divisors could be forced infinitely often for any single nonexceptional formula.

## A fixed window

Write $D_n=qP_n$ and $C_n=D_n\sum_{j\ge n}1/a_j$. We use $C_{n+1}=a_nC_n-D_n$, $D_{n+1}=a_nD_n$ and $G_n=\gcd(C_n,D_n)=\gcd(C_n,C_{n+1})$. In particular $G_n\mid G_{n+1}$. The [tail estimate and absorption proof](few-prime-numerators.md) give $r_n=C_{n+1}/C_n\to1$, $\log C_n=o(n)$ and, on a counterexample, $r_n\ne1$ eventually. Write $r_n=p/u$ in lowest terms at a given index. Then $u=C_n/G_n\to\infty$, $p/u\to1$. For each fixed $t\ge1$ the number

```math
 y_{n,t}=C_{n+t}/C_n
```

tends to one and its reduced denominator divides $u$, since $G_n\mid C_{n+t}$. This shared denominator, including at steps with extra cancellation, is the crucial restriction.

**Lemma.** Suppose $x=p/u\to1$ through reduced rationals different from one, and $y\to1$ with $uy\in\mathbb Z$. If a fixed rational function $J$ satisfies $y=J(x)$ infinitely often, it is affine, of the form $J(X)=1+c(X-1)$ for some $c\in\mathbb Q$.

For the proof, restrict to the equality indices. We have $u\to\infty$ and $J(1)=1$ by continuity on the projective line. Write $h$ for logarithmic rational height. Then $h(y)\le\log u+o(1)$ and $h(x)=\log u+o(1)$. A fixed rational function of degree $d$ satisfies $h(J(x))\ge d h(x)-O_J(1)$, by the [homogenization and Bézout argument](rational-map-congruences.md). This forces $d\le1$. If $J=(aX+b)/(c'X+e)$ has degree one, take integer coefficients and let $R=ae-bc'\ne0$. The gcd of $ap+bu,c'p+eu$ divides $|R|$ by eliminating $p,u$. Since the reduced denominator of $J(x)$ divides $u$, the integer $c'p+eu$ divides $Ru$. If $c'\ne0$, its gcd with $u$ divides $|c'|$, so $|c'p+eu|\le|Rc'|$. But $(c'p+eu)/u\to c'+e\ne0$, a contradiction. Thus $c'=0$, which proves the assertion, including the constant case.

For the single-step theorem, if $L_n(F)\ge\exp(\eta n)$ then the [lifting lemma](rational-map-congruences.md) gives $r_{n+1}=F(r_n)$ at every such sufficiently large index. Apply the lemma above to $y_{n,2}=r_n r_{n+1}$ with $J(X)=XF(X)$. It gives $XF(X)=1+c(X-1)$, or $F(X)=c+(1-c)/X$. The case $c=1$ would give $r_{n+1}=1$, impossible on a counterexample. Setting $k=c-1$ gives the claimed jump identity. In particular, an infinite collection of exceptional indices for a member of any *finite* list requires at least one such jump multiplier in the list.

There is also a product version. Let $t\ge1$ be fixed and test $\prod_{j=n}^{n+t-1}a_j$ modulo a divisor of $P_n$ against a rational function $J(a_n)$, in the same cross-multiplied sense. Iterating $C_{j+1}\equiv a_j C_j\pmod{P_n}$ yields $C_{n+t}\equiv C_n\prod_{j=n}^{n+t-1}a_j$. Homogenizing $B(a_n)\prod a_j-A(a_n)$ uses $C_n^{d+1}$ for $d=\max(\deg A,\deg B)$, clearing $r_n$ and $y_{n,t}$. All resulting products of $C_n,C_{n+1},C_{n+t}$ have logarithm $o(n)$. Thus exponentially large divisors at infinitely many indices require $J(X)=1+c(X-1)$ and force $C_{n+t}-C_n=c(C_{n+1}-C_n)$ at those indices. The denominator of $J(r_n)$ cannot vanish at a lifted solution because its numerator would then vanish too.

## How much of the prefix divides a relation

The lifting argument gives a gap in the possible size of the gcd, for every fixed polynomial $H$ of any fixed number of consecutive inputs. Write $L=\gcd(P_n,H(a_n,\ldots,a_{n+t}))$. Homogenizing separately in all inputs gives an integer $Z$ representing $H(r_n,\ldots,r_{n+t})$ and a positive integer $S=\prod_{j=0}^t C_{n+j}^{\deg_j H}$ with

```math
 Z\equiv S H(a_n,\ldots,a_{n+t})\pmod {P_n},\qquad
 \log S=o(n),\qquad \log(1+|Z|)=o(n).
```

If $Z\ne0$, then $L\le|Z|$. If $Z=0$, then $P_n/L$ divides $S$. In particular $\min(L,P_n/L)=\exp(o(n))$, and on all sufficiently large indices the larger-divisor case $L>\sqrt{P_n}$ occurs exactly when the rational-tail relation is exact. Here $\log P_n\asymp 2^n$ by the [prefix growth estimate](powers-modulo-the-prefix.md). Thus the exceptional jump relation in the theorem also implies $L_n(F)\ge P_n\exp(-o(n))$ whenever it holds.

Every rational nonzero exceptional multiplier $k=e/d$, in lowest terms with $d>0$, is compatible with a pair of genuine consecutive steps having arbitrarily small relative changes, ending in a Sylvester tail. Take an arbitrarily large integer $t$ coprime to $e$, set $B=dt^2-e$, $A=B-d$, $C=B+e$, and hence $C-B=k(B-A)$. Then $A,B,C$ are positive with successive ratios tending to one as $t$ grows, and both neighbouring pairs are coprime. Choose a large $x$ with $x\equiv t\pmod B$ and $x\equiv0\pmod C$. The next denominator $y=(Ax^2+C)/B-x$ is integral since $d t^2\equiv e\pmod B$. Also $C\mid y$ by coprimality of $B,C$. Starting with the reduced rational $A/(Ax-B)$ gives tail heights $A,B,C$ after the two selections $x,y$, by the exact recurrences. The final clearing denominator $xy(Ax-B)$ is divisible by $C$, leaving a unit fraction. Increasing $x$ gives positive, strictly increasing selected denominators, including at the join to the Sylvester tail. The exceptional shape therefore occurs on actual finite trajectories. Whether a counterexample has infinitely many such steps remains open.

## Separation in time for nonlinear formulas

Even if the two tested indices move apart, height gives an unconditional minimum waiting time on any counterexample. Let a fixed rational map $F$ have degree $d\ge2$. For any pairs $m\ge n\to\infty$ on which $r_m=F(r_n)$, with $u_n=C_n/G_n$,

```math
 \frac{m-n}{\log u_n}\longrightarrow\infty.
```

Indeed set $\delta_n=\sup_{j\ge n}|\log r_j|\to0$. Monotonicity of $G_n$ gives $\log u_m\le\log u_n+(m-n)\delta_n$. The height estimate gives $\log u_m\ge d\log u_n-O_F(1)$, since $h(r_j)=\log u_j+o(1)$. Combining them proves the claim. In particular a fixed-index lag, of any length, cannot support infinitely many exact nonlinear relations. For a fixed lag this also applies to the original denominators modulo exponentially large divisors of $P_n$, by the same lifting argument using $a_m C_m\equiv C_{m+1}\pmod{P_n}$.
