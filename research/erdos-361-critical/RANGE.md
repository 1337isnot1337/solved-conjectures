# The optimal inverse range and arithmetic limit sets

This companion to the [integer-cutoff proof](PROOF.md) treats Problems 9.2 and 9.3 in [Matijasevick, *Forbidden subset sums in a linear range*, v1](https://arxiv.org/pdf/2611.17205v1#page=15). As there, $F(N,t)$ is the largest size of a subset of $[1,N]$ without a subset summing to $t$. Write $q(t)$ for the least positive integer not dividing $t$.

## 1. Statements

Fix a prime power $q$. For fixed $s$ with $q(s)=q$ let $t=sT$. The range constant $\theta_q$ is the infimum of the $\theta$ for which the following holds for every such $s$ and every $\varepsilon>0$. For all sufficiently large $T$ and all positive integers $N$ with $`\theta N\le t`$, a subset of $[1,N]$ of size at least $`N/q+\varepsilon T`$ must represent $t$ with at most $`2^{q-2}(\lceil 2s/\varepsilon\rceil+1)`$ distinct terms. This is Theorem 1.2 with the range modified as in Proposition 3.1 of the source.

**Theorem A.** If $p$ is the least prime at least $q$, then

```math
\boxed{\displaystyle
\theta_q=\max\left\{q-2+1/q,\ (p-1)(2-p/q)\right\}.}
```

For example, $\theta_8=25/4$, $\theta_9=70/9$ and $\theta_{25}=24-12/25$. The cases where $q$ or $q+1$ is prime were already known. For $q\ge8$, if the infimum is instead taken for one fixed $s$, the same formula holds with the least prime at least $q$ **not dividing $s$**.

The argument gives a second conclusion for [Erdős 361](https://www.erdosproblems.com/361). For real $x\ge2$ and $k=\lfloor x\rfloor$ put

```math
B(x)=\max\left\{1-\frac{x}{k+1},\ \frac{x}{(k+1)(k+2)}\right\},
\qquad
V_d(x)=\frac{2-x/(d-1)}d\quad(d\ge2).
```

**Theorem B.** Let $t/N\to x\ge23$ as $N\to\infty$. Then

```math
\frac{F(N,t)}N=\max\left\{B(x),\ \frac1{q(t)},
\ \max_{\substack{d\text{ prime},\ d\le 2(k+3)\\ d\nmid t}} V_d(x)\right\}+o(1),
\tag{1}
```

where an empty maximum can just be omitted. Thus for $`0<c\le1/23`$ all limit points of $`F(\lfloor ct\rfloor,t)/t`$ are obtained by setting $x=1/c$, evaluating the maximum for each residue class of $t$ modulo $`\mathop{\mathrm{lcm}}(1,\ldots,2(k+3))`$, and multiplying by $c$. One can ignore $1/q(t)$ when $q(t)>k+3$ since $B(x)\ge1/(k+3)$. Every residue class occurs infinitely often. For $`22/23\le c<1`$, take the limit set at $1-c$ and add $c-1/2$ by the [lower-envelope paper, Lemma 2.2](https://github.com/ChanTinPing/Erdos-361/blob/a38a1eef97dee85f04db2d99a90a4cf3857c71c7/paper/main.pdf). The conclusion here is an explicit finite set, supplementing the previously known extreme values.

We will also obtain the formula

```math
\frac{F(N,t)}N=\max\left\{\frac1q,
\ \max_{\substack{d\text{ prime},\ d\le 2q\\ d\nmid t}} V_d(x)\right\}+o(1)
\tag{2}
```

if $q(t)=q\ge8$ is fixed and $`q-2+1/q\le x\le q-1`$.

The [two-window supplement](GAPS.md) extends Theorem B to $x\ge7$.

## 2. The structural assertion

We prove a single assertion with two sets of parameters. Let $Q$ be fixed and let $t/N\to x$, with all positive integers strictly smaller than $Q$ dividing $t$. Use either of the following hypotheses.

- **A.** $Q\ge8$ is an integer and $`Q-2+1/Q\le x\le Q-1`$.
- **B.** $Q\ge24$ is real, $`k=\lfloor x\rfloor\ge Q-3`$ and $`B(x)\le1/Q`$.

In A we also have $`B(x)\le1/Q`$. This follows by substitution on $[Q-2+1/Q,Q-1)$ and at the endpoint. In both cases the integer $h=\lfloor x\rfloor$ satisfies $h\ge3Q/4$.

Suppose along a sequence there are avoiding sets of limiting density $\rho_0>1/Q$ relative to $N$. By the [midpoint transfer in Section 3](PROOF.md), deleting $o(N)$ elements gives a set generating an additive monoid omitting $t$. Denote that monoid by $S$, including zero. Pass to a subsequence such that

```math
|S\cap[1,N]|/N\longrightarrow\rho\ge\rho_0>1/Q .
```

**Assertion.** After passing to a further subsequence, there is a fixed prime $`Q\le d<3Q/2`$ which does not divide $t$, and a unit $u$ modulo $d$ for which

```math
S\cap[0,N]\subseteq\{n:n\equiv0\text{ or }u\pmod d\},
\qquad
\rho\le V_d(x).
\tag{3}
```

In A the residue $u$ is necessarily $-t$ modulo $d$.

All limits below may be taken on further subsequences. In particular any bounded integer parameter can be fixed, and any fixed finite collection of residues and normalized counts or endpoints can be assumed to stabilize or converge. When discussing a minimum of a residue class we use only the points through $N$.

Here are two tools.

**Prefix estimate.** Consider $S\cap[1,Y]$ where $Y/N\to y>0$, and suppose its count divided by $N$ tends to $w>0$. Its gcd $g$ is bounded. If $g$ divides $t$, then

```math
x/2\le\sum_{j\ge1}(y-jgw)_+,\qquad v_+=\max(v,0).
\tag{4}
```

Indeed, adjoin zero, divide by $g$, and apply the reflection and growth estimate (2) of the [integer-cutoff proof](PROOF.md) with a sufficiently large fixed number of folds. The normalized maximum before division is at most $y+o(1)$. In particular, for $0<y\le1$,

```math
gw\le\frac{y^2}{x+7y/8}.
\tag{5}
```

For $l$ positive summands on the right of (4), $`gw\le(2ly-x)/(l(l+1))`$. Here $l\ge2$ since $x>2$. With $v=x/y$, use
$`(2l-v)(v+7/8)\le(l+7/16)^2\le l(l+1)`$.
It follows already that the gcd of $S\cap[1,N]$ is one. Indeed it is smaller than $Q$ by density, so divides $t$, and a gcd at least two contradicts (5) since $`2(x+7/8)>Q`$.

**Dense multiples.** Suppose there are $H$ missing positive multiples of $d$ through an integer $Y$ and $`\lfloor Y/d\rfloor\ge 2H+1`$. Every multiple of $d$ strictly larger than $Y$ belongs to $S$. Indeed, in units of $d$, at a first missing integer $z$ above the cutoff, the $\lfloor z/2\rfloor$ disjoint unordered pairs of positive integers summing to $z$ must all be broken, including the singleton pair when $z$ is even. The same argument for numbers at or below the cutoff shows that every multiple above $d(2H+1)$ belongs to $S$. We always have a positive linear margin in the cutoff condition.

## 3. What a bounded quotient forces

Use Kneser's theorem in a finite abelian group in the following form. After quotienting by the stabilizer of a sumset, the size of that sumset in the quotient is at least the sum of the image sizes minus the number of additions. This applies also to repeated summands. A period of any partial sum is a period of the whole sum.

Suppose $S\cap[0,N]$ projects to $C$ modulo some bounded integer, with $hC$ missing the target residue. Reduce the modulus by quotienting out the stabilizer of $hC$ first, and call the resulting order $d$. Thus $hC$ in this notation is aperiodic, still omits $t$ and contains zero. In particular $d\ge Q$. We show that $C$ has only two elements. Here is the extra constraint from closure in the original interval.

For $0\le z\le1$ let $C_z$ consist of the classes of elements through $zN$. Each class with minimum $a$ contains at most $(N-a)/d+1$ elements through $N$. Integration of the indicators for $z\ge a/N$ therefore gives

```math
\int_0^1 |C_z|\,dz\ge d\rho-o(1)>d/Q .
```

Choose $z$ so that for $X=C_z$ and $Z=C_{1-z}$ we have $`|X|+|Z|>2d/Q`$. Crucially $X+Z\subseteq C$ by closure. Let $H$ be the stabilizer of $h(X+Z)$, write $w=|H|$, $D=d/w$, and use bars for images in the quotient. Put $s=|\bar X|+|\bar Z|-2$. Since the sumset contains zero and misses $t$, we have $D\ge Q$. Kneser gives

```math
hs+2\le D <(s+2)Q/2.
\tag{6}
```

In particular $s\ge1$. Also $s\le2$. For $s=3$, the left endpoint is at least $3Q-4$ in A or $3Q-7$ in B, each at least $5Q/2$. The contradiction only increases with $s$.

For $s=1$ or 2, (6) gives $2D/Q\ge s+1$. Thus $`|X|+|Z|>(s+1)w`$. Across the $s+2$ occupied cosets counted in the two sets, the total number of holes is strictly less than $w$. Each pair of occupied cosets from opposite sets therefore sums onto a full coset by pigeonholing. The projected sum $`\bar X+\bar Z`$ is aperiodic as its $h$-fold sum is, hence has at least $s+1$ elements. So $C$ contains at least $s+1$ full cosets.

If $C$ had any further point then $`|C|\ge(s+1)w+1`$, so aperiodicity of $hC$ gives $`|hC|\ge h(s+1)w+1>d`$ by (6) and $h\ge3Q/4$. Thus $C$ consists of just those full cosets. This forces $w=1$ by aperiodicity. Either $C$ has two elements, or

```math
|C|=3,\qquad 2h+2\le d<2Q.
\tag{7}
```

### Excluding the three classes

Write $`C=\{0,u,v\}`$. It generates the whole group by the gcd observation. Since $hC$ is aperiodic, Kneser applied to $\lfloor h/2\rfloor$ copies of $2C$ and possibly one copy of $C$ shows that $`|2C|\le5`$. Otherwise $`|hC|\ge 2h+1+\lfloor h/2\rfloor>d-1`$, using $h\ge Q-2$ in A and $h\ge Q-3$ in B. A collision among $0,u,v,2u,u+v,2v$ leaves just these possibilities after interchanging $u,v$ if needed.

1. The three classes are $0,u,-u$ or $0,u,2u$, with $u$ a generator.
2. The modulus is even and one of the classes is $d/2$, or the two nonzero classes differ by $d/2$.

In the even case $d/2<Q$ divides $t$, so the target is $d/2$ modulo $d$. This excludes the presence of $d/2$ in $C$. It also excludes $0,u,2u$ in case A for even $d$. Indeed $d=2Q-2$ there and the target is reached with $\lceil(Q-1)/2\rceil\le h$ terms.

Write $\alpha,\beta$ for the limiting minima of the two nonzero classes divided by $N$, and $\lambda$ for the limit of $d$ times the number of missing positive multiples of $d$ through $N$, divided by $N$. In the opposite pair and in the pair differing by $d/2$, each nonzero class doubles outside $C$, so $\alpha,\beta\ge1/2$. For the latter statement, doubling a member of the pair to zero would give the excluded class $d/2$, and doubling one to the other also forces one member to be $d/2$. In the progression $0,u,2u$ the bounds are $\alpha\ge1/3$, $\beta\ge1/2$ and $\alpha+\beta\ge1$, by considering residues $3u$ and $4u$ outside $C$. Thus with $\Delta=2-d/Q$,

```math
1\le\alpha+\beta,\qquad
\alpha+\beta+\lambda\le 3-d\rho<1+\Delta .
```

In all cases $\lambda<\Delta$, and each nonzero minimum is at most $`2/3+\Delta`$, or $`1/2+\Delta`$ when both are at least $1/2$.

We can reach the target **residue** with at most $\lfloor d/2\rfloor$ nonzero terms. This is immediate for the two progressions. For classes differing by $d/2$, use $d/2$ copies of the first class, switching one term to the other class if necessary. Use the minimum available representative each time. The remainder is a multiple of $d$ whose limiting ratio to $N$ is strictly larger than $2\lambda$.

- In B, $\Delta\le4/Q$. A lower bound for the limiting remainder ratio is $`Q-3-Q(2/3+4/Q)=Q/3-7>8/Q`$.
- In A with odd $d=2Q-1$, we have $\Delta=1/Q$. A lower bound is $`Q-2+1/Q-(Q-1)(2/3+1/Q)=(Q-7)/3+2/Q>2/Q`$.
- In A with even $d=2Q-2$, use the stronger bound $1/2+2/Q$ for both minima. The remainder ratio is at least $`Q-2+1/Q-(Q-1)(1/2+2/Q)=Q/2-7/2+3/Q>4/Q`$.

The dense multiples observation completes a representation of $t$, a contradiction. This excludes (7).

### Consequence of two classes

This part works whenever the support through $N$ is contained in two classes $0,u$ modulo a fixed $d\ge Q$ with $d\nmid t$. Both classes are used by density, and $u$ is a unit by the gcd. Its limiting minimum $\alpha$ is at least $1/2$ since $2u$ is absent. With $\lambda$ the normalized hole count for multiples as above,

```math
\alpha+\lambda\le2-d\rho<2-d/Q .
```

Thus $d<3Q/2$ and $\lambda<1/2$. Let $1\le j<d$ satisfy $ju\equiv t\bmod d$. The dense multiples observation, applied after $j$ copies of a minimum, implies

```math
x\le j\alpha+2\lambda.
```

In particular $j\ge2$, and $`x\le j(2-d\rho)<j(2-d/Q)`$.

In A, if $j\le d-2$ this gives $`x<(d-2)(2-d/Q)\le Q-2+1/Q`$, impossible. Thus $j=d-1$, so $t$ is a unit and $d$ must be prime as every prime factor of a composite $d$ would be below $Q$.

In B, if $d$ is composite, its largest proper divisor is at least $\sqrt d>4$ and below $Q$, so divides $t$. Hence $j\le d-4$ and $`x<(d-4)(2-d/Q)\le Q-4+4/Q<Q-3`$, impossible. Thus $d$ is prime. In B a unit target alone need not imply $j=d-1$, so we use just $j\le d-1$. In either case

```math
\rho\le V_d(x).
```

## 4. Producing the quotient

Suppose first that the least positive element of $S$ is at most $N/2$. There is $`b\in S\cap[N/4,N/2]`$, by taking the first multiple of that least element to reach $N/4$. Pass to a subsequence with $(N-b)/N\to y\in[1/2,3/4]$.

Use the Apéry window of the [lower-envelope paper, Lemma 4.1 and (6.3)](https://github.com/ChanTinPing/Erdos-361/blob/a38a1eef97dee85f04db2d99a90a4cf3857c71c7/paper/main.pdf). Let $R$ be the residues of $S\cap[0,N]$ modulo $b$. Since $b$ is available for addition, counting the first point of each occupied class gives exactly

```math
|R|=|S\cap[0,N]|-|S\cap[0,N-b]|.
```

Moreover $hR$ misses the residue of $t$, since $hN<t+b$ for large $N$, and one could pad a sum in that residue by copies of $b$.

If $`|R|/b`$ tends to a value above $1/h$, the index $d$ of the stabilizer of $hR$ is bounded. Indeed Kneser gives $`h|R|/b\le1+(h-2)/d`$ since the entire target coset is absent. Reducing modulo $d$ yields exactly a bounded quotient as in Section 3.

Otherwise, fixing the limit on a subsequence, the count through $N-b$ divided by $N$ tends to

```math
w\ge\rho-(1-y)/h>1/Q-(1-y)/h>0 .
```

Let $g$ be the gcd through this cutoff. If $g$ divides $t$, (5) contradicts the last bound, since

```math
\frac{y^2}{x+7y/8}+\frac{1-y}{h}\le\frac1Q.
\tag{8}
```

In B the left side is bounded by $`(y^2+1-y)/(Q-3)\le 13/(16(Q-3))`$. In A multiply by $Q$ and use $x\ge Q-2+1/Q$, $h\ge Q-2$. Both resulting coefficients $`Q/(Q-2+1/Q+7y/8)`$ and $Q/(Q-2)$ decrease with $Q\ge8$. At $Q=8$ the expression $`8y^2/(49/8+7y/8)+8(1-y)/6`$ is convex in $y$ and is at most one at both endpoints.

Hence $g\ge Q$. Since $gw\le y$,

```math
g<\frac{y}{1/Q-(1-y)/h}\le 2h .
```

The last inequality is equivalent to $`2-y\le 2h/Q`$, true for $h\ge3Q/4$. The fraction of $N$ lost in units of $g$ to holes through $N-b$ is

```math
y-gw< (1-y)(Q/h-1)\le1/6.
```

The dense multiples observation applies since $y\ge1/2$. Thus even $h-1$ terms from $S\cap[0,N]$ cannot reach the target residue modulo $g$, as the remainder would be at least $N-o(N)$ and could be filled. Quotient out the stabilizer of that sumset. Its index $d$ satisfies $Q\le d\le g<2h$. By Kneser the image of $S\cap[0,N]$ has at most two elements, since three would require $`d\ge 2(h-1)+2`$. This again gives the two-class conclusion.

## 5. When the least element is large

We finish the structural assertion by excluding the possibility that all positive elements through $N$ are larger than $N/2$. Put $A=S\cap[1,N]$. Write $a,b$ for the limiting minimum and maximum of $A$ divided by $N$, $D=b-a$, and $g$ for the gcd of differences in $A$. We have $`g\rho\le D\le1/2`$, so $g<Q$ is bounded and divides $t$. Set $v=QD/g$, which satisfies $`1<v\le Q/2`$.

We use [Lev's interval theorem as stated in Theorem 10(i)](https://arxiv.org/pdf/2110.03554v2). For precision let $a_N=\min A$, $b_N=\max A$, $L=(b_N-a_N)/g$ and $m=|A|$. Pass to a subsequence on which the integer $\kappa$ in

```math
L-1=\kappa(m-2)+r,\qquad 0\le r\lt m-2
```

is fixed. Then $`1\le\kappa\le D/(g\rho)<v`$. Apply the theorem to $`(A-a_N)/g`$, which has endpoints $0,L$ and gcd one. With

```math
C_N=g\kappa(L-m+1+r),\qquad C_N/N\to C=\kappa(2D-(\kappa+1)g\rho),
```

it gives every number in the residue $ja_N$ modulo $g$ in the interval $`[ja_N+C_N,jb_N-C_N]`$ as a sum of $j$ terms of $A$ whenever $j\ge2\kappa$.

We may take $j$ to be the largest multiple of $g$ with $ja_N+C_N\le t$. Indeed

```math
2\kappa a+C\le 2\kappa b-\kappa^2g/Q
\le Q(b^2-a^2)/g\le3Q/(4g).
```

The middle bound follows by increasing $\kappa$ to $QD/g$ in the quadratic. For $g=1$ this is strictly less than $x$. For $g\ge2$, rounding $2\kappa$ upwards to a multiple costs at most $ga\le g(1-g/Q)\le Q/4$, still giving a strict margin. Thus $j\ge2\kappa$ eventually. It is bounded, so fix it on a subsequence. Since $g$ divides $t$, avoidance and maximality imply

```math
jb-C\le x\le(j+g)a+C.
\tag{9}
```

### The case $v\ge2$

The interval of possible real fold counts between $(x+C)/b$ and $(x-C)/a$ has length at most $g$ by (9). Hence

```math
x\le \frac{Qab}{v}+(a+b)\frac C D
\le\frac Qv-1+(2-v/Q)(v-7/8).
```

Indeed $b\le1$, $a\le1-v/Q$ and

```math
C/D\le \kappa(2-(\kappa+1)/v)
\le v-1+1/(4v)\le v-7/8 .
```

For $`2\le v\le Q/2`$ the expression $v(1-v/Q)^2$ attains its minimum at an endpoint. This minimum is at least one for $Q\ge8$, and at least $3/2$ for $Q\ge24$. Consequently

```math
Q-\big(Q/v+2v-v^2/Q\big)
=\frac Qv\big(v(1-v/Q)^2-1\big)
```

is nonnegative in A and at least one in B. Since $2-v/Q\ge3/2$, the displayed upper bound for $x$ is at most $Q-1-21/16$ in A and $Q-2-21/16$ in B. Both are impossible.

### The case $v<2$

Here $\kappa=1$ and $C=2(D-g\rho)$. We have $j\ge4$. For $g\ge4$ this follows from divisibility. For $g\le3$ use $`(x-C)/a\ge x>6`$ since $C\le2D\le2(1-a)$, so at least six terms are allowed in the lower endpoint test. From (9),

```math
jD\le ga+4(D-g\rho),\qquad a\ge j\rho .
```

Substituting these bounds and $a\le1-D$ in (9) gives

```math
j(j+g)\rho\le x\le(j+g)(1-g\rho).
\tag{10}
```

If $j\ge k+1$ this gives $`\rho\le x/((k+1)(k+2))`$. Otherwise

```math
\rho\le\frac{1-x/(k+g)}g\le B(x).
```

For the last inequality compare at $`x_*=(k+1)(k+2)/(k+3)`$ where the two lines defining $B$ meet. There it reduces to $(g-1)(g-2)\ge0$. To the left the upper line of $B$ decreases at least as steeply, and to the right $B$ increases. Thus (10) contradicts $\rho>1/Q$ in both cases. This excludes large least elements and proves (3).

## 6. Deducing the formulas

For fixed $d\ge2$ coprime to $t$, all multiples of $d$ together with the residue $-t$ above $t/(d-1)$ give an avoiding set. Its limiting density is at least $V_d(x)$, by counting its two classes. Taking just multiples of $q(t)$ always gives density $`1/q(t)+O(1/N)`$.

**Equation (2).** The constructions give the lower bound. Any positive excess on a subsequence would yield (3) with $Q=q$, a contradiction. There are finitely many primes in the maximum, so the divisibility tests can be fixed along the subsequence.

**Theorem A.** For $q=2,3$ use [Matijasevick, Proposition 3.1](https://arxiv.org/pdf/2611.17205v1#page=7). For $q=4,5,7$ the value $q-1$ follows from the [known linear bound and prime examples](https://github.com/the-omega-institute/trureturing/blob/dev/Library/ArithUnits/matijasevick2026forbiddensubsets.md). We include the argument for the two bounds needed in general.

Fix $q\ge8$ and $s$ with $q(s)=q$. Write $p_s$ for the least prime at least $q$ not dividing $s$, and $L_s$ for the proposed maximum with $p_s$ in place of $p$. If $\theta<L_s$, choose a fixed ratio $x>\theta$ just below a contributing maximum. The interval obstruction works just below $`q-2+1/q=(q-1)(1-1/q)`$. Choose $x>q-2$ and take the integers strictly above $t/(q-1)$ through $N$. At most $q-2$ terms sum to less than $t$, and more terms give too much. This has limiting density above $1/q$. For the other obstruction, take $T$ not divisible by $p_s$ and apply the mixed construction with $d=p_s$. Its density exceeds $1/q$ for $`x<(p_s-1)(2-p_s/q)`$. In each case take $`N=\lfloor sT/x\rfloor`$. A positive limiting surplus over $1/q$ violates the claimed implication for some fixed $\varepsilon>0$.

For the upper bound, suppose $`t\ge L_sN`$ and a set has at least $`N/q+\varepsilon T`$ elements. Discard elements below $\varepsilon T/2$. Its size still exceeds $N/q$ by at least $\varepsilon T/2$. Any representation now uses at most $2s/\varepsilon$ terms. Since $`\varepsilon T\le N\le sT/L_s`$, a sequence of failures gives a limiting ratio $x\ge L_s$ and limiting remaining density above $1/q$, after extraction. If $x>q-1$, transfer to the monoid and apply (4) at $y=1$. Its gcd is less than $q$ so divides $t$. The right side of (4) is then at most $(q-1)/2$, impossible.

Otherwise apply (3) with $Q=q$. It implies

```math
x<(d-1)(2-d/q)\le(p_s-1)(2-p_s/q)\le L_s,
```

since $d$ is prime, $d\nmid s$ and the middle expression as a function of integer $d\ge q$ is nonincreasing. This contradiction proves the fixed-$`s`$ assertion. Maximizing over $s$ gives the stated uniform formula, with the maximum attained for $`s=\mathop{\mathrm{lcm}}(1,\ldots,q-1)`$. This completes Theorem A.

**Theorem B.** The two contributions to $B(x)$ follow by taking the integers in $`(t/(j+1),t/j)`$ up to $N$ for $j=k,k+1$, respectively. By the same argument as for the interval obstruction, these sets avoid $t$. The mixed constructions and multiples supply the other contributions to (1).

Take any subsequence violating the upper bound. If $q(t)\le k$ along a further subsequence, the [uniform exact theorem](https://github.com/1337isnot1337/solved-conjectures/blob/bb85c957b5aed5b8ac713c5df6b057b7c2a65bef/research/erdos-361/PROOF.md) already gives the upper bound since $t/N$ stays above $q(t)-1$ by a fixed margin. Otherwise put

```math
Q=\min\{q(t),1/B(x)\}.
```

The value lies in $[k+1,k+3]$, since the minimum of $B$ on the unit interval is $1/(k+3)$ at $`x_*`$ and the endpoint values are at most $1/(k+1)$. There are only finitely many choices, so fix $Q$ on a subsequence. Every positive integer below $Q$ divides $t$. The violation would give density above $1/Q$ in case B of the structural assertion. Its conclusion (3) uses a prime below $2(k+3)$ and contradicts the violation. This proves (1).
