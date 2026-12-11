# The sixth band of the forbidden-sum problem

**Theorem.** [The explicit limit-set formula](GAPS.md) also holds for $6\le x\lt7$. Together with that result and the complementary identity of ChanTinPing, this determines all the limits for $`0<c\le1/6`$ and $`5/6\le c<1`$ in [Matijasevick, Problem 9.3](https://arxiv.org/pdf/2611.17205v1#page=15).

[The next supplement](FIVE.md) determines the limits through $x=5$, where a three-class term enters.

We use the notation, tools and references of [the two-window proof](GAPS.md). An [exact certificate](six.py) verifies the small group enumerations and endpoint inequalities below. There is an additional idea for this band. If a mixed Apéry inequality fails, a period inside **one** of the summands can be used to delete just that summand while retaining a missing residue in a smaller group. This controls the losses from Kneser's theorem in two different prefixes simultaneously.

## 1. Reduction

Only the upper bound needs proof. We again work with a monoid $S$ omitting the target $t$ after transfer. We may suppose the least nondivisor is at least eight as in Section 1 of the two-window proof. Counts and positions are normalized by the cutoff $N$, with limits taken on a subsequence. All strict excesses in density refer to positive limiting margins.

We will treat two situations.

- **I.** If $q(t)=8$ or $11\nmid t$, take the actual limiting ratio $x\in[6,7]$. A violation of the formula gives $\rho>1/Q$ with $Q=\min(q(t),1/B(x),83/10)$. Indeed the maximum of $x/56$ and $V_{11}(x)$ is at least $10/83$. We have $7\le Q\le83/10$.
- **II.** Otherwise $1,\ldots,8$ and $11$ divide $t$. Use the crossing ratio $x=56/9$ and $Q=9$. We prove that at this ratio every monoid of limiting density $\rho>1/9$ is supported through the cutoff on $0,u$ modulo $13$, with $t\equiv12u\not\equiv0\bmod13$. Section 6 transfers this to every ratio in the band.

In both situations all positive integers below $Q$ divide $t$. The prefix bound with target ratio $s>0$ will be denoted by

```math
\phi_s(z)=\max_{j\ge1}(2jz-s)/(j(j+1))
```

for $z>0$, and by zero at zero. In particular the gcd through the full cutoff is one by the same calculation as before.

### Large least element

For a limiting least element $a\ge1/2$, use [Section 2 of the two-window proof](GAPS.md) with $k=6$. The fold count exists by $3Q/4-1/2\le6$ in I. In II, when the difference gcd is one we have $\kappa\le4$, and $2\kappa-\kappa(\kappa+1)/9\le52/9$. For larger gcd the previous round-up bound suffices. For $v<2$ use the previous argument for (10), where $j\ge4$ still holds since $(x-C)/a>6$ for $x\ge6$, $C\le2D$ and $D>0$.

For $v\ge2$ the endpoint bounds on $L(v)$ in I are strictly below six. In II keep the exact $\kappa$ in the loss term. For $\kappa\le3$ we get

```math
x\le9/v-1+(2-v/9)\kappa(2-(\kappa+1)/v)<56/9
```

on $[2,9/2]$. For $\kappa=1$ the expression is $5/v+29/9-2v/9$. For $\kappa=2$ use $3/v+4v/9\ge 2\sqrt{4/3}$, and for $\kappa=3$ the expression increases to six. For $\kappa=4$ the difference gcd is one, and with the upper endpoint denoted here by $b$ we have $8b-C>8a+20/9\ge56/9$. This contradicts (9) of the range proof since $j\ge8$.

## 2. The full support

If there are only two occupied classes in a bounded quotient of order $d\ge Q$ with $d\nmid t$, the argument of [the range proof](RANGE.md) gives $d<3Q/2$ and $x<j(2-d/Q)$ with $1\le j<d$. A composite $d$ with largest proper divisor at least four gives $x<Q-4+4/Q<6$ as before. For $d=9$ the target is a multiple of three so $j\le6$ and $x<6$. Thus $d$ is prime. In I the resulting $V_d$ bound contradicts the assumed violation. In II only $d=13$ is possible, and $j=12$ since $11(2-13/9)<56/9$. Henceforth exclude this desired conclusion in II.

We show that in every bounded modulus the full support reaches the target residue with six summands, allowing zero. Suppose otherwise. Reduce by the period and repeat the paired-prefix argument of Section 3 of the two-window proof with $k=6$. Here $6s+2\le D<(s+2)Q/2$ implies $1\le s\le4$ and $2D/Q\ge s+1$. We again have $s+1$ full cosets. Since $D\le6(s+1)$ except possibly for $s=1,D=13$ in II, we again get $m=s+1$ classes in the aperiodic quotient and

```math
6(m-1)+2\le d<(m+1)Q/2.
```

In the exception the two full cosets project to a two-element set $P$ modulo $13$. Writing $A$ for the full support modulo $13$, the sum $P+5A$ must miss the target since one summand fills its coset. Kneser then gives $2+5(|A|-1)\le12$, so $|A|\le3$. We exclude three classes modulo $13$ below, independently of this six-summand assertion.

For $m=5$ only $d=26$ in II could occur. The enumeration `supports` gives no such five-element support. For $m=4$ the possibilities in II are $20,21,22$, all divisors of $t$. In I only $20$ could occur and it too divides $t$. For $m=3$ the only possibilities surviving divisibility are $16$ and, in II, $17$. At $16$ we have $Q>8$ so $t$ is a multiple of eight. At $17$ every nonzero target is tested. The enumeration gives precisely the types allowed in the three-class argument in [the preceding proof](GAPS.md). Its cost bounds are strictly below $56/9$ at $Q=9$ for both moduli and below six at $d=16$, $Q\le83/10$. This proves the assertion subject to the promised three-class check.

### Three classes in II

In fact in II, for every bounded $d\ge13$ not dividing $t$, the full support has at least four classes. To see this, suppose the classes are $0,u,v$. Let $\alpha,\beta$ be the two nonzero minima, $M=\alpha+\beta$, and $\lambda$ the normalized holes for multiples, in units of $d$, as in [the preceding proof](GAPS.md). We have $M\ge1$ because if $u+v$ is outside the support use closure, and if $u+v=0$ both classes double outside it since they generate the group. Hence

```math
1+\lambda\le M+\lambda<3-d/9.
```

Only $13,16,17$ remain. At $13$ the sixfold sum reaches every residue by Kneser in the prime group, without the preceding assertion. At $16,17$ use the preceding assertion once $13$ is handled. For $\lambda<1/2$, if either nonzero class has order two then $d=16$ and it is the target residue itself. Otherwise each minimum is at least half the other since a double is either in the other nonzero class or outside the support. Put $z=\max(\alpha,\beta)$. Then $3z/2+\lambda<14/9$, so $6z+2\lambda<3+28/9<56/9$ using $z\le1$. Dense multiples now fill the remainder.

It remains to exclude $\lambda\ge1/2$ at $13$. In that case $M<19/18$, $z<19/27$, and the two nonzero classes together miss fewer than $1/18$ in units of $13$ from the intervals between their minima and the cutoff. The least positive multiple of $13$ has normalized size at most $\lambda<5/9$. Choose a word for the target of length $3\le j\le8$ using only $u,v$. Such words exist since $`3\{u,v\}+5\{0,u,v\}`$ fills the prime group by Kneser. The certificate checks this directly as well.

All integers of the right residue strictly inside the normalized interval

```math
\big(j(19/27+1/18),\ j(1-1/18)\big)
```

with a positive margin are sums of the specified classes. Indeed split the word in two as evenly as possible. Each part of length $l$ misses at most $l/18+o(1)$ from its sum interval in units of $13$, by the integer sumset bound $|A+B|\ge|A|+|B|-1$. Each part's interval has width at least $\lfloor j/2\rfloor(1-19/27)>j/18$. The first and the reflected second therefore overlap by more than the total holes for any such target. The displayed interval has width $5j/27\ge5/9$, and its lower endpoint is below $56/9$ even for $j=8$. Subtracting copies of the least positive multiple of $13$ puts the target inside with a positive margin, a contradiction. This completes the three-class check.

## 3. Windows and prefix bounds

Write $D_b(z)=f(z)-f(z-b)$ for the normalized residue count modulo a positive member $b$ of $S$, with $f$ zero for negative arguments. By Section 2 the inequalities with six full copies in Section 4 of [the two-window proof](GAPS.md) are valid. In particular if $b\le1/2$, $y=1-b$ and $w=f(y)$, then $w\ge\rho-b/6$.

**Finishing I.** Use the last $b$ through $1/2$ as there. If the gcd $g$ through $y$ does not divide $t$, then $g<6Q/(12-Q)<14$ and the holes through $y$ in units of $g$ are less than $(Q/6-1)/2<1/4$. The same argument yields an aperiodic fivefold obstruction in order $d\le g$. Two classes are excluded and three require $12\le d\le13$. Since $12$ divides $t$ we have $g=d=13$. Both nonzero minima are at least $y\ge1/2$, and their sum plus $\lambda$ is less than $3-130/83$. Thus six copies cost at most six times the larger minimum, which even after adding $2\lambda$ is less than six. This contradicts the sixfold assertion by dense multiples. So $w\le\phi_x(y)$. The remaining inequalities in Sections 4–5 there apply with $k=6$, lower bound $r=3/25$ and $q=8$ as a lower bound on a nondividing gcd. [The function `cover`](gaps.py) now covers the whole rectangle $[6,7]\times[1/4,1/2]$ in ten leaves, with $r$ constant. This proves I.

**Prefixes in II.** From now on $x=56/9$. We claim that for every $0\le z\le1$,

```math
f(z)\le U(z):=\max\left(\phi_x(z),
 \ \phi_{11/9}(z)/9,\ \phi_{2/9}(z)/17\right).
\tag{1}
```

For a positive-mass prefix let $g$ be its gcd. If $g\mid t$ use the first bound as before. Otherwise $g\ge9$. If $g<17$, five copies of the full support reach the target modulo $g$. Indeed reducing a failure by its period gives order $d<17$ with at least three classes, so $d\ge12$. The only possibilities are $13,16$, where four classes would be required by Section 2 and hence $d\ge17$ by Kneser. For $g\ge17$ use six copies. Subtract their actual representatives. The remaining multiple of $g$ is still missing, with normalized size at least $11/9$ or $2/9$, respectively. Apply the prefix estimate to this new target and divide by $g$. This proves (1).

For $16/45\le b\le1/2$ and $y=1-b$, we will use

```math
w/y>\begin{cases}
2/27 & b\le25/54,
\\ 1/15 & b\ge25/54 .
\end{cases}
\tag{2}
```

The second lower bound suffices at the common endpoint, where the first also holds. For $b\le7/18$ use $w>1/9-b/6$. For larger $b$ add six full copies and one through $y$ to get $5w>2/3-b-U(1-2b)$. Check the two bounds at the endpoints of the three resulting intervals, using convexity of $U$. Also the prefix through $y$ has gcd one. If its gcd were at least two and divided $t$, its density relative to $y$ would be at most $y/(2x)<1/15$. Otherwise the second or third term in (1) applies, each giving a relative density less than $1/15$ since $y\le29/45$ and $\phi_s(y)\le y^2/(s+7y/8)$ for $s/y\ge2$. For $s=2/9$ simply use $\phi_s(y)\le y$. For $s=11/9$ the estimate with $7/8$ is valid here as the maximizing index is at least two.

## 4. Mixed windows in II

Put $R=D_b(1)$ and $T=D_b(1-b)$. For a positive member $16/45\le b\le1/2$ we claim

```math
jR+lT\le b
\quad\text{if}\quad
j+l(1-b)\le x+b,
\tag{3}
```

for $(j,l)=(4,4),(3,6)$ when $b\le25/54$, and for $(5,3),(4,5)$ throughout this range. Use $\beta=2/27$ in the first two rows and $\beta=1/15$ in the last two.

A strict failure gives by Kneser a bounded quotient of order $d$ where $jA+lB$ is aperiodic and omits $t$. Here $A,B$ are the full and prefix supports through $1,y$. At a budget equality lower one of the thresholds through $y$ by $o(N)$, using that **prefix cutoff for all $l$ copies**. Counts have unchanged limits, the gcd argument still holds, and the full support is retained. Since $0\in B\subseteq A$ and six copies of $A$ suffice, $B$ is a proper subset. With $p=|A|-1$ and $q'=|B|-1$ we have

```math
p>q'\ge1,\qquad jp+lq'+2\le d,\qquad
p\ge\begin{cases}2&d=9,\\3&d>9.\end{cases}
\tag{4}
```

Indeed the possible orders not dividing $t$ start at $9,13,16,17,\ldots$.

Closure gives the following additional bounds.

```math
p\ge\min(\lfloor 2d/9\rfloor-1,\lceil 3d/17\rceil),
\quad
q'\ge\min(\lfloor 2d\beta\rfloor-1,\lceil \gamma d\rceil),
\tag{5}
```

where $\gamma=1/10$ for the first two rows and $1/11$ for the last two.

To prove them let $C$ be either support, through $z=1$ or $y$, and write $\eta=1/9$ or $\beta$ respectively. Pair the sublevels at $s,z-s$ as in [the range proof, Section 3](RANGE.md), choosing the pair whose support sizes sum to more than $2d\eta$. This is possible by integration since $f(z)>z\eta$. Their sumset $P$ lies in $C$ and contains zero. If aperiodic, it gives $|C|-1\ge\lfloor2d\eta\rfloor-1$ by Kneser. Otherwise let its period have index $D$. The period lies in $P$. Thus, **deleting one copy of $C$** from the original sum, the remaining sum in order $D$ still misses $t$. Indeed any lift discrepancy in the subgroup can be supplied by that deleted copy.

After further reduction by the period of this shorter sum, let the order be $D'\le D$. In this quotient the full support still has at least three classes and the prefix at least two, since it generates. Kneser gives $D'\ge 2j+l$ when deleting $A$, or $D'\ge 2j+l+1$ when deleting $B$. These bounds are at least 12. Hence $D'\ge13$ and the full support has at least four classes by Section 2. Repeating with this information gives $D'\ge14$, so $D\ge16$ since $14,15$ divide $t$.

In order $D$ the paired sum is aperiodic and the sizes of the paired images sum to more than $2D\eta$. Thus $|P|\ge(d/D)\lfloor2D\eta\rfloor$. Since $C$ itself is aperiodic by (4)'s setup, $|C|-1\ge|P|$. For integers $D\ge16$ the ratios $\lfloor2D\eta\rfloor/D$ are at least $3/17,1/10,1/11$ for $\eta=1/9,2/27,1/15$ respectively. This follows by checking $16\le D<24$ and then using $\lfloor v\rfloor>v-1$ for larger $D$. This proves (5).

For $d\ge48$ both terms in the first minimum are at least $3d/17$ and both terms in the second at least $\gamma d$. This contradicts (4). For smaller $d$, `mixed` in [the certificate](six.py) checks the integer bounds (4)–(5) and divisibility. Eight cases remain.

- At $d=26$ we have $|B|=3$, $\beta=2/27$. Since $B$ generates, the two nonzero minima in this prefix sum to at least $y$, as in Section 2. Thus holes for multiples up to $y$ in units of $d$ amount to less than $y(2-26\beta)<1/9$.
- At $d=18$ or $19$ with $\beta=2/27$, $|B|=2$, the nonzero class generates and has minimum at least $y/2$. The corresponding hole bound is $y(3/2-d\beta)<1/9$ since $y\le29/45$.

These bounds are less than $y/2$, so all later multiples are present. Six summands leave at least $2/9$ and thus complete the target, a contradiction.

The two remaining cases are $(j,l,d)=(3,6,17),(4,5,19)$ with $|A|=4,|B|=2$. Scale classes to $`B=\{0,1\}`$. Kneser is tight in (4), so $|A+B|=5$ by first adding those two summands. Thus $A$ is a run of four consecutive residues since adjoining its shift adds just one. The minimum $\alpha$ in class one is at most $y(2-d\beta)<1/2$, using the respective lower bounds $b\ge25/63,25/54$ from the budget. Hence $2\in A$. Holes for multiples are less than $y(3/2-d\beta)<1/6$, so dense multiples apply.

At $17$ the runs $0,1,2,3$ and $-1,0,1,2$ miss respectively $16,13$ in the mixed sum. Reach these with five threes and one one, or four negative ones. At $19$ the missed residues are $18,14$. Use six threes or five negative ones. For the six threes, the sum of the three nonzero minima plus $\lambda$ is less than $4-19/9$ and the third minimum is at most the sum of the first two. Thus six times the third minimum plus $2\lambda$ is less than $3(4-19/9)<x$. The other words plainly have cost plus $2\lambda$ below $x$. This proves (3).

## 5. Empty interval and completion of II at the crossing

Set $L=16/45$ and $H=13/27$. No positive member has a limiting position in $[L,H]$. Indeed the following rows give $\rho\le c b+f(1-2b)$ in the indicated ranges by bounding $R+T$.

| Range of $b$ | Rows $(j,l)$ | $c$ |
| --- | --- | --- |
| $16/45$ to $25/63$ | $(4,4)$ | $1/4$ |
| $25/63$ to $4/9$ | $(3,6),(6,1)$ | $8/33$ |
| $4/9$ to $25/54$ | $(3,6),(5,3)$ | $5/21$ |
| $25/54$ to $13/27$ | $(4,5),(5,3)$ | $3/13$ |

The first two lines give $\rho\le1/9$ using (1). Hence $a\ge4/9-L=4/45$, since multiples of the least positive element cannot cross a longer gap. This makes $f(1-2b)=0$ for $b\ge41/90$. Using (1) before that point proves the same contradiction for the remaining rows. The function `forbidden` checks the inequalities at the endpoints of the indicated subintervals, sufficient by convexity. To apply these gaps to the limiting support, pass to a Hausdorff limit of the normalized elements in $[0,1]$, and every inequality applies to a sequence approaching a putative point. In particular multiples with limiting position strictly below one remain available.

Let $p=U(L)$. Recall $a\le1/2$ from Section 1. First suppose there is no point from $H$ through $1/2$. Take the last point $b$ through half the cutoff and its successor $b'$. As in the two-window proof, $b'\ge h=2/3-5p>57/100$. Thus $b\le L$, $a\ge h-L$, and $2a>L$ implies $a\ge h/2$. The prefix through $1-a$ lies in $[a,L]\cup[h,1-a]$. If the second interval is absent we have an immediate contradiction since $f(1-a)>1/9-a/6>p$. Otherwise the total length is at most $L+1-2a-h$. The count exceeds a quarter of this length. Indeed for $a\le1/3$ it exceeds $1/18$ while $L+1-2h<2/9$, and for $a\ge1/3$ it exceeds $1/9-L/6$ while $L+1-2/3-h<1/8$. In any bounded quotient of order $d$ the prefix therefore occupies more than $d/4$ classes.

Apply the Apéry rows $(4,3)$ and $(3,3,3)$ at the least element $a$, using thresholds $1,1-a,1-2a$ in that order. The budgets hold strictly since $a\ge h/2>5/18$. A violation would give a bounded quotient in which the repeated prefix already fills the group by Kneser since at least six copies of a set of size greater than $d/4$ in an aperiodic sum need more than $d$ places for $d\ge9$. If $a\le1/3$, the latter row yields $\rho\le a/3$ since $1-3a<a$. If $a>1/3$, use the first row, noting $D_a(1)\ge D_a(1-a)$ by nesting of residue sets. Since $1-2a<a$, this gives $\rho\le2a/7\le 2L/7<1/9$. Both contradict our hypothesis.

Now consider the other possibility. Let $e$ be the first point between $H$ and $1/2$, and $z$ the last through $1-e$. Work with the corresponding actual endpoints on a subsequence. We have $a\ge H-L$ and $1-2e<a$. At each endpoint $v=e,z$, the row $(6,1)$ gives $5 f(1-v)>2/3-v$. All elements through $1-e$ outside the low prefix through $L$ are in $[e,z]$. Therefore their normalized count is at least $m(e)=(2/3-e)/5-p$, while $z\le Z(e)=5(1-e-2/15+p)/4$ by using $f(1-z)\le p+1-z-e$.

If a low point $u\le L$ exists it lies in $[H/3,L/2]\cup[H/2,L]$ by the forbidden interval and taking multiples. For integers $i\ge1,j\ge3$, apply the repeated-sum endpoint estimate of [ChanTinPing, Lemma 4.4](https://github.com/ChanTinPing/Erdos-361/blob/a38a1eef97dee85f04db2d99a90a4cf3857c71c7/paper/main.pdf) to the band $[e,z]$ with adjusted target $x-iu$. It forbids

```math
Z(H)-m(H)<(x-iu)/j\lt H+m(H)
```

since $Z(e)-m(e)$ decreases and $e+m(e)$ increases. The function `last_gap` removes the corresponding open intervals for $1\le i\le39$, $3\le j\le12$, retaining endpoints. Nothing remains. Without any low point, $f(1-e)\le1-2e$, which together with the row at $e$ gives $e<13/27$, also impossible.

## 6. Returning to the actual cutoff

In II replace the actual cutoff by $N_0=\lfloor9t/56\rfloor$ for the same monoid. Any positive limiting excess over the baseline $\max(t/56,N-t/7)$ gives a positive limiting excess over $N_0/9$ there by monotonicity and unit cost of extending the cutoff. Thus only classes $0,u$ modulo $13$ occur through $N_0$, with $12u\equiv t$. For a smaller actual cutoff the same restriction gives the bound directly by the two-class argument with the actual cutoff, since a putative violation has density greater than $1/9$.

For a larger actual cutoff use units of $N_0$ and let $s$ be the limiting ratio $N/N_0\le28/27$. Let $\alpha$ be the minimum in class $u$ and $\lambda$ the holes for multiples through $N_0$ in units of $13$. We have $\alpha\ge1/2$, $\alpha+\lambda<5/9$, and $12\alpha+2\lambda\ge56/9$, hence $\lambda<2/45$. Any extra class $ju$ with $3\le j\le12$ would reach the target residue with cost at most $\lfloor12/j\rfloor s+(12\bmod j)\alpha$, leaving more than $2\lambda$ for multiples. If class $2u$ occurs with minimum $\beta$, six copies give $6\beta+2\lambda\ge56/9$. Thus the new class contributes at most $\lambda/3$ in units of $13$. The full normalized count in these units is at most

```math
2s-\alpha-\lambda+\lambda/3\le 2s-(56/9)/12.
```

This is exactly the $V_{13}$ bound upon returning to the actual cutoff. The theorem follows.
