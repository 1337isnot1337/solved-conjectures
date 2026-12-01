# The three translated denominators on a Mordell curve

**Partial theorem for Erdős #364.** Let $4\mid n$, $n>0$, and uniquely write $n^3-n=k w^3$ with $k$ positive cubefree. On $E_k:Y^2=X^3+k^2$ the point

```math
P=(-kw/n,k/n)
```

is primitive modulo rational torsion. Consequently a fixed rank-one $E_k$ supports at most one such positive center. Moreover if $p\ge5$ has $v_p(k)=1$, and some $Q\in E_k(\mathbb Q)$ has $3Q$ outside the subgroup of points reducing to infinity at $p$, the rank-one curve supports no powerful triple. This is a second generator criterion using the cubefree part in place of the [squarefree part](elliptic-primitivity.md). The rank may exceed one, and a rank-one generator can pass the local tests.

## The orbit and its denominators

Write $n+i=k_i b_i^3$ for $i=-1,0,1$, with $k_i$ cubefree. The three terms are pairwise coprime, $k=\prod k_i$, and $w=\prod b_i$. The displayed point satisfies the equation. Take $T=(0,k)$, of order three. The addition law gives

```math
Y(P)=k/n,\qquad Y(P+T)=\frac{k(1-3n)}{1+n},\qquad
Y(P-T)=\frac{k(1+3n)}{n-1}.
```

Written in lowest terms, the three denominators are $b_0^3,b_1^3,b_{-1}^3$, respectively. Indeed each outer term is odd and its gcd with the extra numerator factor divides four. At a prime $p\ge5$ dividing $k$, let $e=v_p(k)$ and $a=\lfloor v_p(n^3-n)/3\rfloor$. Exactly one of these translates has its ordinate of valuation $-3a$, using the translate associated with the term divisible by $p$. The other two ordinates have positive valuation; this follows directly from the three formulas, including when $p\mid n$. For $a>0$ the chosen translate lies in the formal group with parameter of valuation $a$. Tripling preserves its depth. For $a=0$ it reduces to a finite smooth point on $Y^2=X^3$ over $\mathbb F_p$. The smooth group is additive of order $p$, so tripling keeps this reduction nonzero. All translates have the same triple. Thus the ordinary coordinate denominator of $Y(3P)$ has valuation exactly $3a$ at $p$. In particular powerfulness requires $3P$ to reduce to infinity at every $p\ge5$ with $v_p(k)=1$.

The rational torsion is precisely $\langle T\rangle$. Indeed $k>1$ since three positive pairwise coprime consecutive integers cannot all be cubes. There is no rational two-torsion since $-k^2$ is not a cube. For primes $p\equiv2\pmod3$ of good reduction, cubing permutes the field, so $`\#E_k(\mathbb F_p)=p+1`$. Dirichlet's theorem and prime-to-$`p`$ torsion injection exclude every prime $\ell\ge5$ by choosing $p\equiv1\pmod\ell$. Choosing $p\equiv5\pmod9$ excludes torsion of order nine and a subgroup of order nine. This proves the torsion assertion and $P$ is nontorsion.

## Integral centers descend through multiplication prime to six

For a nontorsion rational point $U$ put $N(U)=k/Y(U)$. Suppose $P=mQ$ for $m$ prime to six. We prove $N(Q)$ is an integer and $v_2(N(Q))=v_2(n)$.

If $p\mid k$ and $v_p(Y(Q))>v_p(k)=e$, then $v_p(X(Q)^3)=2e$ with $e=1$ or $2$, which is impossible. At $p\ge5$ outside $k$, a nonintegral $N(Q)$ means that $Q$ reduces to a finite two-torsion point at this good prime. Its odd multiple has the same reduction, which would make $N(P)$ nonintegral.

Consider $p=3$ outside $k$. If $v_3(Y(Q))=d>0$, then $X(Q)$ is a unit and $-k^2$ is a cube modulo nine. A unit which is a cube modulo nine is a cube in $\mathbb Q_3$, by Hensel lifting on $1+3\mathbb Z_3$ (equivalently the 3-adic logarithm). Choose $r^3=-k^2$ there and put $S=(r,0)$. Since $X(Q)\equiv r\pmod3$, factoring the difference of cubes gives $v_3(X(Q)-r)=2d-1$; the quadratic factor has valuation one. Translation by $S$ has abscissa $r+3r^2/(X(Q)-r)$. If $d>1$ the translate reduces to infinity. If $d=1$ its abscissa differs from $r$ modulo three, so the translate is again in the nonsingular subgroup. The unique singular reduction on this minimal cubic is $(r,0)$. Thus $Q$ lies in the nontrivial coset of the nonsingular subgroup represented by $S$. Every odd multiple belongs to that coset and has ordinate divisible by three. This contradicts integrality of $N(P)$.

At two pass to $L=\mathbb Q_2(\lambda)$ with $\lambda^3=2k$, choosing a root in $\mathbb Q_2$ when the valuation is divisible by three. Such a root exists then since every odd 2-adic unit is a cube. Otherwise the extension is totally ramified of degree three. In both cases the residue field is $\mathbb F_2$. The change of coordinates

```math
U=X/\lambda^2,\qquad V=(Y/k-1)/2
```

gives $V^2+V=U^3$ of good reduction with three residue points. Normalize the extended valuation by $v(2)=1$. At $P$, $v(V)=-1-v_2(n)<-1$, so $P$ reduces to infinity. Since $3\nmid m$, $Q$ reduces to infinity as well. On the formal group multiplication by the odd $m$ preserves the parameter valuation, and hence preserves $v(V)$, which equals minus three times that valuation. Now $N(Q)=1/(2V(Q)+1)$ has exactly the claimed positive valuation. This concludes the descent of integrality.

## Recognizing the center from the cubic descent class

Use the three-isogeny descent homomorphism $\delta(U)=[Y(U)-k]\in\mathbb Q^\times/\mathbb Q^{\times3}$, with $\delta(T)=[1/(2k)]$. Brackets mean rational cubeclass. For the center point,

```math
\delta(P)=[(n+1)/(n-1)],
```

since $[k]=[n(n-1)(n+1)]$. These formulas follow also from the divisor of $Y-k$. [Cohen and Pazuki, Definition 1.3 and Proposition 1.4](https://arxiv.org/abs/0903.4963)

For an arbitrary rational point with $N=N(Q)$, the curve equation gives $N^3-N=k(-NX(Q)/k)^3$. In particular, when $N$ is an integer divisible by four, $M=|N|$ has cubefree part $k$ in $M^3-M$. Changing the sign of $Q$ ensures $N=M>0$. If $P=mQ$ with $m$ prime to six, then for this choice $\delta(Q)=\delta(P)^{\pm1}$. At each $p\mid k$ the three assignments to the lower, middle and upper terms read respectively $-e,0,e$ in the valuation of the descent class modulo three, with $e=v_p(k)$. They are distinct. Thus the middle cubefree coefficient is the same at $n$ and $M$ and the two outer coefficients either agree or are interchanged.

Fix the middle coefficient and the coefficient of $n-1$. At both centers these give a positive solution of the same binomial equation $|a x^3-b y^3|=1$, with the middle always filling the same coordinate. Its coefficients are distinct because they are coprime and two positive cubes cannot differ by one. Bennett's uniqueness gives the same middle integer, hence $M=n$. The ordinate now determines the rational abscissa uniquely by cubing, so the original $Q$ equals $P$ or $-P$. Infinite order excludes $|m|>1$. This argument also shows directly that two positive centers on one curve with the same descent class up to inverse coincide. [Bennett, Theorem 3.3](https://personal.math.ubc.ca/~bennett/B-BLMS.pdf)

## The factors three and two

Use additive notation for cubeclasses $a=[n-1], b=[n], c=[n+1]$ in this paragraph and let $d=[2]$. Then $\delta(P)=c-a$, and the torsion image is spanned by $a+b+c+d$. The equality $c=a$ would make both outer numbers cubes by coprimality. Equality with either of the two other torsion images gives $a=b+d$ or $c=b+d$. The outer term is odd and coprime to $2n$, so this requires an outer cube and $2n$ a cube. In that event $n=4t^3$ and $y^3-4t^3=\pm1$ with $t>0$. The exhaustive cubic Thue calculation below has only $t=0$. Therefore $\delta(P)$ is outside the torsion image, ruling out a multiple of three modulo torsion.

The torsion has odd order, so a double modulo torsion would be an actual double. If $P=2Q$ and $z=N(Q)=u/v$ in lowest terms, duplication gives

```math
n=\frac{8z}{1+18z^2-27z^4}
=\frac{8uv^3}{v^4+18u^2v^2-27u^4}.
```

The denominator $F(v,u)$ is prime to $u$. Its common primes with $v$ can only include three, and if $3\mid v$ its valuation at three is exactly three. If $3\nmid v$ the form is a unit at three. Its valuation at two is zero for opposite parities and exactly three when both are odd, by reduction modulo sixteen. Integrality therefore forces $F(v,u)$ into the eight-element list below. The quartic is irreducible since a root squared is $-9\pm6\sqrt3$, of negative norm in the real quadratic field. PARI's unconditional Thue solver returned the following primitive absolute coordinate pairs. Both signs of each coordinate are immaterial here. [PARI documentation for thueinit](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Polynomials_and_power_series.html#thueinit)

| Value | $(|v|,|u|)$ |
| --- | --- |
| $1$ | $(1,0)$ |
| $-8$ | $(1,1)$ |
| $-27$ | $(0,1)$ |
| $216$ | $(3,1)$ |
| $-1,8,27,-216$ | none |

```gp
B = thueinit(x^4+18*x^2-27,1);
C = [1,-1,8,-8,27,-27,216,-216];
for(i=1,#C,print(C[i]," ",select(z->gcd(z[1],z[2])==1,thue(B,C[i]))));
D = thueinit(x^3-4,1);
print(thue(D,1)," ",thue(D,-1));
```

The cubic outputs are $(1,0)$ and $(-1,0)$ respectively. The quartic outputs with $uv\ne0$ give $|n|=1$, excluding the double. For any prime larger than three a torsion summand can be absorbed into the multiple. This completes the primitivity proof.

In rank one $P$ generates the free quotient. Another center point must be $\pm P+jT$. The translates have center coordinate of absolute value less than one when $n\ge4$ and $j=\pm1$, by the displayed ordinate formulas; negation changes only the sign. This proves uniqueness. Finally if $3P$ reduces to infinity at a specified prime, then $3Q$ does so for every rational $Q$ in rank one. This proves the asserted exclusion criterion.
