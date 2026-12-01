# A generator criterion on the congruent-number curve

**Partial theorem for Erdős #364.** Let $4\mid n$, $n>0$, and write $n^3-n=Dw^2$ with $D$ squarefree. On the curve $E_D:Y^2=X^3-D^2X$, the point

```math
P=(Dn,D^2w)
```

is primitive in the free abelian group $E_D(\mathbb Q)/E_D(\mathbb Q)_{\rm tors}$. In particular, if the rank is one, $P$ generates that quotient, and there is **at most one** such center for this $D$. For a rank-one twist, a single rational point $Q$ with $2Q\ne O$ and $X(2Q)$ integral at even one odd prime dividing $D$ excludes **every powerful triple** on that twist. The test does not require $Q$ to be a generator.

We use the classical congruent-number curve and its full two-descent, as in Stephanie Chan's application to simultaneous Pell equations. Chan treats all integral points and controls integral multiples. The conclusion here uses the extra divisibility $D\mid X(P)$ and the uniqueness theorem for a squareclass in a Pell sequence. [Chan, §2, Theorem 1.4, and Lemma 9.2](https://arxiv.org/abs/2004.03331) and [Bennett and Walsh, Theorems 1.1–1.2](https://personal.math.ubc.ca/~bennett/BW-PAMS.pdf)

## Recovering the center from two squareclasses

Write $n=bv^2$, $n^2-1=du^2$, with $b,d$ squarefree. Since the two integers are coprime, $D=bd$ and $w=uv$. Moreover $d\equiv7\pmod8$ because $n$ is a multiple of four and $u$ is odd. In particular $D>1$. Two-descent on $E_D$ records the three squareclasses of $(X-D,X,X+D)$ for nontorsion points. Each component is a homomorphism to $\mathbb Q^\times/(\mathbb Q^\times)^2$ with the standard values at the two-torsion points. The torsion subgroup is $`\{O,(0,0),(D,0),(-D,0)\}`$. The point $P$ is nontorsion since its ordinate is nonzero.

If an integral nontorsion point $R$ has the same three classes as $P$, then $D\mid X(R)$. Indeed for each $q\mid D$ at least one of $Dn-D,Dn,Dn+D$ has valuation exactly one: some member of $n-1,n,n+1$ is prime to $q$. At $R$ the corresponding coordinate then has positive odd valuation. Reducing it modulo $q$ gives $q\mid X(R)$. Write $X(R)=DN$. The real locus and integrality imply $N\ge2$, because the other possible interval $-D\le X\le0$ contains no nontorsion multiple of $D$. The squareclass of $X(R)$ equals that of $X(P)$, so $N$ has squarefree part $b$. The curve equation gives $N^3-N$ squareclass $D$, hence $N^2-1$ squareclass $d$.

There is only one possible $N$, namely $n$. For $b>1$ this is precisely the uniqueness of the solution $b^2v^4-du^2=1$ from Bennett and Walsh. For $b=1$ Cohn's theorem allows two square coordinates only when $d=1785$, incompatible with $d\equiv7\pmod8$. Therefore $R=\pm P$. This argument allows any integer $N\ge2$, including odd $N$.

## Primitivity modulo torsion

Suppose $P=mQ+T$ for a torsion point $T$ and an odd integer $m>1$. Then $P=m(Q+T)$. An integral multiple forces its rational divisor $Q+T$ to be integral: a nonintegral point is in the formal group at a denominator prime and all its finite multiples stay there. This is also [Chan's Lemma 9.2](https://arxiv.org/abs/2004.03331). Odd multiplication preserves each of the three squareclasses. By the preceding uniqueness $Q+T=\pm P$, contradicting infinite order.

There is no even multiple modulo torsion either. This follows from Chan's Theorem 1.4(1)–(3), where the possible nontorsion integral point in a torsion coset has odd $X/D$. Here is a direct check. The coordinate $X(P)$ has squareclass $d\ne1$, whereas the $X$-coordinate of a rational double is a square. Translation by $(0,0)$ or $(-D,0)$ gives the negative coordinates $X=-D/n$ and $X=-D+2D/(n+1)$ respectively. Translation by $(D,0)$ gives $X'=D+2D/(n-1)$. At a double both $X'$ and $X'-D$ are squares by two-descent. Their ratio $(n+1)/2$ has odd valuation at two. This excludes every torsion translate and proves primitivity.

## A check using any rational point on a rank-one twist

Duplication gives a coordinate in lowest terms:

```math
X(2P)=\frac{(n^2+1)^2}{4w^2}.
```

In fact $n^2+1$ is odd and coprime to $n(n^2-1)$. The three terms are pairwise coprime. At any odd $p\mid D$, its exponent in their product is $1+2v_p(w)$. Every odd prime outside $D$ has even exponent, and $4\mid n$ handles two. Thus all three terms are powerful exactly when $2P$ reduces to the point at infinity at every odd $p\mid D$. For this integral Weierstrass equation, reduction to infinity of a finite rational point is equivalent to negative valuation of its $X$-coordinate.

If $E_D$ has rank one, every rational point is $jP+T$ by primitivity. The points reducing to infinity form a subgroup at each prime, so the condition for a powerful center implies it for every $2Q$, with the point at infinity itself allowed. Conversely, given such a center with its associated $P$, the condition on all doubles includes $2P$. This proves the claimed obstruction. Two rank-one centers would have points differing only by sign and torsion. The translations above yield negative abscissae or $X'/D=1+2/(n-1)$ strictly between one and two. Thus only the original center can occur.

For example, on $D=15$ the point $(60,450)$ corresponds to $n=4$. Its double has coordinate $289/16$, integral at both three and five. PARI/GP gives matching lower and upper Mordell–Weil ranks of one with `ellrank(ellinit([-225,0]))`; primitivity makes any localized power test on this twist decisive. The argument covers arbitrarily large $D$ whenever the rank-one and local hypotheses are certified.

## Counting centers at higher rank

There is also an injection from these centers to the image of the single squareclass homomorphism $\alpha(R)=[X(R)]$, modulo the image of torsion. At $P$ the value is $d$; the torsion images are $1,-1,D,-D$ (at $(0,0)$ the descent value is $-D^2$). In a given quotient class the two possible positive squarefree kernels are consequently $d$ and $b=D/d$. The recovery argument for fixed $b,d$ above already makes the center unique for each orientation.

The two orientations cannot both occur. If $b$ were also the outer kernel of a center it would satisfy $b\equiv7\pmod8$, just as $d$ does. For every $q\mid b$, the equation $n^2-du^2=1$ gives $(-d/q)=1$ since $q\mid n$. Hence the Jacobi symbol $(-d/b)=1$. Interchanging the pair would also force $(-b/d)=1$. These statements contradict quadratic reciprocity for the coprime positive integers $b,d\equiv3\pmod4$. When $b$ is even, or $b=1$, it already fails the required outer congruence.

In particular the number of centers is at most $|\alpha(E_D(\mathbb Q))|/4$. It is also at most $2^r-1$ for rank $r$: centers in the same class modulo $2E_D(\mathbb Q)$ and torsion have the same class under $\alpha$ modulo torsion, and the zero class is excluded by primitivity. The open issue for Erdős #364 is the existence of a center satisfying all the denominator conditions as $D$ varies. Even in rank one, the local images of the generators are unknown in general.
