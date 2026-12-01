# Continuous tests on compact group labels cannot separate orbits

**Partial theorem.** Let $A$ be any compact Hausdorff abelian group, let $r$ be a completely additive map from the positive integers into $A$, and let $f$ be a continuous real-valued function on $A$. If
```math
f(r(n))=f(r(\sigma(n)))\qquad(n\ge2),
```
then $f(r(n))$ is constant. This allows arbitrary prime weights, infinitely many phase coordinates, and disconnected groups. It also applies to continuous maps into a Hausdorff space, since continuous real-valued functions separate points of the compact Hausdorff image.

In particular, any orbit invariant uniformly approximable on the integers by finite linear combinations of unit-modulus completely multiplicative characters is constant. Indeed the countably many characters used by an approximating sequence give a label in a product of circles. On the closure of the labels the trigonometric polynomials are uniformly Cauchy, since their suprema there equal their suprema on the dense set of labels. Their limit is continuous, and the theorem applies to its real and imaginary parts. This includes the restriction of any Bohr almost periodic function on the multiplicative group of positive rationals.

## Pairs of shifts available away from any finite set of primes

Replace $A$ by the closure of $r(\mathbb N)$, a subgroup since a closed submonoid of a compact group is a group. Quotient by all translations that preserve $f$. The resulting group, still denoted by $A$, has the compatible translation-invariant metric
```math
d_f(u,v)=\sup_{x\in A}|f(x+u)-f(x+v)|.
```
Indeed translates of a continuous function on a compact group vary continuously in uniform norm, and the quotient maps injectively into this metric space of functions. Compactness gives the original quotient topology. We can now use subsequences, and the translation stabilizer of $f$ is zero.

For each finite prime set $E$ take the closure of the pairs $(r(t),r(\sigma(t)))$ with $t$ coprime to all primes in $E$, and let $P$ be the intersection of these compact sets. It is a subgroup. For addition, approximate the first pair away from $E$, then the second away from $E$ and the chosen first input. The coprime product approximates their sum by multiplicativity of $\sigma$. This shows closure under addition, and compactness gives inverses. Applying invariance to $nt$ with $(n,t)=1$ and taking limits gives
```math
f(r(n)+a)=f(r(\sigma(n))+b)\qquad ((a,b)\in P,\ n\ge1).
```

Write $A_0,B$ for the first and second projections of $P$. If $(a,0)\in P$, comparing the identity with $(0,0)$ makes $a$ a translation stabilizing $f$ on a dense set, so $a=0$. Thus $P$ is the graph, in reversed coordinate order, of a continuous surjective homomorphism $\beta:B\to A_0$. Put $J=\ker\beta$. For $b,b'\in B$ the same identity and density of $r(\mathbb N)$ give
```math
d_f(\beta b,\beta b')\le d_f(b,b').
```

## The output shifts have finite index

If $A/B$ has at least $k$ elements, we can choose positive integers $d_1,\ldots,d_k$ whose labels represent different cosets, by density. For $k$ at least the absolute tuple size in Pollack's Proposition 1, two of the admissible forms $d_i t-1$ are simultaneously prime for arbitrarily large $t$. The forms are distinct and admissibility follows by taking $t=0$ modulo any prime. Fix one pair of indices recurring for infinitely many $t$. For a prime $p$ tending to infinity every subsequential limit of $r(p+1)$ lies in $B$, by taking a further subsequence on which the input labels also converge. Thus the constant difference
```math
r(d_i)-r(d_j)=r(d_i t)-r(d_j t)
```
belongs to $B$, contradicting the choice of cosets. Hence $B$ is closed of finite index, and is open. [Pollack, Proposition 1 and proof of Lemma 1](https://www.pollack-math.net/preimages-maier3.pdf#page=3)

## The input shifts and the kernel generate the whole group

We claim $A_0+J=A$. Otherwise the quotient by this closed subgroup has a nonprincipal continuous circle character. Pull it back to $\chi$ on $A$. Since $\chi$ kills $J$, the rule $\eta(\beta b)=\chi(b)$ defines a character of $A_0$. [Pontryagin duality, Theorem 14.14](https://www.math.uni-leipzig.de/~eisner/book-EFHN.pdf#page=280)

The value $\chi(r(p))$ is 1 at all but finitely many primes. Otherwise choose distinct $p_i$ and exponents $e_i\ge1$ such that $|\chi(r(p_i^{e_i}))-1|\ge1$, possible for any nonidentity point of the circle by taking a power. A subsequential limit of the pairs from $p_i^{e_i}$ is in $P$, whose first projection $A_0$ is killed by $\chi$. This is a contradiction. Therefore $F(n)=\chi(r(n))$ is determined by the valuations at finitely many primes and is continuous at every positive integer in the congruence topology.

Fix $j\ge1$. By Dirichlet's theorem take primes $p$ tending to infinity in a progression sufficiently close to 1 to ensure $F(p+1)=F(2)$ and $F(1+p+\cdots+p^j)=F(j+1)$. Along a subsequence let the pairs for $p,p^j$ converge to $(a,b),(ja,c)$ in $P$. The definition of $\eta$ gives
```math
F(j+1)=\chi(c)=\eta(ja)=\chi(b)^j=F(2)^j.
```
Taking $j=3$ and using complete multiplicativity at 4 gives $F(2)=1$, hence $F(n)=1$ for all $n$. Density contradicts the choice of $\chi$ and proves the claim.

## A finite quotient forces every output shift to occur

Choose $\epsilon>0$ small enough that the $d_f$-ball of radius $\epsilon$ at zero lies in $B$. The subgroup $U$ generated by this ball is open, contained in $B$, and of finite index in $A$. Since $\beta$ does not increase $d_f$, it sends the ball into itself and $\beta(U)\subseteq U$. Thus $\beta$ induces a surjective map from $B/U$ onto $(A_0+U)/U$ with kernel containing $(J+U)/U$. The latter two subgroups generate $A/U$ by the preceding claim. Counting in this finite quotient yields
```math
|B/U|\ \ge\ |(A_0+U)/U|\,|(J+U)/U|\ \ge\ |A/U|.
```
As $U\subseteq B\subseteq A$, this forces $B=A$. This counting step also applies when the original compact group is infinite-dimensional.

At $n=1$ the shift identity says $f(\beta b)=f(b)$. As $b$ ranges over $A$, it follows that $J$ stabilizes $f$ everywhere, so $J=0$. Now $A_0+J=A$ gives $A_0=A$. Write $\alpha=\beta^{-1}$. We have $f(\alpha a)=f(a)$, and the shift identity at any $n$ shows that $r(\sigma(n))-\alpha(r(n))$ stabilizes $f$ everywhere. It is therefore zero.

Finally put $x=r(2)$. The orbit $2,3,4,7,8$ gives $\alpha^2x=2x$ and $\alpha^4x=3x$. Applying $\alpha^2$ to the first equality gives $4x=3x$, whence $x=0$. For each odd prime $p$, all prime divisors of $p+1$ are smaller than $p$. Induction in $\alpha r(p)=r(p+1)$ gives $r(p)=0$ at every prime. This proves constancy after the stabilizer quotient and hence the original theorem.

An arbitrary component indicator need not be a continuous test of a compact group label. The theorem eliminates this class of possible witnesses for disjointness. The [full conjecture](README.md) remains open.
