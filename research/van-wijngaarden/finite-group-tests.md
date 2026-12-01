# Finite abelian group tests for orbit membership are constant

**Partial theorem.** Let $A$ be any finite abelian group, $\lambda$ any completely additive map from the positive integers to $A$ (so $\lambda(rs)=\lambda(r)+\lambda(s)$ without a coprimality requirement), and $f$ any function on $A$. If $f(\lambda(n))=f(\lambda(\sigma(n)))$ for all $n\ge2$, then $f(\lambda(n))$ is constant. In particular no finite Boolean combination of tests on weighted prime exponents modulo fixed integers can separate two components. The weights on the primes can be arbitrary and the test on the resulting tuple need not respect any group operation.

This extends the [multiplicative-invariant obstruction](monoid-invariants.md) in a different direction. There the output of the invariant itself obeyed the coprime product law. Here it is an arbitrary function of group labels.

## Pairs of labels obtainable off every finite set of primes

Replace $A$ by the image of $\lambda$, which is a group because it is a submonoid of a finite group. Quotient by all translations preserving $f$ on $A$. We may thus assume $\lambda$ is surjective and the only $s$ with $f(x+s)=f(x)$ for all $x$ is zero. The identity at $n=1$ holds automatically.

For each finite prime set $E$ consider all pairs $(\lambda(t),\lambda(\sigma(t)))$ with $t$ divisible by no prime of $E$. Let $P$ be the intersection of these finite sets of pairs. Some finite $E$ already realizes this intersection, since there are finitely many pairs and the sets shrink upon adjoining primes. Moreover $P$ is a subgroup of $A\times A$. To add any two pairs in $P$ off a prescribed finite set, choose coprime witnesses successively by excluding the factors of the first. Then use multiplicativity of $\sigma$ on coprime inputs. Finite order supplies the inverses.

Write $A_0,B_0$ for the two projections of $P$, and
```math
K_1=\{a:(a,0)\in P\},\qquad K_2=\{b:(0,b)\in P\}.
```
For every integer $n$ and every $(a,b)\in P$, take a witness coprime to $n$ and apply invariance to their product. This gives
```math
f(\lambda(n)+a)=f(\lambda(\sigma(n))+b).
```
Taking $b=0$ shows $K_1=0$ by surjectivity and the translation reduction.

We claim $A_0+K_2=A$. Suppose otherwise and choose a nonprincipal complex character $\chi$ of $A$ trivial on $A_0+K_2$. The rule taking $a$ to $\chi(b)$ for $(a,b)\in P$ defines a character $\eta$ of $A_0$, since the freedom in $b$ is exactly $K_2$. Set $F(n)=\chi(\lambda(n))$. At every prime outside the fixed stabilizing set $E$ we have $F(p)=1$ since $\lambda(p)\in A_0$. Thus $F$ depends only on the valuations at $E$. It is continuous at every positive integer in the congruence topology.

Fix $j\ge1$. Choose a modulus $M$ so that $F$ is constant in the indicated neighborhoods of both 2 and $j+1$ modulo $M$. Take a prime $p\equiv1\pmod M$ outside $E$. The pairs from $p$ and $p^j$ are both in $P$, so
```math
F(j+1)=F(\sigma(p^j))=\eta(j\lambda(p))
       =F(p+1)^j=F(2)^j.
```
Here $\sigma(p^j)\equiv j+1\pmod M$ and $p+1\equiv2\pmod M$. Taking $j=3$ gives $F(4)=F(2)^3$ while complete multiplicativity gives $F(4)=F(2)^2$. Thus $F(2)=1$ and the formula makes $F$ identically 1, contradicting surjectivity of $\lambda$ and nonprincipality of $\chi$. This proves the claim.

## The only possible label dynamics collapses on the orbit of 2

Projection onto the second coordinate is injective on $P$ because $K_1=0$. Projection onto the first coordinate has kernel of size $|K_2|$. Consequently
```math
|B_0|=|P|=|A_0|\,|K_2|\ge |A|,
```
where the inequality uses $A_0+K_2=A$. Hence $B_0=A$. For $n=1$ the translation identity gives $f(a)=f(b)$ for every $(a,b)\in P$. For each $b\in A$ choose such an $a$. The pair $(a,b+s)$ also lies in $P$ for every $s\in K_2$, so $f(b+s)=f(b)$ for all $b$. The translation reduction forces $K_2=0$. It follows that $A_0=A$ and that $P$ is the graph of an automorphism $\alpha$ of $A$ with $f(\alpha(a))=f(a)$ for all $a$.

The translation identity now gives, for all $a,n$,
```math
f(\alpha(a)+\alpha(\lambda(n)))=f(a+\lambda(n))
=f(\alpha(a)+\lambda(\sigma(n))).
```
Triviality of the translation stabilizer implies $\lambda(\sigma(n))=\alpha(\lambda(n))$ for every $n$, including those divisible by primes in $E$.

Put $x=\lambda(2)$. The actual initial orbit $2,3,4,7,8$ gives $\alpha^2(x)=2x$ and $\alpha^4(x)=3x$. But $\alpha^4(x)=\alpha^2(2x)=4x$, so $x=0$. Now induct on the primes: for odd prime $p$, every prime factor of $p+1$ is smaller than $p$. Hence $\alpha(\lambda(p))=\lambda(p+1)=0$ and $\lambda(p)=0$. This proves the theorem.

## A finite monoid extension with unrestricted prime supports

Let $M$ be a finite commutative monoid and let $\lambda$ now be completely multiplicative into $M$, written multiplicatively. Suppose every label in $M$ is realized by inputs coprime to any prescribed finite set of primes. For any function $f$ on $M$, the same invariant identity forces $f(\lambda(n))$ to be constant for all $n\ge2$. This allows tests that truncate prime counts, as well as group coordinates, whenever the stated support condition holds.

Identify $u,v$ in $M$ if $f(ux)=f(vx)$ for every $x\in M$. This is a monoid congruence, so we can work in the quotient, where distinct elements are distinguished by some multiplier. Form the stable set $P$ of pairs as above. It is a submonoid, its first projection is all of $M$, and $f(a)=f(b)$ for all $(a,b)\in P$ by invariance. If $(a,b),(a',b)\in P$, for any $x$ choose $(x,y)\in P$. Multiplying the pairs gives $f(ax)=f(by)=f(a'x)$. Hence $a=a'$. Projection onto the second coordinate is injective; finiteness and the surjective first projection now force both projections to be bijections. Thus $P$ is the graph of an automorphism $\alpha$ and $f\circ\alpha=f$. For every $n$, multiplication by a witness coprime to $n$ gives $f(x\lambda(n))=f(\alpha(x)\lambda(\sigma(n)))$ for all $x$. Distinguishing elements by multipliers again yields $\lambda(\sigma(n))=\alpha(\lambda(n))$.

Set $u=\lambda(2)$. The orbit through 8 gives $\alpha^2(u)=u^2$ and $u^3=u^4$. The latter makes all powers from the third onward equal. Taking $t$ a large multiple of the order of $\alpha$ gives $u=\alpha^{2t}(u)=u^{2^t}$, so $u$ is idempotent. Write $v=\alpha(u)=\lambda(3)$. Since $\alpha^2(u)=u$, the orbit $8,15,24$ gives $\lambda(24)=u$, while $24=3\cdot8$ gives $\lambda(24)=vu$. Applying $\alpha$ to $vu=u$ yields $uv=v$, hence $v=u$. Induction on the odd primes using $p+1$ now gives label $u$ at every integer at least 2 in the quotient. The value at 1 can differ.

The argument restricts possible arithmetic descriptions of components. A general component indicator does not come with such a finite group representation. [Full problem](README.md)
