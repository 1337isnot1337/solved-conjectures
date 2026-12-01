# The periodic correction required by a finite monoid separator

Suppose that some nonconstant orbit invariant is a function of a completely multiplicative label in a finite commutative monoid. Then there exist a nontrivial finite abelian group $A$, a surjective completely additive label $r$ into $A$, an automorphism $\alpha$, an integer $L$ and a function $\delta$ depending only on the truncated valuations $\min(v_p(n),v_p(L))$ at primes dividing $L$, such that
```math
r(\sigma(n))=\alpha(r(n))+\delta(n)\qquad(n\ge1).
```
There is a function $g$ on $A$ with trivial translation stabilizer for which $g(r(\sigma(n)))$ is a nonconstant orbit invariant. Conversely data with these two properties give a finite monoid separator because the invariant is a function of $(r(n),n\bmod L)$, which is a monoid label. Necessarily $|A|$ and $L\varphi(L)$ have a common prime factor, and no nontrivial character of $A$ composed with $r$ is continuous in the congruence topology. These are necessary conditions on this proposed class of obstructions to the [full conjecture](README.md).

## Removing the dependence on unsaturated prime types

Use the [minimal-group reduction](minimal-group.md) with the original monoid $M$, map $\lambda$, test $f$, minimal group $K=eM$ and $L$ chosen with $\lambda(L)=e$. Its result shows that $f$ is nonconstant on $K$. Factor $K$ by the translation stabilizer of the restriction of $f$. This gives $A,g$ and the label $r(n)$ induced by $e\lambda(n)$.

Let $E$ contain 2 and all primes whose $\lambda$-value occurs at finitely many primes. The labels of the other primes generate a submonoid $M_0$ with minimal group $K_0=e_0M_0$. Each generating label for $M_0$ is available at infinitely many primes outside $E$. For every prescribed finite set of forbidden input primes there exist coprime-to-that-set inputs $t$ of each of the following two kinds with the following label pairs $(\lambda(t),\lambda(\sigma(t)))$.
```math
(e_0,e),\qquad (e_0,e_0).
```

For the first kind, take a product of sufficiently large powers of one fresh prime of each generating type outside $E$, ensuring the input label lies in $K_0$. Adjoin a fresh prime congruent to $-1$ modulo $L$ to put the output in $K$. Such inputs can be made repeatedly with pairwise disjoint prime supports. The pairs take only finitely many group values. Multiplying sufficiently many instances of one pair gives the two identities $e_0,e$.

For the second kind put $D=\prod_{q\in E}q(q-1)$. Choose the powers in the first product to have exponents divisible by $D$, sufficiently large and divisible by a common period of powers in $M_0$. Its divisor sum is coprime to every $q\in E$, by the geometric sum modulo $q$. Choose an integer $W$ with $\lambda(W)=e_0$ using only representatives of the infinite generating types outside the primes of $D$ and outside $E$; a product of a common idempotent power for each type suffices. Take a fresh prime $p\equiv1\pmod {WD}$ and adjoin $p^j$ to the input, with $j\equiv0\pmod D$ and $j+1\equiv0\pmod W$. The congruences for $j$ are compatible. Now $\sigma(p^j)$ is divisible by $W$ and coprime to all of $E$. The complete output has label in $K_0$, since it is supported off $E$ and contains the factor $W$. The input still has label in $K_0$. The same disjoint repetition gives $(e_0,e_0)$.

Apply invariance to $nt$ with $t$ of each kind and coprime to $n$. The two identities yield
```math
f(e_0\lambda(n))=f(e_0\lambda(\sigma(n))),\qquad
f(e_0\lambda(n))=g(r(\sigma(n))).
```
Hence $h(n)=g(r(\sigma(n)))$ is invariant. Moreover $h(n)=g(r(n))$ for $L\mid n$ since $e_0$ acts as the identity on $K$. As $r(L\mathbb N)=A$, $h$ is nonconstant on integers at least 2.

## The group relation at every prime power

Use the stable pair group $P$ of $(r(t),r(\sigma(t)))$ off arbitrary finite prime sets, with projections $A_0,B_0$ and kernels $K_1,K_2$ as in the [finite group proof](finite-group-tests.md). For every $L\mid n$, the identity $g(r(n))=g(r(\sigma(n)))$ above can be applied at $nt$ with $t$ coprime to $n$. It gives, for every $(a,b)\in P$,
```math
g(r(n)+a)=g(r(\sigma(n))+b).
```
The first labels at these multiples cover $A$ and $g$ has trivial translation stabilizer, so $K_1=0$. The character argument proving $A_0+K_2=A$ in the finite group proof used only complete additivity of $r$ and the definition of $P$; it applies verbatim. Counting the two projections then gives $B_0=A$. Fix one multiple $n$ of $L$ and compare $(a,b)$ and $(a,b+s)$ for $s\in K_2$. As $b$ ranges over $A$ the identity shows $s$ stabilizes $g$. Thus $K_2=0$ and $P$ is the graph of an automorphism $\alpha$ of $A$.

Varying $a$ at a fixed $n$ shows that $g(x)=g(\alpha(x)+\gamma)$ for all $x$, with $\gamma=r(\sigma(n))-\alpha(r(n))$. Triviality of the translation stabilizer makes $\gamma$ independent of the multiple $n$ of $L$. The difference $\delta(n)=r(\sigma(n))-\alpha(r(n))$ is additive on coprime inputs. For $p\nmid L$, apply it to $L p^j$ to get $\delta(p^j)=0$. For $p^b\parallel L$, apply it to $(L/p^b)p^j$ with $j\ge b$ to get $\delta(p^j)=\gamma-\delta(L/p^b)$, independently of $j$. This proves the asserted periodic correction.

If a character $\chi$ of $A$ composed with $r$ is continuous, fix $j\ge1$ and take $p\nmid L$ prime sufficiently close to 1 in congruences. Using the relation on $p,p^j$ gives $\chi(r(j+1))=\chi(r(2))^j$ by continuity at $j+1,2$. Complete additivity at 4 gives $\chi(r(2))=1$, as in the group proof, and hence $\chi$ is principal.

## An obstruction must involve overlapping prime factors

Suppose that $d=L\varphi(L)$ is coprime to $|A|$. Given any fixed $n$, choose $u$ coprime to $nL$ with $r(u)$ an arbitrarily prescribed group value; this is possible because $A_0=A$. Put $t=u^d$. Its divisor sum is coprime to $L$ because for each prime factor of $u$ the exponents are multiples of $d$, so each geometric sum is 1 modulo each prime dividing $L$. Therefore $\delta(nt)=\delta(n)$ and $\delta(\sigma(nt))=\delta(\sigma(n))$. Also $r(\sigma(t))=\alpha(r(t))$, and $a=\alpha(r(t))$ ranges over $A$ since multiplication by $d$ is invertible.

Write $w=r(\sigma(n))$. Invariance of $h$ at $nt$ yields, for all $a\in A$,
```math
g(w+a)=g(\alpha(w+a)+\delta(\sigma(n))).
```
Comparison with $g(x)=g(\alpha(x)+\gamma)$ gives $\delta(\sigma(n))=\gamma$ for every $n$. For any $j\ge1$ choose a prime $p\equiv1\pmod L$ and put $n=p^{j-1}$. Then $\sigma(n)\equiv j\pmod L$, so periodicity gives $\delta(j)=\gamma$. Since $\delta(1)=0$, the correction vanishes identically. The resulting exact automorphism relation forces $r$ to vanish from the orbit $2,3,4,7,8$ and induction on the primes, as in the group proof. This contradicts nontriviality of $A$.

The remaining possibility is a discontinuous finite group label with a nonzero periodic correction and common torsion at the specified primes. The derivation does not exhibit such a label or settle whether one exists.
