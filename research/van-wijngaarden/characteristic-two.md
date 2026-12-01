# Any finite monoid separator needs a characteristic-two obstruction

The [periodic-correction reduction](local-corrections.md) gives a surjective completely additive label $r$ in a nontrivial finite abelian group $A$, with automorphism $\alpha$ and $r(\sigma(n))=\alpha(r(n))+\delta(n)$. The correction is additive on coprime inputs, depends only on the valuations truncated at the exponents of $L$, and is zero on inputs coprime to $L$. The same reduction gives a test $g$ with trivial translation stabilizer, a fixed $\gamma$ such that $g(x)=g(\alpha(x)+\gamma)$, and the orbit invariant $g(r(\sigma(n)))$.

**Partial theorem.** The group $A$ must have even order, regardless of $L$. Its quotient $V=A/2A$ is nonzero, carries the induced automorphism, and the correction projected to $V$ is nonzero. In particular at least one prime divisor of $L$ must exceed 1000. This last necessary condition is an exact finite elimination valid simultaneously for all group orders, local exponents, and automorphisms.

## All shifts by twice a group label are available

Primes whose $r$-value occurs only finitely often can all be excluded. The remaining prime values generate $A$, since the first projection of the stable pair group in the reduction is $A$. Accordingly every $a\in A$ can be realized as $r(u)$ with $u$ squarefree and coprime to any fixed finite set. Represent $a$ as a sum of these generators with nonnegative multiplicities, then choose distinct fresh primes.

Choose a positive $j\equiv2\pmod4$ with $j\equiv1\pmod\ell$ for every odd prime $\ell\mid |A|L\varphi(L)$. For any such squarefree $u$ coprime to $nL$, put $t=u^j$. Each prime $q\mid L$ is coprime to $\sigma(t)$. Indeed $j+1$ is odd and is coprime to $q(q-1)$. For a prime $p\mid u$, if $p\equiv1\pmod q$ then $\sigma(p^j)\equiv j+1\not\equiv0\pmod q$. Otherwise a zero would make the order of $p$ modulo $q$ divide $j+1$ as well as $q-1$, which is impossible. Furthermore $jA=2A$ by the choice of $j$.

In particular if $|A|$ is odd, $r(t)$ ranges over all of $A$. The last argument of the periodic-correction proof applies with these $t$, since $\delta(nt)=\delta(n)$ and $\delta(\sigma(nt))=\delta(\sigma(n))$, while $r(\sigma(t))=\alpha(r(t))$ ranges over $A$. Comparing invariance at $nt$ with $g(x)=g(\alpha(x)+\gamma)$ gives $\delta(\sigma(n))=\gamma$ for every $n$. Taking $n=p^{d-1}$ for primes $p\equiv1\pmod L$ shows $\delta(d)=\gamma$ for every $d\ge1$. Hence $\delta=0$, and the orbit of 2 forces the group label to be trivial by the [automorphism argument](finite-group-tests.md). This proves evenness.

The quotient $V=A/2A$ is therefore a nonzero vector space over $\mathbb F_2$. Complete additivity, surjectivity, the automorphism and the correction relation descend to $V$. If the correction vanished there, the same all-input automorphism argument would give $V=0$.

## An exact certificate for local primes through 1000

Suppose for contradiction that $L$ has no prime factor exceeding 1000. Write $r$ and $\alpha$ for the maps on $V$. For every prime $p>1000$ the two identities
```math
r(p)=\alpha^{-1}r(p+1),\qquad
r(p^2+p+1)=0
```
hold. The second follows from $r(\sigma(p^2))=\alpha(2r(p))=0$. The first reduces any prime greater than 1000 to smaller primes, since $p+1$ is even and composite. Multiplicities can be reduced modulo 2. Thus expanding any $r(v)$ gives a finite sum of terms $\alpha^{-j}r(s)$ with prime $s\le1000$.

The [elimination certificate](characteristic-two-witnesses.txt) lists 168 triples $(s,p,j)$. In each row $p>1000$ is prime. Expand $r(p^2+p+1)$ by the first identity and discard the seeds proved zero in preceding rows. The sole remaining term is $\alpha^{-j}r(s)$. The second identity and invertibility force $r(s)=0$. The rows exhaust the primes through 1000. All prime labels therefore vanish by induction and complete additivity, contradicting surjectivity onto $V$.

The [independent checker](check_characteristic_two.py) uses integer trial division and symmetric difference of finite sets. Run `python research/van-wijngaarden/check_characteristic_two.py` from the repository root. The witness primes were found by searching their quadratic divisor sums and keeping rows that isolate one surviving seed; the checker only verifies the supplied triples. The argument establishes a uniform exclusion for the specified prime support. Larger local prime divisors and the [full conjecture](README.md) remain open.
