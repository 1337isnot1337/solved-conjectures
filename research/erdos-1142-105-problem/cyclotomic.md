# A pointwise cyclotomic obstruction

Let $P(n)$ mean that $n>2$ and $n-2^k$ is prime for every positive exponent with $2^k<n$. Let $\Phi_m$ be the cyclotomic polynomial of index $m$.

**Theorem.** For any integers $m\ge2$ and $t\ge1$, put $x=2^t$. If

```math
n>x^{m-1}+\Phi_m(x) \quad\text{and}\quad P(n),
```

then $\gcd(\Phi_m(n),\Phi_m(x))=1$. In particular, if $2^K<n$ and $t(m-1)\le K-2$, the coprimality holds. The result includes primes dividing the index $m$.

**Proof.** Suppose $p$ is a prime dividing both values. It is odd, since the constant term of $\Phi_m$ is 1 and $x$ is even. Write $m=p^v s$ with $p$ coprime to $s$. Both $n$ and $x$ modulo $p$ have order exactly $s$. Indeed, for $v=0$ the roots of $X^m-1$ are simple in characteristic $p$, and the cyclotomic factors partition them by order. For $v>0$ the identity

```math
\Phi_{p^v s}(X)=\frac{\Phi_s(X^{p^v})}{\Phi_s(X^{p^{v-1}})}
```

gives $\Phi_m(X)=\Phi_s(X)^{p^{v-1}(p-1)}$ over the field with $p$ elements. This includes $s=1$.

The multiplicative group of the field is cyclic. Hence $n$ and $x$ generate the same subgroup. If $s>1$ there is a $j$ between 1 and $s-1$ with $n\equiv x^j$ modulo $p$. If $s=1$ take $j=1$. In either case $1\le j\le m-1$. Consequently $p$ divides $n-2^{tj}$. The size hypothesis gives

```math
n-2^{tj}\ge n-x^{m-1}>\Phi_m(x)\ge p.
```

This is a proper divisor of one of the required prime differences.

Finally, $\Phi_m(x)$ is a positive integer divisor of $1+x+\cdots+x^{m-1}$ for $x\ge2$. The latter is strictly less than $2x^{m-1}$. Thus $t(m-1)\le K-2$ implies $x^{m-1}+\Phi_m(x)<3\cdot 2^{K-2}<2^K$. This proves the stated sufficient range.

**Endpoint.** With $m=2$ the threshold is $2x+1$. At equality the common divisor can be the whole difference $n-x=x+1$. For instance $x=2$ gives $n=5$ and a common factor of 3. The failure of primality at another exponent for 5 does not make 3 a proper divisor of this difference.

**Relation to the order sieve.** The choice $m=2$ tests $\gcd(n+1,2^t+1)$, which can detect primes whose order of 2 is twice the relevant exponent. For general $m$ the common-root test recovers an exponent in the allowed range without taking a discrete logarithm or factoring either cyclotomic value. It applies to arbitrary candidate integers. A universal proof from this route still needs a common factor for *each* sufficiently large candidate, for some usable pair of indices. Size estimates for the product of cyclotomic values alone do not supply such a factor.
