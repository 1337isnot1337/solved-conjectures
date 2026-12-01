# All coprime-multiplicative orbit labels

**Partial theorem.** Let $F$ on the positive integers take values in any commutative monoid with identity 1. Assume $F(1)=1$, assume $F(uv)=F(u)F(v)$ whenever $u,v$ are coprime, and assume $F(n)=F(\sigma(n))$ for every $n\ge2$. Then there is an idempotent $e$ such that $F(n)=e$ for every $n\ge2$. Conversely, every such choice of $e$ works. This includes monoids with zero divisors and functions taking the value zero.

The earlier [cancellative theorem](multiplicative-invariants.md) permitted finitely many exceptional inputs. Here invariance is required at every input from 2 onward.

## A criterion for sets containing 2

Let $B$ contain 1 and 2. Assume $n\in B$ if and only if $\sigma(n)\in B$ for $n\ge2$, and for coprime $u,v$ assume that $uv\in B$ if and only if both factors belong to $B$. We prove $B$ contains every positive integer.

The trajectory $2,3,4,7,8,15$ puts 3 and 5 in $B$ by splitting 15. Since $6=2\cdot3$, every integer through 8 is in $B$. Suppose $n\ge9$ is the least missing integer.

First every power of 2 up to $2n$ belongs to $B$. For $s\ge4$ with $2^s\le2n$, we produce $2^s$ using only odd primes below $2^{s-1}\le n$. The primes $3,5,7$ have weights $v_2(p+1)$ equal to $2,1,3$. Their subset sums contain every integer from 0 through 6. For each $j=3,\ldots,s-2$, add a prime between $2^j$ and $2^{j+1}$ by Bertrand's postulate. Its weight is between 1 and $j+1$. The interval already covered reaches at least $6+(j-3)$, so adding this prime still gives all subset sums up to the new total. The final total is at least $s$. Choose primes with weight sum exactly $s$. They all belong to $B$, as does their product. The divisor sum of this product therefore belongs to $B$ and has $2^s$ as an exact prime-power factor. This proves the assertion for $s\ge4$, and the smaller powers were obtained above.

It follows that **every even number below $2n$ belongs to $B$**. Besides powers of 2, such a number splits into exact prime-power factors no larger than half of it, hence smaller than $n$. Multiply those coprime factors.

Minimality forces $n$ to be an odd prime power $p^a$, since mixed-prime integers split into smaller factors. If $a=1$, its divisor sum $p+1$ is even and below $2n$, a contradiction. Suppose $a\ge2$. The divisor sum $S=\sigma(p^a)$ satisfies $S<3n/2$. If it is even it belongs to $B$. If it has at least two distinct prime factors they are distinct at the level of their exact powers, each exact power is below $n$, and $S$ again belongs to $B$. Either conclusion forces $n\in B$.

The only case left is $S=q^b$ with $q$ odd. Since $S\equiv1\pmod p$, the odd primes $p,q$ are distinct. If $b$ is odd, $\sigma(q^b)$ is even and

```math
\frac{\sigma(q^b)}{n}
   <\frac p{p-1}\frac q{q-1}\le\frac{15}{8}<2.
```

So $\sigma(q^b)\in B$ and two backwards implications give $n\in B$. If $b$ is even, $S$ is an odd square. Ljunggren's square-repunit theorem leaves only $p^a=81$, $q^b=121$ here. In that case $\sigma(121)=133=7\cdot19$, with both prime factors smaller than 81, giving the same contradiction. This finishes the proof of the set criterion. [Square-repunit classification, Lemma 4](https://math.colgate.edu/~integers/m34/m34.pdf#page=4)

## Removing cancellation

Put $e=F(2)$. The inputs 3, 8 and 24 lie on the orbit of 2. Since $24=3\cdot8$ is a coprime product, $e=e^2$. If the codomain is $M$, the set $eM$ is a commutative monoid with identity $e$. The map $H(n)=eF(n)$ is coprime-multiplicative, is invariant, and satisfies $H(1)=H(2)=e$.

In a commutative monoid a product is invertible exactly when both factors are invertible. Consequently the set of $n$ for which $H(n)$ is a unit of $eM$ satisfies the set criterion, and is all the positive integers. Thus $H$ takes values in an abelian group. By the [cancellative theorem](multiplicative-invariants.md) it is identically that group's identity $e$. We have proved the absorption identity $eF(n)=e$ for every $n$.

Suppose now that $F(n)\ne e$ for some $n\ge2$. The set of such integers is closed under $\sigma$ by invariance. It is also closed under taking any exact prime-power factor. Indeed, if $n=p^b t$ with $p\nmid t$ and $F(p^b)=e$, then $F(n)=eF(t)=e$. By the [prime-power descent](prime-power-descent.md) this set must contain 2, contradicting $F(2)=e$. This proves the theorem. Its converse follows from idempotence.

The full conjecture would make every orbit label constant on integers from 2 onwards. The theorem establishes this for every label admitting the stated coprime product rule. An arbitrary component indicator has no known such product rule.
