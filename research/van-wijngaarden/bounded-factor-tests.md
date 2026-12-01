# Orbit-invariant sets recognized by prime types cannot have bounded factor count

**Partial theorem.** Color the primes with finitely many colors. Suppose membership in a set $`S\subseteq\{2,3,\ldots\}`$ depends only on the number of prime factors of each color, counted with multiplicity. If $S$ is nonempty and forward invariant under $\sigma$, then $\Omega(n)$ is unbounded on $S$. No density hypothesis is imposed on the individual colors. This statement concerns the whole set $S$, and does not assert that each individual orbit has unbounded factor count.

**Proof.** Suppose that $\Omega(n)\le C$ throughout $S$. Let $E$ contain 2 and all primes in finite color classes. It is finite. Write $D=(\max E)^C$; the part of any $n\in S$ supported on $E$ is at most $D$. Maximize the number $r$ of prime factors outside $E$, with multiplicity, among members of $S$. If $r=0$, the nonempty set $S$ is finite, contradicting strict increase under $\sigma$.

Take a member attaining $r>0$ and retain its $E$-part. Replace the $r$ other prime occurrences by distinct primes $p_1,\ldots,p_r$ of the respective colors. They can be chosen in succession arbitrarily large, because these colors are infinite. Fix an integer $T>\log_2 D$. Choose $p_1>D^{T+1}$ and $p_{i+1}>D^{T+1}p_i$ for $1\le i<r$. The new input is still in $S$.

At any step with $r$ distinct primes outside $E$, each greater than $D$, write the current integer as $s\prod_i q_i$ with $s$ supported on $E$. Its successor is $\sigma(s)\prod_i(q_i+1)$ and belongs to $S$. Each $q_i+1>D$ must have a prime factor outside $E$, since the entire $E$-part of the successor is at most $D$. Maximality of $r$ forces **exactly one** outside factor in each $q_i+1$, counted with multiplicity, and none in $\sigma(s)$. Thus
```math
q_i+1=a_i q'_i,\qquad 2\le a_i\le D,\qquad q_i/D\lt q'_i\le q_i .
```
Indeed $a_i$ is supported on $E$ and is even since $q_i$ is odd. The chosen size separations ensure that through $T$ steps the descendants from the different $p_i$ stay distinct and greater than $D$, since after $j\le T$ steps each lies in $(p_i/D^j,p_i]$. Thus the argument applies throughout. At each step the $E$-part changes from $s$ to $\sigma(s)\prod_i a_i\ge2s$. After $T$ steps it exceeds $D$, a contradiction.

## Finite monoids with eventually constant powers

As an application, let $M$ be a finite commutative monoid in which the powers of every element eventually become constant. Such monoids are called aperiodic. Let $\lambda$ be completely multiplicative into $M$, and let $f$ be any function on its image. If $f(\lambda(n))=f(\lambda(\sigma(n)))$ for $n\ge2$, then $f(\lambda(n))$ is constant for all $n\ge2$. This allows arbitrary finite exceptional prime colors. In particular it covers all finite Boolean combinations of tests comparing the counts of primes of specified types with fixed thresholds, including support tests.

Replace $M$ by the image of $\lambda$ and take $R\ge1$ so that $s^{R+1}=s^R$ for every $s\in M$. The element $z=\prod_{s\in M}s^R$ satisfies $sz=z$ for all $s$. Take an integer $L$ with $\lambda(L)=z$, and put $c=f(z)$.

First any integer $n$ having two distinct prime factors $p,q$ each with exponent at least $R$ has $f(\lambda(n))=c$. Its label is preserved when these exponents are increased. Assign the $p$-part of $L$ to $q$ and the rest of $L$ to $p$. If $(p,B)=1$, one can force $B\mid\sigma(p^e)$ by taking $e+1$ a sufficiently large multiple of $B\varphi(B)$. Indeed, blocks of $\varphi(B)$ successive powers are congruent termwise modulo $B$, and the number of blocks is a multiple of $B$. The case $B=1$ is immediate. Thus the two exponents can be increased to make $\sigma(n')$ divisible by $L$ while retaining the original label. Invariance and absorption give the assertion.

Next suppose just one prime $p$ has exponent at least $R$. Increase its exponent without changing the label, now forcing the divisor sum to be divisible by $q^R t^R$ for any two different primes $q,t$ other than $p$. Its value belongs to the preceding case. Thus **every** input divisible by any $p^R$ has value $c$.

If a value different from $c$ occurs at an input at least 2, let $S$ be all such inputs. Color a prime $p$ by $\lambda(p)$. Membership depends only on the color counts, and $S$ is forward invariant. No member has even $R$ prime occurrences of one color, since one could replace those occurrences by $R$ copies of one prime of the same color, thereby preserving the label and producing a multiple of a prime power of exponent $R$. It follows that $\Omega(n)\le (R-1)|M|$ on $S$, contradicting the theorem above.

Together with the [finite group result](finite-group-tests.md), this rules out two families of prime-factor descriptions of separate components. The unrestricted [conjecture](README.md) remains open.
