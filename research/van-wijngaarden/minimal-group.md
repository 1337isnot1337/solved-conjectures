# A finite monoid obstruction must already distinguish its minimal group

Let $M$ be the finite commutative image of a completely multiplicative map $\lambda$ on the positive integers, and let $f$ be a function on $M$ such that $f(\lambda(n))=f(\lambda(\sigma(n)))$ for $n\ge2$. The minimal ideal $K$ of $M$ is a group. Write $e$ for its identity and $\rho(n)=e\lambda(n)$ for the resulting completely multiplicative group label.

**Partial theorem.** If $f$ is constant on $K$, it is constant on the labels of all integers at least 2. In particular this holds for **all finite commutative monoids with zero**, including those with nontrivial groups outside their minimal ideal. It also holds whenever $\rho$ is continuous at all positive integers in the congruence topology. The latter includes eventual group coordinates built from finitely many prime valuations or from group-valued characters on residue classes with the finitely many nonunit prime labels specified separately.

For completeness, choose $P,R\ge1$ so that $s^{a+P}=s^a$ for all $s\in M$, $a\ge R$. Take $N\ge R$ divisible by $P$. Then $e=\prod_{s\in M}s^N$ is idempotent, and every $es$ satisfies $(es)^P=e$. Thus $K=eM$ is a group with identity $e$. Every nonempty ideal containing $t$ contains $et$, hence all of $K$ by the group property. Fix an integer $L$ such that $\lambda(L)=e$; every multiple of $L$ has label in $K$.

## Escaping a proper collection of labels

Suppose $f$ has constant value $c$ on $K$. Let $S$ be the set of inputs at least 2 with value different from $c$. Color each prime by its element of $M$, and take $E$ to consist of 2 and all primes in finite color classes.

Call an occurrence of an exact prime power $p^a$ eligible for the following construction if $a\ge R$ and $P\mid a+1$. Its exponent may be increased to any larger $a'\equiv a\pmod P$ without changing the label. For any integer $B$ coprime to $p$, take $a'+1$ a multiple of both $P$ and $B\varphi(B)$; then $B\mid\sigma(p^{a'})$. The block argument for this divisibility is given in the [aperiodic case](bounded-factor-tests.md).

A start with two eligible distinct primes has value $c$, since one exponent can supply the part of $L$ coprime to the first prime and the other can supply its remaining part. The adjusted start has the same label and its divisor sum is a multiple of $L$.

First, if the count of an infinite prime color in an input is at least $2a$, where $a\ge R$ is fixed with $P\mid a+1$, represent $2a$ of these occurrences by $a$ copies of each of two distinct fresh primes of that color. Represent the remaining occurrences using other primes in the color. This preserves the input label and creates two eligible exact powers, so the original input has value $c$. Thus every infinite color has bounded count on $S$.

Next suppose an input in $S$ has any exact prime exponent $b\ge R$, with no congruence requirement. Increasing it to $b'\equiv b\pmod P$ preserves the label. Choose arbitrarily many distinct primes $`\ell>\max(E\cup\{p,P\})`$ and additionally impose $b'+1\equiv0\pmod\ell$ for every chosen $\ell$, by the Chinese remainder theorem. For each such $\ell$, $1+p+\cdots+p^{\ell-1}$ divides $\sigma(p^{b'})$. Any prime divisor $q$ of this sum has multiplicative order $\ell$ for $p$ modulo $q$. Indeed the order divides $\ell$; order 1 would give $q=\ell$ and $q\mid p-1$, impossible since $\ell>p$. Consequently $q\equiv1\pmod\ell$, so $q\notin E$, and the primes obtained for different $\ell$ are distinct. The successor has arbitrarily many factors from infinite colors, contradicting their uniform bounds on the forward-invariant set $S$.

All prime exponents on $S$ are now less than $R$. The finitely many primes of $E$ have bounded total multiplicity, and the finitely many infinite colors also have bounded counts. Thus $\Omega$ is bounded on $S$. Membership in $S$ depends only on the color counts. The [bounded-factor theorem](bounded-factor-tests.md) forces $S$ to be empty, as claimed.

## Getting an invariant identity on all multiples of one integer

For every fixed $n$ and $L$ there is a $t$ coprime to $n$ with $\rho(t)=\rho(\sigma(t))=e$ and $L\mid\sigma(t)$. Take infinitely many distinct primes $p\equiv-1\pmod L$ avoiding $n$; the pairs $(\rho(p),\rho(p+1))$ take finitely many values. Take a product of $|K|$ distinct primes sharing one pair. This gives the stated properties, including when $K$ is trivial. For a multiple $n$ of $L$, both $nt$ and $\sigma(nt)$ have labels in $K$. Invariance and the identity labels of the multiplier give
```math
f(\rho(n))=f(\rho(\sigma(n)))\qquad(L\mid n,\ n\ge2).
```

If $F=f\circ\rho$ is continuous in the congruence topology, this identity makes $F$ constant on all multiples of $L$ at least 2. For any such $m$ and any $d\ge1$, the [graph closure](README.md) supplies inputs approaching $m$ with images approaching $d\sigma(m)$; the inputs are eventually divisible by $L$. Continuity gives $F(m)=F(d\sigma(m))$. For two multiples take a common multiple of their divisor sums. Finally $\rho$ maps multiples of $L$ at least 2 onto $K$, by complete multiplicativity, surjectivity onto $K$ and the group property. Hence $f$ is constant on $K$ and the preceding argument applies.

A remaining mixed case allows a nonconstant test on a discontinuous group coordinate inside the minimal ideal, with invariance there known only on multiples of $L$. The [all-input group theorem](finite-group-tests.md) requires the identity at every input. Neither result resolves the unrestricted [orbit conjecture](README.md).
