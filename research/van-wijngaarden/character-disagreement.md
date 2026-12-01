# Character obstructions must disagree on a divergent set of primes

The [one-step closure theorem](one-step-closure.md) defines the finite abelian quotient $G=\mathbb Q_{>0}^{\times}/H$. Whether the congruence neighborhoods of 2 and 5 always contain starts with equal divisor sums is equivalent to whether 2 has identity image in $G$.

**Partial theorem.** Every nonprincipal character $\chi$ of $G$, viewed as a completely multiplicative function on positive integers, disagrees with **every** Dirichlet character $\theta$ on a set of primes of divergent reciprocal sum. Primes dividing the modulus of $\theta$ may be omitted. Consequently the integers in each fixed reduced residue class are equidistributed over $G$. In particular an obstruction detecting 2 cannot be obtained by modifying a Dirichlet character at primes with convergent reciprocal sum.

We prove a shifted-prime statement in the course of the argument. This is related to Elliott's proximity lemma for a character that takes the value 1 at every sufficiently large shifted prime. In our application the prescribed value at $p+1$ may depend on the class of $p$. [Elliott, Lemma 4, pp. 7–9](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/0886-01.pdf#page=7)

## Avoiding a thin set in a shifted prime

Let $E$ be a set of primes with $\sum_{q\in E}1/q<\infty$. The upper relative density, among primes $p$, of those with $q\mid p+1$ for some $q\in E$ above $T$ tends to zero as $T\to\infty$.

To see this, take $0<\alpha<1/4$ and consider $p\le x$. For $T<q\le x^{1-\alpha}$, Brun–Titchmarsh bounds the count by
```math
\ll \frac{x}{\alpha\log x}\sum_{\substack{q\in E\\q>T}}\frac1{q-1}.
```
For larger $q$ drop the restriction $q\in E$. Write $p=rq-1$, with $r\le2x^\alpha$. Apart from the prime 2, $r$ must be even. For even $r$, the upper-bound sieve for the two forms $q,rq-1$ gives
```math
\ll \frac{x}{r(\log x)^2}\frac r{\varphi(r)}
```
possibilities. Indeed the variable is bounded by $(x+1)/r$, whose logarithm is comparable to $\log x$ uniformly here. Primes dividing $r$ remove one residue class and other odd primes remove two, giving the displayed singular-series bound. Summing uses $\sum_{r\le Y}1/\varphi(r)\ll1+\log Y$, by expanding $r/\varphi(r)=\sum_{d\mid r}\mu^2(d)/\varphi(d)$ and using the convergent sum $\sum_d\mu^2(d)/(d\varphi(d))$. The resulting upper relative density is $O(\alpha+\alpha^{-1}\sum_{q\in E, q>T}1/(q-1))$. First let $T$ increase, then let $\alpha$ decrease. [Ford, sieve lectures, Theorems 2.5 and 2.7](https://ford126.web.illinois.edu/sieve2023.pdf#page=21)

Let $C\ge1$ and let $K$ be any multiple of $2C$. There are infinitely many primes $p=Ku-1$ with $u\equiv1\pmod C$ and $u$ free of prime divisors from $E$. Here are the local details. The class $p\equiv K-1\pmod {KC}$ is reduced. For a finite part of $E$, impose $q\nmid u$ at each of its primes. At $q\mid C$ this is automatic. At $q\mid K$ with $q\nmid C$ it keeps a proportion $1-1/q$ of the lifted classes. At $q\nmid KC$ it keeps $1-1/(q-1)$ of the reduced classes, since the excluded class is $p\equiv-1\pmod q$. The latter factors are positive since $2\mid K$. By the prime number theorem in fixed progressions and the Chinese remainder theorem, the density relative to all primes is bounded below by a positive constant depending on $K,C,E$, uniformly in the finite cutoff. This uses convergence of the reciprocal sum. The preceding tail bound then removes the remaining primes of $E$ while retaining a positive lower relative density.

## Applying the test to the quotient

Suppose $\chi$ agrees with a Dirichlet character $\theta$ of modulus $C$ at all primes outside $E$ and outside the divisors of $C$. By the [character test](one-step-closure.md), there are a modulus $D$ and a unit character $\psi$ modulo $D$ such that $\chi(p+1)=\psi(p)$ at primes $p\nmid D$. Choose $K$ to be any multiple of $2CD$. For a prime $p=Ku-1$ just produced, $u\equiv1\pmod C$ and $\chi(u)=\theta(u)=1$. Thus
```math
\chi(K)=\chi(p+1)=\psi(-1).
```
Applying this first to $K=2CD$ and then to $K=2CDn$ gives $\chi(n)=1$ for every $n$. This proves the disagreement assertion.

For equidistribution, each nonprincipal $\chi$ multiplied by any Dirichlet character has mean zero by Halász's theorem. To check its hypothesis, the disagreement assertion gives divergent pretentious distance from the constant 1. For a twist $n^{it}$ with $t\ne0$, take a common multiple $h$ of the orders of the characters. The inequality $|1-z^h|\le h|1-z|$ for $|z|=1$ reduces the needed divergence to $\sum_p(1-\cos(ht\log p))/p=\infty$. The latter follows by partial summation from the prime number theorem. Character orthogonality on the fixed residue group and on $G$ now gives the uniform proportion $1/|G|$ in each reduced class. [Granville, Harper and Soundararajan, *A new proof of Halász's theorem, and its consequences*](https://arxiv.org/abs/1706.03749)

This leaves open the existence of a genuinely nonpretentious character detecting 2 and, separately, the intersection of the two prescribed integer orbits.
