# A sieve for a prime factor above the fourth-root scale

Fix $0<\varepsilon<1/8$. The number of primary pseudoperfect $n\in[X,2X]$ with $P^+(n)>X^{1/4+\varepsilon}$ is

```math
 O_\varepsilon\!\left(\frac{\sqrt X(\log\log X)^5}{\log X}\right).
```

Together with the unrestricted square-root count, this moves the large-prime exclusion from exponent $1/3$ down to $1/4$ at the cost of a logarithmic rather than a power saving. The proof uses the exact congruences at a balanced divisor and at small primes dividing its complement. [Unrestricted count](square-root-count.md) · [Earlier large-prime estimate](large-final-prime.md)

## A modular hyperbola from a balanced divisor

By the prime-cluster tail we may omit $O(\sqrt X/(\log X)^2)$ numbers and use a fixed bound $K\ll\log\log X$ on successive divisor ratios throughout the rest of the count. Indeed take the dyadic occupancy cutoff to be a large constant times $\log\log X$. The previous large-prime bound discards $p=P^+(n)>X^{3/8}$ with a power saving. Write $n=ape$ where $ap$ is the half containing $p$ in a balanced factorization, so both $ap$ and $e$ lie in $[\sqrt X/K,K\sqrt{2X}]$. Consequently

```math
 X^{1/8}/K\le a\le 2K X^{1/4-\varepsilon}.
```

Write $A(a)=a-\sum_{q\mid a,\ q\ {\rm prime}} a/q$ and choose $c$ with $cA(a)\equiv1\pmod a$. All factors under discussion are squarefree. Reduction of the original equation gives $pe\equiv c\pmod a$ and $ae\equiv-1\pmod p$. In particular $t=(ae+1)/p$ is an integer with

```math
          t(p-ac)\equiv1\pmod{a^2}.
```

Indeed $tp^2=p+ape\equiv p+ac\pmod{a^2}$, and $p$ is a unit modulo $a$. Thus $t\equiv p^{-1}+acp^{-2}\equiv (p-ac)^{-1}\pmod{a^2}$. For fixed $a,p,t$, the complement $e=(pt-1)/a$ is unique. We may enlarge the ranges to $1\le p\le P=2K\sqrt X/a$ and $1\le t\le T=4K^2a^2$.

## Distribution of small residue classes in this box

For each prime $\ell$ not dividing $a$, reject $p,t$ if $p=0\pmod\ell$. When $p$ is a unit, also reject them if $e=(pt-1)/a\pmod{\ell^2}$ is divisible by $\ell$ but differs from $-\ell(ap)^{-1}\pmod{\ell^2}$. The latter necessity follows from $n/\ell\equiv-1\pmod\ell$ when $\ell\mid e$. The rejection at $p=0$ is valid for primes $\ell<p$, which is the only range we sieve. For each unit $p$, the residue $e$ ranges bijectively modulo $\ell^2$ as $t$ does. The fraction of rejected pairs therefore equals

```math
 g(\ell)=1-(1-1/\ell)(1-1/\ell+1/\ell^2).
```

For squarefree $h$ coprime to $a$ multiply these fractions to define $g(h)$. On the modular hyperbola, the number rejected at **every** prime dividing $h$ equals $Vg(h)+R_h$, where

```math
 V=PT\frac{\varphi(a^2)}{a^4},\qquad
 |R_h|\ll h^4 X^{o(1)}(a+P/a).
```

To prove this, fix one pair of classes modulo $h^2$. Substitute $p=r+h^2u$, $t=s+h^2v$ in the hyperbola and divide each factor by $h^2$ modulo $a^2$. This gives two translated intervals of lengths $P/h^2+O(1)$ and $T/h^2+O(1)$ whose coordinate product equals the unit $h^{-4}\pmod{a^2}$. For two intervals of lengths at most the modulus $a^2$, the modular-hyperbola box count equals their area times $\varphi(a^2)/a^4$ with error $a^{1+o(1)}$, uniformly in their translates and the unit. This is the ordinary fixed-rectangle case of the completed Kloosterman-sum estimate. Longer intervals split into $O((1+P/a^2)(1+T/a^2))$ boxes. Rounding the two lengths contributes $O((P+T+1)/a^2)$ per class. Since $T/a^2\ll K^2$, all these errors together are $O(X^{o(1)}(a+P/a))$ per class. Now sum over the $h^4g(h)$ rejected pairs of classes, using CRT. [Shparlinski, Theorem 13 and its proof](https://arxiv.org/pdf/1103.2879#page=13)

In this range there is a $b=b(\varepsilon)>0$ such that $|R_h|\ll h^4 P X^{-b}$. Indeed $a/P\ll K X^{-2\varepsilon}$ and $1/a\le K X^{-1/8}$. This is where the fourth-root threshold enters.

## The upper-bound sieve

Choose $z=X^{b/40}$, decreasing $b$ if necessary so $z<X^{1/4}$. The squarefree sieve indices $d\le z$ use primes not dividing $a$. Set $w(d)=\prod_{\ell\mid d}(1/g(\ell)-1)$ and $G=\sum_{d\le z}1/w(d)$ over these indices. The Selberg square upper bound for the surviving pairs is

```math
 V/G+O\!\left(\sum_{h\le z^2}3^{\omega(h)}|R_h|\right).
```

For completeness take real weights satisfying $\sum_{r\mid d,\ d\le z}\lambda_d g(d)=\mu(r)/(w(r)G)$, where the sum is over multiples $d$ of the fixed $r$. Möbius inversion gives $\lambda_1=1$ and $|\lambda_d|\le1$. For the last bound, the numerator after inversion is bounded by $\sum_{s\le z/d,(s,d)=1}1/w(s)$, apart from the multiplier $1/(g(d)w(d))=\sum_{u\mid d}1/w(u)$, and all products $us$ occur distinctly in $G$. For any pair surviving every rejection its squared divisor weight is one, with the weight summed over those $d$ for which the pair is rejected at every prime of $d$. On expanding squares, $g([d,e])=g(d)g(e)\sum_{r\mid(d,e)}w(r)$ gives main term $V/G$. Each possible least common multiple $h$ has at most $3^{\omega(h)}$ representations. Since $3^{\omega(h)}\le h^2$, the error is $O(P X^{-b}z^{14})$.

To lower-bound $G$, take only primes $\ell\le z^\kappa$ not dividing $a$, for a sufficiently small fixed $\kappa>0$. Their full product of local weights is $\prod(1-g(\ell))^{-1}\gg (\log z)^2(\varphi(a)/a)^2$ by Mertens's theorem and $g(\ell)=2/\ell+O(1/\ell^2)$. Under the probability measure proportional to $1/w(d)$ on their squarefree products, the mean of $\log d$ is $\sum g(\ell)\log \ell\ll\kappa\log z$. Thus at least half the weight is on $d\le z$ by Markov's inequality. Finally $a/\varphi(a)\ll\log\log X$ uniformly in our range, for example by separating prime divisors at $\log X$ and using Mertens's theorem below it.

Since $V\ll K^2P$, each $a$ accounts for $O_\varepsilon(K^2P(\log\log X)^2/(\log X)^2)$ solutions. Summing $P=2K\sqrt X/a$ costs $O(K\sqrt X\log X)$, proving the claimed bound. The unresolved range includes supports with every prime below the fourth-root scale and possible sparse families at any size. This upper count leaves the original infinitude question open. [Full question](https://www.erdosproblems.com/313)
