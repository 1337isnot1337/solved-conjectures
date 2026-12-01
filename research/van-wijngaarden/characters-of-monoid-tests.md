# Distribution of the group labels in a possible finite monoid separator

Use the [group reduction](local-corrections.md) for any nonconstant orbit invariant recognized by a finite multiplicative monoid. It gives a surjective completely additive label $r$ into a nontrivial finite abelian group $A$ and an automorphism $\alpha$ of $A$. Except at finitely many primes,
```math
r(p+1)=\alpha(r(p)).
```
The invariant itself can be written $h(n)=g(\alpha(r(n))+\delta(n))$, where $\delta$ is periodic and $g$ is nonconstant.

Say that a character $\chi$ of $A$ belongs to $T$ if $\chi\circ r$ agrees with a Dirichlet character at all primes outside a set of convergent reciprocal sum, disregarding primes dividing the modulus. This is a subgroup of the character group $\widehat A$. Write $`\alpha^*\chi=\chi\circ\alpha`$.

**Partial theorem.** If $\chi$ and $`\alpha^*\chi`$ both belong to $T$, then $\chi$ is principal. In particular $|T|^2\le |A|$. In each fixed arithmetic progression the distribution of $r(n)$ is asymptotically invariant under every translation in the subgroup
```math
K=\{a\in A:\chi(a)=1\text{ for all }\chi\in T\},
\qquad |K|\ge\sqrt{|A|}.
```
When $A$ is cyclic the labels are equidistributed over all of $A$ in each arithmetic progression. In that case each value of $h$ has the same positive relative density in every progression in which integers are counted, given by its proportion among the values of $g$ with multiplicity.

## Two consecutive characters

Suppose $F(n)=\chi(r(n))$ agrees with a Dirichlet character $\theta$ outside a prime set $E_1$ of convergent reciprocal sum and the prime divisors of its modulus. Suppose $J(n)=\chi(\alpha(r(n)))$ likewise agrees with $\eta$ outside $E_2$ and its modulus. Let $D$ be a common multiple of the moduli. For every positive multiple $d$ of $2D$, the [shifted-prime avoidance lemma](character-disagreement.md) gives a set of primes $p=du-1$ of positive lower relative density with $u\equiv1\pmod D$ and $u$ free of primes from $E_1$. This set has divergent reciprocal sum by partial summation. Thus infinitely many such $p$ lie outside $E_2$, and we can exclude the finitely many exceptions to the displayed relation at primes.

Now $F(u)=1$ and $J(p)=\eta(-1)$, since $p\equiv-1\pmod D$. Therefore
```math
F(d)=F(du)=F(p+1)=J(p)=\eta(-1).
```
Applying this to $d=2D$ and $d=2Dn$ gives $F(n)=1$ for every $n$. By surjectivity $\chi$ is principal. In particular $T$ and $`\alpha^*T`$ intersect trivially and their product in $\widehat A$ has size $|T|^2$. For cyclic $A$ every subgroup of $\widehat A$ is preserved by all its automorphisms, forcing $T$ to be trivial.

## Distribution in progressions

Each $\chi\notin T$ disagrees with every Dirichlet character on a set of primes with divergent reciprocal sum. The finite-order Halász argument from the [character disagreement proof](character-disagreement.md) gives mean zero for $\chi(r(n))$ in every fixed reduced residue class. For other residue classes factor out the common divisor of the representative and modulus and use complete multiplicativity. [Granville, Harper and Soundararajan on Halász's theorem](https://arxiv.org/abs/1706.03749)

By character orthogonality, for each $a\in A$ and $k\in K$ the counts with labels $a$ and $a+k$ in any fixed progression through $X$ differ by $o(X)$. The characters in $T$ cancel exactly in this difference, and the remaining characters contribute $o(X)$. Finite abelian duality gives $|K|=|A|/|T|$. If $A$ is cyclic, $K=A$, so the relative frequency of each label is $1/|A|$. Refine the progression modulo a period of $\delta$ and apply the formula for $h$ to get the value frequencies stated above.

This constrains an arithmetic description of two different components, with no bound on the local primes involved in the reduction. It leaves the existence of a separator and the [prescribed-orbit question](README.md) open.
