# An arithmetic obstruction to using symmetric planes

The embedding required by the [Erdős–Larson reduction](README.md) may have no collineation taking a specified point to another. This distinction matters even for the set of admissible orders. For every fixed integer $r\ge0$, the following set of integers $q$ has upper Banach density zero. It consists of orders of planes admitting a point-transitive collineation group for which the order of a point stabilizer has at most $r$ distinct prime factors in common with $q^2+q+1$.

In particular, orders admitting a Singer group (a group regular on the points) have upper Banach density zero. The group can be nonabelian. For cyclic Singer groups, Peluse obtains the far more precise initial-interval asymptotic $N/\log N$. Our deduction below uses Lander's fixed-point theorem and a finite periodic sieve. [Lander](https://doi.org/10.1112/jlms/s2-24.2.193) · [Peluse](https://arxiv.org/abs/2003.04929)

## Primes forced into point stabilizers

Write $V(q)=q^2+q+1$. Suppose two primes $\ell,p$ satisfy the following conditions.

- The prime $\ell$ is odd and divides $V(q)$.
- The prime $p$ divides $q$ exactly once and is congruent to $-1$ modulo $\ell$.

If a point-transitive group $G$ acts on a projective plane of order $q$, its order is divisible by $V(q)$, by orbit-stabilizer. It therefore has an element of order $\ell$. A plane is a symmetric design with parameters $v=V(q)$, $k=q+1$ and $\lambda=1$. Lander proves that if a prime dividing the square-free part of $k-\lambda$ has even multiplicative order modulo the odd prime order of a design automorphism, that automorphism has an odd number of fixed points. Here $k-\lambda=q$, and the order of $p$ modulo $\ell$ is two. Hence the element fixes a point. Since every point stabilizer is conjugate to that one, $\ell$ divides the order of each stabilizer. [Lander, *Symmetric Designs and Self-Dual Codes*](https://doi.org/10.1112/jlms/s2-24.2.193)

## Uniform sieve

For a set of positive integers, upper Banach density zero means that for every $\varepsilon>0$, all sufficiently long intervals have at most an $\varepsilon$ fraction of their integers in the set. We show that, uniformly in this sense, all but a zero-density set of integers $q$ have more than $r$ distinct primes $\ell$ satisfying the two conditions above. The witnessing prime $p$ is allowed to depend on $\ell$.

Take a finite set $L$ of primes congruent to one modulo three. For each $\ell\in L$, there are exactly two residues modulo $\ell$ for which $V(q)=0$ in the residue field, the two elements of order three. For a uniformly random residue modulo the product of $L$, the number $X$ of these congruences satisfied is a sum of independent indicators with expectation $\mu=\sum_{\ell\in L}2/\ell$ and variance at most $\mu$. Dirichlet's theorem on the divergent reciprocal sum of primes in a reduced progression lets us make $\mu$ arbitrarily large. Chebyshev's inequality bounds the probability of $X\le r$ by $\mu/(\mu-r)^2$ for $\mu>r$.

Next, for each of this finite set of primes $\ell$, take a finite set of primes $P_\ell$ congruent to $-1$ modulo $\ell$. Choose these sets disjoint from $L$ and from one another. For a random residue modulo $p^2$, the probability that $p$ divides $q$ exactly once is $(p-1)/p^2$. The reciprocal sum in this progression diverges too. By the Chinese remainder theorem, the probability of no witness from $P_\ell$ is

```math
\prod_{p\in P_\ell}\left(1-\frac{p-1}{p^2}\right).
```

For any $\varepsilon>0$, choose $L$ so the Chebyshev bound is below $\varepsilon/2$. Choose the sets $P_\ell$ so that the sum of the displayed probabilities over $L$ is below $\varepsilon/2$. The union bound now gives a periodic exceptional set of density less than $\varepsilon$ containing all $q$ that lack more than $r$ forced primes. Its modulus is the product of the primes in $L$ and the squares of all witness primes. In any interval of length $H$, the fraction in this set differs from its periodic density by at most the modulus divided by $H$. Letting $H$ grow and then letting $\varepsilon$ decrease proves the uniform assertion.

## Implication for problem 665

If the answer is positive, there are constants $B,K$ for which the admissible orders with a $q$-point set meeting each line at most $K$ times have bounded gaps. For every fixed $r$, even the subset of these orders at which **no** plane admits a point-transitive group with at most $r$ common stabilizer primes has bounded gaps. Indeed, a set meeting every sufficiently late interval of length $B+1$ has at least $\lfloor H/(B+1)\rfloor$ elements in every sufficiently late interval of length $H$. The orders ruled out by the preceding sieve contribute $o(H)$ uniformly. Taking a sufficiently large fixed $H$ proves the assertion.

Thus a family of designs obtained by restricting planes with Singer symmetry cannot settle the conjecture positively, even if one allows every finite Singer group. Lander's fixed-point theorem requires automorphisms. The point set supplied by the necessity proof carries no such assumption, and the sieve leaves those planes unresolved.
