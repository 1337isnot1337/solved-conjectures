# From prime steps to distinct multiples for arbitrary moduli

## Statement

Use a block of length $`h`$ to mean $`h`$ consecutive integers, including both endpoints. Write

- $`P(n)`$ for the least length guaranteeing distinct multiples of the primes up to $`n`$ in **every** block,
- $`H(n)`$ for the corresponding length for all of $`1,\ldots,n`$,
- $`f(n)`$ for the least integer multiplier such that every set of $`n`$ distinct integers at least two, with maximum $`M`$, has distinct multiples in every block of length $`f(n)M`$.

The [Erdős–Pomerance conjecture](https://www.erdosproblems.com/711) asks whether $`H(n)=n^{1+o(1)}`$. Its formulation with two open ends adds one to the length. The [Erdős–Surányi problem](https://www.erdosproblems.com/709) asks for good bounds or an asymptotic formula for $`f(n)`$. The last definition imposes **no** bound on $`M`$ in terms of $`n`$.

**Theorem.** Put $`L=\lceil P(12n)/(4n)\rceil`$. As $`n\to\infty`$,

```math
 H(n)\ll nL^2\log n,\qquad f(n)\ll L^3\log n.
```

In particular the following three statements are equivalent.

```math
 P(n)=n^{1+o(1)},\qquad
 H(n)=n^{1+o(1)},\qquad
 f(n)=n^{o(1)}.
```

Thus restricting the conjecture to prime moduli retains the entire difficulty at the subpower scale. The implications hold for every starting point. The theorem leaves open the truth of the equivalent statements and the sharp order of the three functions.

## Proof

We first record how to use a matching for primes. Suppose that to each of $`r`$ distinct primes $`p\in[4n,12n]`$ we assign a residue $`0\le b_p<p`$. Then

```math
 \left|\bigcup_p\{b_p+jp:0\le j\lt L\}\right|\ge r.                  \qquad (1)
```

Indeed the Chinese remainder theorem gives a positive integer $`X`$ with $`X\equiv-b_p\pmod p`$ for each selected prime. In the block starting at $`X`$ of length $`P(12n)`$, select distinct multiples of all primes up to $`12n`$ and retain those for our primes. After subtracting $`X`$, the resulting points have the required form. There is no negative index because $`b_p<p`$. An index at least $`L`$ gives offset at least $`4nL\ge P(12n)`$, beyond the last point of the block.

We will bound the union of any family of progressions

```math
 S=\bigcup_{d\in D}\{a_d+jd:0\le j\lt L\},
 \qquad s=|D|,\qquad 1\le s\le n,                               \qquad (2)
```

where the steps are distinct positive integers and the starts are integers.

### Bounded moduli

Suppose first that $`d\le n`$ and $`0\le a_d<d`$. Choose an integer $`t`$ uniformly from $`[4n,10n]`$. For each $`d`$ the translated range contains $`[5n,10n]`$, so the prime number theorem gives a probability $`\gg1/\log n`$ that $`d+t`$ is prime. For some common $`t`$ we get $`\gg s/\log n`$ distinct primes in $`[4n,12n]`$.

Use $`b_{d+t}=a_d`$ for the selected steps. The union in (1) lies in the union of the $`L`$ translates $`S+jt`$ for $`0\le j<L`$. Hence

```math
 |S|\gg \frac{s}{L\log n}.                                      \qquad (3)
```

### Arbitrary moduli

Now allow arbitrary $`d`$ and $`a_d`$. We claim

```math
 |S|\gg \frac{s}{L^2\log n}.                                    \qquad (4)
```

Write $`\{z\}`$ for fractional part. Choose $`\alpha`$ uniformly in $`[0,1)`$. For distinct $`d,e`$ the fractional part of $`\alpha(d-e)`$ is uniform. Thus the expected number of unordered pairs with circular distance between $`\{\alpha d\}`$ and $`\{\alpha e\}`$ less than $`1/(2n)`$ is $`\binom{s}{2}/n<s/2`$. Fix a choice with fewer than $`s/2`$ such pairs and delete at most one point per pair to remove every conflict. The remaining more than $`s/2`$ values $`u_d=\{\alpha d\}`$ have mutual distance at least $`1/(2n)`$.

Take a common real scale $`R`$ uniformly in $`[2n,4n]`$ and set

```math
 p_d=\lfloor R(2+u_d)\rfloor,\qquad b_d=\lfloor R\{\alpha a_d\}\rfloor.
```

For **every** such scale the $`p_d`$ are distinct, since the unrounded values differ by at least one. They lie in $`[4n,12n]`$, and $`0\le b_d<p_d`$. For each remaining step the unrounded value is uniform on an interval of length at most $`6n`$ containing $`[6n,8n]`$. Therefore its floor is prime with probability $`\gg1/\log n`$, by the prime number theorem applied just to $`[6n,8n)`$. Fix a scale giving $`\gg s/\log n`$ primes. Neither independence of the prime events nor any estimate in short intervals is needed.

Apply (1) with residue $`b_d`$ for each such prime $`p_d`$. For an original point $`x=a_d+jd`$ write $`v=\{\alpha a_d\}`$. Its new point is

```math
 \begin{aligned}
 b_d+jp_d &= R\big(\{\alpha x\}+q\big)-E,
 \\ q &= 2j+\lfloor v+ju_d\rfloor,
 \\ E &= \{Rv\}+j\{R(2+u_d)\}.
 \end{aligned}
```

Here $`0\le q\le 3j<3L`$ and $`0\le E<j+1\le L`$. For fixed $`x,q`$ this puts the new integer in a half-open interval of length $`L`$ with right endpoint $`R(\{\alpha x\}+q)`$. There are at most $`L`$ possibilities. Even a point $`x`$ belonging to many original rows thus gives at most $`3L^2`$ different new points. The lower bound (1) proves (4).

### From unions to matchings

Let $`D`$ be any nonempty subset of the required moduli. In a block of $`LM`$ integers, with all moduli at most $`M`$, measure offsets from its first point. The first multiple of $`d`$ has offset $`0\le a_d<d`$ and the next $`L-1`$ multiples also fit, since $`a_d+(L-1)d\le LM-1`$.

For $`1,\ldots,n`$ use $`M=n`$ and (3). Concatenating $`\lceil C L\log n\rceil`$ disjoint blocks, with a sufficiently large absolute $`C`$, gives at least $`s`$ distinct neighbors of $`D`$ in their union. This holds simultaneously for all $`D`$, so Hall's marriage theorem gives the required matching. For an arbitrary family of size $`n`$ use (4) and $`\lceil C L^2\log n\rceil`$ blocks. This proves both upper bounds.

Finally $`P(n)\le H(n)`$, and taking $`2,\ldots,n`$ in the definition of $`f`$ gives $`H(n)\le n f(n-1)`$ for $`n\ge 2`$. There is always a spare point for the modulus one. The largest prime up to $`n`$ is at least $`n/2`$ for large $`n`$, so $`P(n)\gg n`$. The theorem now gives the equivalence.

## Context and limits

The argument uses the rotation and lift idea of [Green and Ruzsa, Propositions 2.1 and 4.1](https://arxiv.org/abs/1712.02108). The common random scale directs the separated rotations to **primes of size comparable to the number of moduli**, with no dependence on the size of the original steps. This control matters when the guarantee depends on the largest prime.

[Shin's Theorem 2 for #709](https://github.com/La5u/erdos-709/blob/1761232efe2d719034192ec4b3cbfb6000850285/paper/erdos709.tex) already identifies the third statement with Bourgain's mild arithmetic Kakeya assertion in its liminf form. [Shin's Theorems 1 and 3 for #711](https://github.com/La5u/erdos-711/blob/2fb09395ff8c05374229210a0979ffa41f727a47/paper/erdos711.tex) compare all and prime moduli at the $`4/3`$ threshold and give additional exponent inequalities. Our comparison reaches the subpower endpoint. It gives no improvement on the unconditional $`4/3`$ upper exponent by inserting the known prime bound. See the [source audit](PRIOR.md) for scope and further references.
