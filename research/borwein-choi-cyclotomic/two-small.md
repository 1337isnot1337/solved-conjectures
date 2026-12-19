# Borwein–Choi with two unrestricted odd primes

[Issue 58](https://github.com/1337isnot1337/solved-conjectures/issues/58) · 12 December 2026 · Partial result

Let $`P_3(M)`$ be the third smallest **distinct** prime divisor of the odd integer $`M`$, or infinity if there are fewer than three. Let $`\Omega(M)`$ count prime factors **with multiplicity**.

**Theorem.** For every $`k`$ there is a finite $`C(k)`$ such that if $`\Omega(M)\le k`$ and $`P_3(M)>C(k)`$, every Littlewood polynomial of length $`2^tM`$ whose zeros are all roots of unity factors as a signed mixed-radix product of prime geometric sums. This holds simultaneously at every $`t\ge0`$.

The factorization is the one in [Borwein and Choi, Conjecture 4.1](https://www.sfu.ca/~schoia/paper/cyclo1.pdf#page=13), spelled out [here](large-primes.md#statement). The two smallest primes and all multiplicities within the budget are unrestricted. For example, fix $`3^i5^j`$ and the exponents of any fixed number of other primes. **Every** tuple of sufficiently large distinct other primes works, with no restriction on their ratios or additive relations.

The closest comparison is [Kevin Fathi, 4 December 2026](https://doi.org/10.5281/zenodo.24850536), denoted by F. Theorem H.22 gives explicit size bounds together with a divisibility hypothesis. With $`M=CB`$ and $`C`$ supported on at most two primes, it requires

```math
 \gcd\left(B,\frac{2h-d}{\gcd(h,d)}\right)=1
 \qquad(h,d\mid M,\quad h\lt d\lt 2h).
```

We dispense with this hypothesis for bounded $`\Omega(M)`$. We use the beginning of F's proof and his parity equations. The new step uses a limit on a torus, followed by a two-dimensional determinant argument in which the cases involving three and five need special attention. This proof gives no numerical cutoff. The [earlier bound](large-primes.md) is explicit when **all** primes are large. The general conjecture remains open.

## A graph of coprime pairs

For coprime odd $`u,v>1`$ put

```math
 x_{u,v}=\frac{[(2v)^{-1}]_u}{u}\pmod1,\qquad
 \sigma(x)=\mathop{\mathrm{sgn}}\sin(2\pi x).
```

Here $`[z]_m`$ is the least nonnegative residue modulo $`m`$.

**Graph lemma.** Consider a sequence of finite sets of distinct odd integers greater than one of uniformly bounded cardinality. Join **all** coprime pairs. Delete isolated vertices. Suppose the largest remaining vertex tends to infinity. Each vertex is a product of a bounded factor supported on a fixed set $`S`$ of at most two odd primes and a factor whose prime divisors tend uniformly to infinity. Then along this sequence the product

```math
 \prod_{(u,v)} \sigma(kx_{u,v})
```

cannot be constant on the units for infinitely many members of the sequence. Both orientations of each edge occur. Units are taken modulo the least common multiple of the vertices.

### Why this proves the theorem

Take a sequence of failures with fixed $`k`$ and $`P_3(M)\to\infty`$. At each length take a shortest failing divisor length. The hypotheses pass to divisors. Normalize the first two signs to be positive. The word has no constant prime first block by the [induction argument](large-primes.md#reducing-a-failure-to-an-odd-gcd-class). By F, Theorems 1.3 and 3.1, we can take $`t\ge2`$ and more than four distinct odd primes. Pass to a subsequence on which each prime in the ordered list is fixed or tends to infinity. At most two are fixed, giving $`S`$. Write $`M=CB`$ with $`C`$ the part supported on $`S`$. After a further subsequence $`C`$ is fixed.

Use F's upper odd jumping divisors $`\mathcal U`$, lower occupied positions $`\mathcal B`$ including the endpoint, least shared divisor $`h`$ and first odd jump $`a_0`$. We need two upper jumping divisors with gcd less than $`h`$. The first part of the proof of F, Theorem H.22, pp. 210–211, gives exactly the hypotheses of Lemma H.7 for this, **before** using the extra divisibility condition. Here are details of that dependency.

* Put $`L=\min_{p\mid B}p`$, which eventually exceeds $`945,2C`$ and $`32\omega(M)\tau(M)+3`$. By intersection and the grid identity, $`a_0`$ is coprime to the gcd of the lower positions and has at least three distinct primes. A lower position avoiding a prime of $`B`$ in $`a_0`$ gives $`a_0\ge Lh`$. Thus the minimum is interior and the upper odd mask is silent at $`h`$.
* If $`h`$ does not divide the gcd of the upper jumping divisors, the lower positions $`h,2h`$ are silent by the minimum property. Otherwise $`h\mid315`$ by F, Theorem 3.13. The first lower row then has no common odd prime by F, Lemma 6.4 and its gcd consequence. As in H.22, agreement through distance three makes its first odd jump require three distinct primes, excluding $`h`$. A change at $`2h`$ would now require an odd change at $`h`$ in the second lower row. F, Theorem 3.5 excludes a prime power. Otherwise $`h\ge15`$ and the short-window comparison transfers agreement through three to that row. Without a common odd prime the same first-jump bound applies. With a common odd prime each change needs at least two primes outside the common ones by the gcd-one family from Lemma 6.4. Either way $`h`$ would need a prime of $`B`$.
* The three silences and the interior minimum give the pair by F, Lemma H.7. This stops before the estimate for the number of corrections in H.22.

Let $`A`$ be the set of odd active Euler indices in the top word. Let $`g`$ be the numerically least gcd of two distinct members of $`A`$. Then $`g\lt h`$, and every member of $`A`$ is at least $`h`$ and has gcd at least $`h`$ with each lower position. These statements follow by divisor inversion as in [the earlier reduction](large-primes.md#reducing-a-failure-to-an-odd-gcd-class). Take as vertices all $`a/g`$ with $`a\in A`$ divisible by $`g`$. Their coprime pairs are precisely the pairs of original gcd $`g`$. By [the parity equation and its conversion to sine signs](large-primes.md#how-the-parity-equation-supplies-the-phases), the product in the graph lemma is constant. The number of vertices is at most $`2^k`$.

At least one nonisolated vertex tends to infinity after passage to a subsequence. Indeed, take a pair $`u,v`$. If both are bounded, they must be powers of two different fixed odd primes $`p,q`$. Each lower position is divisible by both primes, since otherwise its gcd with $`gu`$ or $`gv`$ divides $`g`$. The first odd jump $`a_0`$ is an odd active index coprime to $`pq`$. Hence $`\gcd(a_0,gu)`$ divides $`g`$ and equals $`g`$ by minimality. This supplies the nonisolated vertex $`a_0/g>1`$ avoiding both fixed primes. Its prime divisors tend to infinity. The graph lemma now contradicts the sequence.

## Proof of the graph lemma

Suppose there is a sequence of exceptions. Write each vertex as $`aU`$, where $`a`$ is supported on $`S`$ and $`U`$ is prime to $`S`$. We call $`U`$ its rough part. After taking subsequences we may fix the vertex indices, the edges, the factors $`a`$ and all residues modulo the fixed least common multiple $`D`$ of those factors. A rough part is either identically one or tends to infinity. We can also stabilize every rational linear relation among the vertices by a diagonal subsequence. Each such equality then holds eventually or fails eventually. Regard the vertices as vectors in the rational vector space of sequences modulo eventual equality. In particular, different rough parts are nonproportional. Indeed a fixed ratio in lowest terms would require its numerator and denominator to divide rough numbers.

Let $`R`$ be the largest vertex, choosing its index fixed. Stabilize all ratios of vertices to $`R`$ to have limits. Call a vector large if its limiting ratio to $`R`$ is nonzero. We use the word only for vectors in the span of the vertices, on which the limit is a linear functional. Every rough part of a large vertex is large.

### Crossings in a torus

For a directed edge $`(aU,v)`$ split the phase by the Chinese remainder theorem as

```math
 x_{aU,v}=\frac{[(2Uv)^{-1}]_a}{a}+y_{a,v},
 \qquad y_{a,v}=\frac{[(2av)^{-1}]_U}{U}\pmod1.
```

Use zero for a term of modulus one. In this formula and below the subscript $`a,v`$ suppresses $`U`$. We include residues of both fixed factors and rough parts in the earlier subsequence choice. Fix a unit $`s\bmod D`$. For uniform units $`k`$ with $`k\equiv s\bmod D`$ the first term multiplied by $`k`$ is fixed. Edges with $`U=1`$ thus contribute fixed signs.

For all other edges together, the points $`(ky_{a,v})`$ converge in distribution along a subsequence to uniform measure on a connected subtorus. Here is the argument. Stabilize every integer relation among the $`y`$ modulo one by another diagonal choice. The lattice of eventual relations is saturated, since any fixed nonzero integer is eventually prime to all rough parts. In an integral basis extending a basis of this lattice, its annihilator is a coordinate torus. For a character outside the lattice, the corresponding sum of phases has order $`m>1`$ with least prime factor tending to infinity. Its exponential average over the units is $`\mu(m)/\varphi(m)`$ by inclusion-exclusion and therefore tends to zero. Characters in the lattice have average one. Approximation by trigonometric polynomials proves the convergence.

Each rough coordinate is a nonconstant character on this torus, written additively. At every point away from the sine zeros the product of signs is the same, since two different values would occur on two open sets of positive limiting measure. Group the characters by rational proportionality. Within any group each crossing of zeros has even multiplicity. In fact the characters in a group are integer multiples of a primitive character. On a level set of that character we may avoid all zeros from other groups, since each of their restrictions varies. Crossing this level transversely flips the sign once for every vanishing factor in our group. This proves the assertion also for a one-dimensional torus, where there is just one group.

### A rational plane

Fix a large rough part $`U`$. Any character proportional to one from a tail $`aU`$ has the same rough part. A proportionality gives an eventual equality of two fixed nonzero integer multiples of the phases, whose orders are the respective rough parts. For two tails $`aU,cU`$ the characters corresponding to $`v,w`$ are proportional exactly if $`U,v,w`$ lie in the same rational plane. Indeed, clearing the inverses in a proportionality gives a fixed nontrivial integral combination of $`v,w`$ divisible by $`U`$. The quotient is bounded because $`U`$ is large. Passing to a constant quotient gives the plane relation. Conversely, clearing a rational plane relation gives the modular relation, since all fixed nonzero integers are eventually units modulo $`U`$. The neighbor and $`U`$ are independent by coprimality.

Take the plane spanned by $`R`$ and any neighbor. Fix an alternating area form $`[\,\cdot\,,\,\cdot\,]`$ there, scaled so all determinants of vertices and rough parts are integers. Two independent vertices of the plane have no common prime outside $`S`$ eventually. Indeed fixed integer combinations of them give nonzero fixed multiples of each of the original coprime spanning vertices. Consequently any two vertices with relatively prime fixed factors are either proportional or joined. Define

```math
 \delta=\max \{|[u,v]|:\{u,v\}\text{ an edge in the plane}\}>0 .
```

Pairs with relatively prime fixed factors always have absolute determinant at most $`\delta`$. A pair attaining $`\delta`$ has at least one large endpoint since the kernel of the limiting ratio in this plane has dimension at most one.

### The equation at the maximum determinant

Fix any large $`U`$ in this plane occurring as a rough part of an endpoint at the maximum. For every oriented edge in the plane with tail $`cU`$, choose the sign of the neighbor $`v`$ to make $`n_v=[U,v]>0`$. Negating an individual phase preserves its zeros. These edges give exactly one group of proportional characters by the plane criterion. Put

```math
 L_0=\mathop{\mathrm{lcm}}_{(c,v)}(c n_v),
 \qquad m_{c,v}=L_0/(c n_v).
```

After orienting the primitive character, the rough characters are positive multiples in the ratio $`m_{c,v}`$. In fact $`c n_v y_{c,v}`$ is common to all, since $`n_w v-n_v w`$ is a fixed rational multiple of $`U`$ and denominators are invertible modulo $`U`$. Hence we can parameterize their **doubled** values as $`m_{c,v}t`$ with $`t`$ running over the circle. To see this, their integer coefficients on the primitive character are proportional to the $`m_{c,v}`$, and the two integer lists therefore give the same circle image. Indeed, divide each list by its gcd, which does not change its image since multiplication by an integer on the circle is surjective.

A sine vanishes when the doubled total phase is integral. At $`t=\ell/L_0`$ the even-crossing condition gives, for every integer $`\ell`$ and every unit $`s\bmod D`$,

```math
 \sum_{(c,v)}
 \mathbf 1\{\,\ell\equiv n_v [s v^{-1}]_c\pmod{c n_v}\,\}
 \equiv0\pmod2 .
```

Here we have absorbed the common factor $`-U^{-1}`$ into the smooth unit $`s`$. The condition holds for all units, since the torus and its relations are independent of that choice.

Use the generating function over the field of two elements for $`\ell\ge0`$. Its summands are $`X^{n_v[s v^{-1}]_c}/(1-X^{c n_v})`$. Multiply by $`1-X^\delta`$ and evaluate in the algebraic closure at a primitive root $`\zeta`$ of order the odd part of $`\delta`$. Only periods $`c n_v=\delta`$ survive. Indeed a denominator with at least the same order of vanishing there would require a multiple of $`\delta`$, by the power-of-two multiplicity in characteristic two. Every period is at most $`\delta`$. This gives

```math
 \sum_{c n_v=\delta} \zeta_c^{\,s v^{-1}}=0,\qquad
 \zeta_c=\zeta^{\delta/c},
```

where $`\zeta_c`$ has order $`c`$. Call these pairs the maximizing pairs at $`U`$. This equation, for every large $`U`$ that occurs, will be the only analytic input to the [finite determinant argument](determinants.md). That argument rules out the maximum, proving the graph lemma.

## Audit

The [arithmetic checks](README.md#arithmetic-check) are reproducible using [this script](check_determinants.py). This is an author-side proof check. There has been no independent review or Lean verification. The proof uses the quoted results of F as stated. The [earlier source audit](README.md#bounded-prior-resolution-check) was supplemented by the December paper and companion, searches under two small or prescribed primes, prime thresholds, arbitrary dyadic height and the conjecture's name, and checks of the repository history. F, Theorems H.20 and H.22 and Corollary H.21 are the relevant comparisons found. This bounded check cannot establish priority.
