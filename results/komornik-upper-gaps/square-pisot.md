# Upper gaps at square roots of Pisot numbers

[Komornik's conjecture, tracked in #1759](https://github.com/1337isnot1337/solved-conjectures/issues/1759), concerns the increasing enumeration of the distinct real numbers

```math
X_m(q)=\left\{\sum_{i=0}^{n}d_i q^i:
n\ge0,\quad d_i\in\{0,\ldots,m\}\right\},
\qquad q>1,\quad m\in\mathbb N,\quad m\ge1.
```

Write $`L_m(q)`$ for the limsup of consecutive gaps. For $`m=1`$, Komornik asks if $`L_1(q)=0`$ for every non-Pisot $`q`$ below the golden ratio. A Pisot number is a real algebraic integer greater than one whose other conjugates all have modulus less than one. This definition includes rational integers greater than one.

## Result

**Theorem.** Let $`\beta`$ be Pisot, $`1\lt\beta\le m+1`$, and let $`\lambda>0`$. The consecutive gaps in the distinct elements of

```math
X_m(\beta)+\lambda X_m(\beta)
```

tend to zero if $`\lambda\notin\mathbb Q(\beta)`$. If $`\lambda\in\mathbb Q(\beta)`$, the gaps are bounded below by a positive constant.

**Corollary.** For $`1\lt q\le\sqrt{m+1}`$,

```math
L_m(q)=0\quad\Longleftrightarrow\quad q\text{ is not Pisot}.
```

Indeed, [Feng, JEMS 18 (2016), Theorem 1.4](https://ems.press/content/serial-article-files/32096?nt=1#page=3) gives the vanishing when $`q^2`$ is not Pisot and $`q\lt\sqrt{m+1}`$. If $`\beta=q^2`$ is Pisot, separate even and odd indices to get

```math
X_m(q)=X_m(\beta)+q X_m(\beta).
```

If $`q\in\mathbb Q(\beta)`$ then the fields coincide. The positive square root $`q`$ is an algebraic integer and the squares of all its other conjugates have modulus below one, so it is Pisot. If $`q\notin\mathbb Q(\beta)`$, the conjugate $`-q`$ precludes that. Apply the theorem with $`\lambda=q`$. The endpoint is covered since $`m+1`$ is Pisot. Conversely the square of any Pisot number is Pisot, so these cases exhaust the claim.

This fills the square-Pisot exception in the indicated range. The binary interval $`\sqrt2\lt q\lt(1+\sqrt5)/2`$ remains outside the corollary. The scope here is real gaps, distinct from exact subset-sum coverage by integer floors.

## Proof of the theorem

Put $`K=\mathbb Q(\beta)`$, $`X=X_m(\beta)`$, $`R=m/(\beta-1)\ge1`$. Write

```math
P_k=\left\{\sum_{i=0}^{k-1}d_i\beta^i: 0\le d_i\le m,\ d_i\in\mathbb Z\right\}.
```

The sets $`P_k`$ have gaps at most one. Induct by adjoining translates by $`j\beta^k`$ for $`0\le j\le m`$. Each copy spans $`R(\beta^k-1)\ge\beta^k-1`$, so even a gap between copies is at most one. These sets contain zero and grow without bound, and $`X`$ is locally finite. In particular every closed unit interval in the positive half-line meets $`X`$. We will use the exact decomposition

```math
X=P_k+\beta^k X.
```

### The lattice of conjugates

Use the real vector space $`V`$ of conjugate coordinates of $`K`$, with one real coordinate for each real embedding and one complex coordinate for each conjugate pair of non-real embeddings. The distinguished real coordinate is the given embedding. Let $`e=(1,0,\ldots,0)`$. Write $`\iota(a)`$ for the vector of embeddings, and $`a^\star`$ for all but its distinguished coordinate. The group

```math
\Lambda=\iota(\mathbb Z[\beta])
```

is a full lattice by the Vandermonde determinant on the power basis. For all $`a\in X`$, the vectors $`a^\star`$ lie in one fixed compact box $`W`$, since each other coordinate has modulus bounded by $`m/(1-|\sigma(\beta)|)`$.

This already proves the assertion for $`\lambda\in K`$. Clear a fixed denominator to put $`\lambda`$ in $`\mathbb Z[\beta]`$ after multiplication by a positive integer. All differences of points of the sumset, multiplied by that same integer, then have lattice coordinates and bounded other coordinates. Only finitely many such differences have absolute value at most one before multiplication. This bounds nonzero distances away from zero.

For the rest of the proof suppose $`\lambda\notin K`$. We keep track of a real translation at every scale through

```math
\pi(t)=\big((t/\beta^j)e+\Lambda\big)_{j\ge0},
\qquad G=\overline{\pi(\mathbb R)}\subseteq(V/\Lambda)^{\mathbb N_0}.
```

This is a compact metrizable group. We need the density

```math
\overline{\{(\pi(t),\pi(-t/\lambda)):t\in\mathbb R\}}=G\times G. \tag{1}
```

To see it, first consider real-linear functionals $`f`$ on $`V`$ with $`f(\Lambda)\subseteq\mathbb Z`$. Then $`f(e)\in K`$. Indeed the functional on the power basis has rational values. By nondegeneracy of the trace pairing it is $`a\mapsto\mathop{\mathrm{Tr}}_{K/\mathbb Q}(ba)`$ for some $`b\in K`$. Extending this equality from the real basis $`\iota(1),\ldots,\iota(\beta^{[K:\mathbb Q]-1})`$ to $`V`$, the distinguished coefficient is $`b`$.

On any finite collection of coordinates, characters of the product of tori therefore restrict along the joint line to exponentials with frequencies $`u-v/\lambda`$, with $`u,v\in K`$. Here the factors $`\beta^{-j}`$ from the scales also belong to $`K`$. A character trivial along the line has $`u=v=0`$, so is trivial on the two projected lines separately. By the character form of Kronecker's theorem, the closure on these coordinates is the product of the two closures. Finite coordinates suffice for (1).

### Only finitely many local patterns over one phase

For $`t\in\mathbb R`$ let $`f_t(x)=\min(1,\mathop{\mathrm{dist}}(x+t,X))`$. Take all limits of $`(\pi(t),f_t)`$ along sequences $`t\to+\infty`$, using locally uniform convergence on the functions. Denote this compact space by $`\Omega`$. Compactness follows from the uniform bound and the Lipschitz constant one, by taking the intersection of closed tail orbit closures in the resulting compact product. Translation by $`s`$ adds $`\pi(s)`$ and replaces $`f(x)`$ by $`f(x+s)`$. It preserves $`\Omega`$.

For $`\omega=(g,f)\in\Omega`$, write $`Z(\omega)=\{x:f(x)=0\}`$. Each closed unit interval meets $`Z(\omega)`$, by taking limits of points of $`X-t`$ in that interval. Along **any** sequence realizing $`\omega`$, every fixed zero is approximated by points of $`X-t`$, and every convergent sequence of such points limits to a zero. Both statements follow from the definition of $`f_t`$.

We claim that the projection $`\Omega\to G`$ has uniformly finite fibers. Fix a phase $`g`$ and consider the functions on $`[-A,A]`$ for $`A\ge1`$. Choose $`j`$ so that $`\beta^j>A+1`$. For any approximating translate $`t`$, a point $`p+\beta^j a-t`$ relevant to this restricted distance function has

```math
p\in P_j,\quad a\in X,\quad
-R-1\le a-t/\beta^j\le1.
```

Indeed points outside $`[-A-1,A+1]`$ cannot lower the capped distance, and $`0\le p/\beta^j\le R`$. Keep all high parts $`a`$ satisfying the displayed bounds. Their vectors

```math
\iota(a)-(t/\beta^j)e
```

belong to the same translated lattice, in the fixed compact set $`[-R-1,1]\times W`$. As $`\pi(t)\to g`$, the lattice translate converges modulo $`\Lambda`$ to the coset $`-g_j`$. Passing to a subsequence, the retained sets of vectors converge to subsets of this coset in the box. Explicitly, one can choose lifts of the cosets converging in $`V`$, leaving only finitely many lattice labels in the enlarged box and then keeping their membership fixed.

There is a uniform bound $`B`$ for the number of points of any lattice translate in this fixed box, by discreteness. The limiting subset determines the restricted distance function. For each of its distinguished coordinates $`u`$, take every point $`p+\beta^j u`$ with $`p\in P_j`$, then take the capped distance to the union. This uses the independence of the low digits in the exact decomposition of $`X`$. Thus at most $`2^B`$ restrictions occur at fixed phase, independently of $`A`$. Any larger finite family of distinct functions would be distinguished on one sufficiently large compact interval. This proves the claim.

### Joint translations give an interval

On $`\Omega\times\Omega`$ let $`s\in\mathbb R`$ act by translation through $`s`$ on the first factor and $`-s/\lambda`$ on the second. Every nonempty compact invariant subset projects onto $`G\times G`$ by (1). Each such subset contains one minimal under inclusion, by compactness and the intersection of nested compact invariant sets. Distinct minimal sets are disjoint, and all meet the same fiber. By the finite bound just proved, there are only finitely many minimal sets in the entire product.

Put $`S=(1+\lambda)R>1`$, $`c=(S-1)/2`$ and $`J=[c,c+1]\subset(0,S)`$. For each minimal set $`M`$ define the compact set of attainable errors by

```math
F_M=J\cap\left\{-u-\lambda v:
(\omega,\eta)\in M,\quad
u\in Z(\omega)\cap[-c-\lambda-1,-c],\quad
v\in Z(\eta)\cap[0,1]\right\}.
```

Compactness follows from the closed zero conditions on bounded intervals. We show that $`F_M`$ contains an interval of positive length.

For each $`s\in[0,1]`$, take a pair in $`M`$ with phases $`(\pi(s),0)`$. Choose a zero $`v\in[0,1]`$ of the second function and a zero $`u`$ of the first in $`[-c-\lambda v-1,-c-\lambda v]`$. Then $`-u-\lambda v\in F_M`$. The possible values of $`u+s`$ and $`v`$ form finite sets **independent of** $`s`$. In fact the scale-zero coset condition implies that $`u+s`$ and $`v`$ are distinguished coordinates of lattice points with other coordinates in $`W`$. This follows by taking limits of $`\iota(a)-te`$ for approximating points $`a-t`$ at the respective phases. Their distinguished coordinates are bounded as well.

It follows that $`[0,1]`$ is contained in finitely many translates of $`F_M`$, since $`s=(-u-\lambda v)+(u+s+\lambda v)`$. A finite union of closed sets with empty interior has empty interior. This proves the assertion.

### Using the low digits

There is now **one** integer $`k`$ for which

```math
\beta^{-k}(P_k+\lambda P_k)\cap F_M\ne\varnothing
```

for every minimal set $`M`$. Indeed $`\beta^{-k}P_k`$ approximates every point in $`[0,R]`$ to within $`R\beta^{-k}`$, by the gap bound and the two endpoints. Thus the indicated scaled sum approximates every point in $`[0,S]`$ to within $`S\beta^{-k}`$. There are only finitely many intervals to hit.

Suppose the gaps do not tend to zero. Take midpoints $`z_i\to\infty`$ of gaps whose lengths are bounded below by $`2\delta>0`$. Fix the common $`k`$ above and put $`w_i=z_i/\beta^k`$. Consider all limit pairs in $`\Omega\times\Omega`$ formed along subsequences by using translates $`t_i`$ and $`(w_i-t_i)/\lambda`$, where both tend to positive infinity. This set is nonempty by using $`t_i=w_i/2`$ and extracting a subsequence. It is compact by diagonal selection and invariant because we may add any fixed $`s`$ to the first translate and subtract $`s/\lambda`$ from the second.

It contains a minimal set $`M`$. Choose $`p,p'\in P_k`$, a pair $`(\omega,\eta)\in M`$ and zeros $`u,v`$ witnessing

```math
-u-\lambda v=\beta^{-k}(p+\lambda p').
```

Along the subsequence realizing this pair, there are $`a_i,b_i\in X`$ with $`a_i-t_i\to u`$ and $`b_i-(w_i-t_i)/\lambda\to v`$. Hence

```math
(p+\beta^k a_i)+\lambda(p'+\beta^k b_i)-z_i
\longrightarrow p+\lambda p'+\beta^k(u+\lambda v)=0.
```

Each approximant belongs to $`X+\lambda X`$, contradicting the lower bound $`\delta`$ for the distance. This proves the theorem.

## Context and verification

[Akiyama–Komornik, Section 7, Question (2)](https://arxiv.org/pdf/1103.4508v1#page=14) states the binary question explicitly. See also [Feng, p. 183](https://doi.org/10.4171/JEMS/587), which attributes the binary conjecture to V. Komornik, *On expansions in non-integer bases*, 2002, pp. 345–354. The [preprint, p. 3](https://arxiv.org/pdf/1109.1407#page=3) gives the same statement. The original chapter was not inspected directly. [Akiyama–Komornik, Lemma 2.5](https://arxiv.org/abs/1103.4508) and Feng give a different route when a power of the base has arbitrarily small gaps. [Baker–Kong, Theorem 4.1](https://pure-oai.bham.ac.uk/ws/files/84176324/Complexity_Champernowne_21_11_2019.pdf#page=17) also record the square restriction. The [bounded search](https://github.com/1337isnot1337/solved-conjectures/issues/1759) found no earlier general removal of it. [Erdős 1096](https://www.erdosproblems.com/1096), about a neighborhood of one, is already settled. [Pedro Acosta De Leon’s short note](https://zenodo.org/records/19601254/files/erdos_1096.pdf#page=1) spells out the deduction from Feng for $`1\lt q\lt\sqrt{\theta}`$, where $`\theta`$ is the smallest Pisot number. This interval does not cover the general square-Pisot question.

The argument uses only the elementary lattice bound for Pisot conjugates, compactness and the character criterion for density on tori. It does not assume a substitution-spectrum conjecture. [Finite checks](check-squares.py) use integer interval arithmetic to certify distance at most $`1/8`$ throughout $`[16,24]`$ for the square roots of the golden ratio, the tribonacci constant and $`1+\sqrt3`$, with digit bounds 1, 1 and 2 respectively. This is a partial result without independent review; see [the Lean coverage](FORMALIZATION.md).
