# The small-set Dirichlet eigenvalue of the two-edge affine graph

On the residues modulo a prime $`p`$ take the directed edges $`g_0(z)=xz`$ and $`g_1(z)=xz+1`$, where $`x\ne0`$. Give both labels weight one half. Write $`S_t(x)`$ for the vertices reachable from zero in $`t`$ steps and $`Y_t=|S_t(x)|`$. These vertices are exactly the subset sums of the first $`t`$ powers of $`x`$, since each step shifts the previous digits one place. Leading zeros make this also the forward ball of radius $`t`$.

Use counting measure and permutation operators $`U_g f=f\circ g^{-1}`$. The quadratic form of the normalized symmetrized Laplacian and its small-set Dirichlet eigenvalue are

```math
 \mathcal E_x(f)=\tfrac14\sum_{b=0}^1\|U_{g_b}f-f\|_2^2,
 \qquad \Lambda_{p,x}(k)=\inf_{\|f\|_2=1,\ |\mathop{\mathrm{supp}} f|\le k}\mathcal E_x(f).
```

Fix a nontorsion algebraic unit $`\alpha`$ and put $`H=\ln M(\alpha)`$. At every prime where its minimal polynomial has a reduction root $`x`$, uniformly over those roots,

```math
                (\ln k)^2\Lambda_{p,x}(k)
                 \longrightarrow \frac{\pi^2 H^2}{2}
                 \qquad(k\to\infty,\ k/p\to0).                         \qquad (1)
```

Thus the optimal constant for functions supported on small sets detects the Mahler measure.

## A finite inequality from the directed paths

For a nonempty set $`A`$, let $`\Phi_x(A)`$ be the fraction of its outgoing labeled edges leaving it. For every multiplier, every $`1\le k\le p`$ and every positive integer $`t`$,

```math
 t\Phi_x(A)\ge 1-|A|/Y_t,\qquad
 t^2\Lambda_{p,x}(k)\ge 1-k/Y_t.                                     \qquad (2)
```

Choose a uniform endpoint in $`S_t(x)`$, then a uniform representing binary word for that endpoint. Complementing all bits reflects the endpoint about half the all-ones sum and bijects the two fibers. Each letter is therefore marginally fair. From any vertex $`z`$, the resulting endpoint is uniform on $`x^t z+S_t(x)`$.

Start with the uniform law on $`A`$. Its total variation displacement under any word is at most the sum of its separate letter displacements, by telescoping the product of permutations. Averaging costs at most $`t\Phi_x(A)`$. The final law assigns $`A`$ mass at most $`|A|/Y_t`$, proving the first inequality. For a unit vector $`f`$ supported on at most $`k`$ vertices, the averaged permutation matrix has entries at most $`1/Y_t`$. The absolute value of its matrix coefficient at $`f`$ is at most $`\|f\|_1^2/Y_t\le k/Y_t`$. Telescoping each word $`w`$, applying Cauchy–Schwarz to its $`t`$ displacements and using the fair marginals gives

```math
 2(1-k/Y_t)\le \mathbb E\|U_w f-f\|_2^2\le 2t^2\mathcal E_x(f).
```

## Lower bound for a fixed unit

Each unitary Fourier coefficient of a unit vector supported on at most $`k`$ vertices has squared modulus at most $`k/p`$. In the Fourier basis the symmetric operator joins consecutive sites on the multiplicative orbits of $`x`$. The edge indexed by $`h`$ has weight of modulus $`v(h)/2`$, with $`v(h)=|(1+e^{2\pi i h/p})/2|`$. At endpoint moduli $`b,c`$ its energy contribution is at least $`(b^2+c^2)/2-v(h)bc`$.

Let $`F`$ be the minimal polynomial of $`\alpha`$. There is a fixed $`\delta_F>0`$ such that for every sufficiently large $`L`$ the number of nonzero starts of $`L`$ consecutive edges with $`v>1-\delta_F`$ is at most $`C_F p e^{-LH}`$. On such an arc the centered residues divided by $`p`$ satisfy the recurrence $`F`$ exactly. In its conjugate eigenbasis their initial vector has coordinate bounds $`O_F(\min(1,|\alpha_i|^{-L}))`$. For two different starts the determinant of the difference vector and its first $`\deg F-1`$ recurrence iterates has absolute value at least $`1/p`$. Indeed, multiplying each column by $`p`$ gives integral columns that reduce into one line modulo $`p`$, and irreducibility makes the rational determinant nonzero. The same argument applies against zero. Scaling the coordinate box to bounded radii gives separation $`\gg_F(e^{LH}/p)^{1/\deg F}`$. Packing gives the stated count, including the absence of nonzero starts when $`pe^{-LH}`$ is sufficiently small. An entirely strong nonzero cycle is impossible by periodic extension. [Arc count and recurrence proof](the-hilbert-schmidt-profile-and-cubic-crossover-of-the-affine-walk.md#the-symmetric-trace-on-a-fixed-algebraic-source)

Cut each nonzero Fourier cycle at the edges with $`v\le1-\delta_F`$. A remaining path of $`s>L`$ vertices supplies $`s-L`$ starts of $`L`$ strong edges, and $`s\le(L+1)(s-L)`$. The squared Fourier mass on these long paths and the zero frequency is at most

```math
                         k/p+C_F k(L+1)e^{-LH}.
```

Take $`L=\lceil(\ln k+3\ln\ln k)/H\rceil`$. The discarded mass tends to zero. Each internal edge pays at least half its squared difference of endpoint moduli. Each weak edge pays at least $`\delta_F/2`$ times the squared modulus at each of its endpoints. Those penalties cover the energy of extending each endpoint of a short path linearly to zero over $`q=\lceil1/\delta_F\rceil`$ extra edges. The first Dirichlet eigenvalue of a path with zero endpoints separated by $`s-1+2q`$ edges is $`1-\cos(\pi/(s-1+2q))`$. Summing the short-path estimates gives $`\mathcal E_x(f)\ge(1-o(1))(1-\cos(\pi/(L+2q)))`$, proving the lower half of (1).

## A test function with small support

Write $`\sigma(z)=xz`$ and $`\tau(z)=z+1`$. For an integer $`L\ge2`$ let $`B=L^4`$ and let $`\nu`$ be the law of $`\sum_{i=0}^{L-1}x^i D_i`$ for independent uniform integer digits from zero through $`B-1`$. Put $`\nu_j=(\sigma^{-j})_*\nu`$ for $`0\le j\lt L`$ and form

```math
 a_j=\sqrt{\frac{2}{L+1}}\sin\!\left(\frac{(j+1)\pi}{L+1}\right),
 \qquad \mu=\sum_{j=0}^{L-1} a_j^2\nu_j,\qquad f=\sqrt\mu .
```

Then $`\|f\|_2=1`$. Comparing square roots of the laws by level before summing over the levels gives

```math
 \|U_\sigma f-f\|_2^2
 \le 2-2\sum_{j=0}^{L-2}a_j a_{j+1}
 =2\left(1-\cos\frac{\pi}{L+1}\right).
```

The shared levels have identical conditional laws, and summing out the level increases the affinity by Cauchy–Schwarz. Translation by one shifts digit $`j`$ by one in level $`j`$, so its total variation cost is at most $`1/B`$. Hence $`\|U_\tau f-f\|_2\le\sqrt{2/B}`$. The displacement under $`\tau\sigma`$ is at most the sum of these two bounds. Thus $`\mathcal E_x(f)\le(\pi^2/2+o(1))/L^2`$.

The native digit sums occupy a box of radii $`LB\max(1,|\alpha_i|)^L`$ in the embeddings of $`\alpha`$. Counting points of the fixed order lattice by translated fundamental cells gives at most $`C_F(LB)^{\deg F}e^{LH}`$ sums, with complex embeddings counted twice. Reduction can only decrease their number and the union over levels costs at most a factor $`L`$. Hence $`|\mathop{\mathrm{supp}} f|\le C_F L^{5\deg F+1}e^{LH}`$. Taking $`L=\lfloor(\ln k-(5\deg F+3)\ln\ln k)/H\rfloor`$ fits the support into $`k`$ for all sufficiently large $`k`$ and proves the upper half of (1).

## The uniform question

Lehmer's conjecture is equivalent to the existence of constants $`c,\eta>0`$ such that, on a density-one set of primes, every $`x`$ of multiplicative order at least $`(\log_2 p)\log_2\log_2\log_2 p`$ satisfies

```math
      \Lambda_{p,x}(k)\ge\frac{c}{\ln^2(2k)}
                     \qquad(1\le k\le p^\eta).                           \qquad (3)
```

Under Lehmer, the prime-field subset-sum theorem gives $`Y_n\ge e^{an}`$ for some fixed $`a>0`$ simultaneously at all eligible multipliers on a density-one set, with $`n=\lfloor\log_2 p\rfloor+1`$. Splitting words into consecutive blocks gives $`Y_n\le Y_t^{\lceil n/t\rceil}`$, so $`Y_t\ge e^{at/2}`$ for $`t\le n`$. Choose $`t=\lceil(2/a)\ln(2k)\rceil`$ and $`\eta`$ small enough for $`t\le n`$. Equation (2) proves (3). [Prime-field equivalence, Theorem 4](https://arxiv.org/pdf/1810.13363#page=3)

Conversely, a positive density of primes split the minimal polynomial of a fixed nontorsion unit completely. The splitting primes with any reduction root of order at most $`(\log_2 p)^2`$ have density zero, by taking the product of the nonzero norms of $`\alpha^j-1`$ up to that order on each dyadic interval. Along the remaining splitting primes where (3) holds take $`k=\lfloor p^{\min(\eta,1/2)}\rfloor`$. Equation (1) gives $`H\ge\sqrt{2c}/\pi`$. Every nonzero algebraic integer of measure below two is a unit. This proves the equivalence. The uniform positive constant in (3) remains open.
