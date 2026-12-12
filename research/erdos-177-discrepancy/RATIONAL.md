# Rational translates and approximate block dimension

[Issue 1346](https://github.com/1337isnot1337/solved-conjectures/issues/1346) · [Erdős 177](README.md) · [Earlier block theorem](BLOCKS.md)

**Partial theorem, 12 December 2026.** Suppose a signing $`x`$ satisfies
$`D(d)\le C\sqrt d`$ on all arithmetic progressions. There is a constant $`c(x)>0`$ such that its aligned blocks of length $`M`$ span a space of dimension at least $`c(x)\sqrt M`$ for **every** positive integer $`M`$. As [before](BLOCKS.md), the alignment can be chosen separately at each length. The alphabet of any hierarchy describing these blocks therefore has to grow at this rate even if the lengths use an increasing set of primes.

There is also a quantitative obstruction to **approximation**. Use a fixed stationary law $`m`$ on endpoint signings with a common constant $`C`$. Write $`T`$ for the left shift and $`W=(x_0,\ldots,x_{M-1})^{\mathsf T}`$. Let $`m_0`$ be any $`T^M`$-invariant probability whose average over the $`M`$ shifts is $`m`$. Define the uncentered second moments
$`B=M^{-1}\mathbb E_{m_0}WW^*`$ and $`A=M^{-1}\mathbb E_m WW^*`$. Both have trace one.

For every $`\epsilon>0`$ there are an integer $`K=K(m,\epsilon)\ge1`$ and a constant $`L=L(C)`$ such that for every $`M,m_0`$ and every orthogonal projection $`P`$ of rank $`r`$ in $`\mathbb C^M`$,

```math
 \mathop{\mathrm{tr}}(PB)
 \le \epsilon+\gcd(K,M)\mathop{\mathrm{tr}}(PA)
 \le \epsilon+L\gcd(K,M)\,\frac{r}{\sqrt M}.
 \tag{1}
```

In particular, the sum of the largest $`o(\sqrt M)`$ eigenvalues of $`B`$ tends to zero, uniformly in the choice of alignment with this average law. Even if all the individual block coefficients can be chosen freely, approximation by such a space leaves a relative squared error tending to one. At lengths whose least prime factor tends to infinity, $`\|B-A\|_1\to0`$ in trace norm. These conclusions allow the approximating spaces to change with $`M`$.

The proof first treats a general measure on the circle. A stronger selection property than the one for [a fixed set of primes](BLOCKS.md#a-selection-result-for-spectral-measures) will control *all* the matrices in (1).

## A large set with few rational differences

Let $`\mu`$ be a probability on $`\mathbb T=\mathbb R/\mathbb Z`$ satisfying

```math
 \int \frac{d\mu(t)}{\|qt\|^2}\le C_0 q\qquad(q\ge1).
 \tag{2}
```

Write $`P_M(t)=Mt`$ and let $`\tau_M(\mu)`$ be the largest mass of a Borel set on which $`P_M`$ is injective. By taking the largest conditional weight in each finite fiber this maximum exists.

**Selection theorem.** For every $`\eta>0`$ there are a Borel set $`E`$ of mass at least $`1-\eta`$ and a positive integer $`K`$ such that

```math
 s,t\in E,\quad s-t\in\mathbb Q/\mathbb Z
 \quad\Longrightarrow\quad K(s-t)=0\quad\text{in }\mathbb T.
 \tag{3}
```

In particular, on $`E`$ each fiber of $`P_M`$ has at most $`\gcd(K,M)`$ points. At integers coprime to $`K`$, a single branch retains at least $`1-\eta`$ of the mass.

### A lower bound simultaneous in all integers

We first show $`\inf_M\tau_M(\mu)>0`$. Suppose it is zero. By divisibility, $`\tau_{j!}(\mu)\to0`$.

We use two steps of [the earlier argument](BLOCKS.md) unchanged. On
$`Y=\mathrm{SL}_2(\mathbb Z)\backslash\mathrm{SL}_2(\mathbb R)`$
write $`u(t)`$ for the lower unitriangular matrix with lower entry $`t`$ and $`a_s=\mathop{\mathrm{diag}}(e^s,e^{-s})`$. By [the cusp estimate](BLOCKS.md#geodesic-averages) the time averages of the laws of $`[u(t)a_s]`$ with $`t\sim\mu`$ over $`0\le s\le N`$ are tight. Every weak limit $`\nu`$ is invariant under the diagonal flow, and the mass of lattices with shortest vector shorter than $`\delta`$ is $`O_{C_0}(\delta^4)`$. Thus $`\nu`$ cannot dominate any positive multiple of Haar probability. By the [partition argument](BLOCKS.md#positive-entropy-of-the-limit) its time-one entropy is at least one. Neither step uses a choice of prime set.

Use the restricted direct product $`L_f`$ of the groups $`\mathrm{SL}_2(\mathbb Q_p)`$ over **all** primes, with respect to $`\mathrm{SL}_2(\mathbb Z_p)`$. Put $`U=\prod_p\mathrm{SL}_2(\mathbb Z_p)`$, a compact open subgroup, and let $`\Gamma`$ be the diagonal copy of $`\mathrm{SL}_2(\mathbb Q)`$. With $`H=\mathrm{SL}_2(\mathbb R)`$ we have

```math
 Y\simeq\Gamma\backslash(H\times L_f/U),\qquad
 [g]\longmapsto[(g,U)] .
```

Indeed, the projection of $`\Gamma`$ is dense in $`L_f`$. For finitely many prescribed places use elementary matrices over each local field. Approximate their entries simultaneously, padding the other places with zero in each operation, by rational numbers integral outside the chosen places. This follows by clearing those denominators and using the Chinese remainder theorem. Hence every coset of $`U`$ is reached. The rational matrices in $`U`$ are precisely the integral ones. Openness of $`U`$ now gives the identification topologically, and $`\Gamma`$ is discrete in the product and intersects the second factor trivially.

For $`l\in L_f`$ let $`d(l)`$ be the least positive integer making all entries of $`d(l)l`$ integral at every finite place. It is bi-invariant under $`U`$, satisfies $`d(l^{-1})=d(l)`$ by the two-by-two inverse formula, and $`d(l_1l_2)`$ divides $`d(l_1)d(l_2)`$. Thus $`\log d(l_1^{-1}l_2)`$ defines an invariant proper metric on $`L_f/U`$. In fact
$`B_j=\{l:d(l)\mid j!\}`$ are compact open sets exhausting $`L_f`$. Compactness follows by bounding the entries at the finitely many primes at most $`j`$ and imposing $`U`$ elsewhere. Each $`B_j/U`$ is finite and every bounded ball lies in one. These groups and the leaf space $`L_f/U`$ are locally compact and second countable.

We show that $`\nu`$ is recurrent along $`L_f/U`$ in [Lindenstrauss's Definition 2.3](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n1-p03.pdf#page=9). Otherwise, as in [the finite-place return argument](BLOCKS.md#returns-at-the-finite-places), there are $`m`$ and a compact set $`F`$ of positive mass with no two points related by a parameter outside $`B_m`$. The parameters of a leaf at $`[g]`$ use the lift $`(g,U)`$. Changing this lift by an integral matrix preserves all the sets $`B_j`$. For each $`j>m`$ the relation with parameters in $`B_j\setminus B_m`$ is closed, by compactness and local lifts. Choose an open neighborhood $`V_j`$ of $`F`$ avoiding this relation on $`V_j\times V_j`$.

If $`r\in\mathbb Q`$, the two points from $`t`$ and $`t+r`$ at time $`s`$ are related by the finite components of $`u(-r)`$. Their parameter has denominator exactly the reduced denominator of $`r`$. Thus the preimage of $`V_j`$ in any fiber of $`P_{j!}`$ has at most $`m!`$ points. Its mass is at most $`m!\,\tau_{j!}(\mu)`$ by disintegration. Average in time and pass to the limit using openness. This gives $`\nu(F)\le m!\,\tau_{j!}(\mu)`$ for every $`j>m`$, a contradiction.

### Why the rigidity argument applies

[Lindenstrauss's Theorem 1.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n1-p03.pdf#page=2) assumes a finite product of algebraic groups. Here we use the **proof** of [Theorem 7.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n1-p03.pdf#page=30) up to unipotent invariance. The paragraph following the statement of [Theorem 7.6](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n1-p03.pdf#page=36) explicitly identifies that entropy-to-recurrence theorem as the only place where the proof of Theorem 7.1 uses the algebraic restriction on the second group.

In our application Theorem 7.6 holds directly. Its statement relates positive entropy of almost all diagonal ergodic components to recurrence along the real upper unipotent group. The underlying space, probability, diagonal action and real unipotent leaves are exactly those on $`Y`$, so apply Theorem 7.6 with **trivial** second group and lattice $`\mathrm{SL}_2(\mathbb Z)`$. Changing the sign of the time parameter does not affect entropy. This supplies the input to the proof of Theorem 7.1 on the displayed product quotient. The other hypotheses there are the invariant metric, the local product charts, discreteness and trivial intersection checked above, diagonal invariance and recurrence in the second factor. No classification of algebraic measures on an infinite product is required.

Indeed restrict $`\nu`$ to the union of its positive-entropy diagonal components and normalize. This union has positive mass by entropy decomposition. Recurrence passes to this restriction because every positive-measure subset is still a test set for the original recurrence. The proof of Theorem 7.1 gives upper unipotent invariance. The transpose-inverse involution preserves the rational and integral groups here, so applying the same proof after that involution gives lower unipotent invariance. These two groups generate $`H`$, whose only invariant probability on $`Y`$ is Haar probability. This contradicts the cusp bound and proves the simultaneous lower bound.

### Passing from one branch to most of the measure

For $`P_{j!}`$, write $`w_j(t)`$ for the conditional probability of $`t`$ within its fiber. Choose Borel versions summing to one on every fiber. Since the fibers are nested, the conditional weights decrease almost everywhere by successive disintegration. On a fixed conull Borel set they therefore have a limit $`w`$. For a fiber with weights $`p_i`$, the conditional expectation of $`w_j`$ is $`\sum_i p_i^2\ge(\max_i p_i)^2`$. It follows that

```math
 \int w\,d\mu\ge \lim_{j\to\infty}\tau_{j!}(\mu)^2>0 .
```

For some $`a>0`$ the set $`w\ge a`$ in that conull set has positive mass. In each rational translate class it has at most $`1/a`$ members. Any larger finite subset would eventually lie in one fiber, contradicting the sum of the weights. Ordering the members by their representatives in $`[0,1)`$ separates this set into finitely many Borel sets meeting each class at most once. The order is measurable by enumerating the rational translations.

The same proof works for every positive-mass restriction of $`\mu`$, since after normalization it still satisfies (2) with a new constant. Hence countably many such Borel sets cover almost all the mass. To see this, take the supremum of the masses covered by countable unions and combine a sequence approaching it. Any leftover mass would supply another positive-mass set. Take a finite subunion of mass greater than $`1-\eta/2`$. Each class now has only finitely many members in the subunion. Retain those points whose rational differences from all other members there have denominators dividing $`j!`$. These Borel sets increase to the subunion. A large enough $`j`$ gives (3) with $`K=j!`$.

## From rational differences to covariance

Use the spectral probability $`\mu`$ of the coordinate for the stationary law $`m`$, with Fourier convention
$`\int e(ht)\,d\mu(t)=\mathbb E_m x_h\overline{x_0}`$ and $`e(t)=\exp(2\pi i t)`$. The [spectral test](ENTROPY.md#spectral-test) gives (2), and its [interval consequence](BLOCKS.md#geodesic-averages) is $`\mu(I)\le C_1\sqrt{|I|}`$ for each interval $`I`$, with $`C_1`$ depending only on $`C`$.

### The spectral matrix of aligned blocks

Let $`W_j=(x_{jM+r})_{0\le r\lt M}`$ be column vectors. Under $`m_0`$ they form a stationary process. By the matrix spectral theorem they have a positive matrix measure $`G`$ with

```math
 \int e(jz)\,dG(z)=\frac{1}{M}\mathbb E_{m_0}W_jW_0^* .
```

Equivalently, apply the ordinary spectral theorem to all scalar combinations and polarize. In particular $`\int dG=B`$. Put $`\lambda=\mathop{\mathrm{tr}}G`$, a probability, and $`G'=dG/d\lambda`$, positive of trace one almost everywhere. For $`0\le z\lt1`$ let $`V(z)`$ have the orthonormal columns

```math
 v_a(z)=M^{-1/2}\left(e(r(a+z)/M)\right)_{0\le r\lt M},
 \qquad 0\le a\lt M .
```

Set $`D=V^*G'V`$. The diagonal entries of $`D(z)`$ are the conditional weights of $`\mu`$ at $`t_a=(a+z)/M`$ over $`P_M`$, and $`\lambda=(P_M)_*\mu`$. In fact, for each integer $`h`$,

```math
 \int\sum_a e(ht_a)D_{aa}(z)\,d\lambda(z)
 =\sum_{\substack{0\le r,s\lt M\\M\mid h-r+s}}
       \int e\left(\frac{h-r+s}{M}z\right)dG_{rs}(z)
 =\frac1M\sum_{s=0}^{M-1}\mathbb E_{m_0}x_{h+s}\overline{x_s}.
```

Here the sum over $`a`$ enforces the congruence, and $`r`$ is the unique residue of $`h+s`$. The last expression is the Fourier coefficient of $`\mu`$ by the averaging assumption. This proves the assertion, including the sign of the phase and the normalization. Consequently

```math
 B=\int VDV^*\,d\lambda,\qquad
 A=\int V\mathop{\mathrm{diag}}(D)V^*\,d\lambda .
 \tag{4}
```

For the second identity use $`A_{rs}=M^{-1}\int e((r-s)t)\,d\mu(t)`$.

### The trace estimate

Choose $`E,K`$ from (3). At each $`z`$ project diagonally by $`Q`$ onto the indices with $`t_a\in E`$. Let $`b(z)=\mathop{\mathrm{tr}}((I-Q)D)`$, so $`\int b\,d\lambda\le\eta`$. In trace norm,

```math
 \|D-QDQ\|_1
 \le\|(I-Q)D\|_1+\|QD(I-Q)\|_1
 \le 2\sqrt{b(z)} .
```

For the second inequality factor $`D=D^{1/2}D^{1/2}`$ and use Hilbert–Schmidt Cauchy–Schwarz and $`\mathop{\mathrm{tr}}D=1`$. At most $`k=\gcd(K,M)`$ indices survive, so

```math
 QDQ\preceq k\,\mathop{\mathrm{diag}}(D)
```

in the positive semidefinite order. Indeed write $`D`$ as a Gram matrix and apply Cauchy–Schwarz to a sum of at most $`k`$ vectors. By (4), integrating the two estimates gives
$`\mathop{\mathrm{tr}}(PB)\le 2\sqrt\eta+k\mathop{\mathrm{tr}}(PA)`$. When $`k=1`$ the retained matrix is already diagonal and the omitted diagonal mass integrates to at most $`\eta`$, so $`\|B-A\|_1\le2\sqrt\eta+\eta`$.

Finally put $`v(t)=M^{-1/2}(e(rt))_{0\le r\lt M}`$. As in [the earlier projection estimate](BLOCKS.md#the-block-span), the sum over the $`M`$ intervals of length $`1/M`$ of the suprema of $`\|Pv(t)\|^2`$ is at most $`(1+4\pi)r`$. This follows by integrating the derivative of each squared norm and using orthonormality of the columns of $`V(z)`$. Each interval has mass at most $`C_1/\sqrt M`$. Integration gives the second inequality of (1), taking $`\eta`$ small enough for the first. This proves the claims about approximate rank and trace norm.

### Consequences for individual words

For a fixed signing take a limit $`m`$ of empirical shift averages along intervals of increasing length. One may extend the signing arbitrarily to negative indices when taking this limit. Finite windows crossing the original left endpoint have vanishing weight. For each fixed $`M`$ and offset, pass to a further subsequence to get a limit $`m_0`$ at just the aligned starts. Removing incomplete blocks changes no limit, so the shift average of $`m_0`$ is the **same** $`m`$ for all these choices. Projecting onto the span of those blocks gives $`\mathop{\mathrm{tr}}(PB)=1`$. Use (1) with $`\epsilon=1/2`$ and bound $`\gcd(K,M)`$ by $`K`$. This proves the asserted lower bound at all lengths.

There is a correlation version. Let $`y`$ be any bounded sequence. Suppose that along some $`M\to\infty`$ there are offsets and subspaces of dimension $`o(\sqrt M)`$ such that the upper mean squared distance of its aligned blocks to the corresponding space, divided by $`M`$, tends to zero. Here at each fixed $`M`$ take the limsup as the number of consecutive blocks tends to infinity, uniformly over the first block. Then

```math
 \lim_{N\to\infty}\ \sup_{a,h\ge0}
 \left|\frac1N\sum_{j=0}^{N-1}x_{a+j}\overline{y_{h+j}}\right|=0 .
```

Indeed, if correlations stay away from zero, pass to a subsequence with an empirical limit $`m`$ on the first words. Fix $`M`$, align them according to the second words, and take the aligned limit as above. For the projection $`P`$ onto the chosen space, the part of the normalized correlation with projected second blocks has limsup at most $`\|y\|_\infty\sqrt{\mathop{\mathrm{tr}}(PB)}`$ by Cauchy–Schwarz. The remainder has limsup bounded by the square root of the normalized upper mean squared distance. Both bounds tend to zero along the chosen lengths by (1) with $`m`$ fixed. The proof also works when the first words are arbitrary internally admissible words with the same constant, since only their limiting law is used.

This leaves open the possibility of signings with genuinely large block dimension. None of the arguments constructs or excludes an unrestricted endpoint signing.
