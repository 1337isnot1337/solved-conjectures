# Orthogonality to automatic sequences at the square-root endpoint

Fix $`C>0`$. A word $`x`$ on $`0,\ldots,N-1`$ is admissible here if it has signs as entries and every progression of positive step $`d`$ contained in it has absolute sum at most $`C\sqrt d`$.

**Theorem.** For every fixed complex automatic sequence $`g`$,

```math
\lim_{N\to\infty}\quad
\sup_{\substack{x\ {\rm admissible}\\ a\ge0}}
\frac1N\left|\sum_{j=0}^{N-1}x_j\overline{g(a+j)}\right|=0 ,
```

with the supremum taken as zero if there are no such words. In particular, the proportion of sign agreements with any fixed automatic sign sequence would tend uniformly to one half. The starting point in that sequence is arbitrary, and one can change the admissible word completely at each length.

A spectrum allowed by progression discrepancy gives unusually little mass to short vectors in the space of lattices. Meanwhile, averaging over the block lengths of an automatic sequence gives measures related to multiplication by its base. The bridge is a measure-rigidity theorem of Ronggang Shi.

## The spectral obstruction

Write $`T_b(t)=bt\bmod1`$ on the circle. We prove that a finite positive measure $`\mu`$ satisfying

```math
\int\frac{d\mu(t)}{\|qt\|^2}\le K q \qquad(q\ge1) \tag{1}
```

for some finite $`K`$ is mutually singular with **every** $`T_b`$-invariant probability measure, for every integer $`b\ge2`$. Here $`\|\,\cdot\,\|`$ denotes distance to an integer. By [the spectral test](ENTROPY.md#spectral-test), (1) holds for the coordinate spectral measure of any stationary law carried by admissible sequences. It is preserved, with a new constant, under any fixed positive integral dilation of the circle.

**Zero entropy.** A ball of radius $`0<r<1`$ about any $`t`$ has $`\mu`$-mass $`O_K(\sqrt r)`$. Indeed, pigeonholing the first $`\lceil r^{-1/2}\rceil+1`$ multiples of $`t`$, starting at zero, gives $`1\le q\le 2r^{-1/2}`$ with $`\|qt\|\le\sqrt r`$. Everywhere in the ball the corresponding distance is at most $`3\sqrt r`$. Apply (1).

A $`T_b`$-invariant probability of entropy zero is carried by a set of Hausdorff dimension zero. For example, use the nonergodic Shannon–McMillan–Breiman theorem for the partition into base-$`b`$ digits. For any $`\epsilon>0`$ almost every point eventually belongs at every depth $`n`$ to a cylinder of probability at least $`e^{-\epsilon n}`$. There are at most $`e^{\epsilon n}`$ such intervals of length $`b^{-n}`$. Taking countably many $`\epsilon`$ decreasing to zero proves the assertion, including the countable ambiguous endpoints. The ball estimate gives singularity with this part.

**The input for positive entropy.** In the space $`Y=\mathrm{SL}_2(\mathbb Z)\backslash\mathrm{SL}_2(\mathbb R)`$ of unimodular row lattices put

```math
u(t)=\begin{pmatrix}1&0\\ t&1\end{pmatrix},\qquad
a_s=\begin{pmatrix}e^s&0\\0&e^{-s}\end{pmatrix},\qquad
A_R\lambda=\frac1R\int_0^R(t\mapsto\mathbb Z^2u(t)a_s)_*\lambda\,ds .
```

We use the following consequence of [Shi, *Convergence of measures under diagonal actions on homogeneous spaces*, v5](https://arxiv.org/pdf/1103.1244v5). For a $`T_{b^2}`$-invariant ergodic probability $`\lambda`$ of positive entropy every vague subsequential limit of $`A_R\lambda`$ as $`R\to\infty`$ is a scalar multiple of Haar probability $`m_Y`$. Zero is allowed.

For precision we give the reduction to [Corollary 4.2, pp. 9–10](https://arxiv.org/pdf/1103.1244v5#page=9). Taking the square of the base lets us work throughout in special linear groups. Set

```math
H=\mathrm{SL}_2(\mathbb R),\qquad L=\prod_{p\mid b}\mathrm{SL}_2(\mathbb Q_p),\qquad
\Gamma=\mathrm{SL}_2(\mathbb Z[1/b]),\qquad X=\Gamma\backslash (H\times L).
```

Use the diagonal embedding. This subgroup is discrete by the product formula and meets $`L`$ trivially. Factoring out the right action of $`\prod_{p\mid b}\mathrm{SL}_2(\mathbb Z_p)`$ gives a proper map from $`X`$ onto $`Y`$ equivariant for $`H`$. Indeed the projection of $`\Gamma`$ to $`L`$ is dense, since the coefficient ring is dense in the product of the local fields by the Chinese remainder theorem and the elementary matrices generate each local group. Thus the finite coordinates can be made integral by left multiplication, and the remaining left identifications are by $`\mathrm{SL}_2(\mathbb Z)`$.

Write $`D=\mathop{\mathrm{diag}}(b,b^{-1})`$ at every place. Right translation by $`D`$ preserves the compact unipotent orbit

```math
\mathbb Z[1/b]\backslash\left(\mathbb R\times\prod_{p\mid b}\mathbb Q_p\right)
\longrightarrow X,\qquad v\longmapsto\Gamma u(v),
```

acting by multiplication by $`b^2`$ since $`D^{-1}u(v)D=u(b^2v)`$. Representatives with integral finite coordinates and real coordinate in $`[0,1)`$ are unique. On this orbit the factor keeps the real coordinate modulo one and maps it to $`\mathbb Z^2 u(t)`$. An ergodic invariant lift of $`\lambda`$ exists by averaging any lift and then taking an ergodic component, since almost every component projects to the prescribed ergodic law.

The lift has positive entropy by the factor inequality. Its entropy contribution along the real lower unipotent subgroup is positive by the argument of [Shi, Lemma 5.2](https://arxiv.org/pdf/1103.1244v5#page=12). On the compact additive quotient this is the whole expanding direction, as every finite coordinate contracts. Equivalently, this quotient is the natural extension of multiplication by $`b^2`$ on the circle. The successive real coordinates backwards determine the finite coordinates modulo successive powers of $`b^2`$, and a leaf with fixed past varies only in the real coordinate. The conditional entropy of the next base-$`b^2`$ digit given the past is the positive entropy of that extension.

The finite components of $`D`$ are non-neutral of Shi's class A, with adjoint eigenvalues $`1,b^2,b^{-2}`$ of distinct local norms. The real component is $`a_{\log b}`$. Corollary 4.2 now gives $`H`$-invariance of every nonzero vague limit of the real flow averages upstairs. Take a further vaguely convergent subsequence upstairs and use properness to project the limit. Its projection is $`H`$-invariant, hence scalar Haar. We require no full-mass conclusion or friendliness assumption for this input.

The same conclusion holds for a mixture of positive-entropy ergodic components. For any compactly supported continuous test function with zero Haar integral, its integral against each component's averages tends to zero by the subsequential assertion and vague relative compactness. Integrate over the components by dominated convergence. This characterizes scalar Haar limits also for the mixture.

**A common part cannot escape.** Let $`\lambda`$ be such a mixture. Suppose a nonzero measure $`\rho`$ is dominated by both $`\lambda`$ and $`\mu`$. Denote by $`U_\epsilon`$ the open set of lattices having a nonzero vector of Euclidean length below $`0<\epsilon<1`$. If $`\mathbb Z^2u(t)a_s\in U_\epsilon`$ for $`s\ge0`$, some integer pair $`(p,q)`$ has

```math
|(p+qt)e^s|<\epsilon,\qquad |q|e^{-s}<\epsilon .
```

The second coordinate cannot vanish, and negation allows $`q>0`$. Hence (1) gives, uniformly in $`s`$,

```math
\rho\{t:\mathbb Z^2u(t)a_s\in U_\epsilon\}
\le K\epsilon^2 e^{-2s}\sum_{1\le q\le\epsilon e^s}q
\le K\epsilon^4 . \tag{2}
```

The complement of $`U_\epsilon`$ is compact by Mahler's criterion. Thus $`A_R\rho`$ is tight. Along a common subsequence take a full-mass weak limit $`\tau`$ of these measures and a vague limit of $`A_R\lambda`$. Then $`\tau`$ is dominated by a scalar multiple of $`m_Y`$. It is diagonal-flow invariant by averaging. Haar ergodicity for the diagonal flow implies $`\tau=\rho(\mathbb T)m_Y`$. Equivalently, its bounded density is invariant, hence constant by the Mautner argument. Invariance under the diagonal flow implies invariance under each of the two unipotent groups by conjugating to the identity and using strong continuity on $`L^2`$. Those groups generate the real special linear group.

In fact $`m_Y(U_\epsilon)\gg\epsilon^2`$. To see this, parametrize matrices by first row $`v`$ and second row $`w(v)+zv`$ where $`w(v)=(-v_2,v_1)/|v|^2`$. Haar measure is proportional to $`dv\,dz`$, since right multiplication preserves area in $`v`$ and translates $`z`$ by a function of $`v`$. The region $`0<|v|<\epsilon`$, $`v_1>0`$, $`0\le z<1`$ injects in the quotient. Two independent short vectors would have determinant of modulus at least one. The sign choice thus fixes the primitive first row, and the interval fixes the shear. The image lies in $`U_\epsilon`$, proving the lower bound. But (2) passes to the open set in the weak limit and gives $`\tau(U_\epsilon)\le K\epsilon^4`$. This contradicts $`\rho(\mathbb T)>0`$ for small $`\epsilon`$.

For an arbitrary $`T_b`$-invariant probability, take its ergodic decomposition for $`T_{b^2}`$ and split it into the zero-entropy part and the positive-entropy part. The first has entropy zero by affinity and the second was just handled. This proves the spectral obstruction.

## Automatic blocks

For a fixed base $`b`$, list the finite kernel of $`g`$ as $`g_1=g,g_2,\ldots,g_r`$, so that

```math
g_i(bn+j)=g_{\delta(i,j)}(n),\qquad 0\le j\lt b.
```

The joint state $`s=(g_i(n))_{i=1}^r`$ runs through a finite set $`F`$. For $`L\ge0`$ write $`w_{L,s,i}`$ for the word of length $`b^L`$ in coordinate $`i`$ starting at $`b^L n`$. It depends only on $`s`$ by the digit recursion. Put

```math
\nu_{L,s,i}(dt)=
\frac1{b^L}\left|\sum_{j=0}^{b^L-1}w_{L,s,i}(j)e^{2\pi ijt}\right|^2dt,\qquad
\nu_{L,i}=\frac1{|F|}\sum_{s\in F}\nu_{L,s,i}.
```

The masses are uniformly bounded. Taking the image under $`T_b`$ kills cross terms between different residue classes. Within class $`j`$ the subword is $`w_{L-1,s,\delta(i,j)}`$. Consequently, for $`L\ge1`$,

```math
(T_b)_*\nu_{L,i}=\sum_{i'}P_{ii'}\nu_{L-1,i'},\qquad
P_{ii'}=\frac1b\#\{j:\delta(i,j)=i'\}.
```

Take any simultaneous subsequential limits $`\nu_i`$ of the Cesàro averages over $`1\le L\le J`$ as $`J\to\infty`$. The same identity holds without the length indices since the two boundary terms vanish.

For a recurrent class of the finite Markov chain $`P`$, a stationary distribution giving positive weight to every member supplies a positive linear combination of its $`\nu_i`$ invariant under $`T_b`$. The obstruction applies after normalization whenever this combination is nonzero. Thus each recurrent measure is singular to every measure satisfying (1). If $`0\le\rho\le\mu,\nu_i`$ for a transient $`i`$, then $`(T_b^m)_*\rho`$ is dominated by $`(T_b^m)_*\mu`$, which still satisfies (1) with a changed constant. It is also dominated by $`\sum_j(P^m)_{ij}\nu_j`$. The recurrent terms carry none of it, and the total mass of the transient terms tends to zero. This forces $`\rho=0`$ for transient states as well.

## Uniform correlation

If the conclusion fails, some $`\eta>0`$ is exceeded by the absolute normalized correlation on arbitrarily long intervals. Divide any such interval at multiples of $`b^L`$ in the indexing of $`g`$. For each fixed $`L`$ the two ends discarded have bounded total length and the original intervals can be made arbitrarily long. By the triangle inequality one complete aligned block gives absolute normalized correlation at least $`\eta/2`$ with an admissible subword.

For each $`L`$ select such a pair, multiplying the automatic block by a unit complex scalar so that the correlation is real and positive. View both blocks cyclically from a uniformly random position, and average these joint laws over $`1\le L\le J`$. Pass to a subsequential limit as $`J\to\infty`$, taking the simultaneous spectral limits above. This gives a stationary pair $`(X,Y)`$ with $`|\mathbb E X_0\overline{Y_0}|\ge\eta/2`$. A fixed progression crosses the artificial join with probability tending to zero under this average, so the law of $`X`$ is supported on admissible sequences. Its coordinate spectrum satisfies (1).

Use the convention that the coefficient obtained by integrating $`e^{-2\pi iht}`$ is $`\mathbb E Y_h\overline{Y_0}`$. At each fixed lag $`h`$ the cyclic correlation of a block differs from the corresponding Fourier coefficient of its displayed measure by $`O_g(|h|/b^L)`$, since only the wrapping pairs differ. The scalar phases cancel. The chosen block's measure is bounded by $`|F|\nu_{L,1}`$. Hence the limiting coordinate spectrum of $`Y`$ is dominated by $`|F|\nu_1`$.

We have proved that the two coordinate spectral measures are mutually singular. By the spectral theorem for the bilateral shift on the joint probability space, the two coordinate vectors belong to orthogonal spectral subspaces. This contradicts the positive correlation and proves the theorem.
