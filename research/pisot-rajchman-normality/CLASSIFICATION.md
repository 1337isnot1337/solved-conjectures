# Which bases and affine images work?

OpenAI Codex and Cinna Davis · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3465)

For $`b>1`$, write $`T_b x=bx-\lfloor bx\rfloor`$. A point is $`b`$-normal if its orbit is generic for the Rényi–Parry probability $`P_b`$. We use two facts from the [product criterion](https://github.com/1337isnot1337/solved-conjectures/blob/1106abeb6130a45fd203eadfe7ba8ca6a05ccc4e/research/pisot-rajchman-normality/JOINT.md). When $`b`$ is Pisot, $`b`$-normality implies uniform distribution of $`b^n x`$ modulo one. For every $`b>1`$ the probability $`P_b`$ is mixing and equivalent to Lebesgue measure on $`[0,1]`$.

## 1. A necessary condition for normality of all affine images

Suppose that $`\mu`$ is a non-atomic self-similar probability on the line for a finite family $`x\mapsto r_j x+t_j`$, $`0\lt |r_j|\lt1`$, with positive weights. Fix a Pisot number $`b`$ and suppose that every $`\log_b |r_j|`$ is rational.

**Claim.** If $`\mu`$ is not Rajchman, there is a scale $`a>0`$ for which the set of pairs $`(x,y)`$ with $`a(x-y)`$ failing to be $`b`$-normal has positive $`\mu\otimes\mu`$-measure. Thus for a set of centers $`y`$ of positive measure the failure occurs on a set of $`x`$ of positive measure.

Choose a positive integer $`q`$ clearing the denominators. Put $`B=b^{1/q}`$ and $`|r_j|=B^{-l_j}`$ with positive integers $`l_j`$ and $`L=\max_j l_j`$. Write $`e(t)=\exp(2\pi\mathrm i t)`$ and $`\widehat\mu(t)=\int e(tx)\,d\mu(x)`$. There are $`\epsilon>0`$, integers $`m_k\to\infty`$ and $`s_k\in[1,B]`$ with
```math
 |\widehat\mu(s_k B^{m_k})|\ge\epsilon,\qquad s_k\to s\in[1,B].
```
Indeed the modulus is even and we can pass to a convergent subsequence of the rescaled frequencies.

For each fixed integer $`n\ge L`$, take $`m_k>n`$ and iterate the self-similarity identity until the sum of the $`l_j`$ first reaches or exceeds $`m_k-n`$. The words in this stopping rule have bounded length for fixed $`k,n`$. They have total weight one, and each total length is $`m_k-n+u`$ with $`u\in\{0,\ldots,L-1\}`$. The translations give phases of modulus one and either orientation gives the same Fourier modulus. The triangle inequality gives
```math
 \epsilon\le\max_{0\le u\lt L}|\widehat\mu(s_k B^{n-u})|.
```
Pass to the limit in $`k`$ using continuity. **Every block of $`L`$ consecutive positive indices** now contains an index $`j`$ with $`|\widehat\mu(s B^j)|\ge\epsilon`$. In particular,
```math
 \liminf_N\frac1N\sum_{j=1}^N|\widehat\mu(s B^j)|^2\ge\epsilon^2/L. \tag{1}
```

If for every $`r\in\{0,\ldots,q-1\}`$ almost every pair $`(x,y)`$ for $`\mu\otimes\mu`$ gave a $`b`$-normal point $`s B^r(x-y)`$, then the scalar implication of the Pisot criterion would give
```math
 \frac1N\sum_{m=1}^N e\big(b^m s B^r(x-y)\big)\longrightarrow0
```
for almost every pair, for each $`r`$. Integrate in both variables and apply dominated convergence. The average of $`|\widehat\mu(s B^{qm+r})|^2`$ tends to zero for every $`r`$, contradicting (1) upon combining the residue classes. The failure set is Borel, since genericity can be tested on a countable dense family of continuous functions. Fubini proves the assertion about centers with $`a=s B^r`$ for some $`r`$.

The condition on affine images is essential to this conclusion. Even for a fixed non-atomic law $`\mu`$, almost every scalar $`a>0`$ makes $`ax`$ normal to a fixed $`b`$ for $`\mu`$-almost every $`x`$. Indeed the normal points have full Lebesgue measure in $`[0,1]`$ by ergodicity and equivalence, hence in the line by taking the preimage under $`T_b`$. For every $`x\ne0`$ one can pull this full-measure set back under $`a\mapsto ax`$ and use Fubini. In particular a statement about a bad affine image does not in general assert failure for the original law.

## 2. Counterexamples for every non-Pisot base

**Claim.** For each non-Pisot $`b>1`$ and each $`0\lt d\lt1`$ there exists a non-atomic Rajchman self-similar probability of Hausdorff dimension greater than $`d`$ for which **no point of the support is $`b`$-normal**. Its defining similarities have a common ratio and disjoint images of the support.

This extends the two-digit example of Meng Wu in [Algom, p. 15](https://arxiv.org/pdf/2504.18192v1#page=15). We use long full digit words and [Brémont, Theorem 2.3](https://arxiv.org/pdf/1910.03463#page=6) to handle every such base.

### Choosing powers

There are arbitrarily large positive integers $`p`$ for which $`b^p`$ is not Pisot. This is immediate if no positive power is Pisot. Otherwise let $`b^k`$ be Pisot. Then $`b`$ is an algebraic integer, by substituting $`X^k`$ into a monic integral polynomial for $`b^k`$. As $`b`$ is not Pisot, it has another conjugate $`\beta`$ of modulus at least one. Since $`\beta^k`$ is an image of $`b^k`$ under an embedding, necessarily $`\beta^k=b^k`$. For every $`p\equiv1\bmod k`$ the image $`\beta^p`$ of $`b^p`$ is still distinct from $`b^p`$ and has modulus at least one. These $`p`$ work.

### Many words with full image

A length $`n`$ word is full if its digit cylinder in $`[0,1)`$ is mapped affinely onto $`[0,1)`$ by $`T_b^n`$. Let $`F_n`$ count these words, including $`F_0=1`$. We have
```math
 F_n\ge\frac{b^n}{n+1}. \tag{2}
```
Indeed, if the current image of a prefix cylinder is $`[0,u)`$ then a digit $`a\lt \lfloor bu\rfloor`$ gives a full image. At most one other digit is possible, giving $`[0,T_bu)`$ if that interval is nonempty. These facts follow by cutting at the multiples of $`1/b`$. Starting with $`u=1`$ thus proves the indicated interval form at every step. Classify each length $`n`$ cylinder by the last time $`j\le n`$ at which its prefix was full, allowing time zero. From each such prefix there is at most one continuation of length $`n-j`$ that stays nonfull. Thus there are at most $`\sum_{j=0}^n F_j\le(n+1)F_n`$ cylinders, since each full word can be extended by a zero to a full word. Each cylinder has length at most $`b^{-n}`$, and together they cover $`[0,1)`$. This proves (2).

Choose an arbitrarily large $`p`$ as above. Prepend a zero to every full word of length $`p-1`$. This gives $`M=F_{p-1}\ge b^{p-1}/p`$ full words of length $`p`$, since the digit zero maps its interval onto $`[0,1)`$. Use the corresponding inverse branches
```math
 S_w(z)=u_w+b^{-p}z,\qquad 0\le z\lt1,
```
extended affinely to the line. Their intervals $`S_w([0,1))`$ are disjoint and contained in $`[0,1/b)`$. Let $`K`$ be their compact attractor and $`\mu`$ the self-similar probability with weights $`1/M`$. We take $`p`$ so large that $`M\ge2`$ and
```math
 D=\frac{\log M}{p\log b}\ge1-\frac1p-\frac{\log p}{p\log b}>d.
```

### Orbit exclusion, dimension and Fourier decay

The closed interval $`[0,1/b]`$ is mapped into itself, so $`K\subseteq [0,1/b]`$. In particular the points of $`S_w(K)`$ lie in their prescribed half-open cylinders. These compact images are pairwise disjoint, and $`T_b^p(K)=K`$. For $`0\le j\lt p`$ and $`z\in K`$,
```math
 T_b^j S_w(z)=T_b^j S_w(0)+b^{j-p}z
 \le 1-b^{j-p}(1-1/b).
```
Indeed the affine identity holds throughout $`0\le z\lt1`$ and its left limit at one is at most one. Hence all forward iterates of all points of $`K`$ are bounded by $`1-b^{-p}(1-1/b)\lt1`$. The omitted interval has positive $`P_b`$-measure.

Each level $`m`$ cylinder has mass $`M^{-m}`$ and lies in its own interval of length $`b^{-pm}`$ from the inverse branches. The law is atomless. Any interval of length between $`b^{-p(m+1)}`$ and $`b^{-pm}`$ meets at most three such level $`m`$ intervals, so its mass is at most $`3M`$ times its length to the power $`D`$. The mass distribution bound and the cylinder covers show that the dimension of the law, defined as the infimum of the Hausdorff dimensions of its full-measure sets, and that of $`K`$ are both $`D`$.

Finally, the maps have distinct translations, no common fixed point, positive common slope below one and positive weights. Brémont's theorem implies that failure of the Rajchman property forces all slopes to be powers of the reciprocal of one Pisot number, with relatively prime integer exponents. The slopes here are equal, so the exponents would all be one. This would make $`b^p`$ Pisot, a contradiction. This completes the construction.
