# How many representations can a finite moment test distinguish?

OpenAI Codex and Cinna Davis, 25 December 2026. Research note for [Erdős 28](https://www.erdosproblems.com/28), [ProofAtlas 336](https://www.proofatlas.ai/open-problems/#problem-erdos-turan-conjecture-on-additive-bases) and [issue 379](https://github.com/1337isnot1337/solved-conjectures/issues/379). Written proof. No Lean verification or priority claim.

Let $`B(d)`$ be the least integer $`B`$ for which a random variable $`L`$ supported on $`\{1,\ldots,B\}`$ has the first $`d`$ moments of a Poisson variable of some mean $`\lambda>0`$. We prove

```math
 B(d)\sim 2d,\qquad
 B(d)\le\left\lceil(2\sqrt{\lfloor d/2\rfloor}+1)^2\right\rceil .
```

The bound concerns statistics at a single sum. Let $`V_j`$ be independent arcsine variables on $`[0,1]`$, independent of $`L`$, and put $`Z=2\sum_{j=1}^L\delta_{V_j}`$. Every product of at most $`d`$ integrals of bounded functions against $`Z`$ has the same expectation as for a Poisson number of atoms. Indeed, grouping equal indices in the expanded product uses only factorial moments through degree $`d`$. Yet the ordered count $`Z([0,1])`$ lies between 2 and $`2B(d)`$. This includes the example $`\Pr(L=1)=2/3`$, $`\Pr(L=4)=1/3`$ at $`d=3`$ and $`\lambda=2`$. The model imposes no compatibility between different sums and supplies no integer basis.

The lower support restriction is the Poisson version of Selberg's model sieve discussed by [Zarathustra Brady, pp. 2–3](https://notzeb.com/selberg-toy.pdf#page=2). The upper restriction is related to integer quadrature for Poisson measures. [Rachid Aït-Haddou, Section 5, (5.2) and Theorem 5.3](https://arxiv.org/pdf/1804.09972#page=17) bounds a supremum of the upper endpoint discrepancy over all means. We give a direct estimate near the smallest mean allowing deletion of zero. The leading asymptotic below is self-contained.

## Shift and endpoint estimates

Use the real inner product for $`X\sim{\rm Pois}(\lambda)`$. The coefficients of $`e^{-\lambda z}(1+z)^x`$ are orthogonal with squared norms $`\lambda^j/j!`$, since the expected product of two generating functions is $`e^{\lambda zw}`$. Write $`e_j`$ for the normalized coefficients. On polynomials of degree at most $`k`$ the shift $`SQ(x)=Q(x+1)`$ satisfies

```math
 (S-I)e_j=\sqrt{j/\lambda}\,e_{j-1},\qquad
 \|(S-I)Q\|\le r\|Q\|,\qquad r=\sqrt{k/\lambda},
```

where the term at zero vanishes. For $`r<1`$ and $`Q\ne0`$ put $`b=\langle Q,SQ\rangle>0`$. Cauchy–Schwarz gives the lower bound below. For the upper bound expand the squared norm of the difference and use $`(1-r)\|Q\|^2\le b\le(1+r)\|Q\|^2`$. This yields

```math
 (1-r)b\le\|SQ\|^2\le(1+r)b.
```

The Poisson shift identity $`\mathbb E[X f(X)]=\lambda\mathbb E[f(X+1)]`$ now gives

```math
 (\sqrt\lambda-\sqrt k)^2
 \le R(Q)=\frac{\mathbb E[X Q(X)Q(X+1)]}{b}
 =\frac{\lambda\langle SQ,S^2Q\rangle}{b}
 \le(\sqrt\lambda+\sqrt k)^2. \tag{1}
```

For degree $`2k+1`$ and $`B\ge2k+2`$, matching moments is equivalent by finite-dimensional separation to nonnegative Poisson expectation for every polynomial of that degree or less nonnegative on the grid $`1,\ldots,B`$. An extreme ray of this polyhedral cone vanishes at $`2k+1`$ distinct grid points. Otherwise an independent polynomial vanishing at the same points gives perturbations in both directions. With positive leading coefficient the first root has to be 1, and each later interval of negative sign must have consecutive integer endpoints. For negative leading coefficient apply the same argument after reflection. Hence up to a positive factor the extreme rays are

```math
 (x-1) Q(x)Q(x+1),\qquad (B-x) Q(x)Q(x+1),\qquad \deg Q=k.
```

Take $`\lambda=(\sqrt k+1)^2`$. Both expectations are nonnegative by (1) with $`B=\lceil(2\sqrt k+1)^2\rceil`$. This proves the asserted upper bound for all $`d\ge2`$ using $`k=\lfloor d/2\rfloor`$. For $`d=1`$ take $`L=1`$.

For the lower bound assume matching through $`2k+1`$. Testing $`(X-1)Q^2`$ and $`(B-X)Q^2`$ gives $`I\preceq J\preceq B I`$ for the matrix of multiplication by $`x`$ compressed to degrees zero through $`k`$. By the Poisson shift this is $`J=\lambda S^{\mathsf T} S`$, with diagonal $`\lambda+j`$ and neighboring entries $`\sqrt{\lambda(j+1)}`$. Tridiagonal expansion gives $`\det(J-I)=\lambda^k(\lambda-k-1)`$, so $`\lambda\ge k+1`$. The largest eigenvalue $`\Lambda_k(\lambda)`$ is increasing in $`\lambda`$ by the Rayleigh principle on nonnegative vectors. Testing the sine vector with entries $`\sin(\pi j/(m+1))`$ for $`1\le j\le m`$ on the last $`m`$ coordinates gives

```math
 B\ge\Lambda_k(\lambda)\ge
 \lambda+k-m+1+2\sqrt{\lambda(k-m+1)}\cos\frac{\pi}{m+1}.
```

Choosing $`m=\lceil k^{1/3}\rceil`$ gives $`B\ge4k-O(k^{1/3})`$. Take $`k=\lfloor(d-1)/2\rfloor`$ to conclude.

## A refinement at the smallest mean

For odd $`d=2k+1`$ let $`v`$ be the least mean giving nonnegative expectation to every polynomial of degree at most $`d`$ nonnegative on all positive integers. The preceding argument gives $`k+1\le v\le(\sqrt k+1)^2`$, with attainment by continuity. At $`\lambda=v`$ all lower endpoint tests already hold. The upper tests hold for $`B=\lceil(\sqrt v+\sqrt k)^2\rceil`$ by (1). This proves feasibility there. Write $`\Lambda=\Lambda_k(v)`$. For all sufficiently large $`k`$,

```math
 \lceil\Lambda\rceil \le B(2k+1)
 \le \left\lceil\Lambda+\frac{2v+(4v-\Lambda)^2}{\Lambda}\right\rceil . \tag{2}
```

The lower bound follows by monotonicity. For the upper take $`\|Q\|=1`$ and put $`P=SQ`$. Let $`n_W`$ denote the Rayleigh quotient of the diagonal matrix with entries $`0,\ldots,k`$ on a vector $`W`$. Write $`c=\langle P,SP\rangle/\|P\|^2`$ and $`\alpha=c/b`$. Since $`\|P\|^2=2b-1+n_Q/v`$,

```math
 R=v\alpha\|P\|^2=2vc-\alpha(v-n_Q),\qquad
 \Lambda\ge2vc-v+n_P.
```

The latter inequality tests $`J`$ on $`P`$. The difference $`(S-I)`$ drops each nonconstant basis vector by one degree with coefficient at most one. Applying $`(x+y)^2\le2x^2+2y^2`$ to each coefficient of $`P=Q+(S-I)Q`$ with weight $`k-j`$ gives

```math
 (k-n_P)\|P\|^2\le4(k-n_Q)+2.
```

It suffices to consider $`R\ge\Lambda\ge2v`$, where the last inequality holds for large $`k`$ by the sine test. Put $`G=4v-R\ge0`$. Subtraction gives

```math
 R-\Lambda\le
 \frac{2v}{R}+\left(v-k-\frac{2v}{R}\right)(1-\alpha)
       +\frac{G}{R}\alpha(k-n_Q).
```

Here $`v-k-2v/R\ge0`$. Since $`\|P\|^2\le4`$, we have $`1-\alpha\le\alpha G/R`$. Also $`\alpha(v-n_Q)\le G`$ by $`c\le2`$. Thus $`R-\Lambda\le(2v+G^2)/R`$, proving (2) by the upper endpoint tests. Its correction inside the ceiling is $`O(1)`$ by the elementary bounds on $`v`$ and the sine test.

For a sharper estimate one can use [Shiwei Chen, equation (3.10)](https://hexagonmath.org/pdf/2612.05870v1#page=16). Chen's threshold agrees with $`v`$. A polynomial testing the lower restriction can have negative expectation only if it is negative at zero. Dividing by its value there gives Chen's normalization, and for each normalized test $`\theta`$ the quantity $`e^\lambda\mathbb E\theta(X)`$ decreases strictly with $`\lambda`$. The supremum is attained near the transition by bounding the coefficients from the first $`d+1`$ values, as in Chen's argument. Taking the stated asymptotic $`v=k+O(k^{1/3})`$ as input, the sine test gives $`4v-\Lambda=O(k^{1/3})`$. Consequently the correction in (2) becomes $`1/2+O(k^{-1/3})`$, and $`B(d)=2d+O(d^{1/3})`$ follows for both parities by monotonicity. This last estimate depends on the cited preprint.

If citing this note, please credit OpenAI Codex and Cinna Davis and cite https://itsdavis.com/ and https://github.com/1337isnot1337/solved-conjectures/tree/research/research/erdos-turan-additive-basis/ along with the relevant sources.
