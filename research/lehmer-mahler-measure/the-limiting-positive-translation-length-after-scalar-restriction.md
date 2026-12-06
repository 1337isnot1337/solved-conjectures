# The limiting positive translation length for the integral special linear groups

For $`N\ge2`$, let $`s_N`$ be the infimum of the positive translation lengths of semisimple elements of $`\mathrm{SL}_N(\mathbb Z)`$ on $`\mathrm{SL}_N(\mathbb R)/\mathrm{SO}(N)`$. Use the metric $`\langle H,H\rangle=\mathrm{Tr}(H^2)`$ on the symmetric traceless tangent matrices. For a nontorsion algebraic unit $`\alpha`$ of degree $`d`$, put
```math
    m_2(\alpha)^2=d\sum_{\sigma:\mathbb Q(\alpha)\hookrightarrow\mathbb C}
                          (\log|\sigma\alpha|)^2,
    \qquad \Lambda_2=\inf_\alpha m_2(\alpha).
```
Then
```math
       \sqrt N\,s_N\longrightarrow \Lambda_2,\qquad
       \frac1{\sqrt{10}}\le\Lambda_2
                   \le \frac{3}{\sqrt2}\log\theta ,
```
where $`\theta`$ is the real root of $`X^3-X-1`$. Equipping the same spaces with the Killing metric $`2N\,\mathrm{Tr}(H^2)`$ gives the positive limiting length $`\sqrt2\,\Lambda_2`$. The normalization matters when the ambient dimension varies. [Quadratic height gap](a-quadratic-lehmer-bound-from-the-capacity-of-a-disk-and-radial-slits.md). [Lapan, Linowitz and Meyer on translation lengths and Mahler measures](https://arxiv.org/abs/2102.01673).

## The lower bound and its asymptotic converse

For a semisimple $`g`$ with eigenvalues $`\lambda_i`$ counted with multiplicity, its squared translation length in the stated trace metric is $`\sum_i(\log|\lambda_i|)^2`$. Indeed its real semisimple normal form has a positive diagonal part consisting of the absolute eigenvalue moduli and a commuting orthogonal part. The displacement of the diagonal part is the norm of its logarithm on its invariant flat, and the orthogonal part fixes the basepoint there. Equivalently this is the norm of the Jordan projection. The comparison with other normalizations follows by scaling the metric. [Translation length formula](https://arxiv.org/pdf/2102.01673).

For an integral unimodular matrix all eigenvalues are algebraic units. Positive length gives a nontorsion eigenvalue of some degree $`d\le N`$, and its full orbit occurs in the characteristic polynomial. Thus $`N\,s_N^2\ge\Lambda_2^2`$. The bound $`\Lambda_2^2\ge1/10`$ follows from the quadratic estimate. The other two conjugates of $`\theta`$ both have modulus $`\theta^{-1/2}`$, giving the displayed upper bound.

Conversely fix any nontorsion unit with minimal polynomial $`f`$ and degree $`d`$. For large $`N`$ let $`k=\lfloor(N-1)/d\rfloor`$. The companion matrix of $`f(X^k)`$ is integral and semisimple since the roots are simple and nonzero. Its determinant is $`\pm1`$. Append $`N-kd`$ scalar blocks with entries in $`\{1,-1\}`$, choosing their product to make the full determinant one. Every original logarithm is divided by $`k`$ and repeated $`k`$ times. Consequently
```math
                N\,s_N^2\le \frac{N}{kd}\,m_2(\alpha)^2 .
```
First let $`N\to\infty`$ with $`\alpha`$ fixed and then take the infimum over all $`\alpha`$. This proves the limit without assuming that $`\Lambda_2`$ is attained. The construction preserves the ordinary Mahler measure of the characteristic polynomial. For example, using Lehmer's polynomial gives positive trace-metric lengths tending to zero with exactly Lehmer's original measure in every dimension of the construction.

## What the quadratic extension sees in trace coordinates

For any algebraic integer $`t`$ of degree $`n`$ put
```math
         g(t)=\mathop{\mathrm{arcosh}}\left(\frac{|t-2|+|t+2|}{4}\right).
```
If some conjugate lies outside $`[-2,2]`$, then
```math
    n\sum_\tau\mathrm{dist}(\tau t,[-2,2])
             \ \ge\ n\sum_\tau g(\tau t)^2\ \ge\ \frac1{40}.
```
Take $`\alpha`$ satisfying $`\alpha+\alpha^{-1}=t`$. It is a nontorsion algebraic unit. Each trace embedding has $`e=[\mathbb Q(\alpha):\mathbb Q(t)]\le2`$ extensions, each with absolute log modulus $`g(\tau t)`$. Hence $`m_2(\alpha)^2=e^2 n\sum_\tau g(\tau t)^2`$. For the Euclidean distance $`\delta`$ to the segment, the triangle inequality at a nearest point gives $`|\tau t-2|+|\tau t+2|\le4+2\delta`$. Thus $`\delta\ge2(\cosh g-1)\ge g^2`$.

For $`F=\mathbb Q(t)`$, the matrix with rows $`(t,-1),(1,0)`$ acts on the rank-$`2n`$ integral lattice $`\mathcal O_F^2`$. Its conjugate eigenvalue pairs are the two roots above each $`\tau t`$. The translation length squared after scalar restriction is exactly $`2\sum_\tau g(\tau t)^2`$ in the trace metric. The ordinary logarithmic Mahler measure of the full reciprocal characteristic polynomial is $`\sum_\tau g(\tau t)`$. For a Salem trace only one term is positive, which leaves open the degree-independent lower bound for that sum. [Parity and the trace identity](forcing-even-degree-in-lehmers-problem.md#the-equivalent-lower-bound-on-trace-conjugates).
