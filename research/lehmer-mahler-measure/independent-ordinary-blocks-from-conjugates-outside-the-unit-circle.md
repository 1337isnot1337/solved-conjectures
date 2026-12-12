# Independent ordinary binary blocks from the expanding conjugates

Let $`\alpha`$ be a nontorsion algebraic unit of degree $`d`$ and logarithmic Mahler measure $`H`$. Use one binary digit per power. Block $`j`$ occupies the positions $`m_j,\ldots,m_j+j-1`$, where $`m_j=j(j-1)/2`$. The rate $`c(\alpha)`$ is the supremum of the $`c`$ for which one can choose a set of binary words in every block, giving at least $`e^{cj}`$ choices there, with distinct scalar sums for all tuples at every finite stopping block. In particular $`c(\alpha)\le H`$ by the fixed-unit lattice bound on the total number of words. [Independent alphabets and the general lower bound](independent-alphabets-in-consecutive-binary-blocks.md) [Fixed-unit upper bound](recovering-small-mahler-factors-from-bounded-digit-relations.md)

Choose any conjugation-stable collection of conjugates outside the unit circle. Let $`r`$ be its real dimension, counting a complex pair twice, and $`s`$ the sum of its positive logarithmic moduli, counting both members of each pair. Write
```math
 a=e^{-s},\qquad b=\sqrt{1-a^2},\qquad
 I(s)=b\,\mathop{\mathrm{arctanh}} b-s=s+O(s^2).
```

Along every sequence on which $`H\to0`$, set $`J=\lfloor\sqrt{d/H}\rfloor`$. There is an absolute $`C`$ such that eventually
```math
 c(\alpha) \ge
 I(s)-C\,\frac{r}{J}\log\!\left(2+\frac{J}{\sqrt r}\right).             \tag{1}
```
In particular $`c(\alpha)/H\to1`$ if the chosen conjugates carry $`s=(1-o(1))H`$ and $`r\log(2+J/\sqrt r)=o(\sqrt{dH})`$. This includes arbitrarily many expanding conjugates when their number is $`o(\sqrt{dH}/\log d)`$. The rate holds in each prescribed block including the first. It gives the product $`e^c e^{2c}\cdots e^{tc}`$ in the ordinary list. Along a hypothetical sequence with $`H\to0`$ this rate also tends to zero. A fixed positive lower bound on that sequence would require additional arithmetic input.

## Simultaneously filling the initial blocks

Demand $`k_j=\lceil Hj/\log2\rceil`$ actual positions in every block through $`J`$, jointly linearly independent over the rationals. For small $`H`$ one has $`k_j\le j`$. Rado's independent transversal theorem, applied with $`k_j`$ copies of each block, gives such positions if every union of blocks has rank at least the sum of its demands. A subfamily of copies has the same union as the full blocks it meets and at most their combined demand. [Rado's theorem, Theorem 11.2.2 in Oxley](https://www.maths.psl.eu/~benoist/refs/Oxley.pdf)

A union of size $`S`$ among the first $`\lfloor\sqrt d\rfloor`$ blocks lies in the first $`d`$ powers and has rank $`S`$. Every other nonempty union has $`S\ge\lfloor\sqrt d\rfloor`$ and meets at most $`\sqrt{2S}`$ blocks, since their lengths are distinct. Its total demand is at most
```math
               HS/\log2+\sqrt{2S}=(1/\log2+o(1))HS.
```
Here $`H d^{1/4}\to\infty`$ by Dobrowolski's lower bound, uniformly for these unions. The first $`J(J+1)/2`$ sites partition into $`m\le(1+o(1))/(2H)`$ consecutive intervals of at most $`d`$ sites. Each is independent, so the rank of the union is at least $`S/m\ge(2-o(1))HS`$. This exceeds the demand. All subsets of the selected sites in each block now give at least $`e^{Hj}`$ choices with joint injectivity. [Dobrowolski's degree bound](https://doi.org/10.4064/aa-34-4-391-401)

## A small-ball estimate for one later block

Act on the chosen real embedding space by the inverse $`T`$ of multiplication by $`\alpha`$. Let $`v`$ be the projection of one, $`G=\sum_{i\ge0}T^ivv^{\mathsf T}(T^{\mathsf T})^i`$ and $`A=G^{-1/2}TG^{1/2}`$. The series converges, and spanning by the projected powers makes $`G`$ positive definite. Set $`w=G^{-1/2}v`$. Then
```math
 I-AA^{\mathsf T}=ww^{\mathsf T},\qquad
 \|w\|=b,\qquad
 \sum_{i\ge0} A^iww^{\mathsf T}(A^{\mathsf T})^i=I .
```
The middle equality follows by taking determinants. Signs are equivalent to binary digits by a fixed translation and scaling on each block. Normalize their input vector to $`u=\gamma w`$ with $`\gamma=a\sqrt{\mathop{\mathrm{arctanh}}(b)/b}\le1`$; the inequality follows by integrating $`(1-z^2)^{-1}`$ on $`[0,b]`$. For independent fair signs let $`S_j=\sum_{i=0}^{j-1}\epsilon_i A^i u`$. Write $`Z`$ for an independent standard Gaussian vector and $`g`$ for its density. The one-step Gaussian density estimate and its positive iterates give
```math
      \mathop{\mathrm{density}}(S_j+A^j Z)\le e^{j(s-I(s))}g .
```
This estimate uses only the displayed rank-one identity. It applies on any chosen subset of expanding embeddings and to reversed words in the original powers. [One-coordinate Gaussian calculation](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#a-bound-on-the-largest-binary-word-fiber)

Write $`B`$ for the unit Euclidean ball in these coordinates. Since $`\Pr(\|Z\|\le2\sqrt r)\ge3/4`$, for every $`z`$ and $`R\ge0`$,
```math
 \Pr(S_j\in z+A^j R B)
 \le 2e^{-jI(s)}
       \left[C_0\!\left(1+\frac{R}{\sqrt r}\right)\right]^r .
```
Indeed the two events for $`S_j`$ and $`Z`$ separately imply membership of their smoothed sum in the translate of $`A^j(R+2\sqrt r)B`$. Integrate the density bound there. The determinant contributes $`e^{-js}`$ and $`(2\pi)^{-r/2}|B|\le (e/r)^{r/2}`$, by integrating the standard Gaussian on $`\sqrt r B`$.

Read a block from the highest power down, dividing by its highest power at the selected embeddings. All earlier signed words then contribute vectors in $`A^j\sqrt{m_j}B`$. Indeed the matrix with columns $`u,Au,\ldots,A^{m_j-1}u`$ has operator norm at most one by the Gramian identity. Choose a maximal set of centers in the support of $`S_j`$ whose closed translates of this tail ball are pairwise disjoint. The translates with radius $`2\sqrt{m_j}`$ cover the support. The probability bound therefore gives a choice of at least
```math
       \exp\!\left(j I(s)-Cr\log(2+j/\sqrt r)\right)
```
centers. Choose an actual word for each. If the highest differing block of two tuples lies above $`J`$, its disjoint translates distinguish the sums whatever choices were made in the earlier blocks. If it lies at or below $`J`$, the independent positions distinguish the sums. As $`\log(2+y/\sqrt r)/y`$ decreases for $`y>0`$, this proves (1). For a prime reduction $`\alpha\mapsto x`$, the same finite product remains injective whenever $`p>N^d e^{(N-1)H}`$ for $`N=t(t+1)/2`$; the norm of every nonzero signed difference at that width is smaller than $`p`$.

The same proof gives a longer initial range. Fix $`0<\kappa<1/4`$ and let $`J'`$ be maximal with $`J'(J'+1)/2\le\kappa d\log(1/H)/H`$. The finite-horizon theorem supplies the initial independent block alphabets at rate $`H`$, since $`Hd\to\infty`$. Every one of their binary words fits in the tail ball used for later blocks. Thus (1) also holds with $`J'`$ in place of $`J`$. In particular a projection with $`s=(1-o(1))H`$ suffices for the sharp first-order rate under the weaker bound
```math
 r\log(2+J'/\sqrt r)=o\!\left(\sqrt{dH\log(1/H)}\right).
```
[Finite-horizon theorem and sharp threshold in a repeating basis](the-finite-horizon-for-independent-binary-blocks-in-a-repeating-basis.md)

## An estimate using the individual directions of the past words

In the same coordinates put $`D_m=I-A^m(A^{\mathsf T})^m`$ and let its eigenvalues be $`\lambda_1,\ldots,\lambda_r`$. All differences of earlier words before applying $`A^j`$ lie in $`E=2\sqrt m\,D_m^{1/2} B`$, by the finite Gramian identity and $`\gamma\le1`$. A sharper loss in the logarithmic count for block $`j`$ is
```math
 \inf_{\tau>0}
   \left\{\frac{\tau}{2}+
     \frac12\sum_{i=1}^r\log^+\!\left(\frac{4m_j\lambda_i}{\tau}\right)\right\},
 \qquad \log^+x=\log\max(1,x).
```
In particular, a direction with zero eigenvalue makes no contribution.

For a positive matrix $`Q\succeq I`$, convolve the Gaussian density estimate with the centered Gaussian of covariance $`A^j(Q-I)(A^{\mathsf T})^j`$. Its supremum bound survives, including when the additional covariance is singular. Evaluate the convolution at $`z`$. The centered kernel for $`S_j\in z+A^j E`$ is at least its peak times $`\exp(-\sup_{y\in E}y^{\mathsf T}Q^{-1}y/2)`$. Thus the local probability is at most
```math
 e^{-jI(s)}\sqrt{\det Q}\,
             \exp\!\left(\tfrac12\sup_{y\in E}y^{\mathsf T}Q^{-1}y\right).
```
Choose the eigenvalues of $`Q`$ to be $`\max(1,4m_j\lambda_i/\tau)`$ in the eigenbasis of $`D_{m_j}`$. Greedily retain a center and discard its translate by $`A^j E`$ at each choice. The estimate bounds the discarded probability mass, giving the stated count and excluding all canceling differences.
