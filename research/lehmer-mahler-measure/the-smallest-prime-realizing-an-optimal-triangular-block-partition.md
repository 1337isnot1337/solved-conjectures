# The smallest prime realizing an optimal triangular block partition

Put $`n=t^2`$ and $`D=4^t-1`$. At a prime-field mark $`x`$, take the $`2t^3`$ binary entries $`2^j x^i`$ for $`0\le i<n`$ and $`0\le j<2t`$, ordered first by $`i`$ and then by $`j`$. The **word partition** identifies two binary words when their sums agree. Let $`B(\Pi)`$ be the number of classes of a partition $`\Pi`$. Equivalently these classes are the values of length-$`n`$ words with digits $`0,\ldots,D`$.

Cut the ordered entries into $`t`$ consecutive blocks, allowing the cut positions to vary. The rate is the largest $`c`$ for which the blocks admit alphabets of at least $`e^{cj}`$ subset sums in block $`j`$, with distinct outputs for every tuple. Both the block alphabets and all collisions among their tuples can be read from the full word partition. Write $`\mu_t`$ for the minimum rate over primes $`p>2^{4t^3}`$ and marks with $`\mathop{\mathrm{ord}}_p(x)>2t^2`$. Let $`\mathcal P_t`$ be the nonempty finite set of word partitions attaining this minimum. [Adaptive block theorem and degree estimate (5)](independent-triangular-blocks-in-one-prime-field-subset-sum-list.md#slow-and-fast-marks)

For $`\Pi\in\mathcal P_t`$ let $`p_{\min}(\Pi)`$ be the least prime having a mark of order greater than $`2t^2`$ whose **entire word partition equals $`\Pi`$**. In this second minimization the prime may lie below $`2^{4t^3}`$. Write $`H_*`$ for the infimum of logarithmic Mahler measure over nontorsion algebraic units. Then
```math
 \lim_{t\to\infty}\ \max_{\Pi\in\mathcal P_t}
       \left|\frac{\log p_{\min}(\Pi)}{t^2}-H_*\right|=0.               \tag{1}
```
For any fixed $`\kappa>H_*`$ and all sufficiently large $`t`$, each minimizing partition is realized somewhere in the same interval $`(e^{\kappa t^2},2e^{\kappa t^2}]`$. The witnessing prime can depend on the partition. A small prime at which extra collisions merely reduce the rate does not witness that partition.

## Which sources can minimize

The adaptive block theorem gives $`\mu_t\to2H_*`$. Marks with $`B(\Pi)\ge2^n`$ have rate at least $`\log2-O(1/t)`$, whereas the plastic unit has measure below $`\sqrt2`$. Hence every minimizer has $`B(\Pi)<2^n`$ for large $`t`$. In the original prime range the complete partition of every such mark lifts to an algebraic unit $`\alpha`$ of degree $`d<t/2`$ with $`H=\log M(\alpha)<\log2`$. Its minimal polynomial $`P`$ has coefficient sum $`R=\sum_i|P_i|\le 2^dt`$. The order condition makes $`\alpha`$ nontorsion. Estimate (5) of the adaptive theorem gives, with an absolute error,
```math
        2(H-H_*)+2\log(4/3)\,\frac dt
                  \le \mu_t-2H_*+O(1/t).
```
Both terms on the left are nonnegative. Thus $`H=H_*+o(1)`$ and $`d=o(t)`$ uniformly over all minimizing partitions, including ties. This degree conclusion uses the freedom to stop the blocks at different positions.

## Realizing the complete partition

In fact take any partition with $`B=B(\Pi)<2^n`$ in the original prime and order range. For its source above put
```math
             E=(n-1)H+d\log(nD).
```
Each nonzero native value $`F(\alpha)`$ of a difference between two digit words has nonzero integral norm of absolute value at most $`e^E`$. Indeed at each conjugate its modulus is at most $`nD\max(1,|\sigma\alpha|^{n-1})`$. Any prime $`p>e^E`$ with a degree-one prime ideal in $`K=\mathbb Q(\alpha)`$ therefore gives a linear reduction preserving every digit-word equality in both directions.

For clarity, one can find an order-admissible degree-one reduction in $`(Y,2Y]`$ whenever $`Y\ge e^E`$, for all sufficiently large $`t`$. The discriminant bound gives $`\log|\Delta_K|\le d\log d+(2d-2)H`$, while $`\log Y\ge d\log D\gg dt`$. Apply the prime-ideal theorem of Thorner and Zaman to the trivial relative extension $`K/K`$. Its relative error is $`o(1)`$ uniformly, since $`\log Y/\log(|\Delta_K|d^d)\to\infty`$. The main term at $`Y`$ is $`\mathop{\mathrm{Li}}(Y)`$, with $`\mathop{\mathrm{Li}}(Y^\beta)`$ subtracted if the Dedekind zeta function has an exceptional real zero $`\beta`$. In that case the derivative of the main term is $`(1-y^{\beta-1})/\log y`$. Its increment on $`(Y,2Y]`$ is comparable to $`(Y/\log Y)\min(1,(1-\beta)\log Y)`$, and each endpoint main term is at most a constant times this increment. Thus subtracting the estimates preserves the relative error. Their bound (1.4) gives $`1-\beta\ge\exp(-O(d\log(2d)))`$. The dyad consequently contains at least $`(Y/\log Y)\exp(-O(d\log(2d)))`$ prime ideals. [Thorner–Zaman, Theorem 1.1 and bound (1.4)](https://arxiv.org/pdf/1803.02823)

At most $`O(d\sqrt Y)`$ of these ideals have residue degree greater than one. Each rational prime accounts for at most $`d`$ of the others. To enforce the order condition also discard primes dividing the nonzero integer $`\prod_{j=1}^{2t^2}|N_{K/\mathbb Q}(\alpha^j-1)|`$. Its logarithm is $`O(dt^2+t^4)`$ because each factor is at most $`2^d e^{jH}`$. These deletions leave a prime: $`\log Y\gg dt`$, $`d<t/2`$, and $`t/\log(2d)\to\infty`$.

Taking $`Y=e^E`$ gives a quantitative bound on the least witness even for a nonminimizing slow partition:
```math
       B\le p_{\min}(\Pi)\le 2e^E
          \le 2(Cn)^d B,\qquad
       1\le\frac{\log p_{\min}(\Pi)}{\log B}
          \le 1+O\!\left(\frac{\log(2t)}t\right).                       \tag{2}
```
Here the notation $`p_{\min}(\Pi)`$ uses the same least-witness definition. The lower bound counts the distinct residue classes. For the upper bound use $`B\ge (D-R-2)^d e^{(n-d)H}`$ and $`R/D=o(1)`$ uniformly. Also $`B\ge(D+1)^d`$ by independence of the first $`d`$ powers. [Finite digit-volume bound (V)](independent-triangular-blocks-in-one-prime-field-subset-sum-list.md#volume-bounds-for-the-finite-digit-support)

For minimizing partitions, $`E/t^2=H_*+o(1)`$ by the degree estimate. Thus $`Y=e^{\kappa t^2}`$ is admissible in the prime-ideal argument for each fixed $`\kappa>H_*`$. Finally any witness contains an injective product of at least $`\exp(\mu_t t(t+1)/2)`$ residues. This proves the matching lower bound in (1), also when $`H_*=0`$.
