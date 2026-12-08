# Counting frequencies of small total loss from one binary collision

Let $`a_1,\ldots,a_n`$ be any list in a finite abelian group $`G`$. Let $`u=e^{-E}`$ be the probability that two independent fair binary subset sums of this list agree. On the character group with uniform probability write $`\chi(a_i)=e^{2\pi i\theta_i}`$, and put
```math
 F(\chi)=\prod_{i=1}^n\cos^2(\pi\theta_i),\qquad
 \ell(\chi)=-\ln F(\chi),\qquad Z(t)=\mathbb E_\chi F(\chi)^t.
```
Set the loss to infinity when the product vanishes. Orthogonality gives $`Z(1)=u`$. For integer $`t\ge1`$, $`Z(t)`$ is the collision probability for the sum of $`t`$ independent copies of the original word on the same sites. With an absolute constant $`C`$, for all real $`t\ge1`$ and $`s>0`$ one has
```math
 -\ln Z(t)\le C E\ln(2t),\qquad
 -\ln\Pr_\chi\{\ell(\chi)\le s\}
       \le C E\ln(2+E/s).                                             \tag{1}
```
The bounds depend on the collision of a single word. They allow repetitions in the list, arbitrary word length and arbitrary group exponent. The logarithmic factors are necessary even for cyclic groups of prime order.

## Combining copies at successive powers of two

We use the following fixed-arc estimate. For any binary list with Fourier product $`J`$, the uniform mean of $`J`$ on the event that all centered phases have absolute value at most $`1/5`$, with the indicator included in the mean, is at least $`(\mathbb E J)^K`$ for an absolute $`K`$. The cited proof uses the Walsh transform on the input cube, a compactly supported positive definite test on the circle, and character orthogonality. For finite abelian $`G`$ the same proof applies by averaging each character at a group element over $`\widehat G`$. These are the only group-specific integrals in that proof. [Fixed-arc inequality (1) and its proof](how-much-fair-binary-collision-mass-stays-away-from-the-fourier-zeros.md#a-compactly-supported-fourier-test)

Use the expanded list with entries $`2^j a_i`$, $`0\le j<k`$, for the least $`k\ge1`$ such that $`(4^k-1)/3\ge t`$. Its Fourier product is $`J(\chi)=\prod_{j=0}^{k-1}F(\chi^{2^j})`$. If the two words agree separately in each of the $`k`$ original independent lists, the expanded sums agree. Consequently $`\mathbb E J\ge u^k`$, even when doubling on the group has a kernel.

On the fixed-arc event for the expanded list, each centered phase doubles as a real number at every step. Indeed twice a number in $`[-1/5,1/5]`$ already lies in the centered interval. The identity $`2\cos^2 v-1\le\cos^4 v`$ and nonnegativity of $`\cos(2v)`$ for $`|v|\le\pi/5`$ give
```math
 J(\chi)\le F(\chi)^{1+4+\cdots+4^{k-1}}\le F(\chi)^t .
```
Averaging on this event gives $`Z(t)\ge u^{Kk}`$. This proves the first bound since $`k\ll\ln(2t)`$.

If the list has any nonzero step then $`E\ge\ln2`$, by conditioning on the other steps. Otherwise (1) is immediate. We have $`Z(t)\le\Pr(\ell\le s)+e^{-ts}`$. Put $`v=E/s`$ and take $`t=A(1+v)\ln(2+v)`$, with a sufficiently large absolute $`A`$. Then $`t\ge1`$, $`\ln(2t)\ll_A\ln(2+v)`$, and $`ts\ge C E\ln(2t)+\ln2`$, with $`C`$ the constant in the first inequality of (1). Subtracting the tail proves the second inequality.

## What a slow prime multiplier must carry

Take $`G=\mathbb F_p`$, $`n=\lceil\log_2p\rceil`$, $`a_i=x^{i-1}`$ and $`Q=\ln p`$. Suppose that $`x`$ has order above $`\sqrt p`$ and that along a sequence $`E=o(Q)`$. For any $`L\to\infty`$ with $`EL=o(Q)`$, (1) gives
```math
 \#\{h\ne0:\ell(h)\le E e^{-L}\}
        \ge p\exp[-C E(1+L)]-1=p^{1-o(1)} .                           \tag{2}
```
For instance $`L=\sqrt{Q/E}`$ gives a deficit of at most $`O(\sqrt{EQ})`$ in the logarithm of the count. For each fixed $`\lambda>0`$ the finite-source edge theorem shows that every nonzero channel eventually has $`\ell(h)>p^{-2\lambda}`$ on this same sequence. Thus the interval $`(p^{-2\lambda},E e^{-L}]`$ itself must contain $`p^{1-o(1)}`$ frequencies. Its upper endpoint is small relative to $`E`$ and can still grow in absolute terms. A uniform power saving for the total collision at the original width remains open. [Fixed polynomial-width edge and original binary growth](the-sharp-outer-edge-of-binary-affine-transmission.md#what-the-edge-determines-about-the-original-binary-word)

## Every nonzero residue is a product of two frequencies in the band

Under the hypotheses of (2), fix $`\lambda>0`$, set $`s=Ee^{-L}`$ and take $`t=\lceil e^{2L}\rceil`$. For all sufficiently large primes, **each** $`y\in\mathbb F_p^\times`$ has at least $`(p-1)e^{-8CEL}/2=p^{1-o(1)}`$ ordered representations $`hh'=y`$ with both losses in $`(p^{-2\lambda},s]`$. Here $`C\ge1`$ is any absolute constant valid in the first inequality of (1).

Indeed $`F(h)^t=\sum_v c_v e^{2\pi i v h/p}`$ with $`c_v\ge0`$, $`\sum_v c_v=1`$ and $`c_0=Z(t)`$, since the integer power is the Fourier transform of a sum of independent word differences. In the mean of $`F(h)^t F(y/h)^t`$ over $`h\ne0`$, the pair of zero indices contributes $`Z(t)^2`$. Each unnormalized character sum with just one nonzero index equals $`-1`$. With both indices nonzero, Weil's Kloosterman bound gives absolute value at most $`2\sqrt p`$, uniformly in $`y`$. Outside the two upper loss cutoffs the product weight is at most $`e^{-ts}`$, since one factor already has that bound. Thus the fraction of ordered representations satisfying both upper cutoffs is at least
```math
 Z(t)^2-\frac{2\sqrt p}{p-1}-e^{-ts}.                                  \tag{3}
```
For $`L\ge1`$, (1) gives $`Z(t)^2\ge e^{-8CEL}`$, and $`ts\ge E e^L`$. Since $`E\ge\ln2`$, $`L\to\infty`$ and $`EL=o(\ln p)`$, the two errors together are eventually at most half this lower bound. The edge exclusion following (2) gives the lower cutoff for both factors. [Weil's Kloosterman bound and the two-frequency expansion](multiplicative-windows-and-products-of-small-prime-cycle-frequencies.md#which-residues-can-two-small-modes-represent)

The same band occupies at least $`|I|e^{-4CEL}/2`$ positions in every multiplicative interval $`I=\{w g^j:0\le j<m\}`$ with $`w,g\ne0`$ and $`p^\delta\le m\le\mathop{\mathrm{ord}}_p(g)`$, for each fixed $`0<\delta<1`$. The additive character means on such an interval are $`O_\delta(p^{-c(\delta)})`$ at nonzero indices with $`c(\delta)>0`$. Expanding the single factor $`F^t`$ gives a mean at least $`Z(t)-O_\delta(p^{-c(\delta)})`$ and removing losses above $`s`$ costs at most $`e^{-ts}`$. [Character means on multiplicative windows](multiplicative-windows-and-products-of-small-prime-cycle-frequencies.md#heat-averages-on-multiplicative-windows)

## The cost in the two parameters

Let $`t,d`$ be positive integers, $`B=2t+1`$, and take the $`d`$ steps $`1,B,\ldots,B^{d-1}`$ modulo any prime $`p>2t B^d`$. For an equality between sums of $`t`$ words all signed coefficients lie between $`-t`$ and $`t`$. No wrap is possible, and reduction at the lowest nonzero base-$`B`$ digit excludes every nontrivial relation. Independence of the $`d`$ coordinates gives the exact values
```math
 u=2^{-d},\qquad Z(t)=\left(4^{-t}\binom{2t}{t}\right)^d.
```
In particular $`-\ln Z(t)=(d/2)\ln t+O(d)`$. For $`d/s\to\infty`$ choose $`t=\lceil d/(2s)\rceil`$ in this construction. Then $`\Pr(\ell\le s)\le e^{ts} Z(t)`$ gives $`-\ln\Pr(\ell\le s)\ge(d/2)\ln(d/s)-O(d)`$. Thus the order in both inequalities of (1) is sharp for general lists. The example selects the prime after the list length and repetition count. Its conclusion concerns the general estimate, while (2) uses the geometric list at its prescribed logarithmic width.
