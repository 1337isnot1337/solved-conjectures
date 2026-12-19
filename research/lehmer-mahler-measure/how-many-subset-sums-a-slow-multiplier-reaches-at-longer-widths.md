# How many subset sums a slow multiplier reaches at longer widths

Let $`S_m(y)`$ be the ordinary binary subset sums of the first $`m`$ powers of $`y\in\mathbb F_p^\times`$, starting at one. Let $`c_n(y)`$ be the probability that two independent fair words of length $`n=\lfloor\log_2p\rfloor`$ have the same endpoint. Consider any sequence on which $`\mathop{\mathrm{ord}}_p(y)>p^{1/3}`$ and $`-\ln c_n(y)=o(\ln p)`$. This includes every sequence with $`|S_n(y)|=p^{o(1)}`$, by Cauchy–Schwarz.

On a single density-one set of primes, each such multiplier for sufficiently large $`p`$ has an algebraic lift $`\alpha`$, a nontorsion unit whose minimal polynomial vanishes at $`y`$ modulo $`p`$. Write $`H=\ln M(\alpha)`$. Along the sequence $`H\to0`$. At width
```math
 m=\left\lceil\frac{\ln p}{H}\right\rceil
 =O\left(n\left(\frac{\ln n}{\ln\ln n}\right)^3\right)
```
one can select positions, no two consecutive, on which independent fair bits give an endpoint collision probability at most $`p^{-1+o(1)}`$. Thus the subset sums at those positions reach at least $`p^{1-o(1)}`$ different residues. The positions come from a translate of an explicit periodic pattern for the lift. The same residues, up to an invertible affine map, occur with the two prescribed histograms on $`3m+3`$ original sites by taking $`r=m+1`$. The longer width may exceed the width in the Lehmer criterion by an unbounded factor. [The prescribed histograms](counting-subset-sums-with-two-prescribed-histograms.md)

## One list of polynomial factors for each collision scale

Use a dyad $`X\le p\lt 2X`$ with $`X=2^n`$. For each integer $`0\le j<n`$, call a pair $`(p,y)`$ eligible for this list when $`c_n(y)\ge 2^{-j}`$. The shorter width $`l=j+1`$ satisfies $`c_l(y)\ge c_n(y)`$, since convolving with additional digits contracts the squared Euclidean norm of the mass function. The difference of two independent fair word polynomials at width $`l`$ is identically zero with probability $`2^{-l}`$. With probability at least $`2^{-j-1}`$ it is nonzero and vanishes at a given eligible pair.

Sample $`\lceil 10\cdot 2^j\ln(2X)\rceil`$ independent differences. The probability of missing even one eligible pair in the dyad is less than one by a union bound over at most $`4X^2`$ pairs. Fix one successful list for each $`j`$. Remove zero differences, strip powers of $`T`$, normalize the leading sign and take the nonconstant monic irreducible factors. Each is a unit polynomial of degree $`d\le j`$. Its Mahler measure is at most $`\sqrt{j+1}`$ by multiplicativity and the mean-square bound for the signed word. There are $`O(2^j n^2)`$ factors on list $`j`$. Every eligible pair is a root of a factor on its list.

## Bounding extra collisions after reduction

For each listed factor $`P`$, choose a root $`\alpha`$. For each $`1\le m\le n^2`$ fix a probability law on the binary polynomials of width $`m`$. It may depend on $`P,m`$ and on the dyad, and must be chosen before testing individual reductions. Write $`C_\alpha,C_y`$ for the corresponding collision probabilities. At each root $`y`$ of $`P`$ modulo $`p`$, we have $`C_y\ge C_\alpha`$ by reduction.

Take two independent draws. If their difference $`G`$ has $`G(\alpha)\ne0`$, a new collision can occur only at a prime dividing the nonzero resultant. The product over the conjugates gives
```math
 \ln |\mathop{\mathrm{Res}}(P,G)|
 \le d\ln m+(m-1)\ln M(P).
```
Each prime in the dyad accounts for at least $`\ln X`$ in the logarithm and affords at most $`d`$ possible roots. Consequently the sum of $`C_y-C_\alpha`$ over all pairs $`(p,y)`$ with $`P(y)=0`$ in this dyad is $`O(n^3)`$, uniformly in the law, by averaging over the two draws. Pairs already equal at $`\alpha`$ make zero contribution to the excess.

Sum the excesses over factors on list $`j`$, widths through $`n^2`$, and $`j<n`$, with weight $`2^{-j}`$. The total is $`O(n^8)`$. This also holds for any fixed number of preassigned laws at each factor and width. Remove the primes whose individual total exceeds $`n^{10}/X`$. At most $`O(X/n^2)`$ primes are removed per dyad, a set of relative density zero among primes after summing dyads. Nonnegativity then gives the simultaneous bound for each individual list, factor, width and preassigned law at each remaining prime:
```math
 0\le C_y-C_\alpha\le 2^j n^{10}/X .
```
For a sequence as in the statement choose $`j=\lceil-\log_2 c_n(y)\rceil=o(n)`$, so the error is $`O(n^{10}/(p c_n(y)))=p^{-1+o(1)}`$. A cyclotomic factor of conductor $`a`$ would force the order of $`y`$ to divide $`a\le2d^2`$, since $`\varphi(a)^2\ge a/2`$. This excludes all cyclotomic factors at the required order. The same exceptional set works for every sequence considered here.

## Choosing separated positions for every lift

Use the finite binary atom bound for a unit of log Mahler measure $`u>0`$. At width $`b`$ each endpoint has probability at most $`\exp[-bI(u)]`$ under fair bits, where
```math
 I(u)=v\mathop{\mathrm{arctanh}}(v)-u,\qquad v=\sqrt{1-e^{-2u}}.
```
The function is increasing, positive for $`u>0`$, and $`I(u)=u+O(u^2)`$ near zero. Collision probability is bounded by the largest atom. Applying the transfer to fair words at width $`n`$ yields $`c_n(\alpha)\ge c_n(y)-p^{-1+o(1)}=p^{-o(1)}`$, hence $`H\to0`$. [Finite binary atom estimate and proof](https://github.com/sashakolpakov/solved-conjectures/blob/9234c3d64588882fc69b77c79579e583a1ebf51a/research/lehmer-mahler-measure/the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#a-bound-on-the-largest-binary-word-fiber)

Write $`K=\mathbb Q(\alpha)`$. There exists $`k=3e`$ with $`e=[K:\mathbb Q(\alpha^k)]`$. Start at $`k_0=3`$ and put $`k_{i+1}=3[K:\mathbb Q(\alpha^{k_i})]`$. Each term divides the next, first by definition and then by the tower law for the nested power fields. Since $`k_i\le3d`$, the sequence stabilizes. Write $`\beta=\alpha^k`$ and $`L=\mathbb Q(\beta)`$. Counting the conjugates of $`\beta`$ with their multiplicities gives $`\ln M(\beta)=kH/e=3H`$.

We choose $`e`$ residues modulo $`k`$ whose powers of $`\alpha`$ form a basis of $`K`$ over $`L`$ and whose periodic repetitions never touch. If $`L(\alpha^2)=K`$, use $`0,2,\ldots,2e-2`$. Otherwise $`[K:L(\alpha^2)]=2`$ and $`e`$ is even. Use
```math
 0,2,\ldots,e-2,\qquad e+1,e+3,\ldots,2e-1 .
```
The first group gives a basis for $`L(\alpha^2)`$. The second multiplies that basis by $`\alpha^{e+1}`$ and spans its complementary space $`\alpha L(\alpha^2)`$. Both choices leave a gap at the period boundary. Translating the pattern preserves linear independence, since it multiplies all powers by a common power of $`\alpha`$ and rescales wrapped residues by powers of $`\beta`$ in $`L`$.

At width $`m`$, pick a translate with at least $`m/3`$ selected sites, which exists by averaging. Give these bits independent fair values and fix the others to zero. Within each residue class the sums are a scalar times ordinary sums at $`\beta`$ on consecutive powers. Linear independence over $`L`$ lets the endpoint recover the sum in each class. Thus the largest atom of the joint endpoint is at most $`\exp[-m I(3H)/3]`$. This probability law can be fixed for each factor and width before reduction. Applying the transfer with this law and the fair-word law proves
```math
 C_y\le \exp[-m I(3H)/3]+O\left(\frac{n^{10}}{p c_n(y)}\right)
 \qquad (1\le m\le n^2).
```
At $`m=\lceil\ln p/H\rceil`$ both terms are at most $`p^{-1+o(1)}`$. This width is in range because $`d\le n`$ and Dobrowolski's bound gives $`H\gg(\ln\ln n/\ln n)^3`$ for these nontorsion units, with bounded degrees covered by a constant. Cauchy–Schwarz yields the claimed support. The conclusion controls the logarithm of the number of residues. A positive proportion of the field or a fixed positive exponential rate at the original width would require a stronger estimate. [Dobrowolski's lower bound](https://doi.org/10.4064/aa-34-4-391-401)
