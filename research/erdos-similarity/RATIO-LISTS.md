# A second way to count placements in the two-summand problem

[Campaign and claim](https://github.com/1337isnot1337/solved-conjectures/issues/532#issuecomment-7717784595) · [ProofAtlas 500](https://www.proofatlas.ai/open-problems/#problem-erd-s-similarity-conjecture) · [First proof](SUMSETS.md) · [Source audit](AUDIT.md)

**Research extension, 14 December 2026.** The cost of locating rows in the [published theorem](https://github.com/1337isnot1337/solved-conjectures/blob/68de898c8/results/erdos-120-similarity/SUMSETS.md) depends on the absolute span of their scales. This note gives a different sufficient condition involving only the number of different ratios. The conjecture for all infinite sets remains open.

## Statement

Suppose that $`X`$ contains translates of configurations
```math
a_1 > a_2 > \cdots > a_m > 0,\qquad a_{i+1}\le a_i/2,
```
for unbounded $`m`$. The translation may vary with the configuration. Put
```math
d=\#\{a_i/a_j:1\le i,j\le m\},\qquad n=m+d.
```
Suppose along these configurations
```math
 n\log(2+m^2/n)=o(m^2/\log m).
```
Then for every infinite real set $`Y`$ and every $`\eta>0`$, some compact subset of $`[0,1]`$ of measure greater than $`1-\eta`$ avoids every nonconstant affine image of both $`X+Y`$ and $`X-Y`$.

For instance $`d\le m^{2-\epsilon}`$ for any fixed $`\epsilon>0`$ suffices. In particular one may take arbitrary finite geometric progressions of unbounded length with ratios in $`(0,1/2]`$ varying from block to block. These have $`d=2m-1`$. There is no lower bound on the ratios.

## The list count

Normalize by $`a_1`$, giving $`u_i=a_i/a_1`$. Give each $`w\in[0,3]`$ the label
```math
 C(w)_j=\left\lfloor 16\left\{\frac{w}{4u_j}\right\}\right\rfloor,
 \qquad j=1,\ldots,m,
```
where braces denote fractional part. For $`z\in[0,1]`$ and $`s\in[1,2]`$, the list
```math
 (C(z+s u_i))_{1\le i\le m}
```
has distinct labels. For $`i\lt l`$ the two phases in coordinate $`i`$ differ by $`s(1-u_l/u_i)/4\in[1/8,1/2]`$, too far apart for a common arc of length $`1/16`$.

There are at most $`(32e m^2/n)^n`$ lists. To see this, allow independent variables $`Z_j\in[0,1)`$ for the fractional parts of $`z/(4u_j)`$, and $`T_r\in[0,1)`$ for the fractional parts of $`sr/4`$ for the distinct ratios $`r`$. Each entry is read from the sum $`Z_j+T_{u_i/u_j}`$ by taking its multiple by 16, rounding down and reducing modulo 16. It suffices to know the sides of the at most $`32m^2`$ hyperplanes
```math
Z_j+T_{u_i/u_j}=h/16,\qquad 0\le h\le31.
```
Every list occurs off the hyperplanes in this enlarged parameter space. Increase all $`Z_j`$ by the same sufficiently small positive amount. This keeps every variable below one and every floor unchanged, including those attained at equality.

In dimension $`n`$, at most $`H`$ hyperplanes cut space into at most $`\sum_{j=0}^n\binom Hj`$ regions. Indeed each new hyperplane splits at most as many regions as the previous ones cut out on it. Repeated hyperplanes add no regions. This gives the binomial recurrence with the zero-dimensional and empty cases both equal to one. For $`H=32m^2`$, multiply the sum by $`(n/H)^n`$, bound the result by $`(1+n/H)^H\le e^n`$, and divide back. This proves the count.

## Assigning holes and paying for the boundaries

Use $`L,B,\rho,k,Q`$ from the [random frequency proof](SUMSETS.md). For clarity $`B=16L`$, $`\rho=1/(32L)`$, $`k=\lfloor m/(8B\log m)\rfloor`$ and $`Q=2LBk`$. Fix $`L\ge8`$ and take $`m`$ sufficiently large. It suffices to consider bounded $`Y`$. Partition $`[0,3]`$ at every change of any label coordinate. There are finitely many pieces, say $`J`$, however small the last offset is. Take each nonsingleton piece closed on the left and open on the right, and always include the final singleton. Choose $`\delta>0`$ with $`2J\delta\le1`$ and enlarge each piece to its open $`\delta`$-neighborhood. The sum of the lengths is at most four.

Choose $`y_0,\sigma,b_1,\ldots,b_k`$ as in the first proof with
```math
y_0+\sigma a_1 b_i\in Y,\qquad
0\lt b_{i+1}\le\rho b_i,\qquad
2b_1\lt\delta,\qquad 2JB b_1\lt 1.
```
This is possible because $`J`$ was fixed first. Give each **distinct label** an independent draw $`\lambda`$ of the random frequency, using the same draw on all pieces with that label. On each enlarged piece take the open portion with $`\|\lambda w\|\lt 3/L`$, and repeat the union with period one. The cost in one period is at most
```math
 (4+2JB b_1)\frac{6}{L}\le\frac{30}{L}
```
since each piece pays for at most two extra periods and $`1/\lambda\le B b_1`$.

For every list and every representative of the phase matrix of the $`b_i`$, require a good draw at some label of the list. The failure probability is at most
```math
 (32e m^2/n)^n Q^{k^2} L^m e^{-mk/B}.
```
It tends to zero by the displayed hypothesis and the estimates of the first proof. The list requires no rounding of $`z,s`$. Only the phase matrix uses a representative. The good label gives a row whose phases are $`2/L`$-dense at the actual dilation, and all its tested points lie in the enlarged piece since $`2b_1\lt\delta`$. Thus the periodic open set hits a point in that row for every translation. Rescale by $`a_1`$ and the left endpoint of the dilation interval. Average the translation, reflect, and sum costs exactly as in [Removing all copies](SUMSETS.md#removing-all-copies). This proves the statement.

## Separation from the earlier hypothesis

Take $`X=\{2^{-e_i}:i\ge1\}`$ where $`e_1=1`$. In consecutive runs of lengths $`r=1,2,3,\ldots`$, give the increments $`e_{i+1}-e_i`$ the constant value $`(r+1)^4`$. Each run gives a geometric block of length $`r+1`$, but every increment is at least $`i^2`$ since $`i\le r(r+1)/2`$. Any $`m`$ selected points, with indices $`i_1\lt\cdots\lt i_m`$, have diameter at least $`2^{-e_{i_1}-1}`$ and minimum gap at most $`2^{-e_{i_{m-1}}}`$. Consequently their log diameter-to-gap ratio is at least
```math
  \left(\sum_{j=1}^{m-2}j^2-1\right)\log 2.
```
Thus no choice of blocks in this $`X`$ satisfies the first theorem's hypothesis.

## Scope and checks

This is a further step in the same campaign. The [bounded audit](AUDIT.md) covers the parent question, the two-summand paper and the earlier gap criteria. I additionally searched for variable ratios, finite geometric blocks and ratio sets. The fixed-ratio infinite geometric result does not directly apply to the example above. The example compares sufficient hypotheses on $`X`$, with no assertion about all other possible descriptions of a particular sumset. I checked the half-open boundary convention, normalization, independence across distinct labels and the order of choosing the tiny offsets. [Rational examples](check_lists.py) check the modular encoding and the run construction. No independent review or Lean. For unrelated ratios one can have $`d`$ of order $`m^2`$, which still defeats this estimate.
