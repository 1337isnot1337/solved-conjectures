# Reading a sum across a change of scale

This is part of the [infinite construction](README.md). A stage starts at level $`h`$, lasts $`W`$ levels and has $`K=2^W`$. Its lower positions occupy a modulus $`U^2`$. Set $`A=2^h/U`$, which can be real. Write
```math
 I_n=[4^n,3\cdot 4^n/2)\cap\mathbb Z,\qquad
 Q_A(w,x)=\lfloor A^2\rfloor w+a x+c_w,\qquad
 w\in I_n,\quad 0\le n\lt W,\quad 0\le x\lt\lfloor A/100\rfloor .
```
The step $`a`$ is an integer in $`[A,2A]`$. The integer shifts $`0\le c_w\lt A^2/100`$ are the same for all $`x`$. The step and shifts depend on the principal label of the summand.

For the next stage let the new modulus be $`U^2 F^2`$ and put $`B=AK/F`$. Normally $`F=1`$. When a new position is inserted, $`F=2p`$ for a fixed prime $`p`$, possibly very large. At that transition, after removing the old lower positions the observed integer is
```math
 Q_A(w,x)+r+F^2 Q_B(w',y) .
```
Here the next step is denoted by $`b`$ and $`Q_B`$ uses the next stage's shifts. For fixed next label, $`r`$ belongs to a set $`S\subset[0,F^2/2)`$ of integers. Take $`S=\{0\}`$ when $`F=1`$. Otherwise $`S`$ is a line in the plane over $`\mathbb F_p`$ packed by $`(u,v)\mapsto u+2pv`$, with least nonnegative representatives. For $`D=S-S`$,
```math
 |D|\le4p,\qquad |D-D|\le16p .
```
Indeed, modulo $`p`$ the vector differences stay on a single line, with at most two lifts per component in the first difference and four in the second. We need no prior knowledge of the line parameter $`r`$.

We use widths $`W`$ tending to infinity and at most $`O(W)`$ principal labels on either side of any one transition. Each insertion is isolated by ordinary transitions. With the finite parameters fixed, $`A`$ can be made arbitrarily large before an insertion by repeating ordinary stages. We prove the following assertions.

* The steps can be chosen pairwise coprime in each stage, with special care at insertions.
* Apart from the earlier half of the old stage, for each pair of principal labels the old summand can send one number $`\tau(w,x)\in[1/4,1/2]`$ to accuracy $`10^{-10}2^{-n}`$. This suffices to recover $`w,x,r,w',y`$ from the observed integer. The number sent depends on the two labels but only on the old summand's data. The shifts $`c_w`$ are fixed independently of the partner.

The first half is omitted only in counting pairs across the transition. Inside its own stage every level is used.

## Choosing steps

Put $`Q=F^2 b`$, so $`AKF\le Q\le2AKF`$. Require $`(a,Q)=1`$ and
```math
 \|a^{-1} d\|_Q\gt 2A\quad(0\ne d\in D-D),
```
where $`\|\cdot\|_Q`$ denotes distance to $`Q\mathbb Z`$, and the inverse is taken modulo $`Q`$. Ordinary transitions need only coprimality. Use distinct primes in the indicated step interval for ordinary stages except for the stage just before an insertion. The prime number theorem supplies as many as needed. If both adjacent steps are primes, their intervals for an ordinary transition are disjoint.

At an insertion choose the following stage's steps $`b`$ first, distinct primes in $`[B,2B]`$. Let $`L`$ be a fixed multiple of $`F^2`$ and of all positive integers at most the number of old labels. Number those labels by consecutive integers $`i`$ starting at 1. Take
```math
 a_i=1+L(z+i)
```
with the same integer $`z`$ for all labels, chosen in the interval that puts every step in $`[A,2A]`$. These steps are pairwise coprime. The admissible interval for $`z`$ has length asymptotic to $`A/L`$. For a prime step immediately preceding this stage, exclude the residue classes making any $`a_i`$ divisible by that prime. For each $`b`$ do the same. These exclusions cost a proportion tending to zero, since the preceding steps can be chosen of order $`A/2^{W_{\rm prev}}`$ with the preceding width fixed. The schedule uses at least two ordinary stages between insertions.

For fixed $`F,K,L,i`$ and as $`A\to\infty`$, the fractions $`(a_i^{-1}\bmod Q)/Q`$ are uniformly distributed on the unit circle as $`z`$ runs over this interval. This is uniform in the allowed primes $`b`$. To see it, write the inverse as $`1+F^2 t`$, with $`0\le t\lt b`$. Then
```math
 t\equiv \frac{(1+L(z+i))^{-1}-1}{F^2}\pmod b .
```
This is an invertible affine change of the input to inversion followed by another invertible affine change of the output, over $`\mathbb F_b`$. The interval length divided by $`b`$ is bounded above and below by positive constants for these fixed parameters. The elementary estimate below proves the assertion.

For each nonzero $`d`$ the limiting probability of a violation is at most $`4/(KF)`$, by multiplying the circle coordinate by the fixed integer $`d`$. Thus the cost for each pair of labels is at most $`32/K+o(1)`$. The number of label pairs is $`O(W^2)`$. For all sufficiently large initial widths and then sufficiently late insertions the union bound gives a simultaneous choice. The threshold in $`A`$ need not be uniform in $`F`$. The step after an insertion is prime, so its ordinary transition to the next prime stage needs no extra condition. One can fix all prime steps first.

### The equidistribution estimate

Here is the elementary fourth-moment argument for the classical Kloosterman bound with exponent $`3/4`$, which suffices. For a prime $`b`$ write $`e_b(x)=\exp(2\pi\mathrm i x/b)`$ and
```math
 S(u,v)=\sum_{x\in\mathbb F_b^\times}e_b(ux+v/x).
```
The sum of $`|S(u,v)|^4`$ over $`u,v`$ is $`b^2`$ times the number of quadruples of nonzero elements with equal pair sums and equal pair sums of inverses. For a nonzero pair sum the product is determined as well, giving at most two ordered possibilities for the second pair. A zero pair sum contributes at most $`(b-1)^2`$ quadruples. The moment is therefore at most $`3b^4`$. For $`uv\ne0`$ the same sum occurs at $`b-1`$ parameter pairs by scaling, so it is $`O(b^{3/4})`$. With just one nonzero frequency the sum is $`-1`$.

Consequently the graph of inversion, normalized to the unit square after any two invertible affine coordinate changes, is uniformly distributed. Indeed every fixed nonconstant Fourier monomial has average tending uniformly to zero. Approximation by trigonometric polynomials gives the assertion for continuous functions, then for rectangles by upper and lower continuous approximations. A fixed fine grid gives uniformity in the rectangle endpoints. Intersect with the given interval in the first variable, splitting off complete periods if needed. Its relative length is bounded below, so the second variable is still uniformly distributed. The additional $`1/Q`$ in the inverse fraction tends to zero.

## Choosing shifts and separating the old inputs

The top word $`w'`$ of the new stage is obtained by division by $`F^2\lfloor B^2\rfloor`$ and rounding down. The old word is below $`3K^2/8`$, the non-word parts are below $`0.03 A^2`$ and $`0.03 B^2`$ in their respective units, and $`r\lt F^2/2`$. Thus the total remainder is strictly smaller than the divisor for all large parameters. Subtract the known new word and its shift. Modulo $`Q`$ the remaining observation is
```math
 C_w+a x+r,\qquad C_w=\lfloor A^2\rfloor w+c_w .
```
For a fixed $`w`$, equality implies $`x=\tilde x`$ and $`r=\tilde r`$ by the separation condition and $`Q\gt F^2`$. For a fixed input $`(w,x)`$ and a different word $`v`$ there is at most one conflicting $`(v,\tilde x)`$. Indeed two conflicts would give $`a(\tilde x_1-\tilde x_2)`$ congruent to an element of $`D-D`$, and the same argument applies.

Choose the shifts independently and uniformly over their allowed integer intervals. We have $`Q=o(A^2)`$ at the insertions and may require $`Q\le A^2/200`$ everywhere. Hence a given shift has probability at most $`2/Q`$ at any specified residue. For fixed $`w`$, conditional on its shift, call another word $`v`$ a neighbor if a conflict is possible for any $`x,\tilde x`$. Its probability is at most
```math
 \frac{2}{Q}|D|(2\lfloor A/100\rfloor+1)\le 10/K .
```
These events are independent over $`v\ne w`$. Simultaneously for every $`w`$, level $`m`$ and pair of labels we can make the number of neighboring words in $`I_m`$ at most
```math
 100(4^m/K+W).
```
Indeed for each such count $`N`$ we have $`\mathbb E[2^N]\le\exp(10\cdot4^m/K)`$. Markov's inequality and a union bound over $`O(W^3 4^W)`$ choices give the claim. This argument can be used separately at each boundary because the next stage's shifts have dropped out.

For each pair of labels, process the inputs with $`n\ge\lceil W/2\rceil`$ in order of increasing $`n`$. Choose $`\tau`$ to avoid the closed intervals of radius $`10^{-8}2^{-m}`$ about earlier conflicting values at levels $`m`$. The total length to avoid is at most
```math
 2\cdot10^{-8}\sum_{m=\lceil W/2\rceil}^{W-1}100(4^m/K+W)2^{-m}\lt1/4 .
```
We used the bound of one conflicting input per neighboring word. Thus there is room in $`[1/4,1/2]`$. Even with the stated errors no two conflicting inputs can be confused. Finding $`w,x`$ gives $`r`$ modulo $`Q`$, hence exactly, and the full integer then gives $`y`$. This proves the assertions.
