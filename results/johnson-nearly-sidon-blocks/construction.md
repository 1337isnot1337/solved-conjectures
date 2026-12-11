# Filling entire intervals by replacing each mark with digits

We prove part 2 of the [theorem](README.md). Fix $`h\ge2`$ and first fix the number $`q\ge h`$ of colors. The size of a digit set will tend to infinity before we increase $`q`$. The three properties we need are coverage modulo a common modulus, coverage in the integers at exceptional points, and room to correct carries everywhere else.

## A simultaneous cover of a cyclic group

There are arbitrarily large moduli $`L\sim p^h`$ and sets $`C_i\subset[0,L-1]`$, $`1\le i\le q`$, of size at most $`p+O_{q,h}(1)`$, such that any signed sum of $`h`$ **different** sets covers every residue modulo $`L`$. We can take $`p`$ to run through a fixed arithmetic progression.

Let $`v_i=(1,i,\ldots,i^{h-1})^{\mathsf T}`$. For every matrix $`V`$ of $`h`$ distinct columns with arbitrary signs the determinant is nonzero by Vandermonde. Take a common positive multiple $`D`$ of their absolute determinants and $`h!`$. With $`p\equiv1\pmod D`$, put
```math
 m_j=p+jD\quad(0\le j\lt h),\qquad
 \Lambda=\mathop{\mathrm{diag}}(m_0,\ldots,m_{h-1}),\qquad
 L=\prod_{j=0}^{h-1}m_j.
```
The moduli are pairwise coprime. Any common prime of two would divide their difference, hence $`D`$, which is impossible. Each is coprime to every determinant.

Regard the columns as elements of $`\prod_j\mathbb Z/m_j\mathbb Z=\mathbb Z/L\mathbb Z`$ via the Chinese remainder theorem. For each square choice the map $`x\mapsto Vx`$ from $`\mathbb Z^h`$ onto this group is surjective. Indeed one can solve the entire vector system separately modulo each $`m_j`$, specifying the required component and setting the others to zero, then combine the input vectors. The kernel has basis matrix
```math
 B=V^{-1}\Lambda V=pI+E,\qquad
 E=V^{-1}\mathop{\mathrm{diag}}(0,D,\ldots,(h-1)D)V .
```
The entries are integers by the choice of $`D`$. The columns lie in the kernel and the determinant is $`L`$, the index, proving equality.

Take an integer $`H`$ at least the largest absolute row sum of $`E`$ over all choices, where the absolute row sum means the sum of the absolute values. Every coset has an integer representative in $`B[0,1)^h`$ by subtracting $`B\lfloor B^{-1}x\rfloor`$ coordinatewise from any integer representative $`x`$. This region lies in $`[-H,p+H)^h`$. Therefore we can take
```math
 C_i=\{x v_i\bmod L:-H\le x\lt p+H,\ x\in\mathbb Z\},
```
always using the representatives in $`[0,L-1]`$. The same sets work for all signs, since the sign is in the column of $`V`$.

## Extra digits at the ends

We enlarge each $`C_i`$ to an ordinary set $`U_i`$ and then to a special set $`V_i`$, still in $`[0,L-1]`$. We use the same additions for every color. The special set will only be used at a small fraction of the points. We want **any** $`h`$ sets with at least one special, even with repeated colors, to cover the whole possible interval under signed addition.

For large $`p`$ take $`b=\lceil p/q\rceil`$ and $`t=\lceil L/b^{h-1}\rceil`$. Take $`h`$ digit sets as follows.
```math
 F_j=b^j\{0,\ldots,b-1\}\quad(0\le j\lt h-1),\qquad
 F_{h-1}=b^{h-1}\{0,\ldots,t-1\}.
```
Each of these sets lies in $`[0,L-1]`$. Include the first $`h-1`$ sets and their reflections $`L-1-F_j`$ in every $`U_i`$. In every $`V_i`$ also include the last set and its reflection. In particular,
```math
 |U_i|\le p+2H+2(h-1)b,\qquad |V_i|\le |U_i|+2t.
```
Thus $`|U_i|\le(1+2(h-1)/q)p+O_{q,h}(1)`$ and $`|V_i|\le K_q p`$ for some fixed $`K_q`$ depending on $`q,h`$.

To see coverage for all plus signs, assign the last digit to a special point and the other digits to the remaining points in any order. The sum of the $`F_j`$ is the interval $`[0,tb^{h-1}-1]`$. Replacing $`F_j`$ by its reflection translates it by $`L-1-\max F_j`$, between zero and $`L-1`$. Make the replacements one by one. These intervals overlap or touch, since their length is at least $`L`$, and the final right endpoint is $`h(L-1)`$. For each minus sign first reflect the corresponding input set and then subtract $`L-1`$. The added digit families are closed under this reflection. Consequently with $`r`$ plus signs and $`s`$ minus signs the covered interval is
```math
 J=[-s(L-1),r(L-1)]\cap\mathbb Z .
```
This remains true if the individual sets are enlarged in $`[0,L-1]`$.

## The progressions

We use the interpolation construction in [Johnson's proof for higher orders](https://github.com/alchemist2014/left-to-solve-research/blob/7e7d93b4833638266c4a57f42925c47f75c56498/additive/nearly-sidon-blocks/nearly-sidon-blocks.tex). Its small integral moves are crucial here. Choose distinct positive integers $`a_i`$, $`1\le i\le q`$, with $`a_i-a_j`$ dividing $`a_i`$ for every $`i\ne j`$. Start with 1. Given a list, translate it by a positive common multiple of all its entries and adjoin the translating integer. This preserves the old divisibilities and gives the new ones. One can further translate the whole list by a large common multiple of the differences. For $`h=2`$ do so to ensure $`\max a_i/\min a_i\le1+1/q`$.

Use a large integer $`m`$ and steps $`P_i`$. For $`h\ge3`$ take
```math
 K=1+hm(\max a_i)^{h-1},\qquad
 P_i=\sum_{j=0}^{h-1}(K a_i)^j .
```
For $`h=2`$ take $`K=\lceil m/\min a_i\rceil`$ and $`P_i=1+K a_i`$. For any $`h`$ different colors $`I`$ and signs $`\epsilon_i\in\{-1,1\}`$ we have two facts.

* Distinct index vectors $`0\le x_i\lt m`$ give distinct sums $`\sum_{i\in I}\epsilon_i P_i x_i`$. For $`h\ge3`$, in a difference of two sums the coefficient of every power of $`K`$ has magnitude less than $`K`$. If the difference vanishes, reduction modulo $`K`$ and successive division show that all coefficients vanish. Vandermonde gives equality of the indices.
* There are integers $`c_i`$, independent of $`m`$, with $`\sum_{i\in I}\epsilon_i P_i c_i=1`$. Indeed take
```math
 c_i=\epsilon_i\prod_{j\in I\setminus\{i\}}\frac{a_j}{a_j-a_i}.
```
These are integral by construction, and interpolation at zero applied to $`\sum_{j=0}^{h-1}(KX)^j`$ proves the identity. This also completes the first fact for $`h=2`$. The two steps are coprime, and both are at least $`m`$, so equality of the sums forces both indices to agree.

Take $`R=(h-1)\max |c_i|`$ over the finitely many choices. Choose $`m`$ large enough that $`m\gt 2R`$ and $`2R K_q\le m/q`$. For order two we will also take $`m`$ large enough that $`\max P_i\le(1+2/q)m`$.

Give each color an integer tag $`u_i\ge0`$ and put
```math
 W=1+h(m-1)\max P_i,\qquad
 B=\{W u_i+P_i x:1\le i\le q,\ 0\le x\lt m\}.
```
We use distinct tags such that a sum of $`h`$ of them, with repetitions allowed, determines their multiset. For instance take $`u_i=(h+1)^i`$. For $`h=2`$ we will use shorter tags below. The elements of $`B`$ are distinct. For fixed $`r,s`$, the part of any signed sum after removing $`W`$ times the signed tag sum lies in an interval of width $`W-1`$. Hence the signed tag sum is determined. Equality of two signed tag sums, on moving the negative terms to opposite sides, implies that the signed multiplicity of every tag agrees. In particular the choices with $`h`$ different colors give at least
```math
 |rB-sB|\ge \binom qh\binom hr m^h
```
by the first fact. A coarse point is **special** if $`x\lt R`$ or $`x\ge m-R`$.

## The exact interval identity

For each $`y=W u_i+P_i x\in B`$ use a set $`E_y\subset[0,L-1]`$ containing $`U_i`$, and containing $`V_i`$ when $`y`$ is special. Define
```math
 A=\bigcup_{y\in B}(Ly+E_y).
```
We claim that for every $`r+s=h`$,
```math
 rA-sA=\bigcup_{d\in rB-sB}(Ld+J).
```
The inclusion from left to right is immediate. Fix a signed representation of $`d`$ and a target $`Ld+z`$, $`z\in J`$.

If a color occurs twice, its two indices can be replaced, preserving their signed total, so that one is $`0`$ or $`m-1`$. For equal signs use a representation of their sum with one endpoint. For opposite signs subtract the smaller index from both. The color terms are unchanged. Thus if a color repeats or the representation already uses a special point, the extra digits cover the whole interval.

Otherwise all colors are different and $`R\le x_i\lt m-R`$. Select digits $`w_i\in C_i`$ whose signed sum is $`z+kL`$ for some integer $`k`$, using the simultaneous modular cover. Since both $`z`$ and the signed digit sum lie in $`J`$, we have $`|k|\le h-1`$. Replace each index by $`x_i-kc_i`$. All remain in range, the digit $`w_i`$ remains available at each new index, and the signed coarse sum changes by $`-k`$. This realizes the target and proves the identity. In particular the intervals for nearby coarse sums can overlap. The argument needs overlaps between adjacent coarse intervals. It gives no small block bound for separated progression layers.

Since $`J`$ contains $`[0,L-1]`$ if $`r\ge1`$, or $`[-L+1,0]`$ otherwise, we obtain
```math
 |rA-sA|\ge L\binom qh\binom hr m^h,\qquad
 b_1(rA-sA)\le |rB-sB|\le(qm)^h .
```
Every maximal interval has length at least $`h(L-1)+1`$.

## Prescribing the cardinality

Keep $`q,h,m`$ fixed. Start with the minimal indicated digit families. By the size bounds and the choice of $`m`$,
```math
 |A|\le qm\big((1+2(h-1)/q)p+O_{q,h}(1)\big)+2qR K_q p
 \le qm p\big(1+(2h-1)/q+o(1)\big)
```
as $`p\to\infty`$. For a desired large size $`n`$ choose the largest $`p\equiv1\bmod D`$ below $`n/(qm(1+2h/q))`$. The starting size is at most $`n`$. Fill to exactly $`n`$ by adding unused digits at just one coarse point. There is space since $`L\sim p^h`$ and $`n=O_{q,h,m}(p)`$. The interval identity is unchanged, including at that point. Translate by 1 to give positive integers. This translates each signed sumset by $`r-s`$.

For fixed parameters the lower limit of $`|rA-sA|/n^h`$ is at least
```math
 \binom qh\binom hr q^{-h}(1+2h/q)^{-h}.
```
This tends to $`1/(r!s!)`$ with $`q`$. For each fixed $`q`$, the bound on the block count is constant and the ratio $`n^h/L`$ is bounded. Thus we can choose increasing thresholds for $`n`$ so that the displayed lower bound holds to within $`1/q`$ for all choices of signs and $`f(n)`$ exceeds both $`(qm)^h`$ and $`n^h/L`$. Use each $`q`$ until the next threshold. The counting upper bound in the [statement](README.md) completes the asymptotic estimate.

## Location at order two

Let $`q`$ tend to infinity through primes minus one. For a primitive root $`g`$ modulo $`q+1`$, take as $`u_i`$ the numbers in $`[0,q(q+1)-1]`$ congruent to $`i`$ modulo $`q`$ and to $`g^i`$ modulo $`q+1`$. These are [Ruzsa's Sidon tags, (4.6)](https://bibliotekanauki.pl/articles/1391676.pdf#page=10). The sum of two tags determines the sum and product of the two powers, hence their unordered pair. We have $`W\le1+2(m-1)(1+2/q)m`$. The largest mark after translation is bounded by
```math
 L W q(q+1) \le (2+o(1))n^2 .
```
Indeed $`\max B\lt W q(q+1)`$, $`qmp\le n`$, and we may require $`L/p^2\le 1+1/q`$ in the threshold choice. This proves the asserted location bound without changing the simultaneous conclusion.
