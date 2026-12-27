# When exactly two remainders are missing

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

Fix a positive integer $`g`$ and let $`S`$ tend to infinity through integers. Take
```math
 B=\{0,1,\ldots,S\}\setminus\{g,S-g\}.
```
For example the admissible prefix $`1,2,5,9`$ has this set of subset sums with $`g=4`$, $`S=17`$. Appending $`S-4`$ changes $`S`$ to $`2S-4`$ and preserves the description. Indeed the new set of subset sums is $`B\cup(S-4+B)`$, filling both inner holes. This iteration gives arbitrarily long prefixes.

Write $`H_B`$ for the limit of the supremum of the reciprocal weight of a tail as its minimum tends to infinity. A tail is legal if none of its members is a sum of distinct smaller members plus a remainder in $`B`$. By the [interval formula](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/ESCAPE.md), $`H_B`$ is the supremum of the values of the following patterns.

* For a common period $`q`$ put a finite union of bounded open intervals with rational endpoints at each residue. Scale the endpoints so that their infimum is 1. Write $`Y_x\subseteq\mathbb Z`$ for the periodic set of active sites at time $`x`$.
* If $`v_i\in Y_{x_i}`$ for $`1\le i\le h`$, then $`\sum_i v_i+b`$ is outside $`Y_{\sum_i x_i}`$ for every $`b\in B`$, except when $`h=1,b=0`$. Repetitions are allowed.
* Let $`f(x)`$ be the density of $`Y_x`$, meaning its count per period divided by $`q`$. The value is $`I=\int_1^\infty f(x)\,dx/x`$.

**Theorem.** Put $`a=g+1`$, $`b_*=2g+1`$, $`r_*=b_*/a`$ and $`P_*=a b_*/4`$. Define $`\lambda`$ by
```math
 S\lambda=2\log(1/\lambda)-2-\log P_*,
 \qquad \lambda>0 .
 \tag{1}
```
This equation has a unique positive root, with $`\lambda\sim2\log S/S`$. Then
```math
 H_B=\lambda+O_g(\lambda/S).
 \tag{2}
```
In particular
```math
 S H_B=2\log S-2\log\log S-2-\log((g+1)(2g+1))+o(1).
```

At each time the sites form singletons or pairs at distance $`g`$, separated by gaps of at least $`S-g`$. This follows from the one-input condition and $`2g\in B`$ for large $`S`$. Write $`c(x)`$ for the density of the groups, counting each pair once, and $`d(x)`$ for the density of the pairs. Thus $`f=c+d`$. Let
```math
 p=\max_x c(x),\qquad r=\inf\{x:d(x)>0\}.
```
For every fixed $`K_0`$ and any pattern with $`I\ge\lambda-K_0\lambda/S`$, there are pairs, and
```math
 r=r_*+O_{g,K_0}(\lambda),\qquad
 \int_1^\infty (c-d)\,dx=O_{g,K_0}(1/S).
 \tag{3}
```
The integral measures the total volume of singleton groups. In Section 6 we also locate the right endpoint in an integral estimate for $`f`$.

## 1. Two starting points

Take the period $`q=S+\lceil 2/\lambda\rceil`$ and put the residues $`a,b_*`$ on the intervals
```math
 (1,L),\quad (r_*,L),\qquad L=\frac{2}{a\lambda},
```
respectively. If necessary approximate $`L`$ from below by rational endpoints. The two residues differ by $`g`$ and the gap across periods exceeds $`S`$. Each active representative is less than $`a`$ times its time. For two or more summands with total time less than $`L`$, their representatives plus a remainder therefore give an integer at least $`2a>b_*`$ and strictly below $`aL+S\le q`$. No exclusion fails. The limiting value of this construction is
```math
 \frac{2\log L-\log r_*}{q}=\frac{S\lambda+2}{q}
 =\lambda+O_g(\lambda/S).
 \tag{4}
```

In proving the upper bound it is enough to study $`I\ge\lambda-K_0\lambda/S`$ for fixed $`K_0\ge1`$. All implied constants may now depend on $`g,K_0`$. We have
```math
 p\le1/(S-g),\qquad \int_1^\infty f(x)\,dx\le1 .
 \tag{5}
```
The first assertion counts groups. The second is the [ordinary volume bound](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/WINDOW.md) obtained by quotienting by a single active point. On any interval starting at $`T\ge1`$ these bounds give
```math
 \int_T^\infty f(x)\,\frac{dx}{x}
 \le 2p\log(1+1/(2pT)).
 \tag{6}
```
Indeed moving the mass as far left as the bound $`f\le2p`$ permits gives this upper bound. The right side increases with $`p`$. At $`T=1`$ it follows that $`p\gg1/S`$, by comparison with (1), for instance testing $`p=1/(2S)`$.

Set $`T=(\log S)^5`$. On $`[1,T]`$ the contribution of $`c`$ is at most $`p\log T`$. Use (6) and $`p\le1/(S-g)`$ beyond $`T`$. Comparing with (1) gives
```math
 S\int_1^T d(x)\,\frac{dx}{x}
 \ge\log T-2\log\log S-O(1).
```
Thus the open set of times with pairs below $`T`$ has length at least 1 for large $`S`$. In particular $`1\le r\le T`$.

## 2. Combining paths of two types

Use the two functions
```math
 C_1=c+g d,\qquad C_2=(g+1)c+g d.
```
For any $`T\ge2`$ for which the pair times below $`T`$ have length at least 1, we claim that for every $`1\le z\le\infty`$,
```math
 S p+\int_1^z C_1(x)\,dx+
 \int_z^\infty \frac{C_2(x)}r\,dx
 \le1+O(T^2/S).
 \tag{7}
```

First, every real number above $`20T^2`$ is a sum of active times, at least one of which has a pair. Choose one active time $`v`$ in $`(1,2)`$ and one pair time below $`T`$. Reserve that pair time. Project the set of pair times below $`T`$ onto the circle of circumference $`v`$. Its normalized measure is at least $`1/(2T)`$, since a residue has at most $`1+T/v`$ preimages in the interval. By the [addition estimate in Section 1](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/WINDOW.md), at most $`\lceil4T\rceil+1`$ such summands give any prescribed residue. The circle has no proper open subgroup. Apply this to the residue after subtracting the reserved time. The remaining difference is a nonnegative multiple of $`v`$, as claimed.

Choose a time $`x_0`$ with $`c(x_0)=p`$. Split the time axis $`[1,\infty)`$ at $`x_0,z`$ and remove the parts within $`21T^2`$ of these two finite cuts. On each remaining interval to the left of $`z`$ take a path of times in arithmetic progression of step $`v`$, and on each remaining interval to the right take a path of step $`u`$, where $`u`$ is any pair time below $`T`$. Only bounded intervals covering the support are needed. Use an arbitrary phase in each progression. Include $`x_0`$ as a separate distinguished row. The distance between successive nonempty pieces is large enough to use the preceding sum construction. Thus all the rows can be joined in order by steps at active times, with at least one pair step between pieces. No row is counted at an intermediate joining point.

For each step choose an active site at its time, using the upper member of a pair on steps of size $`u`$ in the second type of path and on at least one step between pieces. Subtract the sum of all preceding chosen sites from each row $`Y_x`$ and denote the resulting rows in order by $`Z_i`$. For $`i\lt j`$,
```math
 (Z_j-Z_i)\cap B=\varnothing .
 \tag{8}
```
Otherwise a site in row $`j`$ is obtained from one in row $`i`$ by adding the intervening sites and a remainder. If a pair was used between them we can replace its upper site by the lower one. The excluded set then contains $`B\cup(B-g)`$, hence every integer in $`[-g,S]`$. Indeed $`B-g`$ contains $`-g`$ through $`-1`$ and fills both missing nonnegative values for large $`S`$.

## 3. Counting the space used by the rows

Here intervals of sites include both integer endpoints. In a row of the first type take the interval from the first through the last site of each group. Its length in sites is 1 for a singleton and $`g+1`$ for a pair. In a row of the second type extend each such interval $`g`$ sites to the left. The densities used by the rows are precisely $`C_1,C_2`$, respectively.

Set $`D_0=S-5g`$. For every group of the distinguished row, starting at $`l`$, use $`[l,l+D_0-1]`$. Move the intervals of every earlier row to the right by $`D_0`$. These intervals, including the distinguished ones, are all disjoint. Here are the details.

* Within a single row this follows from the gap $`S-g`$ between groups.
* Within one piece of the first type, if two intervals intersect, the first site of the later group minus the last of the earlier is at most zero. The last of the later minus the first of the earlier is nonnegative. If that nonnegative difference is not in $`B`$, it must be $`g`$, since it is at most $`2g`$. At least one group then has width $`g`$ and the rows share a site. Both cases contradict (8).
* For two rows of a piece of the second type or from different pieces on the same side of $`x_0`$, intersection implies that the last site of the later group minus the first site of the earlier group lies in $`[-g,3g]`$. A pair step occurs between the rows, excluding this entire range.
* For rows strictly on opposite sides of $`x_0`$, intersection after the shift would put the difference of their first sites, later minus earlier before shifting, in $`[D_0-2g,D_0+2g]\subseteq B`$. For a row after $`x_0`$ meeting the distinguished interval, its first site minus $`l`$ lies in $`[-g,D_0+g]`$. For a row before $`x_0`$ meeting that interval, $`l`$ minus its original first site is in the same range. A pair step again excludes both possibilities.

All rows are periodic with period $`q`$, so their combined density is at most one. Average the phase of each progression uniformly over a step. Its expected contribution is the integral of the appropriate function on its interval divided by the step length. The removed portions cost $`O(T^2/S)`$ by (5), and the distinguished row contributes $`D_0 p=S p+O(1/S)`$. Letting $`v`$ decrease to 1 and $`u`$ decrease to $`r`$ proves (7).

For later use, (7) also gives
```math
 S p+\int_1^\infty C_\rho(x)\,dx\le1+O(T^2/S),\qquad
 C_\rho=(1-\rho)C_1+\rho C_2/r,
 \tag{9}
```
for any nondecreasing continuous $`\rho`$ on $`[1,\infty)`$ with values in $`[0,1]`$. Average (7) over a random cut with distribution function $`\rho`$, allowing mass at 1 and at infinity.

## 4. Optimizing the two costs

Write $`C_\rho=A_1(x)c+A_2(x)d`$. For suitable nondecreasing $`\rho`$ we will prove
```math
 \int_1^\infty \big(f(x)/x-\lambda C_\rho(x)\big)\,dx
 \le p\left(2\log(1/\lambda)-2-\log P(r)+O(\lambda(1+r))\right),
 \tag{10}
```
where $`P(r)\ge P_*`$ with equality only at $`r=r_*`$. The proof uses only $`0\le d\le c\le p`$ and $`d=0`$ before $`r`$. Throughout $`r\le T\le(\log S)^5`$ or $`T`$ is a fixed constant. All cutoffs below are therefore larger than $`r`$ for large $`S`$. We use
```math
 \int_v^{1/(\lambda A)}(1/x-\lambda A)\,dx
 =\log(1/(\lambda A v))-1+\lambda A v.
 \tag{11}
```

**First range, $`1\le r\le r_*`$.** Take $`\rho=1`$. We have $`C_2/r\ge A(c+d)`$ with $`A=b_* /(2r)`$, since $`c\ge d`$. Use the positive parts of $`1/x-\lambda A`$ for $`c`$ starting at 1 and $`d`$ starting at $`r`$. Equation (11) gives (10) with $`P(r)=r A^2=b_*^2/(4r)`$.

**Last range, $`r\ge g+1`$.** Take $`\rho=0`$. Use (11) separately with costs $`1,g`$, giving $`P(r)=g r`$.

**Middle range, $`r_*\le r\le g+1`$.** Put
```math
 t=\frac{g+1-r}{g(r-1)},\qquad
 A=\frac{1+gt}{1+t}=\frac{g^2}{1+(g-1)r},\qquad
 L_0=\frac1{g\lambda},\qquad M=\frac1{A\lambda}.
```
Here $`0\le t\le1`$ and $`L_0\le M`$. Use $`\rho=0`$ up to $`L_0`$. On $`[L_0,M]`$ put
```math
 \rho(x)=\frac{1-1/(g\lambda x)}{1-1/r}.
```
Keep it constant after $`M`$. This function increases to $`(g-1)r/(1+(g-1)r)`$, which belongs to $`[0,1]`$. The costs
```math
 A_1=1-\rho+\rho(g+1)/r,\qquad A_2=g(1-\rho+\rho/r)
```
meet at $`A`$ at $`M`$. On the middle interval $`A_2=1/(\lambda x)`$ and $`A_1\le A_2`$.

Thus a pointwise maximum of the integrand in (10) uses $`c=p`$ through $`M`$, $`d=p`$ from $`r`$ to $`L_0`$, and $`d=tp`$ from $`L_0`$ to $`M`$, with all other values zero. Indeed the coefficient of $`d`$ is zero between $`L_0`$ and $`M`$. For that last portion $`A_1+t A_2=1+gt=A(1+t)`$ independently of $`\rho`$. The integral of $`C_\rho`$ for this choice, divided by $`p`$, is
```math
 L_0-1+g(L_0-r)+(1+gt)(M-L_0)=2/\lambda-1-gr.
```
The integral of $`f/x`$ divided by $`p`$ is $`(1+t)\log M+(1-t)\log L_0-\log r`$. This proves (10) with
```math
 P(r)=r A^{1+t}g^{1-t}.
```

These expressions agree at the endpoints. In the middle range $`r=1+g/(1+gt)`$ decreases with $`t`$. Put $`V=1+gt`$. Then
```math
 \frac{d\log P}{dt}
 =-\frac1V+\frac{g}{V+g}+\log\frac{V}{V+g-1}
 \le -\frac1V+\frac{V}{(V+g)(V+g-1)}\lt0,
```
using $`\log x\le x-1`$. Together with the two outer formulas this proves the minimum assertion. On bounded intervals of $`r`$ we also have $`\log(P(r)/P_*)\gg_g |r-r_*|`$ with a constant depending on the upper endpoint. Both one-sided slopes away from the minimum are strictly positive.

## 5. Returning to a bounded interval of pair times

Combining (1), (9) and (10) gives
```math
 I\le\lambda-p\log(P(r)/P_*)+O(\lambda T^2/S).
 \tag{12}
```
At first $`T=(\log S)^5`$. Since $`p\gg1/S`$ and $`I\ge\lambda-K_0\lambda/S`$, we have $`\log(P(r)/P_*)=o(1)`$, so $`r\to r_*`$. Moreover the loss from the pointwise upper bound used in (10) is at most $`O(\lambda T^2/S)=o(p)`$. Indeed the difference from that bound is nonnegative and can be subtracted from the right side of (12).

On $`[1,6]`$ each coefficient in the pointwise bound is at least $`1/12`$ for large $`S`$. In the first range use the common coefficient obtained with $`A`$, and in the other ranges use $`1/x-\lambda`$ and $`1/x-g\lambda`$. Thus
```math
 \int_r^6(p-d(x))\,dx=o(p).
```
Since $`r_*\lt2`$, the set of pair times below 6 has length at least 1 for all sufficiently large $`S`$. We may now use $`T=6`$ throughout (7)–(12). This proves (2) in view of (4), and also gives $`|r-r_*|=O(\lambda)`$.

## 6. The shape of nearly optimal patterns

Put $`A=b_* /(2r)`$ and $`L_r=1/(\lambda A)`$. In (9) we can now use $`\rho=1`$ regardless of the side from which $`r`$ approaches $`r_*`$. The exact cost is
```math
 C_2/r=A(c+d)+(c-d)/(2r).
```
Define $`f_0(x)=p(1_{[1,L_r]}(x)+1_{[r,L_r]}(x))`$. The calculation in the first range of Section 4 works with this choice of cost for either side, and $`\log(r A^2/P_*)=O(\lambda)`$. Retaining both nonnegative losses in that calculation gives
```math
 \int_1^\infty |f-f_0|\,|1/x-1/L_r|\,dx+
 \frac{\lambda}{2r}\int_1^\infty(c-d)\,dx=O(\lambda/S).
 \tag{13}
```
Indeed the first integral is the loss in filling the positive part, since $`f\le f_0`$ through $`L_r`$ and $`f_0=0`$ thereafter. The second is the extra cost just displayed. This proves the rest of (3).

Outside $`|x-L_r|\le\sqrt\lambda\,L_r`$ the absolute value of the weight difference in (13) is at least a positive constant times $`\lambda^{3/2}`$. Inside it, $`|f-f_0|\le2p`$. Hence
```math
 \int_1^\infty |f-f_0|\,dx=O(1/(S\sqrt\lambda)).
```
Also $`S p+\int C_2/r=1+O(1/S)`$, since any slack in (9) multiplied by $`\lambda`$ contributes to the same comparison as (13), and the excess is $`O(1/S)`$ by (9). Substituting $`f_0`$ in the cost and using (3) gives
```math
 p(S+2/\lambda)=1+O(1/(S\sqrt\lambda)).
```
These estimates concern the distribution in time and do not identify the residue classes of every optimal pattern. The existence question for general fixed prefixes remains open here.
