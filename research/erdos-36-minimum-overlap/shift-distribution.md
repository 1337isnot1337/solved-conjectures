# Where a first-order obstruction must put its mass

Split an interval of length $`L=2n`$ into unit red and blue cells of equal total mass. The red indicator $`a`$ and its on-board complement $`b`$ are extended separately by zero. Write $`C(k)=\int a(x)b(x+k)\,dx`$, $`m=\max C`$, and let $`K`$ consist of the signed integer shifts where $`C(k)=m`$. Erdős asks for the limiting minimum of $`m/n`$. A balanced fractional competitor with smaller peak excludes attainment by the given word. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://doi.org/10.1006/jnth.1996.0064) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704#page=2)

For distance $`s`$, the direction $`V_s(x)`$ sums $`a(y)-a(x)`$ over on-board neighbors $`y=x\pm s`$. Use $`V_0=V_L=0`$. An **obstruction** is a probability distribution $`\lambda`$ on $`K`$ for which every native distance exchange has nonnegative weighted first variation. Finite minimax gives the alternative. If no obstruction exists, a single nonnegative mixture has strictly negative variation at every native contact. A small positive amplitude lowers the whole peak by linear interpolation on the native grid, the positive slack at inactive knots and the uniformly bounded quadratic term. An obstruction on native shifts also has nonnegative weighted slope at every real distance, because the slope at each native shift interpolates linearly between native distances. [Exact finite game and real distances](exchange-distances.md#all-real-distances-in-the-first-order-test)

**Candidate partial theorem, independent review pending.** For any obstruction, write $`F(s^-)=\Pr_\lambda(\lvert k\rvert\lt s)`$ and let $`S`$ be the distinct native maximizing magnitudes strictly below $`L/2`$. Then
```math
F((L/2)^-)>\frac9{41},\qquad
\prod_{s\in S}\left(1+\frac{s}{2m}\right)>\frac{50}{41}.
```
If the word has $`J\ge3`$ interior color changes, some shift of **positive obstruction weight** satisfies
```math
m\left(\frac{6}{5\sqrt J}-\frac2J\right)
\lt \lvert k\rvert \lt \frac L2 .
```
These restrictions allow arbitrarily many maximizing shifts above half the board. A single adjacent-cell exchange with a small endpoint correction strictly lowers the mean over every original real maximizing interval, simultaneously and at an explicit finite amplitude. A more precise test below uses the observed overlap near zero. Another version uses the overlap at the opposite sign and gives a constructive exclusion with arbitrarily many separated groups of contacts.

## The uniform exchange

The direction $`G=1-2a`$ on the board equals $`n^{-1}\sum_{s=1}^{L-1}V_s`$. Each cell sees every cell of the other color once in this sum. Write $`L_v(k)=\int v(x)(b(x+k)-a(x-k))\,dx`$. On expanding $`G=b-a`$, the two same-color counts at displacement $`k`$ sum to $`L-\lvert k\rvert-C(k)-C(-k)`$. The two remaining terms both subtract $`C(k)`$. Thus at a contact,
```math
L_G(k)=L-3m-Z_k,\qquad Z_k=\lvert k\rvert+C(-k).
```
The difference $`C(k)-C(-k)`$ for positive $`k`$ is the red mass in the first $`k`$ cells minus that in the last $`k`$ cells. In particular $`Z_k\ge m`$ on both signs. An obstruction therefore needs $`m\le L/4`$ and $`\mathbb E_\lambda Z_k\le L-3m`$. For $`t>L-3m`$ this implies
```math
\Pr_\lambda(Z_k\lt t)\ \ge\ \beta(t)
=\frac{t-L+3m}{t-m}.
```
Indeed the expectation is at least $`m`$ times the weight below $`t`$ plus $`t`$ times the remaining weight. White's lower bound gives $`m/L>25/132`$. Taking $`t=L/2`$, the resulting ratio $`(3m-L/2)/(L/2-m)`$ exceeds $`9/41`$. Since $`Z_k\ge\lvert k\rvert`$, this proves the first assertion. [White, Theorem 1](https://arxiv.org/pdf/2201.05704#page=2)

## Correcting a short exchange at the two ends

For $`0\lt s\le L/2`$ take $`W_s=V_s+V_{L-s}/2`$. Write $`d(x)=m-C(x)`$. The following bound holds at every contact.
```math
L_{W_s}(k)\le -2\big(d(k-s)+d(k+s)\big)+s\big(1+\mathbf 1_{\{\lvert k\rvert\lt s\}}\big).
```

To prove it, apply the exchange to both colors and sum the two contributions to the overlap derivative. On the entire line the second difference $`\Delta_s^2 u(x)=u(x-s)+u(x+s)-2u(x)`$ applied to each zero-extended color would give $`2\Delta_s^2 C(k)`$. To obtain the actual exchange, pair each $`x\in[0,s)`$ with $`y=x+L-s`$. On the board, $`V_s`$ for color $`u`$ restores the missing value $`u(x)`$ at $`x`$ and $`u(y)`$ at $`y`$ to its full-line second difference. The half exchange between $`x`$ and $`y`$ changes each restoration to $`(u(x)+u(y))/2`$. Off the board the correction subtracts $`u(x)`$ at $`x-s`$ and $`u(y)`$ at $`y+s`$. These subtractions contribute nonpositively to the derivative against either nonnegative color.

Put $`A=(a(x)+a(y))/2`$. The on-board corrections contribute
```math
A\big(b(x+k)+b(y+k)\big)+(1-A)\big(a(x-k)+a(y-k)\big).
```
For $`k\ge s`$ the second blue value and the first red value vanish, up to endpoints of measure zero. For $`k\le-s`$ the other two vanish. The sum is then at most one. In all cases it is at most two. Integration over the first $`s`$ cells proves the bound for real $`s`$, including $`s=L/2`$.

Averaging the bound against any obstruction gives
```math
2\,\mathbb E_\lambda\big[d(k-s)+d(k+s)\big]\le s(1+F(s^-)).
\tag{1}
```
At $`\lvert k\rvert=s`$ one deficit is $`m`$, since the original word is binary. Order the magnitudes in $`S`$. At each one (1) yields
```math
1+\Pr_\lambda(\lvert k\rvert\le s)
\le (1+F(s^-))\left(1+\frac{s}{2m}\right).
```
Iteration proves the product bound. It also gives $`\sum_{s\in S}s>2m\log(50/41)`$.

## A gap between ranges of maximizing shifts

Let $`Q(r)=\int_{-r}^r d(x)\,dx`$. Suppose an obstruction gives no mass to $`u\lt\lvert k\rvert\lt L/2`$, where $`u\ge0`$ and $`u+r\le L/2`$. Set $`h=u+r`$ and $`\theta=F((L/2)^-)`$. At every $`\lvert k\rvert\le u`$, the interval $`[k-h,k+h]`$ contains $`[-r,r]`$. Integrating the left side of (1) over $`0\le s\le h`$ gives at least $`2\theta Q(r)`$. The right side is at most $`(1+\theta)h^2/2`$. For $`r>0`$ we have $`Q(r)>0`$ by continuity and $`C(0)=0`$. Hence
```math
(u+r)^2\ \ge\ \frac{4\theta}{1+\theta}Q(r)\ >\ \frac{18}{25}Q(r).
```
Failure of this last strict inequality excludes an obstruction supported outside the indicated gap.

Two on-board positions separated by $`x\ge0`$ can differ in color only if the interval between them crosses an interior jump. Thus $`C(x)+C(-x)\le Jx`$, and $`Q(r)\ge 2mr-Jr^2/2`$. Choose $`r=2m/J`$ and $`h=6m/(5\sqrt J)`$. For $`J\ge3`$ these choices satisfy $`0\lt r\le h\lt L/2`$ under the necessary bound $`m\le L/4`$. Then $`h^2\le(18/25)Q(r)`$. This forces positive obstruction weight in the claimed intermediate range. Both the window inequality and the bound using $`J`$ scale under dilation of the cells.

## An explicit exchange with unrestricted remaining contacts

Choose $`t>\max(m,L-3m)`$. Suppose every contact has $`\lvert k\rvert\ge s`$, where $`s`$ is a positive native distance at most $`L/2`$, and every contact with $`Z_k\lt t`$ has magnitude exactly $`s`$. If $`s\lt 2m\beta(t)`$, the single direction
```math
W_s+\frac{2m}{t-m}\,G
```
has slope at most $`s-2m\beta(t)\lt0`$ at **every** contact. Indeed the paired-exchange bound is at most $`s-2m`$ at the exceptional contacts and $`s`$ elsewhere. The corresponding bounds on $`L_G(k)`$ are $`L-4m`$ and $`L-3m-t`$. The proposed coefficient gives the same upper bound in both cases. Every component is a nonnegative combination of distance exchanges, and the other maximizing magnitudes can lie anywhere allowed by their scores.

For example, the word `10000001011011101111111010000010` has $`L=32`$, $`m=7`$ and signed contacts
```math
-16,-15,-13,-11,-9,-8,-7,-6,-5,\quad 1,5,6,7,8,9,11.
```
All 32 cells occur as endpoints of maximizing pairs. Both signs have a run of five, and the magnitudes occupy five separate groups. For $`t=12`$ the only contact with $`Z_k\lt t`$ is $`+1`$. Here $`2m\beta(t)=14/5>1`$. Direct counts also give the following rational move.
```math
a+\frac{2V_1+V_{31}+G}{10}.
```
It lowers the normalized peak from $`7/16`$ to $`43/100`$, uniquely at shift $`-6`$. Each pure native distance has a nonnegative slope at some contact. The largest slopes of $`2V_1+V_{31}`$ and $`G`$ separately are one and four, and their sum has largest slope minus one. Replacing each cell by $`e`$ copies and each of the two displayed distances by $`e`$ times its value preserves both normalized peaks and gives $`4e+1`$ consecutive maximizing native shifts on each of the two five-member runs. The previously known numerical upper bounds already exclude the starting ratio.

## One move lowers the mean on every maximizing plateau

Let a plateau be a maximal run $`a_0,\ldots,b_0`$ of maximizing native shifts on either sign. Use the mean of the overlap on the entire real interval $`[a_0,b_0]`$, and its point value for a singleton. The same explicit direction
```math
U=V_1+\frac{1}{2L}V_{L-1}
```
strictly lowers **all these means at once** at every board size. The amplitude $`1/(18L^3)`$ suffices. The arithmetic mean over the native knots of each plateau already has strictly negative slope along $`V_1`$ alone.

Here is the boundary cancellation behind the statement. For a native distance $`s`$, split the missing-neighbor count at signed displacement $`j`$ into $`p_j(s)`$ and $`q_j(s)`$. In $`p_j(s)`$ count red-to-blue pairs of displacement $`j`$ once for a red endpoint in the first $`s`$ cells and once for a blue endpoint in the last $`s`$ cells. In $`q_j(s)`$ interchange first and last. Expanding the full-line second differences as above, the on-board corrections contribute $`p_k+q_k`$. Moving the left red correction or right blue correction one step of length $`s`$ outside sees displacement $`k-s`$. The two other exterior corrections see $`k+s`$. Consequently the following identity is exact on every signed knot.
```math
L_{V_s}(k)=2\Delta_s^2C(k)+p_k-p_{k-s}+q_k-q_{k+s}.
```

It also restricts how the obstruction weights vary along maximizing runs. Set $`\lambda_j=0`$ off the contacts and $`T_s=\frac12\sum_j\lvert\lambda_j-\lambda_{j+s}\rvert`$. Let $`P`$ be the number of red cells in the first $`s`$ positions plus the number of blue cells in the last $`s`$. Then $`p_j\le P`$ and $`q_j\le2s-P`$. After shifting the index, the coefficients multiplying $`p_j`$ are $`\lambda_j-\lambda_{j+s}`$, and those multiplying $`q_j`$ are $`\lambda_j-\lambda_{j-s}`$. Each list has positive part summing to $`T_s`$. An obstruction must therefore satisfy
```math
\mathbb E_\lambda[d(k-s)+d(k+s)]\le sT_s .
```
At $`s=1`$ the left side is at least the sum of the endpoint weights over all maximizing runs, counting a singleton twice. Twice $`T_1`$ is that endpoint sum plus the total variation along edges internal to the runs. Hence the internal variation is at least the endpoint sum. In particular an obstruction cannot be constant on each run.

For the mean statements it suffices to work on a positive run $`[l,r]`$. Interchanging colors reflects the signed shifts and preserves both exchanges. At $`s=1`$, $`q_k=q_{k+1}=0`$ for every positive $`k`$. Put $`p_k=a(0)b(k)+b(L-1)a(L-1-k)`$ in native cell notation, also valid for $`k=0`$. Set $`D=d(l-1)+d(r+1)\ge2`$. Summing the exact identity gives
```math
\sum_{k=l}^r L_{V_1}(k)=-2D+p_r-p_{l-1}\le-2 .
```
This includes singletons. When $`r>l`$, the variation is affine between adjacent native shifts. Giving half weight to the two endpoints instead gives the exact area derivative
```math
\int_l^r L_{V_1}(x)\,dx
=-D+\frac{p_{r-1}+p_r-p_{l-1}-p_l}{2}.
```

With equal end colors $`p_i\le1`$, the area derivative is at most minus one, and $`V_{L-1}=0`$. With a blue left end and red right end all $`p_i=0`$. The area derivative is at most minus two, and adding $`V_{L-1}/(2L)`$ raises it by at most $`(r-l)/L\lt1`$. With a red left end and blue right end the area derivative is at most zero and the endpoint exchange has slope $`-p_k\le0`$ at every positive knot. Strictly negative area derivatives along $`V_1`$ are at most $`-1/2`$. Equality at zero requires $`p_{r-1}=p_r=2`$. On that last unit interval the endpoint exchange has integral minus two. Thus the area derivative along $`U`$ is at most $`-1/L`$ in every case. At singletons the point slope of $`V_1`$ is at most minus two, and the endpoint term changes it by at most $`1/L`$.

The box and balance constraints hold at the stated amplitude since $`U`$ is a positive exchange combination with supremum norm below three. The absolute quadratic error per unit squared amplitude is at most $`9L`$ at a point and $`9L^2`$ in an interval integral. The amplitude $`1/(18L^3)`$ leaves a decrease of at least $`1/(36L^4)`$ in every such point value or integral. Division by a positive plateau length gives the assertion about real means.

On `10000011100111111110100000` the four contacts $`7,8,9,10`$ have nearest-neighbor slopes $`-1,0,1,-2`$. Their sum is exactly ## One move lowers the mean on every maximizing plateau

Let a plateau be a maximal run $`a_0,\ldots,b_0`$ of maximizing native shifts on either sign. Use the mean of the overlap on the entire real interval $`[a_0,b_0]`$, and its point value for a singleton. The same explicit direction
```math
U=V_1+\frac{1}{2L}V_{L-1}
```
strictly lowers **all these means at once** at every board size. The amplitude $`1/(18L^3)`$ suffices. The arithmetic mean over the native knots of each plateau already has strictly negative slope along $`V_1`$ alone.

Here is the boundary cancellation behind the statement. For a native distance $`s`$, split the missing-neighbor count at signed displacement $`j`$ into $`p_j(s)`$ and $`q_j(s)`$. In $`p_j(s)`$ count red-to-blue pairs of displacement $`j`$ once for a red endpoint in the first $`s`$ cells and once for a blue endpoint in the last $`s`$ cells. In $`q_j(s)`$ interchange first and last. Expanding the full-line second differences as above, the on-board corrections contribute $`p_k+q_k`$. Moving the left red correction or right blue correction one step of length $`s`$ outside sees displacement $`k-s`$. The two other exterior corrections see $`k+s`$. Consequently the following identity is exact on every signed knot.
```math
L_{V_s}(k)=2\Delta_s^2C(k)+p_k-p_{k-s}+q_k-q_{k+s}.
```

It also restricts how the obstruction weights vary along maximizing runs. Set $`\lambda_j=0`$ off the contacts and $`T_s=\frac12\sum_j\lvert\lambda_j-\lambda_{j+s}\rvert`$. Let $`P`$ be the number of red cells in the first $`s`$ positions plus the number of blue cells in the last $`s`$. Then $`p_j\le P`$ and $`q_j\le2s-P`$. After shifting the index, the coefficients multiplying $`p_j`$ are $`\lambda_j-\lambda_{j+s}`$, and those multiplying $`q_j`$ are $`\lambda_j-\lambda_{j-s}`$. Each list has positive part summing to $`T_s`$. An obstruction must therefore satisfy
```math
\mathbb E_\lambda[d(k-s)+d(k+s)]\le sT_s .
```
At $`s=1`$ the left side is at least the sum of the endpoint weights over all maximizing runs, counting a singleton twice. Twice $`T_1`$ is that endpoint sum plus the total variation along edges internal to the runs. Hence the internal variation is at least the endpoint sum. In particular an obstruction cannot be constant on each run.

For the mean statements it suffices to work on a positive run $`[l,r]`$. Interchanging colors reflects the signed shifts and preserves both exchanges. At $`s=1`$, $`q_k=q_{k+1}=0`$ for every positive $`k`$. Put $`p_k=a(0)b(k)+b(L-1)a(L-1-k)`$ in native cell notation, also valid for $`k=0`$. Set $`D=d(l-1)+d(r+1)\ge2`$. Summing the exact identity gives
```math
\sum_{k=l}^r L_{V_1}(k)=-2D+p_r-p_{l-1}\le-2 .
```
This includes singletons. When $`r>l`$, the variation is affine between adjacent native shifts. Giving half weight to the two endpoints instead gives the exact area derivative
```math
\int_l^r L_{V_1}(x)\,dx
=-D+\frac{p_{r-1}+p_r-p_{l-1}-p_l}{2}.
```

With equal end colors $`p_i\le1`$, the area derivative is at most minus one, and $`V_{L-1}=0`$. With a blue left end and red right end all $`p_i=0`$. The area derivative is at most minus two, and adding $`V_{L-1}/(2L)`$ raises it by at most $`(r-l)/L\lt1`$. With a red left end and blue right end the area derivative is at most zero and the endpoint exchange has slope $`-p_k\le0`$ at every positive knot. Strictly negative area derivatives along $`V_1`$ are at most $`-1/2`$. Equality at zero requires $`p_{r-1}=p_r=2`$. On that last unit interval the endpoint exchange has integral minus two. Thus the area derivative along $`U`$ is at most $`-1/L`$ in every case. At singletons the point slope of $`V_1`$ is at most minus two, and the endpoint term changes it by at most $`1/L`$.

The box and balance constraints hold at the stated amplitude since $`U`$ is a positive exchange combination with supremum norm below three. The absolute quadratic error per unit squared amplitude is at most $`9L`$ at a point and $`9L^2`$ in an interval integral. The amplitude $`1/(18L^3)`$ leaves a decrease of at least $`1/(36L^4)`$ in every such point value or integral. Division by a positive plateau length gives the assertion about real means.

On `10000011100111111110100000` the four contacts $`7,8,9,10`$ have nearest-neighbor slopes $`-1,0,1,-2`$. -2`$. On replacing every cell by $`e`$ copies, the run becomes $`[7e,10e]`$. The deficits at the adjacent native knots remain one by interpolation and $`p_{10e}=2,\ p_{7e-1}=0`$ by direct indexing of the end cells. Thus the native sum bound is sharp even for arbitrarily long plateaus. On the original word the endpoint correction in $`U`$ leaves a strictly positive slope at shift nine. The mean theorem alone leaves the full peak uncontrolled.

## A limit to the deficit bounds

On the earlier 40-cell word `0000100100111010111111110101100111000000` take weights $`(1,3,1,1,1,2)/9`$ at $`k=(-10,-9,-8,5,6,7)`$. All six shifts maximize with $`m=8`$. The weighted slope of $`G`$ is $`8/9`$. The smallest weighted upper bound on $`L_{W_s}`$ from (1)'s pointwise estimate is $`6/9`$ over native $`1\le s\le20`$. The earlier single-distance bound allows the actual number of missing neighbors at the red and blue endpoints of each maximizing pair in place of the allowance $`2s`$. Its smallest weighted upper bound across $`1\le s\le39`$ is zero. The smallest slack in the total-variation inequality is 4/9 at distance one. The earlier sign-weight and pair-sum inequalities hold as well, with weighted pair sum $`638/81`$. [Single-distance and endpoint bounds](plateau-exchanges.md#an-integer-bound-from-all-maximizing-magnitudes)

These tests also allow the weights at intermediate real distances. For native rows the deficits and missing neighbor masses interpolate between integer distances. The right-hand limit of the paired allowance at a native contact magnitude can only increase, and it is affine up to the next native distance. But the **actual** weighted slope at distance five is $`-12/9`$. Thus the flattening identity and the two families of upper estimates together cannot eliminate every candidate set of weights, even on a word known to admit descent. A proof for all words must gain information beyond those estimates. [Explicit improvement on the same word](exchange-distances.md#a-sharp-distinction-between-small-and-finite-moves)

**Checks and scope.** The verifier checks the signed slope identities, the paired upper bound, its integrated version, the boundary cancellation, the finite plateau-mean decrease and the explicit threshold directions on all balanced words through twelve cells. It recomputes the full signed peak of the 32-cell example and the boundary estimates and actual slopes on the 40-cell word. It also verifies the sharp native mean example and its dilations. Run the verifier from this directory.
```sh
python3 -I -O -B check_shift_distribution.py
```

White's bound, the continuous formulation, finite minimax and the earlier interpolation and endpoint bounds are the inputs. The distribution and boundary estimates here are deductions submitted for independent mathematical review. A bounded check of the primary papers, current bounds, formal statement and the campaign on both permanent branches and both review PRs located no earlier matching distribution theorem. General finite attainment and the exact value of the constant remain open. [Verifier](check_shift_distribution.py) · [Earlier three-distance result](three-related-distances.md) · [Bounds catalogue](https://teorth.github.io/optimizationproblems/constants/1b.html) · [Formal statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB36%C2%BB/) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1278)
