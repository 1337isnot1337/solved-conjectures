# Two large ternary digits cannot lead

Let $`F=\mathbb F_q`$, $`q=3^m>3`$, and consider the graph on two copies of $`F^4`$ with incidence equations

```math
u+s=xy,\qquad v+t=xy^2,\qquad z+r=g_y(x).
```

Delete from $`g_y(x)`$ the terms with coefficient independent of $`y`$. As in the [leading digit theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/digits.md), select $`N`$ of maximal digit sum among the remaining powers of $`x`$, breaking ties by largest ordinary exponent.

**Theorem.** In the absence of a simple eight-cycle, $`N`$ has at least three ternary digits equal to two.

Thus all columns of prime-field degree at most five after a common subtraction give an eight-cycle. In particular this holds for **arbitrary** columns at order 81. Indeed the alternating paths force each difference of two distinct columns to be planar. The [general degree estimate](https://arxiv.org/abs/2407.04570v2) with the identity as outer function bounds its degree by $`m+1`$. This last bound also follows directly by taking $`m+2`$ differences in the inversion formula of the [small-order proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/small.md), without the frequency-independence step. The lift problem for arbitrary proper odd extensions and [Erdős problem 572](https://www.erdosproblems.com/572) remain open.

## 1. Extracting the coefficients

Assume that no eight-cycle exists. The leading digit theorem requires at least two digits equal to two. Suppose there are exactly two, at the positions of a set $`S`$. Put $`L=(q-1)/2`$. We can assume $`m\ge3`$ by the [order-nine result](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/small.md).

Use the first path family of the [simultaneous restriction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/leading-pair.md). Thus $`t=C/s`$, $`s\in F^\times`$, $`C`$ nonsquare, $`\tau=-t/(s-t)`$. Starting at first coordinate $`U`$, use directions $`M+Rs,M+Rt`$ and steps $`\tau V,(1-\tau)V`$, subtracting the common displacement along $`M`$. Set $`X=\sum_{i\in S}2\cdot3^i`$. Extract the coefficient of $`U^{2N-X}V^X`$ in the quadratic moment. This is the smallest split in the [direction proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/dual.md). Write $`j\preceq X`$ for digitwise comparison. The paired binomial factors for $`j,X-j`$ are one for $`j\preceq X`$ and zero otherwise.

Apply a common Frobenius to the extracted identities so that one of the two positions of $`S`$ moves to the units position. Relabel $`S,X,j`$ by this rotation. In particular $`S=\{0,b\}`$ with $`0<b<m`$. Write $`D`$ for the largest ordinary exponent in the rotated coefficient of $`x^N`$. Its set $`T`$ of digits equal to two has at least two members and is a proper subset of the positions. Indeed the simultaneous restriction gives this for the maximum in any cyclic ordering. In the rotated ordering use weights $`3^i+\epsilon`$ with $`\epsilon>0`$ sufficiently small.

Choose an even exponent $`H=2h`$ with $`0<H<q-1`$ and $`0\le 2D-H\le q-1`$. Extract the further coefficient of $`M^{2D-H}R^H`$. Only two copies of the leading direction term can contribute, since the required ordinary degrees sum to $`2D`$ and every reduction decreases that sum. Define

```math
B(z)=\sum_{r=0}^{H} b_r z^r,\qquad
b_r=\binom Dr\binom D{H-r}
```

up to a common nonzero multiplier. In the choices below $`b_0=b_H=1`$ and $`B(1)=0`$. We obtain

```math
0=\sum_{r=1}^{H-1} b_r
\sum_{\substack{j\preceq X\\0<j<X}}
\mathcal B(E_{j,r},E_{X-j,H-r}),\qquad
E_{j,r}(s)=t^r+\tau^j(s^r-t^r),
\tag{1}
```

with $`\mathcal B(V,W)=\sum_s V_sW_s+(\sum_s V_s)(\sum_s W_s)`$. The endpoints are omitted since each path entry has positive powers in both step and direction scales.

We will specify $`H`$ by disjoint blocks of consecutive digits. In a block of size $`d`$, with digits of $`D,H`$ representing integers $`D_0,H_0`$ in that block, use

```math
0\le H_0\le 2D_0,\qquad H_0<3^d,\qquad 2D_0-H_0<3^d.
\tag{2}
```

Then the two subexponents adding to $`H`$ cannot carry across block boundaries. At the lowest block an outgoing carry would require at least $`H_0+3^d>2D_0`$, and we proceed by induction. Thus the paired binomial polynomial factors into the corresponding block polynomials, with the variable raised to the place value at each block start. Internal carries in a block are allowed.

## 2. A formula for the moment

Normalize (1) by $`C^h`$. For $`u=s^2/C=s/t`$ set $`I(j,e)=\sum_{s\ne0}\tau^j u^e`$. As in (2) of the [fourth-power calculation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/four.md), for $`-L<e<L`$ and $`0<j<q-1`$ we have

```math
I(j,e)=(-1)^j\left(\binom{L+e}j-\binom{e^\sharp}j\right)
```

where $`e^\sharp`$ is the representative in $`\{1,\ldots,q-1\}`$ modulo $`q-1`$. This uses $`I(j,e+L)=-I(j,e)`$ and $`\binom{q-1}j=(-1)^j`$. The same proof by summing over the nonsquare ratios applies in characteristic three.

For even $`0\le r\le H`$, define

```math
Z(j,r)=(-1)^j\left(
\binom{L+r/2}j-\binom{r/2}j-\binom{L-r/2}j+\binom{q-1-r/2}j
\right).
\tag{3}
```

For $`j,r>0`$ this is $`C^{-r/2}\sum_s E_{j,r}(s)`$. Odd $`r`$ have zero sum by negation. We also have $`Z(0,r)=0`$ and $`Z(j,0)=1`$ for $`j>0`$, the latter only a formal endpoint convention. Write

```math
\begin{aligned}
W&=\sum_{r=0}^{H}b_r\left(\binom{L+r-h}{X}-\binom{(r-h)^\sharp}{X}\right),\\
F_0&=\sum_{\substack{0\le r\le H\\r\ {\rm even}}} b_r
 \sum_{j\preceq X} Z(j,r)Z(X-j,H-r).
\end{aligned}
```

The normalized right side of (1) is

```math
4W+2b_h+8Z(X,H)+F_0.
\tag{4}
```

To see this, $`\sum_{j\preceq X}\tau^j=(1-\tau)^X`$ and $`\sum_{j\preceq X}1=0`$. Thus expanding the sum of products, deleting the two $`j`$ endpoints and exchanging $`s,t`$ gives, for each interior $`r`$,

```math
2\big(I(X,r-h)+I(X,h-r)-I(0,r-h)-2I(X,h)\big).
```

This is the same expansion as (4) in the fourth-power calculation. Summing with $`b_r`$, the full range gives $`4W+2b_h`$ by symmetry, $`B(1)=0`$ and $`I(0,r-h)=-\mathbf1_{r=h}`$. Removing the endpoints adds $`4Z(X,H)`$. For the products of sums, $`\sum_{j\preceq X}Z(j,H)=-Z(X,H)`$ by interchanging $`s,t`$. Hence each formal $`r`$ endpoint in $`F_0`$ contributes $`-2Z(X,H)`$, giving the other $`4Z(X,H)`$.

## 3. The first split

First take $`H=\sum_{i\in T}2\cdot3^i`$. Each digit is a separate block in (2). Thus $`b_r=1`$ if $`r\preceq H`$, zero otherwise, and $`b_h=1`$. All counts in what follows are reduced modulo three. We use brackets for indicators.

By (3) and the digit rule,

```math
Z(X,H)=[S\subseteq T]+[S\cap T=\varnothing].
```

In $`W`$ the first sum is $`[S=T]`$. Indeed the digits of $`L+r-h`$ are those of $`r`$ on $`T`$ and one elsewhere. Both positions in $`S`$ must be two, and any free digit on $`T\setminus S`$ kills the count.

For the second sum in $`W`$, write $`R_0`$ for the number of $`r\preceq H`$ such that $`(r-h)^\sharp`$ has digit two at both positions of $`S`$. Use cyclic subtraction, with states 0 and 1 for the incoming borrow. For $`r=h`$ the desired all-twos representation uses a borrow throughout, and the alternative all-zeros representation does not pass the test. For other $`r`$ the cyclic borrow is unique. In order of increasing positions, the matrices counting choices from incoming to outgoing borrow are

```math
\begin{array}{c|c}
\text{positions}&\text{matrix}\\ \hline
\text{outside } S\cup T & I_2\\
T\setminus S & P=\begin{pmatrix}2&1\\1&2\end{pmatrix}\\
S\cap T & \begin{pmatrix}0&1\\0&1\end{pmatrix}\\
S\setminus T & \begin{pmatrix}0&0\\0&1\end{pmatrix}.
\end{array}
```

For example on $`S\cap T`$ the digit minus one minus the borrow must equal minus one, leaving one possible digit for either incoming state. The cyclic count is the trace of the product. Since $`P^2=P`$, write $`g`$ for the number of the two open cyclic gaps between positions in $`S`$ that meet $`T\setminus S`$. If any such gap is followed by a position of $`S\cap T`$, then $`R_0=0`$, since the row sums of $`P`$ vanish. Otherwise $`R_0=(-1)^g`$. Thus $`W=[S=T]-R_0`$.

### The remaining sum

For even $`r\preceq H`$ let $`l=H-r`$. The inner sum of $`F_0`$ is particularly short. In (3) call the four top arguments of the binomials $`A,B,C,D`$, with signs $`+,-,-,+`$ in that order. For each ordered pair of arguments, one from $`r`$ and one from $`l`$, count it with its sign product if their digits add to two at **both** positions of $`S`$. This gives precisely the inner sum. In fact $`(-1)^X=1`$, and each digit convolution gives $`\binom{a+b}2`$ for digits $`a,b`$, equal to $`[a+b=2]`$ in the field.

Let $`c_i`$ be the parity of the digits of $`r`$ strictly below position $`i`$, starting and ending with zero since $`r`$ is even. This is also the parity for $`l`$. For the four arguments at $`i`$ their digits are congruent modulo three to

```math
1-c_i-r_i,\quad c_i-r_i,\quad 1+c_i+r_i,\quad -1-c_i+r_i .
\tag{5}
```

Indeed the digit of $`r/2`$ is $`(r_i-c_i+3c_{i+1})/2`$, and the carry into $`L+r/2`$ and the borrow into $`L-r/2`$ are both $`c_i`$. The latter follows by comparing the lower part of $`r/2`$ with $`(3^i-1)/2`$.

Write $`\sigma=[i\in T]`$ and $`c=c_i`$. Substituting $`l_i=2\sigma-r_i`$ into (5) gives the following requirements at each position in $`S`$. For reversed pairs interchange the roles of the two indices, replacing $`r_i`$ by $`l_i`$ in the requirements.

```math
\begin{array}{c|l}
AA,CC & \sigma=0,\ c=0\\
BB,DD & \sigma=0,\ c=1\\
AB,CD & \sigma=1\\
AC,BD & r_i=\sigma\\
AD,BC & \sigma=1,\quad r_i=-c\text{ for }AD,\quad r_i=2+c\text{ for }BC
\end{array}
```

The last row uses residues modulo three, so its forced digits are even. Let $`w=|S\cap T|`$. For $`|T|\ge2`$ the resulting counts are

```math
F_0=\begin{cases}
2(-1)^g+1 & w=0,\\
-1 & w=1,\\
1 & w=2 .
\end{cases}
\tag{6}
```

Here are the details. A group of $`t>0`$ free digits has $`(3^t+1)/2=-1`$ choices of even parity and $`(3^t-1)/2=1`$ of odd parity in the field. The diagonal pairs require disjointness and even parity in each gap, contributing $`2(-1)^g`$. The four ordered pairs from $`AB,CD`$ contribute $`-4(-1)=1`$ if $`w=2`$ and zero otherwise. Those from $`AC,BD`$ contribute $`(-1)^w`$ when at least one free digit remains, since the forced digits have parity $`w`$ and the sign factor is $`-4`$. For $`T=S`$ they contribute $`-4=-1`$. Finally the pairs from $`AD,BC`$ require $`w=2`$ and contribute $`4(-1)=-1`$ for $`T\ne S`$, or $`4=1`$ for $`T=S`$. The disjoint case is valid also when $`|T|=1`$.

If $`w=2`$, then $`W=0`$ whether $`T=S`$ or not, and (4) is nonzero. If $`w=1`$, then $`R_0`$ is zero or minus one, since at least one gap is occupied and only one can precede a position in $`S\setminus T`$. Again (4) is nonzero. If $`w=0`$, (4) vanishes only for $`g=2`$. Hence $`T`$ is disjoint from $`S`$ and meets both open gaps.

## 4. A split across several digits

Let $`i`$ be the last position of $`T`$ in the gap $`0<i<b`$. If a digit of $`D`$ at a position $`k`$ with $`i<k\le b`$ is zero, group positions $`1,\ldots,k`$ into one block and set its $`H`$ value to zero. This satisfies (2) since its highest digit in $`D`$ is zero. Leave the other digits as before. The calculation of Section 3 now applies with the set of twos of $`H`$ contained in just the other gap, still nonempty. This is impossible.

Thus positions $`i+1,\ldots,b`$ all have digit one in $`D`$. Group positions $`i,\ldots,b`$ into one block. Put $`Q=3^{b-i}`$ and $`v=(Q+1)/2`$. In this block $`D_0=Q+v`$. Choose $`H_0=Q+1`$, so $`2D_0-H_0=2Q<3Q`$, as required. All other positions are unchanged. The paired polynomial for the block, normalized to constant one, is

```math
1+z+2z^v+z^Q+z^{Q+1}.
\tag{7}
```

If both subexponents are below $`Q`$ they are at most $`v`$ and must both equal $`v`$. Otherwise the possibilities are $`0,Q+1`$ and $`1,Q`$ in either order. The digit binomials give coefficients $`1`$ at the central term and $`2`$ at the four others before normalization.

Now $`b_h=2`$ and $`Z(X,H)=1`$. Indeed the half-block $`v`$ has a two followed by ones below the top position $`b`$, with zero at $`b`$. The units digit of $`h`$ is zero, so in (3) only the last binomial can contribute at $`X`$, and it does contribute. The first sum in $`W`$ is zero by the units position as well.

For the second sum in $`W`$, over positions $`i,\ldots,b-1`$, the effective signed differences between the block index and $`v`$ are $`-v,1-v,0,v-1,v`$ with weights $`1,1,2,1,1`$. All have absolute value below $`Q`$, and even after subtracting the incoming borrow all lie between $`-Q`$ and $`Q-1`$. Thus the matrix giving the borrow into $`b`$ is

```math
\begin{pmatrix}4&2\\2&4\end{pmatrix}=-P.
```

This simply takes the sign of the full block difference after the incoming borrow. At $`b`$ the result digit is two exactly for a borrow, which persists on output. The former matrix below $`b`$ for these positions was $`P`$. The cyclic weighted count is therefore the negative of the former $`R_0=1`$. We conclude $`W=1`$.

### The products of sums after grouping

Use (5) separately for $`r,l`$. At the units position both digits and both incoming parities are zero. At $`b`$ consider two possibilities.

* At any of the four noncentral choices in (7), one of $`r,l`$ has digit one at $`b`$ and the other zero. Their incoming parities there are opposite. In (5), the pairs allowed at the units position are $`AA,CC,AC,CA,BD,DB`$. Neither diagonal pair works at $`b`$, and exactly two negative pairs do. Indeed if the digit-zero side has incoming parity one these are $`AC,CA`$, and otherwise $`BD,DB`$. This gives the same inner sum for all four choices. Two choices have even block parity and two odd. Since there is at least one free digit in the other gap, the total number of even $`r`$ from these choices is $`2\cdot3^{|T|-1}=0`$ in the field.
* At the central choice $`v,v`$ both digits at $`b`$ are zero with equal incoming parities. The inner sum is $`-4+2[c_b=0]`$. Put $`\epsilon=v\bmod2`$ and let $`a`$ be the number of other positions of $`T`$ in the first gap. There are $`-(-1)^\epsilon`$ even choices of $`r`$ in the field, by the free-digit count. Of these, the number with $`c_b=0`$ is $`J=(-1)^\epsilon`$ if $`a>0`$, or $`J=-[\epsilon=0]`$ if $`a=0`$. Indeed the free digits in the first gap must have parity $`\epsilon`$, and those in the other gap must have even parity. Multiplying by the central weight two yields $`F_0=2(-1)^\epsilon+J`$.

Substitution in (4) gives $`1+2(-1)^\epsilon+J`$. For $`\epsilon=0`$ this is $`J=\pm1`$. For $`\epsilon=1`$ it is $`-1+J`$ with $`J=-1`$ or $`0`$. All are nonzero in characteristic three. This contradicts (1) and proves the theorem.
