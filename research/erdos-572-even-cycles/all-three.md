# Eight-cycles in every first-coordinate lift in characteristic three

**Theorem.** Let $`q=3^m>3`$. For **every** function $`g:\mathbb F_q^2\to\mathbb F_q`$ the graph on two copies of $`\mathbb F_q^4`$ defined by

```math
u+s=xy,\qquad v+t=xy^2,\qquad z+r=g(x,y)
```

contains a simple cycle of length eight.

This concerns all ternary extensions in the [first-coordinate lift question](https://doi.org/10.5281/zenodo.25618738). We do not allow the last equation to depend on the other point or line coordinates. Other odd characteristics over general extensions, and [Erdős problem 572](https://www.erdosproblems.com/572), remain open.

We use the two-place calculation in [the earlier ternary proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/ternary.md), denoted by **T** below. Two changes make an argument for arbitrary degrees possible. First we take the largest ordinary point power, so we can discard a whole string of low digits simultaneously. Then we use a second point split that forces a one at a chosen place between two retained twos. All evaluations of integers in moments are modulo three.

## 1. Point digits in a single interval

Suppose no eight-cycle exists. Write $`P_i=3^i`$, $`L=(q-1)/2`$. Use reduced field polynomials. Subtract a reference column $`g(x,y_0)`$. By the alternating paths and the degree estimate recalled in [the finite-order proof, Section 1](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/medium.md), every exponent of $`x`$ now has digit sum at most $`m+1`$. By T there is a point exponent with at least three digits equal to two. Apply a common output Frobenius to make one of those digits the highest. This permutes the last coordinates and rotates all the point exponents. Select the **largest ordinary** point exponent $`N`$ and write $`a(Y)`$ for its coefficient.

As in Section 1 of the finite-order proof, $`N>2\cdot3^{m-1}`$ and its highest digit is two. The ordinary-degree extraction there applies for every $`m`$, since a reduced coefficient of total ordinary degree $`2N`$ requires two copies of the largest power, with no reduction. In particular:

* $`N`$ has at least two twos. Otherwise there is also a digit one and the characteristic-three argument in the [leading digit theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/digits.md) gives a contradiction.
* $`a`$ is nonconstant, with zero sum. In each cyclic ordering its maximum positive exponent lies strictly between $`L`$ and $`q-1`$ and has at least two twos, by applying the [direction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/dual.md) and [simultaneous](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/leading-pair.md) arguments to the original single-digit splits of $`N`$. We rotate only after extraction in the point variables.

In the first path family of T we take the coefficient of $`U^{2N-K}V^K`$. As in T, Section 1, divide the digits into consecutive blocks. At a block of length $`b`$ with local values $`N_0,K_0`$ require

```math
0\le K_0\le 2N_0,\qquad K_0<3^b,\qquad 0\le 2N_0-K_0<3^b.
\tag{1}
```

A split $`j+k=K`$ with nonzero binomial multiplier cannot carry across block boundaries. Indeed each index is digitwise bounded by $`N`$, and the bound $`2N_0\lt K_0+3^b`$ excludes an outgoing carry if none entered. Start at the units position.

There is a zero digit in $`N`$, since otherwise the digit sum would be at least $`m+2`$. Above the highest zero consider the final run of nonzero digits. A block ending at this zero can have $`K_0=0`$ no matter where the block starts. Outside the block take single digits, with $`K_i=2`$ at every two and zero elsewhere. If the run has at most two twos, keep exactly two twos in all by choosing the starting point of the block appropriately. In detail, retain all twos after the zero and enough of the lowest twos before the zero to reach two in total, starting the block immediately after the last retained low two, or at the units place if none are needed. The split then has the two-place form in Section 1 of T and is impossible by its Sections 2–4, as in [the reduction at order 243](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/medium.md).

Thus the final run has $`s\ge3`$ twos. Set $`K_0=0`$ on the entire prefix through the highest zero. Let $`S`$ be the positions of the remaining twos, and put $`X=\sum_{i\in S}2P_i`$. We have $`m\ge2s-1`$. By a common Frobenius applied **to the extracted identities**, move the lowest retained two to position zero. In these coordinates

```math
0\in S,\qquad m-1\notin S,\qquad
\text{every place strictly between }0\text{ and }\max S\text{ outside }S
\text{ was a one.}
```

Call such places *interior*. Write $`j\preceq X`$ for digitwise comparison. The following two choices are available, specified in the rotated coordinates. Use (1) before rotation.

* At $`K=X`$, the positive point indices are $`j,X-j`$ with $`j\preceq X`$, omitting $`0,X`$.
* At $`K=X+2P_i`$ for any interior $`i`$, the indices are $`j+P_i,X-j+P_i`$ for **all** $`j\preceq X`$. The one in the point power at $`i`$ forces both indices to take that digit.

Every paired point binomial multiplier in these lists is one. This follows at a two from $`\binom2v\binom2{2-v}=1`$ in the field, and the other digits are forced.

## 2. Direction digits and the first point split

Write $`D`$ for the largest exponent of the rotated $`a(Y)`$. Thus $`L\lt D\lt q-1`$. Take a further coefficient $`M^{2D-H}R^H`$ with $`H=2h`$ positive and both exponents at most $`q-1`$. Only two copies of $`D`$ occur. As in T let

```math
b_r=\binom Dr\binom D{H-r}\quad (0\le r\le H),
```

allowing common rescaling. Their sum will always be zero. If $`D`$ has a zero digit, set $`H`$ to zero on the prefix through the highest zero as in (1). Otherwise take an empty prefix. In the remaining suffix let $`T`$ be the positions of the twos in $`D`$ and put $`H=\sum_{i\in T}2P_i`$. The set $`T`$ is nonempty since $`D>L`$. It is proper since $`D\lt q-1`$. Now $`b_r=[r\preceq H]`$.

For clarity we recall the path moment. For a nonsquare $`C`$ and $`v\ne0`$ put $`t=C/v`$, $`\tau=1/(1-v^2/C)`$. Set

```math
E_{j,r}(v)=t^r+\tau^j(v^r-t^r),\quad
\mathcal B(B,D')=\sum_v B_vD'_v+\left(\sum_v B_v\right)\left(\sum_v D'_v\right).
```

For either list of positive point indices $`(j,k)`$ in Section 1 we have

```math
0=C^{-h}\sum_{r=1}^{H-1} b_r
\sum_{(j,k)}\mathcal B(E_{j,r},E_{k,H-r}).
\tag{2}
```

For $`K=X`$, equation (4) of T evaluates this right hand side as

```math
W+2b_h+2b_0 Z(X,H)+F.
\tag{3}
```

Here $`W,F`$ are $`W,F_0`$ of T, Section 2. Explicitly, with $`z^\sharp`$ the representative in $`\{1,\ldots,q-1\}`$ modulo $`q-1`$,

```math
W=\sum_{r=0}^{H} b_r
\left(\binom{L+r-h}{X}-\binom{(r-h)^\sharp}{X}\right).
```

For even $`r`$ take the four numbers

```math
A_r=L+r/2,\qquad B_r=r/2,\qquad C_r=L-r/2,\qquad D_r=q-1-r/2
```

with signs $`+,-,-,+`$. Define $`Z(j,r)`$ as $`(-1)^j`$ times the signed sum of the four binomials with these tops and bottom $`j`$. For odd $`r`$ take $`Z=0`$. Then

```math
F=\sum_{r=0}^{H} b_r\sum_{j\preceq X} Z(j,r)Z(X-j,H-r).
```

The derivation of (3) in T uses $`\sum_{j\preceq X}\tau^j=(1-\tau)^X`$ and $`\sum_{j\preceq X}1=0`$, both valid for any nonempty $`S`$. The endpoint corrections are multiplied by $`b_0=b_H`$. We also use (3) when $`H=q-1`$ with $`b_0=0`$. In this case omit the endpoint term entirely. Every contributing $`r`$ is interior so the required differences $`r-h`$ still lie strictly between $`-L`$ and $`L`$.

### Counting for the chosen suffix

Write $`w=|S\cap T|`$, $`t_0=|T\setminus S|`$. Call an open cyclic gap between successive members of $`S`$ occupied if it meets $`T`$. Let $`g_0`$ be the number of occupied gaps. By the cyclic subtraction of T, Section 3,

```math
\begin{aligned}
W&=[S=T]-R_0,\\
R_0&=\begin{cases}
0&\text{if some occupied gap is followed by a member of }S\cap T,\\
(-1)^{g_0}&\text{otherwise},
\end{cases}\\
Z(X,H)&=[S\subseteq T]+[S\cap T=\varnothing].
\end{aligned}
\tag{4}
```

The same product of two-state matrices applies for any number of positions. Each occupied gap contributes $`P=\left(\begin{smallmatrix}2&1\\1&2\end{smallmatrix}\right)`$ since $`P^2=P`$. At a shared position the matrix has both rows $`(0,1)`$. At an unshared position of $`S`$ it has rows $`(0,0),(0,1)`$.

We give the corresponding count for $`F`$ to include all sizes of $`S`$. At a position of $`S`$ the two selected top digits must add to two. This is the digit convolution in T, Section 3. For each even $`r\preceq H`$ the incoming parity $`c_i`$ of the lower digits of $`r`$ is the same as for $`H-r`$. The four digits at position $`i`$ for $`r`$ are, modulo three,

```math
1-c_i-r_i,\qquad c_i-r_i,\qquad 1+c_i+r_i,\qquad -1-c_i+r_i .
\tag{5}
```

For $`a>0`$ free ternary places, the even and odd counts are $`(3^a+1)/2=-1`$ and $`(3^a-1)/2=1`$ in the field. Using (5) gives the following contributions, including reversals.

* The diagonal pairs require disjointness. All incoming parities at $`S`$ must be equal, so every gap must have even parity. The contribution is $`2(-1)^{g_0}`$ in that case.
* $`AB,CD`$ require $`S\subseteq T`$ and then allow all even choices. They contribute $`-4(-1)=1`$.
* $`AC,BD`$ force $`r_i=[i\in T]`$ at each $`i\in S`$. Their sign factor is $`-4`$. This gives $`(-1)^w`$ if $`t_0>0`$, or $`-[w\text{ even}]`$ if $`t_0=0`$.
* $`AD,BC`$ require $`S\subseteq T`$. At each member of $`S`$ they force a unique even digit given the incoming parity. They contribute $`-1`$ if $`t_0>0`$ and $`1`$ otherwise.

Substituting in (3), where $`b_0=b_h=1`$, gives necessary conditions:

| Relation | Necessary condition |
| --- | --- |
| Disjoint | $`g_0`$ even |
| $`S\subseteq T`$ | $`s`$ odd |
| $`T\subsetneq S`$ | $`|T|`$ even |
| $`0\lt w\lt s`$ and $`t_0>0`$ | $`R_0=0`$ for even $`w`$, and $`R_0=1`$ for odd $`w`$ |

Call the last row partial overlap.

## 3. A forced point digit

**Claim.** In the disjoint case (2) is impossible. In a partial overlap with $`R_0=0`$, no interior position can belong to $`T`$.

Here is the proof. In the disjoint case the necessary condition gives at least two occupied gaps. Choose one other than the gap ending at zero and let $`i`$ be its first position in $`T`$ in increasing order. In the partial case suppose some interior $`i`$ belongs to $`T`$ and use that position. In both cases use the second point split $`K=X+2P_i`$ from Section 1, with the same direction split as in Section 2.

Rotate the **completed** coefficient identity to put $`i`$ at the units place. This is allowed since all the retained splits are digitwise and the identity holds for every nonsquare $`C`$. More explicitly, Frobenius on the entries rotates the positive exponents of $`\tau,v,t`$ while keeping their bases fixed, and rotates $`h`$ since its digits are the indicators of $`T`$. All cyclic gap relations are preserved. Temporarily use these rotated coordinates. Thus $`0\in T\setminus S`$. The point indices are now $`1+j,1+X-j`$ over all $`j\preceq X`$.

### The sum of products

Extend the $`r`$ sum of (2) to both endpoints with the actual entry $`E_{j,0}=1`$. This does not change the pairing since $`\mathcal B`$ kills a constant list in either argument. With $`u=v^2/C`$, summing over the point indices gives

```math
\sum_{j\preceq X}\tau^{1+j}=\tau(1-\tau)^X,\qquad
\sum_{j\preceq X}1=\sum_{j\preceq X}\tau^{2+X}=0
```

where in particular the sum of the identical product powers $`\tau^{2+X}`$ is zero. On expanding the products of the two entries, the mixed terms are the multiples of $`\tau(1-\tau)^X`$. The terms involving $`t^H`$ sum to zero over $`r`$ because $`\sum_r b_r=0`$. Thus the normalized sum of products is

```math
2\sum_{r\preceq H}\sum_{v\ne0}\tau(1-\tau)^X u^{r-h}
=-2\sum_{r\preceq H} I(X+1,1+r-h),
\qquad I(j,e)=\sum_{v\ne0}\tau^j u^e .
```

Here we exchanged $`v,t`$, used $`r\leftrightarrow H-r`$ and $`1-\tau=-u\tau`$. For $`-L\lt e\le L`$ and $`0\lt j\lt q-1`$ we have

```math
I(j,e)=(-1)^j\left(\binom{L+e}j-\binom{e^\sharp}j\right)
```

as in T, also at $`e=L`$ by $`I(j,L)=-I(j,0)`$. Here $`h\le L-1`$ and $`X+1`$ is odd. In the sum for the first binomial, the addition of one to $`L+r-h`$ cannot carry out of the units place in a contributing term, as it would leave a zero there. A position in $`S\setminus T`$ then has digit one, making that binomial zero.

Write $`R_1`$ for the sum of the second binomials. The sum of products is therefore $`-2R_1`$. In the cyclic subtraction for $`R_0`$ replace just the units matrix by

```math
Q=\begin{pmatrix}0&0\\1&-1\end{pmatrix}.
```

Indeed the units digit before incoming borrow is $`1+r_0-1=r_0`$, and the binomial at that digit weights the transition by the resulting digit itself. For incoming borrow zero the weights sum to zero. For incoming borrow one they give one for no outgoing borrow and two for a borrow. As before, when the difference is zero the all-zero representation contributes nothing.

In the disjoint case $`Q`$ occurs at the first occupied position of its gap. Since $`QP=Q`$ and its lower right entry is $`-1`$, this gives $`R_1=R_0=1`$. In the partial case a gap followed by a shared position has a zero product with the matrix there. This persists if one $`P`$ in the gap is replaced by $`Q`$, since both have zero row sums. Thus $`R_1=0`$.

### The product of sums

First use the formal $`Z`$ values from Section 2 for all $`r`$. At $`r=0`$ the true single sum is $`-1`$, while $`Z(1+j,0)=1`$. Correcting the two endpoints therefore adds

```math
-4\sum_{j\preceq X} Z(1+j,H)
=-4[S\cap T=\varnothing].
\tag{6}
```

Indeed, for each of the four binomial tops $`B`$ at $`H`$ the sum of $`(-1)^{1+j}\binom B{1+j}`$ equals minus the units digit of $`B`$ times the indicator that its digits on $`S`$ are all zero. This follows from the alternating binomial sum at each digit. Only $`B_H=h`$ in the disjoint case contributes, with sign minus and units digit one.

In the formal count, the conditions on $`S`$ are unchanged. There is an extra factor, the product of the two top digits at the units place, since both bottom digits there are one. Write $`a=r_0`$. Formula (5) gives units digits

```math
(1-a,-a,1+a,-1+a),\qquad
(a-1,1+a,-a,1-a)
```

for the two lists. The four signed terms $`AC,CA,BD,DB`$ together therefore have weight $`-(a-1)^2`$. They contribute $`-2`$ times the number of assignments on the other $`t_0-1`$ free positions with parity $`w\bmod 2`$, since $`a`$ has to be zero or two. In the partial case $`w`$ is even by the last row of the table when $`R_0=0`$. This count is one if $`t_0=1`$ and minus one otherwise, hence the contribution is nonzero. There are no other contributions in the partial case, proving the claim there.

In the disjoint case $`t_0\ge2`$, so the contribution just computed is $`2`$. The diagonal pairs also contribute. Either $`AA,CC`$ or $`BB,DD`$ apply according to the common incoming parity on $`S`$. In either case their sum of weights at the units place is $`-(-1)^a`$. All gaps must have even parity. If the chosen gap has $`b`$ free positions including the units place, its weighted count is $`-2`$ for $`b=1`$, and $`(-2)(-1)+1=0`$ otherwise. The other occupied gaps give $`(-1)^{g_0-1}=-1`$. The diagonal contribution is therefore $`-[b=1]`$ in the field.

Combining the sum of products, (6) and the two formal contributions gives $`-2-4+2-[b=1]`$, nonzero for either choice. This proves the claim.

## 4. Reducing to a single digit one

Return to the coordinates of Section 1, with $`0\in S`$. Use the first point split. At any digit one in the direction suffix we may change the corresponding digit of $`H`$ from zero to two. In the two direction indices $`r,H-r`$ this forces one each, so $`r-h`$ is unchanged and the paired weights remain one on the shifted list. Thus $`W`$ and $`b_h`$ stay unchanged, and $`b_0`$ becomes zero. The formulas of Section 2 apply with parity reversed by each forced one and, at any shifted position of $`S`$, with both digits there fixed at one instead of zero.

If $`T\subsetneq S`$, its size must be even. The top position is outside $`S`$ and in the suffix, so there is a one there. Shift this position. Only $`AC,BD`$ and their reversals can enter $`F`$. Their contribution changes from $`-1`$ to zero, since all positions are forced and the parity becomes odd. Originally $`Z(X,H)=0`$, so this contradicts (3).

For partial overlap, $`Z(X,H)=0`$ and $`F=(-1)^w`$. A shift at any one outside $`S`$ would reverse the sign of $`F`$, impossible. The same holds at any one in $`S`$ if at least two positions of $`S`$ are unshared. Indeed $`AC,BD`$ pass the shifted position with the digit fixed at one and the remaining unshared position still forbids $`AB,CD,AD,BC`$ and their reversals. A shared position rules out diagonal pairs.

Consequently in the partial case the following alternatives exhaust the possibilities.

* If the prefix through the highest zero is nonempty, the units position is unshared. No one occurs in the suffix, since any such one in $`S`$ would be a second unshared position. Thus $`T`$ is a terminal interval ending at $`m-1`$. If $`R_0\ne0`$, the only occupied gap is the one ending at the units position. Indeed any other occupied gap would be followed by a position in the same terminal interval. This gives $`R_0=-1`$, which is forbidden. If $`R_0=0`$, there is an occupied gap followed by a shared position. It cannot end at zero, so it contains an interior member of $`T`$, contradicting Section 3.
* If there is no zero, exactly one position $`j`$ of $`S`$ is unshared and its digit is one. Every other digit is two. If $`R_0\ne0`$, every occupied gap must precede $`j`$, giving again $`R_0=-1`$. Therefore $`R_0=0`$ and $`w=s-1`$ is even. Section 3 excludes every interior position, since it would necessarily belong to $`T`$. Thus $`S=\{0,\ldots,s-1\}`$. The only occupied gap ends at zero, so $`j\ne0`$.

Finally suppose $`S\subseteq T`$. There can be no zero in $`D`$ because $`0\in S`$. Here $`s`$ is odd. If there are two ones, shift both at once. The counts in $`F`$ are unchanged. The two fixed odd digits preserve the required total parity, and the choices forced at $`S`$ in the $`AD,BC`$ pairs remain uniquely determined and even. The nonzero endpoint term $`2Z(X,H)=2`$ disappears, a contradiction. Hence $`D`$ has exactly one one, at a place outside $`S`$, since $`D\lt q-1`$.

In all remaining cases $`s`$ is odd and $`D=q-1-P_j`$ for some $`j>0`$. If $`j\in S`$ then $`j-1\in S`$ as well.

## 5. Two adjacent direction digits

Group $`i=j-1`$ and $`j`$ into a block of radix nine. There $`D`$ has value five. Use $`H`$ with digit two elsewhere and block value four or six. Both choices satisfy (1) for the direction indices. The normalized block weights for $`r`$ are

```math
\begin{array}{c|c|c}
H_{\rm block}&r_{\rm block}&\text{weights in order}\\ \hline
4&0,1,2,3,4&1,1,2,1,1\\
6&1,2,3,4,5&1,1,2,1,1.
\end{array}
```

Both tables come from dividing by two. Passing from four to six shifts both indices up by one in the block. Thus $`W`$ and $`b_h=2`$ are unchanged. For six there is no endpoint. For four the endpoint multiplier $`b_0`$ is one, and $`Z(X,H)=[i\notin S]`$. To see this, $`h`$ has local digits two and zero, and ones elsewhere. At a member of $`S`$ outside the block only the top $`L+h`$ can have digit two. At $`i`$ it has zero, and $`j\in S`$ would already imply $`i\in S`$.

Write $`F_4,F_6`$ for the respective product terms. At positions of $`S`$ outside the block the two incoming parities are equal and the digits add to two. Hence diagonal pairs are impossible and all other rules for a shared position in Section 2 apply.

**If $`i\notin S`$**, neither position is selected. The total weight in the block is zero and the difference between the even and odd weights is $`2`$ for four and $`-2`$ for six. Each other free position has total weight zero and parity difference one. Thus for four the even and odd counts on the free positions including the block are one and minus one. The $`AB,CD`$ pairs including reversals contribute $`-4`$ by the even count over all positions. The $`AC,BD`$ pairs force $`s`$ odd digits and contribute $`4`$ by the odd count outside $`S`$. The $`AD,BC`$ pairs force even digits and contribute $`4`$. Hence $`F_4=1`$. For six every count reverses sign, so $`F_6=-1`$. The difference between (3) for six and four is $`-1-1-2`$, nonzero.

**If $`i\in S`$**, let $`e`$ be the number of members of $`S`$ outside the block and $`f=m-2-e`$ the number of other positions outside it. Here $`e\ge1`$ and $`f\ge1`$ because $`s\ge3`$ and $`m\ge2s-1`$. At $`i`$ the incoming parities agree but the two digits add modulo three to one or zero, according as the block total is four or six. Thus $`AB,CD`$ cannot enter by (5).

The $`AC,BD`$ pairs require the two digits at $`i`$ to be equal. This occurs just at the central choice of weight two, with both block indices two or both three. It also passes the test at $`j`$ if selected, since the indices agree there and have equal incoming parity. The $`e`$ other selected digits are all forced to one. The remaining $`f`$ free places must furnish one parity for four and the other for six. The contributions are therefore $`-8`$ times opposite nonzero counts, so they are unequal.

For $`AD,BC`$ and their reversals, (5) requires the difference between the two digits at $`i`$ to be one of the two nonzero residues, uniquely specified by the pair and the incoming parity. This selects exactly two noncentral choices differing by three for each pair. If $`j`$ is selected, neither works. The incoming parities there are opposite since the two lower digits sum to one or three. Formula (5) would now require the digits at $`j`$ to agree, whereas they are zero and one. If $`j`$ is unselected, for each assignment of the $`f`$ free places exactly one of the two choices gives even total parity. Indeed the later selected digits are uniquely forced and even, and the two choices have opposite parity. Each pair thus has $`3^f=0`$ choices in the field.

It follows that $`F_4\ne F_6`$, while both endpoint contributions are zero, again contradicting (3). This eliminates the last case and proves the theorem.
