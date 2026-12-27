# A restriction on the last run of point digits

Let $`q=p^m`$ with $`p\ge5`$ prime and $`m\ge2`$. As in the [first-coordinate lift problem](https://doi.org/10.5281/zenodo.25618738), consider the graph

```math
u+s=xy,\qquad v+t=xy^2,\qquad z+r=g(x,y)
```

on two copies of $`\mathbb F_q^4`$. Subtract a reference column $`g(x,y_0)`$ and take reduced field polynomials. Write $`d=(p-1)/2`$, $`L=(q-1)/2`$ and $`P_i=p^i`$, with the units position numbered zero.

**Theorem.** Suppose the graph has no simple eight-cycle. In any common output Frobenius rotation for which the largest ordinary point exponent $`N`$ has top digit greater than $`d`$, consider the final run of digits at least $`d`$ through that top digit. This run must contain a digit strictly between $`d`$ and $`p-1`$.

Such a rotation exists by the [leading digit theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/digits.md). Thus if every point exponent has all its digits either at most $`d`$ or equal to $`p-1`$, there is always an eight-cycle, with no restriction on the direction variable. The proof treats intermediate digits below the final run as well. It does not settle the general odd extension case or [Erdős problem 572](https://www.erdosproblems.com/572). The [characteristic-three proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/all-three.md) gives the unrestricted statement in that characteristic.

## 1. Extracting the point digits

Assume to the contrary that the run contains only $`d`$ and $`2d`$. By the degree bound in [the finite-order proof, Section 1](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/medium.md) the sum of all digits is at most $`md+1`$. Since $`d\ge2`$ and the run contains a $`2d`$, there must be a digit below $`d`$. Let $`S`$ consist of the positions of $`2d`$ in the final run. In particular $`m-1\in S`$. Put

```math
X=\sum_{i\in S}2d P_i .
```

Write $`a(Y)`$ for the coefficient of $`x^N`$. This function is nonconstant and has sum zero by the alternating paths in the leading digit theorem. Its largest exponent $`D`$ satisfies $`L\lt D\lt q-1`$. Indeed the [direction argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/dual.md) uses the admissible single-digit splits of the leading exponent, and those are still isolated by maximal ordinary degree as in Section 1 of the finite-order proof.

We use the first path moment in [the two-place calculation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/ternary.md), called **T** below, in characteristic $`p`$. Write $`j\preceq X`$ for digitwise comparison. The coefficient of $`U^{2N-X}V^X`$ comes only from two copies of $`N`$, by ordinary total degree. In the prefix through the highest digit below $`d`$, the doubled point exponent has local value below the radix of that block. On the rest of the digits $`2N-X`$ has digit $`2d`$. Thus both exponents are at most $`q-1`$.

The positive indices are $`j,X-j`$ with $`j\preceq X`$, $`0\lt j\lt X`$. Indeed at each block of radix $`b`$, the local point exponent $`n`$ and total $`k`$ satisfy $`0\le2n-k\lt b`$. A carry out would require at least $`k+b>2n`$ if none entered. Start with the prefix and then use single digits. The paired binomial multipliers are one because $`\binom{p-1}j=(-1)^j`$ at each digit. At any position $`i`$ strictly between $`\min S`$ and $`\max S`$ outside $`S`$, we can also use $`X+2dP_i`$ in place of $`X`$. Both indices must now take digit $`d`$ there, yielding the pairs

```math
dP_i+j,\quad dP_i+X-j,\qquad j\preceq X
\tag{1}
```

including the two endpoints.

## 2. The direction moment

Choose a direction total $`H=2h`$ with $`2\le H\le q-1`$ and $`0\le 2D-H\le q-1`$. The coefficient at $`M^{2D-H}R^H`$ comes only from the largest power $`D`$ in both factors. Define

```math
b_r=\binom Dr\binom D{H-r}\qquad (0\le r\le H).
```

We use only choices with $`\sum b_r=0`$. For a nonsquare $`C`$, $`v\ne0`$, $`t=C/v`$, $`\tau=1/(1-v^2/C)`$ set

```math
E_{j,r}(v)=t^r+\tau^j(v^r-t^r),\qquad
\mathcal B(B,B')=\sum_v B_vB'_v+\left(\sum_v B_v\right)\left(\sum_v B'_v\right).
```

For the first set of point indices or for (1) the following moment vanishes.

```math
C^{-h}\sum_{r=1}^{H-1}b_r\sum_{(j,k)}
\mathcal B(E_{j,r},E_{k,H-r}).
\tag{2}
```

For the first set, the expansion in T, Section 2 gives

```math
0=4W+2b_h+8b_0 Z(X,H)+F.
\tag{3}
```

For reference, $`z^\sharp`$ denotes the representative in $`\{1,\ldots,q-1\}`$ modulo $`q-1`$. The quantities in (3) are

```math
\begin{aligned}
W&=\sum_{r=0}^{H} b_r
 \left(\binom{L+r-h}{X}-\binom{(r-h)^\sharp}{X}\right),\\
F&=\sum_{r=0}^{H} b_r\sum_{j\preceq X} Z(j,r)Z(X-j,H-r).
\end{aligned}
```

For even $`r`$ define four tops $`A_r=L+r/2`$, $`B_r=r/2`$, $`C_r=L-r/2`$, $`D_r=q-1-r/2`$ with signs $`+,-,-,+`$. Then $`Z(j,r)`$ is $`(-1)^j`$ times the signed sum of the binomials with these tops and bottom $`j`$. It is zero for odd $`r`$. This gives formal values at $`r=0`$. As in T, $`Z(j,0)=1`$ if $`j>0`$. The derivation of (3) there works because $`\sum_{j\preceq X}\tau^j=(1-\tau)^X`$, $`\sum_{j\preceq X}1=0`$ and $`X`$ is even. The two endpoint corrections each have factor $`b_0=b_H`$. If $`H=q-1`$, then $`b_0=0`$ and only interior values of $`r`$ occur, so $`|r-h|\lt L`$ and the endpoint term is omitted.

### Digit parameters

Erase the prefix of $`D`$ through its highest digit below $`d`$, with empty prefix if none. Write $`n_i`$ for the remaining digits, recording zero in the erased positions. At least one $`n_i>d`$ survives because $`D>L`$, and $`n_{m-1}\ge d`$. Use the splits

```math
\max(0,n_i-d)\le h_i\le\min(n_i,d),\qquad h=\sum_i h_iP_i.
\tag{4}
```

The prefix has total zero and twice its original local value below the block radix. Elsewhere $`0\le 2n_i-2h_i\le2d`$. Thus the same argument against carries across boundaries gives the following local weights for $`r_i=u`$.

```math
b^{(i)}_u=\binom{n_i}u\binom{n_i}{2h_i-u},\quad
T_i=(-1)^{h_i}\binom{n_i}{h_i},\quad
\beta_i=b^{(i)}_{h_i}=T_i^2,\quad
\xi_i=\binom{2n_i}{2h_i}.
```

The total weight is $`\xi_i`$ and the alternating sum is $`T_i`$, by multiplying $`(1-z)^{n_i}(1+z)^{n_i}`$. All $`\beta_i`$ are nonzero. At a digit $`n_i>d`$ we have $`\xi_i=0`$ by the digit rule, so the global sum of weights is zero. Write subscripts on $`T,\beta,\xi`$ for products over sets, let $`O`$ denote the complement of $`S`$, and put $`\beta=\beta_S\beta_O=b_h`$. We will often take the smallest $`h_i`$ in (4). At a digit with $`n_i\le d`$ that just forces both indices to zero.

### Two counts

For the second sum in $`W`$, follow the cyclic borrows in $`r-h`$. At $`i\in S`$ the output digit must be $`p-1`$. Thus the outgoing borrow is one and the local weights for incoming borrow zero and one are $`\beta_i\rho_i,\beta_i`$, respectively, where

```math
\rho_i=\frac{b^{(i)}_{h_i-1}}{\beta_i}
=\frac{h_i(n_i-h_i)}{(h_i+1)(n_i-h_i+1)} .
\tag{5}
```

A negative index has weight zero. The denominators are nonzero by (4). In particular $`\rho_i=1`$ exactly when $`n_i=p-1`$. Write $`G_i`$ for the open cyclic gap immediately preceding $`i`$ among positions of $`S`$. Starting that gap with borrow one gives outgoing weights $`(\xi_{G_i}-\beta_{G_i})/2`$ and $`(\xi_{G_i}+\beta_{G_i})/2`$. Indeed the difference on the gap has symmetric weights and weight $`\beta_{G_i}`$ at zero. This includes an empty gap. Hence the second sum in $`W`$ equals $`\beta R_0`$, where

```math
R_0=\prod_{i\in S}
\frac{1-\rho_i+(1+\rho_i)\xi_{G_i}/\beta_{G_i}}2.
\tag{6}
```

When $`r=h`$, the all-zero representation contributes nothing and the all-borrow representation gives the required all-maximal digits.

For $`F`$, convolution over $`j\preceq X`$ requires the two chosen top digits at each position of $`S`$ to add to $`p-1`$, because $`\binom{u+v}{p-1}=[u+v=p-1]`$ in the field for two digits $`u,v`$. If $`c_i`$ is the parity of the lower digits of $`r`$, then the four top digits in the field are

```math
A=d+(r_i+c_i)/2,\quad B=(r_i-c_i)/2,\quad
C'=-1-A,\quad D'=-1-B .
\tag{7}
```

Indeed the carry and borrow at $`L\pm r/2`$ both equal $`c_i`$, by comparing the lower part of $`r/2`$ with $`(P_i-1)/2`$. This is also the incoming parity for $`H-r`$. Substitute $`2h_i-r_i`$ for the other digit. In the following list the letters refer to the four tops, and each rule includes reversals.

* $`AA,CC`$ require $`h_i=0,c_i=0`$, and $`BB,DD`$ require $`h_i=0,c_i=1`$.
* $`AB,CD`$ require $`h_i=d`$.
* $`AC,BD`$ require $`r_i=h_i`$.
* $`AD,BC`$ require $`h_i=d`$ and force either zero or $`p-1`$ at $`r_i`$, uniquely given the incoming parity. In fact $`r_i-h_i`$ must equal $`\pm(d+c_i)`$ modulo $`p`$ and has absolute value at most $`h_i`$.

These rules only test positions in $`S`$. All other positions have no binomial restriction in this convolution.

## 3. Partial selections

Put $`s=|S|`$, $`w=\sum_{i\in S}h_i`$. Call a selection partial when $`0\lt w\lt ds`$. The first sum in $`W`$ and $`Z(X,H)`$ are then zero. Indeed $`L+r-h`$ has digits $`d+r_i-h_i`$, at most $`d+h_i`$. For the endpoint the four tops have digits $`d+h_i,h_i,d-h_i,2d-h_i`$. None is maximal throughout $`S`$.

Only $`AC,BD`$ and their reversals enter $`F`$, forcing the digits on $`S`$ to those of $`h`$. They give

```math
F=-2\beta_S\left(\xi_O+(-1)^w T_O\right).
\tag{8}
```

This is the signed weight of the choices of parity $`w\bmod2`$ on $`O`$, multiplied by $`-4\beta_S`$.

Call a gap occupied if some $`n_i>d`$ in it. If there is no occupied gap, take the smallest choices on $`O`$. Then $`R_0=1`$ and (3) becomes $`-2\beta-4\beta[w\text{ even}]=0`$, impossible for $`p\ge5`$. Thus whenever a partial selection on $`S`$ is possible there is an occupied gap. Equations (3), (6) and (8) now give

```math
(1-2R_0)T_O=(-1)^w .
\tag{9}
```

Varying $`h_i`$ in an occupied gap leaves $`R_0`$ fixed, since the total weight in that gap is zero. At every position there with $`0\lt n_i\lt p-1`$ there are at least two consecutive choices, and $`T_i`$ changes between them. Its successive ratio is $`-(n_i-h_i)/(h_i+1)`$, never one. Thus every nonerased digit in an occupied gap is $`p-1`$.

Take the smallest choices in all other gaps. Then $`T_O=1`$ and

```math
R_0=\prod_{\text{occupied }G_i}\frac{1-\rho_i}{2} .
```

It is zero precisely when some occupied gap is followed by a selected position with $`n_i=p-1`$, independently of the choices on $`S`$. By (9), zero requires $`w`$ even and a nonzero value requires $`R_0=1`$ and $`w`$ odd. Thus **all partial choices on $`S`$ must have the same parity**.

If $`s=1`$ and $`p=5`$, a possible single digit $`n_i=d`$ on $`S`$ needs separate attention. In that case (4) permits the partial value one, so the sole gap is occupied with every nonerased digit there maximal. Use instead zero at the selected position and the smallest choices in the gap. Then $`\beta=b_0=1`$, $`Z(X,H)=1`$, and $`W=-1/2`$ by (6). The $`AC,BD`$ contribution is $`-2`$. The diagonal pairs contribute $`1`$, since each even $`r`$ satisfies exactly two of them and the even weight is $`1/2`$. Thus (3) is $`-2+2+8-2+1=7`$, nonzero in characteristic five.

Apart from this case, if partial choices exist, one of the following holds.

1. Every $`n_i`$ on $`S`$ is zero or $`p-1`$, and both occur.
2. Exactly one $`n_j`$ on $`S`$ is $`p-2`$ and all others there are $`p-1`$. We take $`h_j=d-1`$.

Indeed the possible sums $`w`$ form an integer interval, and at most one of its members is strictly between zero and $`ds`$. A nonconstant interval with this property and a partial choice must abut zero or $`ds`$. At the zero end a nonconstant digit would be $`d`$, allowing the whole interval from zero to $`d`$. This leaves at most one interior sum only in the separate case above. At the upper end the deficit is exactly one, giving case 2.

In case 1 every occupied gap is followed by a nonerased position of $`S`$, since the top position belongs to $`S`$ and the erased places form a prefix. Thus $`R_0=0`$. In case 2 the only way for $`R_0`$ to be nonzero is a single occupied gap followed by $`j`$. But (5) at $`j`$ then gives $`(1-\rho_j)/2=2`$, in conflict with (9). Therefore in either case $`R_0=0`$ and $`w`$ is even.

Every nonerased position in $`O`$ must now be maximal. This was already shown in occupied gaps. Otherwise there is a digit $`d`$ in an unoccupied gap. Changing its choice from zero to one leaves the zero factor of $`R_0`$ unchanged and changes $`T_O`$ by the factor $`-d=1/2`$, contradicting (9).

## 4. A position between selected digits

We first eliminate a partial selection from Section 3 when there is a nonerased $`i\in O`$ strictly between $`\min S`$ and $`\max S`$. We have $`n_i=p-1`$, $`h_i=d`$. Use the shifted point indices (1), with the same direction split. Rotate the **extracted** moment by Frobenius to put $`i`$ at the units position. All splits are digitwise, and $`h`$ rotates in the same way. Thus $`X`$ has units digit zero, and the point indices are now $`d+j,d+X-j`$ for $`j\preceq X`$.

Use the actual entry $`E_{j,0}=1`$ to add the two direction endpoints to (2). This does not change the pairing since a constant list pairs to zero. As in [the shifted point calculation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/all-three.md), Section 3, the normalized sum of products is

```math
2(-1)^d\sum_r b_r I(X+d,d+r-h),\qquad
I(j,e)=\sum_{v\ne0}\tau^j(v^2/C)^e .
\tag{10}
```

Indeed the sum of the point powers of $`\tau`$ is $`\tau^d(1-\tau)^X`$. The identical terms sum to zero, the terms proportional to $`t^H`$ drop out by $`\sum b_r=0`$, and interchanging $`v,t`$ converts $`(1-\tau)^d`$ to $`(-v^2/C)^d\tau^d`$. By [the binomial identity](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/four.md) for $`I`$ and its sign change under adding $`L`$ to the second argument, (10) is

```math
2\sum_r b_r\left(
\binom{L+d+r-h}{X+d}-\binom{(d+r-h)^\sharp}{X+d}
\right).
```

Here $`h\le L-p`$ since a non-units selected digit is deficient. Thus $`-L\lt d+r-h\lt L`$. The first binomial vanishes. A carry from the units place in $`L+d+r-h`$ would leave a digit below $`d`$, and without such a carry the deficient digit prevents the required maximal digits on $`S`$.

For the second binomial the units place in $`d+r-h`$ before the incoming borrow is $`r_0`$. Its weights are all one since the corresponding direction digit is maximal. Thus the borrow matrix there has first row zero and second row $`(-(-1)^d,(-1)^d)`$. Indeed $`\sum_{u=0}^{p-1}\binom ud=0`$ in the field, and the outgoing borrow in the second row comes only from $`u=0`$. Both row sums vanish. The gap with this changed position therefore still has row sums zero. In particular the zero factor in (6) persists. To see this directly, in the gap before a selected position with $`\rho=1`$ that gave the zero factor, the row sums are zero either by the changed matrix or by the original occupied gap. The following selected matrix has identical rows. This makes the cyclic product zero.

For the product of sums the formal endpoint corrections are zero. In fact $`\sum_{j\preceq X}Z(d+j,H)=0`$. At each selected position the alternating sum of the digit binomials requires the respective top digit to be zero. None of the four tops at $`H`$ is zero on all of $`S`$ in the partial case.

Only $`AC,BD`$ and their reversals can contribute as before. They force the same digits on $`S`$ with total parity even. The extra multiplier at the units place is a product of two binomials with bottom $`d`$. For $`x=r_0/2`$ in the prime field each of $`AC,BD`$ gives

```math
\binom{x+d}d\binom xd=\binom{2d}d\binom{x+d}{2d}
=(-1)^d[x=d].
```

Take the representative $`0\le x\le p-1`$ in this formula. Thus the units digit of $`r`$ must be $`p-1`$, or zero for the reversals. In each case it is even. The other free maximal direction digits have even count one if there are none, and $`1/2`$ in the field otherwise. Hence this part of (2) is $`-4(-1)^d\beta_S`$ times a nonzero count. This contradicts the vanishing of (2).

### The remaining partial case

In case 1 of Section 3, the erased prefix contains a member of $`S`$. The occupied gap must then give a nonerased position strictly between selected digits, already excluded. In case 2, no member of $`S`$ is erased. Thus unless $`S`$ is consecutive, there is again such a nonerased position. It remains to treat consecutive $`S`$ with one exceptional selected digit $`n_j=p-2`$. The occupied gap precedes $`\min S`$, so $`j\ne\min S`$ because its successor has to have $`\rho=1`$. Also $`w=ds-1`$ is even, so $`d`$ is odd and at least three.

Group the two selected positions $`j-1,j`$. In the block write $`P=p^2`$ and $`d'=(P-1)/2`$. The local direction exponent is $`n=P-1-p`$. Take the local half-total $`c=d'-2`$, keeping the old local half-totals elsewhere. This is admissible since $`0\le2n-2c\lt P`$. The block has nonzero central weight $`\binom nc^2`$, with the same weight at $`c-1`$, since $`c`$ has low digit $`d-2\ge1`$ and that of $`n`$ is maximal.

We detail why the same counts apply to this block. The point mask on both positions is maximal, so convolution requires the two top arguments to sum to $`-1`$ modulo $`P`$ on the block, by $`\binom{a+b}{P-1}=[a+b=P-1]`$ for two block digits. Formula (7) holds for the block modulo $`P`$, replacing $`d`$ by $`d'`$, since division by two still uses the incoming parity. Thus only $`AC,BD`$ and their reversals can pass there, and they force the central index. Indeed $`0\lt c\lt d'`$ and the difference of a block index from $`c`$ is at most $`c`$ in absolute value. For $`W`$ the first count vanishes by the same strict inequality. The second count vanishes because the block has equal weights at $`c-1,c`$, so every selected position or block has identical rows after the occupied gap. The endpoint term vanishes too.

The selected parity is now that of $`(s-2)d+c`$, which is odd because $`d'=d(1+p)`$ is even. The gap still has alternating weight one and total weight zero. Thus (8) gives $`2\beta`$ with the new central weight, making (3) equal to $`4\beta\ne0`$. This excludes the last partial case.

## 5. All selected digits maximal

It remains to consider a direction exponent for which (4) permits no partial choice. Since the highest position lies in $`S`$ and $`n_{m-1}\ge d`$, this means $`n_i=p-1`$ at every position of $`S`$. Thus $`h_i=d`$ there and $`Z(X,H)=1`$ whenever needed, from the first top. The weight at every selected digit is one for every index.

If there is no occupied gap, take the smallest choices on $`O`$. Then $`\beta=b_0=1`$, and both counts in $`W`$ are one. The $`AB,CD`$ pairs in $`F`$ contribute $`-2`$, the $`AC,BD`$ pairs contribute $`-4[ds\text{ even}]`$, and the $`AD,BC`$ pairs contribute $`4`$. This gives $`12-4[ds\text{ even}]`$ in (3), impossible for $`p\ge5`$.

If there is an occupied gap, $`W=0`$. The first sum vanishes by the zero total weight in that gap, and the second by (6) since $`\rho_i=1`$ on $`S`$. With $`T=T_O`$ the three groups of pairs just listed now contribute $`-2T,-2(-1)^{ds}T,2T`$, respectively. In the last group each orientation forces a unique even digit at each selected position, irrespective of the assigned free digits. Since $`\beta=T^2`$, we require

```math
2T^2+8b_0-2(-1)^{ds}T=0.
\tag{11}
```

Use the minimum choices at all positions of $`O`$ with $`n_i\le d`$. If all digits above $`d`$ in $`O`$ are maximal, then $`T=b_0=1`$, and (11) gives eight or twelve, again impossible.

Hence some digit $`n_i=p-1-k`$ in $`O`$ satisfies $`d\lt n_i\lt p-1`$. Choosing $`h_i=d`$ gives $`b_0=0`$ and forces $`T=(-1)^{ds}`$. There cannot be a second such digit, since varying its choice would change $`T`$. Further, $`k\le2`$, since for $`k\ge3`$ the adjacent choice $`h_i=d-1`$ still has $`b_0=0`$ and changes $`T`$.

For $`k=1`$ the factor $`T_i`$ at $`h_i=d`$ is $`d+1=1/2`$, different from either sign. For $`k=2`$ that factor is $`\binom{d+2}2=3/8`$, so $`p=5`$ or $`11`$. The former cannot have $`p-3>d`$. In characteristic eleven take $`h_i=d-1`$, giving $`b_0=1`$ and $`T=\binom{d+1}2=-1/8`$. Since $`(-1)^{ds}=3/8`$, the left side of (11) becomes $`65/8\ne0`$. This final contradiction proves the theorem.
