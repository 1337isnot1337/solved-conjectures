# Maximal direction digits on the common final run

Consider two copies of $`\mathbb F_q^4`$ with the incidence equations from the [first-coordinate lift question](https://doi.org/10.5281/zenodo.25618738),

```math
u+s=xy,\qquad v+t=xy^2,\qquad z+r=g(x,y),
\qquad q=p^m,\quad p\ge5\ \text{prime},\quad m\ge2 .
```

Put $`d=(p-1)/2`$, $`L=(q-1)/2`$. Work under the assumption of no simple eight-cycle, and make the choices in [the preceding result](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/covered.md). That is, after subtracting a reference column and rotating by an output Frobenius, the largest ordinary point exponent $`N`$ has top digit greater than $`d`$. The largest ordinary exponent $`D`$ of its direction coefficient satisfies $`L\lt D\lt q-1`$. The **common final run** consists of the most significant digits up to but excluding the first position at which either exponent has digit below $`d`$.

**Theorem.** At some position of the common final run, $`D`$ has digit less than $`p-1`$.

The preceding result and the [point digit theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/maximal.md) show that $`N`$ has such a digit as well. Indeed, if the direction run ends first when reading from the top, use the preceding result. Otherwise use the intermediate digit in the final point run. The two positions need not initially be the same.

## 1. When the direction power is too large

Suppose $`D`$ has all digits maximal on the common final run. Write $`s`$ for its length and

```math
P=p^s,\quad Q=q/P,\quad f=(P-1)/2,\quad L=eP+f,\qquad e=(Q-1)/2.
```

In the original digit order write $`D=(P-1)Q+D_0`$, $`N=nQ+N_0`$, with both remainders between zero and $`Q-1`$. Here $`Q\gt1`$ since $`D\lt q-1`$.

First suppose $`D_0\le e`$. Use both totals equal to $`K=(P-1)Q`$ in the second path family of [the two-power argument, Section 2](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/medium.md). These are valid by ordinary degree since $`2D-K\le q-1`$ and $`n\lt P-1`$ gives $`2N-K\le q-1`$. The same extraction works even if a point split has internal carries, by using every positive split with its ordinary binomial weights. In that family the test counts the terms with odd direction index except when it equals the point index. The total point weight at positive indices is

```math
\binom{2N}K-2\binom NK=0
```

because $`2N\ge q`$, $`2N-q\lt K`$ and $`n\lt P-1`$. So the weight of coincidences must vanish. In a coincidence both indices must be multiples of $`Q`$, by the bound $`2D_0\lt Q`$ and the digit rule. Their direction weight is one. The coincidence weight is therefore

```math
\sum_{j\ \mathrm{odd}}\binom nj\binom n{P-1-j}
=\tfrac12\left(\binom{2n}{P-1}-(-1)^f\binom nf\right)\ne0.
```

The top point digit is large so $`2n\ge P`$, and every digit of $`n`$ is at least $`d`$. This is a contradiction.

Hence $`D_0\gt e`$. Its top digit is at least $`d`$, so the top digit of $`N_0`$ is below $`d`$. In particular the common run is now the full final point run. Write its digits as $`n_i=d+a_i`$, $`0\le i\lt s`$, in order from its least significant digit. There is some $`0\lt a_i\lt d`$ by the point digit theorem.

## 2. Moving the common positions to the low block

Erase the prefix $`N_0`$ of the point exponent and, in $`D_0`$, the prefix through the last digit below $`d`$, using zero totals on the erased prefixes. Call the integer remaining in $`D_0`$ after replacing the erased digits by zero $`B`$. It has at least one digit $`B_i\gt d`$ because $`D_0\gt e`$.

In the first path family take the point totals $`2a_i\le K_i\le2d`$ with $`K=\sum_i K_i p^i`$. We need only even digits $`K_i`$. Take all direction totals on the common run equal to $`2d`$ and the others equal to $`2b_i`$ with

```math
\max(0,B_i-d)\le b_i\le\min(B_i,d),\qquad b=\sum b_i p^i .
```

As in the preceding result, the doubled local exponent minus the local total lies below the block radix and is nonnegative. This isolates both ordinary maxima and prevents carries between these blocks. Rotate the extracted identity so the common positions are low. Set

```math
H=2bP+P-1=2h,\qquad
w_j=\binom nj\binom n{K-j},\qquad
g_v=\binom Bv\binom B{2b-v},\qquad T=(-1)^b\binom Bb .
```

The point indices are $`j,k=K-j`$, the direction indices $`r=vP+u,\ l=H-r`$ with $`0\le u\lt P`$. Each pair of direction indices has weight $`g_v`$ since the low direction digits are maximal. The actual indices in the moment are positive. For the full weight sums we have

```math
\sum_j w_j=\sum_v g_v=0,\quad
g_b=T^2\ne0,\qquad \sum_v(-1)^v g_v=T .
\tag{1}
```

Indeed each total sum has a zero digit factor $`\binom{2c}k`$ for $`c\gt d`$ and $`2c-p\lt k\lt p`$. The alternating sum follows from $`(1-z)^B(1+z)^B`$.

## 3. A generating function for the moment

Put $`\rho_i=(-1)^i\binom fi`$ for $`0\le i\lt P`$. These are the coefficients of $`(1-x)^{-1/2}`$ through degree $`P-1`$ in the field, since $`(1-x)^P=1-x^P`$. Let $`F_{jk}=[x^j y^k]\mathcal F(x,y)`$, where

```math
\mathcal F(x,y)=\frac{2xy}{ts(1+ts)(t+s)},\qquad
t=\sqrt{1-x},\quad s=\sqrt{1-y},
\tag{2}
```

using square roots of constant term one. We claim that

```math
0=\sum_{0\lt j\lt K}w_j
\left(T^2(-\rho_j-\rho_{K-j}+2\rho_K)
+T F_{j,K-j}-4g_0\right).
\tag{3}
```

### Sums of products

Use the notation $`I(i,c)`$ of [the preceding result, Section 2](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/covered.md), with normalized products divided by $`C^h`$. For $`1\le i\lt P`$ put $`S_i=\sum_{r=0}^H g_{\lfloor r/P\rfloor}I(i,r-h)`$. We show $`S_i=-T^2\rho_i`$. If $`h=L`$ the two endpoints have weight zero, since then $`H=q-1\gt D`$ before rotation as well. Thus we need only $`|r-h|\lt L`$.

In the binomial formula for $`I(i,r-h)`$, the first top has low block determined by $`u`$ alone, so its sum is zero by (1). In the second top the low block is $`u-f`$ modulo $`P`$, decremented by one if $`r\le h`$. For integer arguments including negative ones, use the coefficients of $`(1+x)^z`$ to define $`\binom zi`$. They depend only on $`z\bmod P`$ for $`i\lt P`$. At fixed $`u`$ the weight of $`r\le h`$ is $`T^2([u\le f]-1/2)`$ by symmetry. Hence Pascal's identity gives

```math
S_i=(-1)^i T^2\sum_{u=0}^{P-1}([u\le f]-1/2)\binom{u-f-1}{i-1}
=-T^2\binom{f+i}i=-T^2\rho_i .
```

The complete sum without the indicator is $`\binom Pi=0`$. The indicated sum is $`(-1)^{i-1}\sum_{v=0}^f\binom{v+i-1}{i-1}`$.

For positive $`j,k`$ expand the product of the two lists as in [the integer formulas](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/medium.md), temporarily allowing the two direction endpoints. Terms independent of $`r`$ vanish by (1). The rest give $`S_j+S_k-2S_K`$, exactly the first term in (3).

### Products of sums

Odd $`r`$ have zero sums. For interior even $`r`$ the normalized single sum at index $`j`$ is the coefficient of $`x^j`$ in

```math
Z(x,u)=(1-t)(t^{u-1}+t^{-u-2}) .
```

Indeed the four binomial tops are $`L+r/2,r/2,L-r/2,q-1-r/2`$ with signs $`+,-,-,+`$ and an overall factor $`(-1)^j`$. Through degree $`P-1`$ one can use $`(u-1)/2,u/2,-(u+1)/2,-1-u/2`$ in their place. This follows by squaring the corresponding units and using reduction modulo $`x^P`$. For $`l`$ we use the same $`u`$ since $`Z(y,-1-u)=Z(y,u)`$ and $`l\equiv-1-u\bmod P`$.

Include the endpoints with these formal values. At fixed $`u`$ the even indices $`r`$ have total weight $`(-1)^u T/2`$ by (1). In the product $`Z(x,u)Z(y,u)`$, the finite sum of each $`(-1)^u z^u`$ for $`0\le u\lt P`$ gives $`2/(1+z)`$ modulo $`(x^P,y^P)`$ because $`z`$ is a unit of constant term one. Therefore

```math
\tfrac12\sum_{u=0}^{P-1}(-1)^u Z(x,u)Z(y,u)
=\frac{2(1-t)(1-s)}{ts}\left(\frac1{1+ts}+\frac1{t+s}\right)
=\mathcal F(x,y)
```

through the required degrees.

If the endpoints have nonzero weight, $`H\lt q-1`$. At $`r=0`$ the actual list is the constant one, with sum $`-1`$ instead of the formal $`[x^j]Z(x,0)=1`$. Its partner has normalized sum $`[y^k]Z(y,-1)=1`$. Thus the actual sum of products plus product of sums is zero there. We remove the formal contribution by subtracting two per endpoint, giving the last term in (3).

## 4. Two coefficient evaluations

For $`X\gt0`$ even, $`A\ge0`$, $`K=2A+X\lt P`$ consider the weight vector with generating polynomial $`z^A(1-z)^X`$, writing $`v_j`$ for its coefficients. We claim

```math
\begin{aligned}
\sum_j v_j\rho_j &=(-1)^A\binom{f+X}{X+A}=:\eta,\\
\sum_j v_j F_{j,K-j} &=-2(-1)^{X/2}4^{-A}\binom{f+A}{A+X/2}=:-2\delta .
\end{aligned}
\tag{4}
```

The first identity is convolution. For the second let $`J(x)=(2-x)/\sqrt{1-x}`$. Multiplication by the denominators verifies

```math
\mathcal F(x,y)=2xy\frac{J(x)-J(y)}{(x-y)(x+y-xy)}.
```

The wanted sum is the coefficient of $`x^{A+X}y^{A+X}`$ in $`(x-y)^X\mathcal F(x,y)`$. Expand

```math
\frac1{x+y-xy}=\sum_{v\ge0}(-1)^v(1-x)^v x^{-v-1}y^v
```

as a series in $`y`$ with Laurent coefficients in $`x`$. Put $`M=A+X-1`$. In the coefficient of $`x^M y^M`$ after removing $`xy`$, the $`J(y)`$ term contributes nothing, since the degree in $`x`$ is at most $`X-2`$. In the other term

```math
[y^M]\frac{(x-y)^{X-1}}{x+y-xy}
=(-1)^M x^{-A-1}(1-x)^A(2-x)^{X-1}.
```

Thus we obtain $`2(-1)^M[x^K](1-x)^{A-1/2}(2-x)^X`$. Substituting $`x=2z/(1+z)`$ changes the coefficient without the initial scalar to

```math
4^{-A}[z^K](1-z^2)^{A-1/2}.
```

For example this follows from $`[x^K]U(x)=2^{-K}[z^K](1+z)^{K-1}U(2z/(1+z))`$, checked on each monomial. This proves (4) by $`K/2=A+X/2`$ and the low-degree expansion of $`(1-z^2)^{-1/2}`$.

Use digits $`t_i,u_i`$ with $`0\le u_i\le t_i\le d`$, taking $`X=\sum 2u_i p^i`$ and $`A=\sum(t_i-u_i)p^i`$. The quantities in (4) factor over the positions as products of

```math
\eta_{u,t}=(-1)^{t-u}\binom{d+2u}{t+u},
\qquad
\delta_{u,t}=(-1)^u4^{u-t}\binom{d+t-u}t .
\tag{5}
```

Indeed if $`f+X`$ would carry, the first such position already forces the binomial in $`\eta`$ to vanish by the digit rule, and its local factor vanishes too. All $`\delta_{u,t}`$ are nonzero. Direct cancellation of factorials gives

```math
R_{u,t}=\frac{\eta_{u,t}}{\delta_{u,t}}
=\frac{4^t\binom d{2u}}{\binom{t+u}u}.
\tag{6}
```

For this identity one can use $`(d+i)!(d-i)!=(-1)^i(d!)^2`$ and $`\binom di=(-1)^i4^{-i}\binom{2i}i`$ for $`0\le i\le d`$. Both sides in (6) vanish when $`2u\gt d`$.

## 5. The least and greatest totals

When all $`K_i=2a_i`$, the weights $`w_j`$ have generating polynomial $`w_0(1-z)^X`$, with $`X=\sum_i2a_i p^i`$, $`w_0\ne0`$. Changing any of the totals to $`2d`$ simply shifts the polynomial to $`w_0^{\rm old}z^A(1-z)^X`$ with digits $`A_i=d-a_i`$ at the changed positions, zero elsewhere. This follows from the local paired binomial ratios in [the preceding proof, Section 3](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/covered.md). We use the original nonzero scalar to normalize both vectors.

Choose a positive shift, possible since some $`0\lt a_i\lt d`$. The weights then vanish at the two endpoints. Using (1) and (4) in (3) gives

```math
T\eta+\delta=0 .
\tag{7}
```

Thus $`2a_i\le d`$ for every digit by (5). Also $`T`$ is fixed under every allowed choice of $`b`$. At a nonerased digit with $`B_i\lt2d`$ there would be two consecutive choices and the ratio of the corresponding factors in $`T`$ would be $`-(B_i-b_i)/(b_i+1)\ne1`$. Hence every nonerased $`B_i`$ is $`2d`$ and $`T=g_0=1`$.

For each digit, the ratio (6) is the same at $`t=u`$ and $`t=d`$ since $`\binom{d+u}u=4^{-u}\binom{2u}u`$. Thus (7) also gives $`\eta+\delta=0`$ for the unshifted vector. For that vector $`\eta=\rho_X`$, $`\delta=\rho_{X/2}`$. Applying (3) directly gives

```math
0=2(1-2\rho_X)-2\rho_{X/2}+8 .
```

Here the two endpoints were removed from the first and last sums in (3), and $`F_{0K}=F_{K0}=0`$. Consequently

```math
\rho_X=5,\qquad \rho_{X/2}=-5 .
\tag{8}
```

This is impossible at $`p=5`$, since $`\delta\ne0`$.

## 6. Moving one total by two

Let $`p\ge7`$. Choose a digit with $`a=a_i\gt0`$, and take the greatest totals at all other positions. Instead of $`2d`$ at this digit take $`2d-2`$. We can ensure that the overall point weights at both endpoints are still zero. For $`p\ge11`$, $`d+a\lt2d-2`$ since $`2a\le d`$. For $`p=7`$ there must be at least two positive $`a_i`$, since otherwise $`a=1`$ and $`\rho_X=3\ne5`$ by the digit rule.

For $`t=d-1`$ put $`W_u(z)=z^{t-u}(1-z)^{2u}`$. At the chosen digit the paired polynomial is proportional to

```math
W_a(z)+\gamma W_{a+1}(z),\qquad
\gamma=\frac{2a+3}{8(a+1)} .
\tag{9}
```

To see this, its coefficient at $`(z-1)^j`$ is $`\binom{d+a}j\binom{2d+2a-j}{2d-2-j}`$ by convolution. It vanishes for $`j\lt2a`$. Its lowest power of $`z`$ is $`d-a-2\ge0`$, and the weights are symmetric about $`t`$. Thus these two polynomials span the possibilities. The ratio of its second coefficient from the low end to its first is $`(d+a)(2a+2)/(d-a-1)`$, which equals $`1/\gamma-(2a+2)`$.

Equations (3) and (4) are linear in the weight vector. In (9) the exponents in $`(1-z)`$ are positive, so each term separately has total weight zero. We use their sum in (3), with no endpoint terms since the actual vector vanishes there. The ratio of the products of the other local factors in (7) was fixed at the greatest totals. Hence at the chosen digit

```math
0=\frac{R_{a,t}}{R_{a,d}}-1+
 \gamma\frac{\delta_{a+1,t}}{\delta_{a,t}}
 \left(\frac{R_{a+1,t}}{R_{a,d}}-1\right).
\tag{10}
```

By (5) and (6) the three relevant expressions are

```math
\frac{R_{a,t}}{R_{a,d}}=\frac{1-2a}4,\qquad
\frac{R_{a+1,t}}{R_{a,d}}=-\frac{(4a+1)(4a+3)}{16(2a+1)},\qquad
\gamma\frac{\delta_{a+1,t}}{\delta_{a,t}}
=-\frac{(2a+3)(2a+1)}{4(a+1)(a+2)}.
```

Substitution makes the right side of (10) equal to

```math
-\frac{13(2a+3)}{64(a+1)(a+2)} .
```

Since $`1\le a\le d/2`$ and $`p\ge7`$, only characteristic thirteen remains.

## 7. Characteristic thirteen

Now $`d=6`$ and $`a=1,2,3`$ are the possible positive excesses. A single positive excess gives $`\rho_X=2,2,1`$ respectively, contradicting (8). Thus there are at least two positive excesses. Keep the greatest totals at all other digits and change the chosen total to eight. There are still no overall endpoint terms.

Write $`W_u(z)=z^{4-u}(1-z)^{2u}`$. The following table uses ordinary binomial coefficients modulo thirteen. The three weights in the second column are the coefficients of $`W_a,W_{a+1},W_{a+2}`$ up to a common scalar, omitting a zero term. They follow by expanding $`\sum_j\binom{6+a}j\binom{6+a}{8-j}z^j`$. The middle columns are the sums of the two local factors (5) at $`t=4`$ with precisely these weights.

| $`a`$ | Weights | Sum of $`\eta`$ | Sum of $`\delta`$ | $`R_{a,6}`$ |
| --- | --- | --- | --- | --- |
| 1 | $`1,9,9`$ | 10 | 7 | 4 |
| 2 | $`1,4,8`$ | 6 | 0 | 1 |
| 3 | $`1,8`$ | 1 | 4 | 11 |

In no row does the sum of $`\eta`$ equal the sum of $`\delta`$ times $`R_{a,6}`$, as the unchanged other digits in (7) would require. This proves the theorem.

The argument restricts leading powers in this family of graphs. By itself it leaves the unrestricted lift question, the broader construction problem and [Erdős problem 572](https://www.erdosproblems.com/572) open.
