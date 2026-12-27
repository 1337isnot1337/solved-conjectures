# Normal continued fractions with sparse digits and linear block complexity

OpenAI Codex and Cinna Davis · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3339)

[Queffélec, end of Section 4](https://arxiv.org/pdf/math/0608249#page=9) and [Bugeaud, Problem 10.50](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=239) ask for a number normal for the regular continued fraction map with a low-complexity expansion in a prescribed integer base. We give a construction with linear block complexity. This is the least possible order, since an irrational expansion has at least $`n+1`$ distinct blocks of length $`n`$.

## 1. Result

Write $`p_b(n,x)`$ for the number of different blocks of length $`n`$ occurring in the base-$`b`$ digits after the point. A real number is *continued fraction normal* if each nonempty word $`w`$ of positive integers occurs in its sequence of partial quotients with limiting frequency $`\mu(I_w)`$. Here $`I_w`$ is the continued fraction cylinder of $`w`$ in the unit interval and

```math
 d\mu(t)=\frac{dt}{(1+t)\log 2}.
```

**Theorem.** Fix an integer $`b\ge2`$, a real $`2\le\theta\le5/2`$ and any nondecreasing unbounded function $`A:\mathbb N\to\mathbb N`$. There are continuum many continued fraction normal Liouville numbers $`x\in(0,1)`$ with all the following properties.

* Every base-$`b`$ digit is 0 or 1. The gaps between successive ones tend to infinity. For all sufficiently large $`M`$ the number of ones through position $`M`$ is at most $`A(M)`$.
* The set of subsequential limits of $`p_b(n,x)/n`$ is exactly $`[1,\theta]`$.

If $`\theta`$ and $`A`$ are computable, one such number is computable.

In particular we can arrange $`\liminf p_b(n,x)/n=1`$ and $`\limsup p_b(n,x)/n=2`$ together. The upper limit 2 is sharp within the class with arbitrarily large relative drops in successive gaps, as explained in Section 5.

The construction appends just four ones at each stage. We choose their three gaps to control the block count. Varying how far out they occur then supplies a family of continued fraction words. Each new portion consists of two single partial quotients and two words. We will require good frequencies even in the early prefixes of those words.

## 2. Prefix estimates on a grid

For a finite word $`W`$ let $`K(W)`$ be the denominator of $`[0;W]`$ in lowest terms, with $`K(\emptyset)=1`$. We use both finite expansions of a rational in $`(0,1)`$, including the one ending in 1. Exactly one has even length. The matrix formula

```math
 \prod_{a\text{ in }W}\begin{pmatrix}a&1\\1&0\end{pmatrix}
 =\begin{pmatrix}Q&Q'\\P&P'\end{pmatrix},
 \qquad [0;W]=P/Q,\qquad Q=K(W)
```

uses the letters in order. The second column gives the preceding convergent. In particular

```math
 K(U)K(V)\le K(UV)\le 2K(U)K(V),\qquad
 2^{(|W|-1)/2}\le K(W)\le\prod_{a\text{ in }W}(a+1).
 \tag{1}
```

The lower growth bound follows by the continuant recurrence in steps of two. Reversal transposes the matrix, so it preserves $`K`$. It also preserves cylinder measure. The endpoints are $`P/Q`$ and $`(P+P')/(Q+Q')`$, and the measure is

```math
 \left|\log_2\frac{(Q+P)(Q+Q')}{Q(Q+Q'+P+P')}\right|,
```

which is symmetric in $`P,Q'`$. The length of the interval is $`1/(Q(Q+Q'))`$.

Let $`C_w(W)`$ count occurrences of $`w`$ contained entirely in $`W`$, allowing overlap. Set

```math
 D_w(W)=C_w(W)-|W|\mu(I_w).
```

When concatenating words the error in adding these discrepancies is at most $`|w|-1`$ per join. We include both orders of each test word in a finite nonempty test list $`\mathcal F`$. Put $`h_0=\max_{w\in\mathcal F}|w|`$.

**Long prefixes.** For rational $`0<\epsilon\le1/10`$ there is a computable $`L=L(\mathcal F,\epsilon)`$ such that, outside a set of Lebesgue measure less than $`1/100`$, all continued fraction prefixes $`U`$ of lengths at least $`L`$ satisfy

```math
 |D_w(U)|\le \epsilon |U|\qquad(w\in\mathcal F).
 \tag{2}
```

Here are the details of effectivity. Choose an integer $`J\ge 5/\epsilon`$ and put $`\tau=1/J`$, $`p=2^{-1-3J}`$. Find a length $`k\ge Jh_0`$ and a finite set of words of length $`k`$ with $`|D_w|<\tau k`$ for all tests, whose cylinders together have Lebesgue measure greater than $`1-p`$. This search terminates by [almost-everywhere continued fraction normality](https://arxiv.org/pdf/1704.03622#page=7). One can enumerate finite candidates and increasing precisions together. Cylinder lengths are rational and the strict frequency tests use computable logarithms.

Given any past word, the conditional density of the continued fraction tail under Lebesgue measure is at most 2. Indeed the derivative in absolute value of the inverse branch is $`(Q+Q't)^{-2}`$ and division by the cylinder length gives the bound. Thus each successive block of length $`k`$ misses the finite set with conditional probability at most $`2p`$. The probability that more than $`\tau t`$ of the first $`t`$ blocks miss is at most

```math
 2^t(2p)^{\tau t}=4^{-t}
```

by summing over sets of indices. The sum over $`t\ge J`$ is less than $`1/100`$. Otherwise, for a prefix of length $`tk+r`$, $`0\le r\lt k`$ and $`t\ge J`$, the contribution of good blocks, bad blocks, joins and the last incomplete block to the absolute discrepancy is at most $`\tau tk+\tau tk+th_0+k\le4\tau tk`$. This proves (2) with $`L=Jk`$.

**A rational grid.** Let $`H`$ be a large integer. A grid in this proof is any translate modulo one of $`\{0,1/H,\ldots,(H-1)/H\}`$. Take

```math
 \delta=\epsilon/4096,\qquad T=H^{1/2-\delta},\qquad S=H^{1/2-2\delta}.
```

For all but $`H/100+o(H)`$ points of any grid, the following holds whenever the point is in $`(0,1)`$ and has reduced denominator at least $`H`$. In either finite expansion take the longest prefix $`U`$ with $`K(U)\le T`$. Then

```math
 S\le K(U)\le T,\qquad
 (\log_2 H)/32\le |U|\le 1+\log_2 H,
 \tag{3}
```

and all prefixes of $`U`$ of length at least $`L`$ satisfy (2). The error is uniform in the translation.

To prove this, there are $`O(T^2)`$ words with denominator at most $`T`$, since a reduced rational has at most two expansions. The cylinders for such words of length at least $`L`$ violating (2) have union of length at most $`1/100`$. An interval of length $`a`$ contains at most $`Ha+2`$ grid points. Applying this to the components of the union, with endpoints included, costs only $`O(T^2)=o(H)`$ beyond the measure estimate.

If $`K(U)=v\lt S`$, its next denominator exceeds $`T`$. By the convergent estimate the point is within $`1/(vT)`$ of a rational of denominator $`v`$, including the possible initial convergent 0. The grid count for this event is

```math
 O\left(\sum_{v\le S} v\left(\frac{H}{vT}+1\right)\right)
 =O(HS/T+S^2)=o(H).
```

Finally, for every length $`l`$ we have

```math
 \sum_{|W|=l}|I_W| K(W)^{1/2}
 \le\left(\sum_{a\ge1}\frac{\sqrt{a+1}}{a^2}\right)^l
 \le 5^l,
```

by (1), $`K(W)\ge\prod a`$ and $`\sum a^{-3/2}\le3`$. Cylinders of words with $`K(W)\ge S`$ and $`|W|\le(\log_2 H)/32`$ therefore have total length $`O(S^{-1/2}5^{(\log_2 H)/32})=o(1)`$. Restricting to $`K(W)\le T`$ again costs $`O(T^2)`$ in the grid count. The upper length bound in (3) follows from (1).

**Using both ends.** Fix an integer $`q\ge2`$. Let a finite word $`W`$ have $`H\le K(W)\le q^2 H`$, and suppose the grid conclusions hold at both $`[0;W]`$ and $`[0;\mathop{\mathrm{rev}}W]`$ for the indicated expansions. Write $`U`$ for the prefix from (3) and $`V`$ for the suffix supplied by reversing the other prefix. They are disjoint. Otherwise a prefix and a suffix covering $`W`$ give $`K(W)\le2T^2\lt H`$ by (1) and monotonicity of continuants under adding letters. Thus $`W=UMV`$ and

```math
 K(M)\le q^2 H/S^2=q^2H^{4\delta},\qquad
 |M|\le1+4\log_2 q+8\delta\log_2 H.
```

For all sufficiently large $`H`$, depending on $`q,\mathcal F,\epsilon`$, we have $`|M|\le\epsilon|U|`$, $`|V|\le40|U|`$ and $`L+3h_0\le\epsilon|U|`$. We claim that **every** prefix $`Y`$ of $`W`$ of length at least $`L`$ satisfies

```math
 |D_w(Y)|\le 100\epsilon |Y|\qquad(w\in\mathcal F).
 \tag{4}
```

This follows from (2) inside $`U`$. Beyond $`U`$ we may charge the whole middle at cost $`|M|`$. Any prefix of $`V`$ is the difference of $`V`$ and one of its suffixes, up to a join error. Both of these words are controlled by the reversed tests, with a cost at most $`L`$ if the suffix is short. Reversal preserves the cylinder measure. Including the two possible joins with the other pieces, the total error is at most

```math
 \epsilon|U|+|M|+2\epsilon|V|+L+3h_0\le100\epsilon |Y|.
```

## 3. Four new digits

Suppose the current number is $`p/q\in(0,1)`$ in lowest terms, with $`q=b^m`$. Take its even continued fraction word $`W_0`$, with preceding denominator $`\ell`$. For any positive real complete quotient $`z`$ the matrix formula gives

```math
 [0;W_0,z]=\frac pq+\frac{1}{q(qz+\ell)} .
 \tag{5}
```

Let $`r\lt s`$ be coprime positive odd integers. We keep these fixed in this step. For a large power of two $`d\ge2`$ put

```math
 X=b^d,\quad A_0=X+1,\quad g=\gcd(A_0,2),\quad H=A_0/g,\quad
 P=(X^r+1)(X^s+1),\quad C=P/A_0^2 .
```

Both factors of $`P`$ are divisible by $`A_0`$. In particular $`C`$ is integral and coprime to $`b`$. The choice of $`d`$ gives

```math
 \frac{\varphi(H)}H\longrightarrow1 ,
 \tag{6}
```

where $`\varphi`$ is Euler's totient. Indeed $`H`$ is odd for $`d\ge2`$, since $`b^d\equiv1\bmod 4`$ when $`b`$ is odd. For any prime dividing $`H`$ the order of $`b`$ is $`2d`$, a power of two, because $`b^d`$ is minus one. Such primes are at least $`2d+1`$ and there are at most $`\log H/\log(2d+1)`$ of them. The sum of their reciprocals tends to zero.

Vary an integer $`v`$ over $`H\le v\lt2H`$ and set

```math
 N=2m+2rsdv,\qquad \frac{p'}{b^N}=\frac pq+\frac{P}{b^N}.
 \tag{7}
```

For large $`d`$ the first new digit lies past position $`m`$. The last new digit is 1, so the denominator is reduced. By (5) this appends the complete quotient

```math
 z=\frac{X^{2rsv}}P-\frac{\ell}{q}.
```

The arithmetic of the four-digit pattern is encoded by

```math
 X^{2rsv}\equiv1-2v P/A_0\pmod P .
 \tag{8}
```

Indeed the polynomials $`Z^r+1,Z^s+1`$ have simple roots and greatest common divisor $`Z+1`$. Their common roots have orders dividing both $`2r`$ and $`2s`$ and cannot be 1. Both polynomials divide $`Z^{2rs}-1`$. Thus

```math
 F(Z)=\frac{(Z^{2rs}-1)(Z+1)}{(Z^r+1)(Z^s+1)}
```

is an integer polynomial by monic division, and $`F(-1)=-2`$ by taking the leading terms at the common root. It follows that $`X^{2rs}\equiv1-2P/A_0\bmod P`$. Squaring $`P/A_0`$ gives a multiple of $`P`$, proving (8).

Let $`u`$ be the residue of $`-2v/g`$ modulo $`H`$ in $`[0,H)`$. It runs once through all residues. Retain the $`\varphi(H)`$ choices for which $`u`$ is a unit. Define $`h`$ by

```math
 \frac{h}{qH}=\left\{\frac{u}{H}-\frac{\ell}{q}\right\}.
```

This fraction is reduced since $`q,H`$ are coprime and $`\ell`$ is a unit modulo $`q`$. By (8) we have

```math
 z=a+\frac h{qH}+\frac1P
```

for a positive integer $`a`$. For large $`d`$ the last two terms sum to less than one. Let $`U_1`$ be the even word for $`h/(qH)`$ and $`l`$ its preceding denominator. Applying (5) again, the complete quotient following $`U_1`$ is

```math
 z'=\frac{P}{(qH)^2}-\frac{l}{qH}
    =\frac{g^2 C}{q^2}-\frac{l}{qH}
    =a'+\frac{h'}{q^2 H}.
```

Here $`a'=\lfloor z'\rfloor`$ is positive for large $`d`$, since $`r+s\ge4`$. The fractional part is reduced. Its numerator is congruent to $`g^2 C H-ql`$ modulo $`q^2H`$, which is a unit modulo both $`q`$ and $`H`$. We used $`\gcd(g,q)=1`$ and $`\gcd(l,qH)=1`$. If $`U_2`$ is the even word for this fraction, (7) has even word

```math
 W_0\, a\, U_1\, a'\, U_2 .
 \tag{9}
```

**Four grids.** Each of $`U_1,\mathop{\mathrm{rev}}U_1,U_2,\mathop{\mathrm{rev}}U_2`$ gives a family of $`\varphi(H)`$ different fractions in a translate of the grid of spacing $`1/H`$. To see this, a reduced fraction $`h/D`$ with even word has reversed fraction $`l/D`$ where $`hl\equiv-1\bmod D`$. Thus the reversal is injective on the numerators. The numerators $`h`$ are distinct and fixed modulo $`q`$, so the same is true for $`l`$. Consequently $`h'`$ is fixed modulo $`q^2`$ and distinct modulo $`q^2 H`$, since $`l`$ is distinct modulo $`qH`$. The inversion formula gives the same properties for the reverse of $`U_2`$.

For fixed $`q,\mathcal F,\epsilon,r,s`$ and sufficiently large $`d`$, at least $`H/2`$ choices of $`v`$ therefore give (4) for both words, by (6) and the four grid estimates. Each word has length at least $`(\log_2 H)/32`$. The two single letters in (9) cost at most two in absolute discrepancy, regardless of their sizes. Define

```math
 L_*=\left\lceil\frac{2L+3h_0+2}{\epsilon}\right\rceil .
```

For every prefix $`Y`$ of the **appended** word $`a\,U_1\,a'\,U_2`$ of length at least $`L_*`$, these choices satisfy

```math
 |D_w(Y)|\le101\epsilon |Y|\qquad(w\in\mathcal F).
 \tag{10}
```

Indeed short pieces of the two words cost at most $`2L`$ and the joins cost at most $`3h_0`$. Crucially, $`L_*`$ is computable from the tests and their tolerance alone.

## 4. An infinite expansion and a finite selection rule

At stage $`j\ge1`$ take as tests all nonempty words of length at most $`j`$ with letters at most $`j`$, and take $`\epsilon_j=1/(1000j)`$. Let $`T_j`$ be the maximum of the values of $`L_*`$ through stage $`j`$. Choose coprime positive odd integers $`r_j\lt s_j`$ so that

```math
 2+\frac{s_j-r_j}{2s_j-r_j}\longrightarrow\theta .
 \tag{11}
```

This is possible because the positive odd-over-odd rationals less than one are dense in $`[0,1]`$, and reducing them preserves oddness. For computable $`\theta`$, search with strict error less than $`1/j`$ using increasingly accurate approximations.

Start at $`1/b`$ with even word $`[0;b-1,1]`$. Denote the old last digit position by $`m`$, the old continued fraction word by $`W_0`$ and the appended word in (9) by $`B_j`$. Choose $`d=d_j`$ and $`v=v_j`$ as above. We can require

```math
 \begin{aligned}
 d_j&\ge (j+1)m,\qquad f_j=N-(r_j+s_j)d_j\ge (j+2)m+2,
 \\ A(f_j)&\ge 4j+1,\qquad |B_j|\ge \max\{j|W_0|,(j+1)T_{j+1}\}.
 \end{aligned}
 \tag{12}
```

In (12), $`f_j`$ is the first new position. All these conditions eventually hold for the choices giving (10) as $`d`$ increases. Use a rational approximation to each test probability with error at most $`1/(8j)`$. Require that in each prefix of $`B_j`$ of length at least $`T_j`$ the count divided by the prefix length differ from that approximation by at most $`1/(2j)`$. By (10) this finite test passes for at least two choices at a common sufficiently large $`d`$. For each accepted word and each such prefix $`Y`$ it implies

```math
 |D_w(Y)|\le |Y|/j.
 \tag{13}
```

All required tests are finite, including (12). We may enumerate powers of two $`d`$ and the indicated integers $`v`$, checking the decomposition (9) by rational arithmetic and insisting that the four new positions lie past the old ones. The first successful pair of choices gives a branching rule. The first positions for the two choices are different, and later stages start after all current digits on their respective branches. Hence the branches give continuum many distinct expansions. For computable data always taking the smaller of the two choices computes the digits of one example.

The base-$`b`$ limit $`x`$ has infinitely many ones and arbitrarily long zero runs. It is irrational, and its continued fraction is the union of the nested finite words, since the cylinders shrink to length zero. The sum of all digits added from position $`f_j`$ on contributes at most $`b^{1-f_j}/(b-1)`$. Thus (12) gives the Liouville property using the preceding denominator $`b^m`$. The desired count of ones follows from $`A(f_j)\ge4j+1`$. The gaps tend to infinity by (12) and the gap description below.

To check normality, fix a test $`w`$. For all sufficiently large $`j`$, (13) holds for the whole of $`B_j`$ since $`T_{j+1}\ge T_j`$. The discrepancy of $`W_0`$ is at most $`|W_0|`$. Since $`|B_j|\ge j|W_0|`$, the discrepancy divided by the full length tends to zero at stage ends. For an arbitrary prefix ending in $`B_j`$ the old part now has discrepancy $`o(|W_0|)`$. The new part obeys (13) or has length less than $`T_j\le |W_0|/j`$ by the previous stage. A join adds at most $`|w|-1`$. This gives the same limit for all prefix lengths.

## 5. Exact complexity

Within group $`j`$ the four positions, relative to $`f_j`$, are

```math
 0,\quad a,\quad a+h,\quad 2a+h,\qquad
 a=r_jd_j,\qquad h=(s_j-r_j)d_j .
```

The gaps are $`a,h,a`$. Here $`a\ne h`$ by parity of the multipliers. Take $`d_j\lt n\le d_{j+1}`$ and let $`m`$ again be the previous last position. All later groups are separated from each other and the current group by more than $`n`$, and the gaps within them are at least $`n`$. Indeed (7) gives $`f_i-m_{\rm old}\ge d_i+1`$. Far enough out, these groups supply the all-zero word and all $`n`$ words with a single one. Words meeting an earlier one start at a position at most $`m`$.

For a block with at least two ones from the current group and no other ones, consider first the blocks containing the two middle ones. There are at most $`(n-h)_+`$, where $`z_+=\max(z,0)`$. The gap $`h`$ uniquely locates the middle pair in each such word. The other possibility is an isolated pair at distance $`a`$. Put $`l=(n-a)_+`$. For the left pair the number of leading zeros must lie in the last $`\min(l,h)`$ positions of $`\{0,\ldots,l-1\}`$ to exclude the next one. For the right pair it must lie in the first $`\min(l,h)`$ positions to exclude the preceding one. Together these give at most $`\min(l,2h)`$ distinct blocks. We have proved

```math
 p_b(n,x)\le n+1+m+(n-h)_++\min\{(n-a)_+,2h\}.
 \tag{14}
```

For $`d_j\le n\le a+2h`$, the same expression without $`m`$ is a lower bound. Indeed the preceding gap exceeds $`a+2h`$ for all sufficiently large $`j`$ by (7), uniformly for $`1\le r_j\lt s_j`$. The next gap does also by (12), since $`d_{j+1}`$ exceeds the current last position. Thus every indicated placement is available, including at $`n=d_j`$.

For positive real $`t`$ the function

```math
 1+\frac{(t-h)_++\min\{(t-a)_+,2h\}}{t}
```

is nondecreasing up to $`t=a+2h`$ and equals $`2+h/t`$ afterwards. Its maximum is $`2+h/(a+2h)`$, the expression in (11). Since $`m/d_j\to0`$, (14) and the lower count at $`n=a+2h`$ give upper limit $`\theta`$. At $`n=d_{j+1}`$ all blocks except those starting no later than the current last position have at most one nonzero digit. As that position is $`o(d_{j+1})`$, the lower limit is 1. Every intermediate value is a limit as well. Up to the peak the counts agree with the displayed function after division by $`n`$ to within $`(m+1)/n`$, and its change in a unit step for $`t\ge d_j`$ is at most $`2/d_j`$ because the numerator of the added term grows by at most two before the peak. This completes the proof.

**A sharp bound with large gap drops.** In any expansion using 0 and 1, with gaps $`g_i`$ between successive ones tending to infinity, suppose $`\liminf g_{i+1}/g_i=0`$. For $`n=g_i`$ one can form at least $`n-g_{i+1}`$ different length-$`n`$ words containing both the one just after this gap and the following one, by varying the number of leading zeros. The first one in each of those words occurs at a different offset. Together with the singletons and the all-zero word this gives upper limit at least 2. The construction has such drops between the gap preceding each group and its first internal gap. This argument imposes no condition on the continued fraction. It gives no universal lower bound of 2 without the gap hypothesis.
