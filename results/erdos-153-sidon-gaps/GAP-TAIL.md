# A single Sidon construction with an inverse-square gap tail

[Problem and related results](README.md) · [Source comparison and audit](tail-review.md) · [Finite checker](check_tail.py) · [Issue 783](https://github.com/1337isnot1337/solved-conjectures/issues/783)

## 1. The distribution theorem

For an integer set $A$ write $`s_1\lt\cdots\lt s_t`$ for its distinct unordered pair sums, including doubles. Write $`N_A(h)`$ for the number of indices $i$ with $`s_{i+1}-s_i\ge h`$.

**Theorem.** For every sufficiently large integer $n$ there is an $n$-point integer Sidon set of diameter $`O(n^2)`$ such that the following estimates hold simultaneously, with absolute constants and some absolute $c>0$.

```math
 \begin{aligned}
 N_A(h)&\ll n^2/h^2 &&(h\ge1),
 \\ N_A(h)&\gg n^2/h^2 &&(1\le h\le cn).
 \end{aligned}
 \tag{1}
```

In particular its maximum gap is comparable to $n$. For this **same** set, for each fixed real $r>0$,

```math
 \frac1t\sum_{i=1}^{t-1}(s_{i+1}-s_i)^r
 \asymp_r
 \begin{cases}
 1&0\lt r\lt 2,
 \\ \log n&r=2,
 \\ n^{r-2}&r>2 .
 \end{cases}
 \tag{2}
```

Indeed, integrate $`r h^{r-1}N_A(h)`$ over positive $h$, taking $`N_A(h)=t-1`$ below one. The upper estimate forces $`N_A(h)=0`$ beyond a constant times $n$ by integrality. Also $`t=n(n+1)/2`$.

The earlier [logarithmic upper bound](https://github.com/1337isnot1337/solved-conjectures/blob/7e151056b364e90b2e51eb04faaea5e29559e904/research/erdos-153-sidon-gaps/LOGARITHMIC-UPPER.md) and [moment computation](https://github.com/1337isnot1337/solved-conjectures/blob/7e151056b364e90b2e51eb04faaea5e29559e904/research/erdos-153-sidon-gaps/GAP-MOMENTS.md) control expected costs for a different construction. Here the upper estimate counts large gaps without losing a logarithm even after requiring it for every threshold. The lower estimate in (1) is for these examples. [Erdős, Sárközy and Sós, Problem 2](https://real.mtak.hu/110604/1/1-s2.0-S0022314X84710407-main.pdf#page=17) asks for divergence at $r=2$ in **all** Sidon sets. That question remains open.

## 2. Three families of marks

Write $`n=3m+e`$, $`0\le e\le2`$. Choose by Bertrand's postulate a prime $`100m\lt p\lt 200m`$. Independently choose $`a,b,c`$ uniformly in $`\mathbb F_p`$. In the proof the field element $c$ is unrelated to the constant in (1). Use the three polynomials

```math
 Q_0(i)=a i^2,\qquad Q_1(i)=-a i^2+b i,\qquad Q_2(i)=-a i^2+c i.
```

Take all pairs $`(i,j)`$ with $`0\le i\lt m`$ and $`0\le j\le2`$, plus $`(m,j)`$ for $`0\le j\lt e`$. Write $`[x]_p`$ for the least nonnegative representative. Choose independent uniform bits $`\delta_{ij}`$, independently of the coefficients. With $`(\sigma_0,\sigma_1,\sigma_2)=(0,1,3)`$ form

```math
 B_{ij}=2pi+[Q_j(i)]_p+p\delta_{ij},
 \qquad
 A_{ij}=24B_{ij}+7(i\bmod 2)+\sigma_j .
 \tag{3}
```

The set of final marks $`A=\{A_{ij}\}`$ has diameter $`O(pm)`$. Require the event

```math
 a\ne0,\quad 2as\notin\{b,c\}\ (0\le s\le2m),\quad
 b-c\ne 2av\ (-2m\le v\le2m).
 \tag{4}
```

It has probability at least $`1-(8m+4)/p`$ by a union bound.

**Sidon check.** On (4), equality of two sums of the $`A_{ij}`$ determines equality of the corresponding sums of the $`B_{ij}`$ and of the tags, since each tag is at most ten. Reduction of the tag sum modulo seven determines the unordered family pair by the distinct sums of $0,1,3$. The remaining part determines the sum of index parities. The two index totals differ by at most one since each low digit of $B$ lies in $`[0,2p-1]`$. The parity forces equal index totals $s$.

Modulo $p$ we must now compare $`Q_j(i)+Q_k(s-i)`$ at two indices $i,i'$ with the family order fixed. In the same family, equality forces $`i=i'`$ or $`i+i'=s`$ by the nonzero quadratic coefficient. For families 0 and 1 or 0 and 2 the sum is affine in $i$, of nonzero slope $`2as-b`$ or $`2as-c`$. For families 1 and 2 a collision with $`i\ne i'`$ gives $`b-c=2a(i+i'-s)`$, excluded by (4). All index comparisons lift uniquely in the indicated ranges. Thus the unordered pairs of labels are determined, which also proves the marks distinct.

## 3. The progressions that fill a row

Call $`B=\{B_{ij}\}`$ the projected marks. For $`0\le s\le2m-2`$ consider the two integer blocks of $p$ sites each,

```math
 [2ps+p,2ps+2p),\qquad [2ps+2p,2ps+3p).
```

They tile consecutive sites as $s$ runs through the stated range. Using just the original $3m$ marks, the pairs from families 0 and 1 of index sum $s$ give modulo $p$ an arithmetic progression of slope $`u_s=2as-b`$ in the first index. Families 0 and 2 give a progression of slope $`u_s+D`$ with $`D=b-c`$. Each uses a consecutive interval of

```math
 t_s=\min(s+1,2m-1-s)
```

indices. Within one progression its pairs use disjoint marks. For a fixed target site in either block, a pair giving its residue has probability at least $1/4$ to hit the site as an integer. Indeed the carry of its two least representatives is zero or one, the desired quotient above $2ps$ is one or two, and the two bits can sum to zero, one or two.

Fix a dyadic window length $`32\le h\le p`$ (an integer power of two) and put $`K=p/h`$. For the row $s$ let $M$ be the power of two with $`M\le t_s\lt 2M`$. Set aside rows with $`M\lt 64K`$. There are $O(K)$ of them. Define the bad nonzero slopes at the remaining depths by

```math
 E_{K,M}=\{x\in\mathbb F_p^\times:
    |q x|_p\le p/M\ \text{for some }1\le q\le 8K\},
 \tag{5}
```

where $`|z|_p`$ is the least absolute representative size. Under (4) call a remaining row bad if both slopes are in $`E_{K,M}`$.

**Covering lemma.** A nonzero slope outside (5) gives at least $`t_s/(4K)`$ candidates in any cyclic interval of $h$ residues, regardless of the starting point.

To prove this, approximate $`[x]_p/p`$ by a fraction $`l/q`$ with $`1\le q\le M`$ and error at most $`1/(qM)`$, by the pigeonhole principle applied to multiples numbered zero through $M$. The reduced denominator $d$ must exceed $8K$, since otherwise it witnesses (5). Each group of $d$ consecutive terms differs, on the unit circle, from a translated regular grid of size $d$ by at most $1/M$ per point. The phase can be reset at the start of each group. The number of terms inside the arc of length $`1/K`$ is at least $`d/K-2d/M-1\ge d/(2K)`$. There are at least $`t_s/(2d)`$ full groups, which proves the lemma.

A first moment bound on the number of bad rows at each $h$ would leave a loss on taking many thresholds. We show next that the excess above a constant times $K$ has expectation smaller by a power of $K$.

## 4. A majorant for rational approximations

Use normalized counting measure for averages on $`\mathbb F_p`$ and the transform

```math
 \widehat f(r)=\mathbb E_x f(x)e_p(-rx),\qquad
 e_p(v)=\exp(2\pi i v/p).
```

For $`64K\le M\le m`$ there is a real nonnegative majorant $`F\ge1_{E_{K,M}}`$ with

```math
 \mathbb E F\ll K/M,\qquad
 \mathbb E F^2\ll (K/M)\log(2K),\qquad
 \max_{r\ne0}|\widehat F(r)|\ll K^{-1/16}.
 \tag{6}
```

**Construction and second moment.** Put $`Q=\lfloor8K\rfloor`$, $`T=2\lceil p/M\rceil`$, and set

```math
 V(z)=\frac2T\#\{0\le i,j\lt T:i-j\equiv z\bmod p\},
 \qquad
 F(x)=1_{x\ne0}\sum_{q=1}^Q V(qx).
```

The support of $V$ has $`|z|_p\lt T`$ and it majorizes one for $`|z|_p\le p/M`$. We have $`T\le3p/M`$, $`2QT\lt p`$ and $`Q\lt p`$. The sum of $V$ is $2T$, giving the mean bound. The deletion of zero in $F$ is important.

For the second moment take $`x\ne0`$ with $`qx,q'x`$ in the support and write $z,z'$ for their least absolute representatives. We have the integer equality $`q'z=qz'`$ since both products have size less than $p/2$. Writing $`q=g u`$, $`q'=g v`$ with $`(u,v)=1`$, we get $`z=u w`$, $`z'=v w`$ for a nonzero integer $w$. At $`j=\max(u,v)`$ there are at most $2j$ choices of $`(u,v)`$, at most $`Q/j`$ of $g$ and at most $`2T/j`$ of $w$. Each choice fixes $x$. Summing and using $`V\le2`$ gives the second bound in (6).

**Nonzero frequencies for smaller $K$.** For $`K\le p^{7/8}`$ first keep the value at zero. By the geometric series bound,

```math
 |\widehat V(k)|=\frac{2}{pT}
 \left|\sum_{j=0}^{T-1} e_p(kj)\right|^2
 \ll M^{-1}(1+|k|_p/M)^{-2}.
```

Fix $`r\ne0`$. The terms from $q$ have $`k=r/q`$. For $`1\le U`$ the number of pairs $`(q,k)`$ with $`1\le q\le Q`$, $`0\lt|k|\le U`$ in least absolute representatives and $`qk\equiv r\bmod p`$ is

```math
 \ll_\epsilon (1+QU/p)(QU)^\epsilon .
```

Indeed the nonzero integer products have $`O(1+QU/p)`$ possibilities. Use the elementary divisor bound for each product. To recall the latter, in a prime factorization the factors $`j+1`$ for exponents $j$ are bounded by $`l^{\epsilon j}`$ when the prime $l$ is at least $`2^{1/\epsilon}`$, with fixed per-prime constants for the finitely many smaller primes.

Apply this count up to $`U=M`$ and then on successive doublings. The decay of $`\widehat V`$ gives a total, for $`\epsilon=1/64`$, of

```math
 \ll (M^{-1}+K/p)(KM)^{1/64}
 \ll K^{-31/32}+p^{-3/32}.
```

The last inequality uses $`M\ge K`$ for the first term and $`M\le p`$, $`K\le p^{7/8}`$ for the second. Removing the zero value costs at most $`2Q/p`$. This proves the claimed bound in this range.

**Nonzero frequencies for larger $K$.** We supply the elementary fourth-moment estimate that we need. For $`u,v\in\mathbb F_p`$ set

```math
 S(u,v)=\sum_{q\ne0} e_p(uq+v/q).
```

The number of quadruples of nonzero elements with equal pair sums and equal sums of reciprocals is $`O(p^2)`$. A nonzero common sum determines the product given the reciprocal sum, hence determines the unordered pair. For zero common sum there are only $`(p-1)^2`$ quadruples. Orthogonality therefore gives $`\sum_{u,v}|S(u,v)|^4\ll p^4`$. When $uv\ne0$ the same sum occurs at $p-1$ parameter pairs by scaling. Consequently $`|S(u,v)|\ll p^{3/4}`$ there. Also $`S(0,v)=-1`$ for $`v\ne0`$.

The normalized Fourier coefficients of the interval $`[1,Q]`$ have total absolute value $`O(\log p)`$ by the geometric series bound. Expanding its indicator gives

```math
 \max_{v\ne0}\left|\sum_{q=1}^Q e_p(v/q)\right|\ll p^{3/4}\log p .
```

In the transform of $F$ change variables to $`z=qx`$ to get

```math
 \widehat F(r)=\frac1p\sum_{z\ne0}V(z)\sum_{q=1}^Q e_p(-rz/q).
```

This is $`O(p^{3/4}\log(p)/M)`$, which is $`O(K^{-1/16})`$ when $`M\ge K\gt p^{7/8}`$. This finishes (6).

## 5. One choice of coefficients at all scales

For $D$ uniform in the field put

```math
 P(D)=\mathbb E_x 1_{E_{K,M}}(x)1_{E_{K,M}}(x+D),\qquad
 R(D)=\mathbb E_x F(x)F(x+D).
```

We have $`P(D)\le R(D)`$ and $`\mathbb E_D P(D)\ll (K/M)^2`$. The Fourier coefficients of $R$ are $`|\widehat F|^2`$. By Parseval and (6),

```math
 \mathbb E_D |R(D)-(\mathbb EF)^2|
 \le\left(\sum_{r\ne0}|\widehat F(r)|^4\right)^{1/2}
 \ll K^{-1/16}\left(\frac K M\log(2K)\right)^{1/2}.
 \tag{7}
```

Work in the original coefficient law **before** imposing (4). For each $M$ let $`S_M`$ be the rows with $`M\le t_s\lt 2M`$, of size at most $2M$. Let $`Z_M`$ count those with both slopes in (5). Given $`D=b-c`$, the elements $a,b$ remain independent uniform. Thus for distinct rows the first slopes $`2as-b`$ are pairwise independent uniform, since the two indices $s$ are distinct modulo $p$. The indicators counted in $`Z_M`$ are conditionally pairwise independent with common mean $`P(D)`$. Hence

```math
 \mathbb E\left|Z_M-|S_M|P(D)\right|
 \le (|S_M|\mathbb E_D P(D))^{1/2}\ll K/\sqrt M .
 \tag{8}
```

Write $`Z=\sum_{M\ge64K} Z_M`$ for this $h$, summing over powers of two up to $m$. For an absolute $C_0$ we claim

```math
 \mathbb E (Z-C_0 K)_+\ll K^{1-1/64}.
 \tag{9}
```

Here $`x_+=\max(x,0)`$. For $`M\gt K^{1+1/16}`$ the entire expectation summed over those depths is $`O(\sum_M K^2/M)=O(K^{1-1/16})`$. At the other depths replace the count by its conditional mean at a total expected absolute cost $`O(\sqrt K)`$ by (8). Bound that mean from above using $R$. Replacing $R$ by $`(\mathbb EF)^2`$ now costs in expected absolute value at most

```math
 C K^{-1/16}\sqrt{K\log(2K)}
 \sum_{M\le K^{1+1/16}}\sqrt M
 \ll K^{1-1/32}\sqrt{\log(2K)}
 \ll K^{1-1/64}
```

by (7). The remaining deterministic total is $`O(\sum_{M\ge64K}K^2/M)=O(K)`$. This proves (9), also when the range of intermediate depths is empty.

As $h$ runs over the dyadic lengths, the $K$ values start at a number in $[1,2)$ and double when read in reverse. It follows from (9) that

```math
 \mathbb E\sum_h (Z-C_0 K)_+/K\ll 1 .
```

By Markov's inequality we may fix coefficients satisfying (4) for which this sum is bounded by an absolute constant, since (4) has probability greater than $1/2$. Thus for **each** dyadic $h$ there are $O(K)$ bad rows, including also the shallow rows set aside in Section 3.

## 6. One choice of bits at all scales

Keep those coefficients fixed. For each $h$ and every good row choose one progression from the covering lemma. For each of its two blocks count the windows of $h$ consecutive sites inside the block that receive no actual integer sum from the chosen pairs. Let $`Y_h`$ denote the total over good rows. This dominates the corresponding count of truly empty windows. For each window, disjointness of the candidate pairs within the progression and the lift probability in Section 3 bound the failure probability by

```math
 (3/4)^{t_s/(4K)}\le \exp(-t_s/(16K)).
```

As there are at most two rows at each depth $`t_s`$, we have $`\mathbb E Y_h\ll p K`$. To choose the bits simultaneously, let $`L=K^{7/6}`$ and split $`Y_h=Y'_h+Y''_h`$ at depth $L$, putting larger depths into $`Y''_h`$. The same exponential bound gives

```math
 \mathbb E Y''_h\ll pK\exp(-K^{1/6}/16)\ll pK^{3/4}.
```

Only $`O(L)`$ bits can affect $`Y'_h`$. Indeed an index in a pair of depth at most $L$ is within $L$ of one end of $`[0,m-1]`$. Changing one bit moves at most one selected sum per row. Each old or new site belongs to at most $h$ windows, so a change affects the count by $`O(hL)`$. Revealing the relevant bits in order, the successive conditional expectations have orthogonal increments of size $`O(hL)`$. This bounds the variance by $`O(h^2L^3)`$ and yields

```math
 \mathbb E |Y'_h-\mathbb E Y'_h|\ll hL^{3/2}=p K^{3/4}.
```

Taking an absolute $C_1$ large enough and summing these errors gives

```math
 \mathbb E\sum_h (Y_h-C_1pK)_+/(pK)\ll \sum_h K^{-1/4}\ll1 .
```

Fix bits with this sum bounded. The $`O(K)`$ bad or shallow rows contribute at most $`O(pK)`$ additional windows even if every site there is empty. Thus for every tested $h$ the number of empty windows lying inside single blocks is $`O(p^2/h)`$.

## 7. Removing all cuts

For a finite set $S$ of integers let $`V_S(h)`$ be the number of intervals of $h$ consecutive integer sites inside its span with no point of $S$, for positive integer $h$. If the gaps of $S$ have lengths $g$, then

```math
 V_S(h)=\sum_g (g-h)_+ .
 \tag{10}
```

The tiled part in Section 3 runs from $p$ to $`(4m-1)p-1`$. By (3) the span of $`B+B`$ extends past these endpoints by at most $O(p)$ sites in total, even for the extra marks at $i=m$. For dyadic $`64\le h\le p`$ only $O(p)$ windows of length $h$ in the span can meet those outside portions. Any other window meets at most two blocks, so one of its consecutive halves lies inside a single block. The chosen half determines the window up to two possibilities. The bound of Section 6 at $h/2$ gives

```math
 V_{B+B}(h)\ll p^2/h .
 \tag{11}
```

For smaller $h$ use the diameter. Monotonicity fills in the intermediate lengths through $p$. At the largest tested length (11) is $O(p)$, so (10) bounds every gap by $O(p)$. Thus (11) holds also above $p$ by monotonicity up to that maximum, and vanishes afterwards.

For integer $`h\ge2`$, every gap at least $h$ contributes at least $h/2$ to $`V_{B+B}(\lfloor h/2\rfloor)`$. Hence at most $`O(p^2/h^2)`$ projected gaps have length at least $h$. Passing to $`A+A`$, each site $s$ of $`B+B`$ gives a nonempty cluster in $`[24s,24s+20]`$. Internal gaps have length at most twenty. Between two successive clusters the gap is at most 44 times the corresponding projected gap. This proves the first inequality in (1), using $`p\asymp n`$ and the trivial $`O(n^2)`$ count for bounded $h$.

## 8. A matching lower tail

Translate the minimum of $A$ to zero and write $`S=A+A`$ in the new coordinates. From (3) there are $`O(1+X/p)`$ marks in $`[0,X]`$ for every $`X\ge0`$, uniformly in the coefficients and bits. Indeed there are at most three marks per index and the initial minimum before translation was $O(p)$. Consequently there are at most $`C_2(X/p)^2`$ sums in that interval for $`X\ge p`$. The span has length at least an absolute positive multiple of $`p^2`$ by the Sidon property and $`n\asymp p`$.

For integers $`1\le h\le c_1 p`$ put $`X=\lfloor c_2 p^2/h\rfloor`$. First fix $`c_2>0`$ small enough that $X$ is within the sum span and $`C_2 c_2\le 1/4`$. Then choose $`c_1>0`$ small enough that $`X\ge\max(p,4h)`$. Each sum excludes at most $h$ starting positions, so

```math
 V_S(h)\ge X-h-C_2 h(X/p)^2\ge X/2\gg p^2/h .
```

Conversely, summing the upper tail in (1) gives $`V_S(j)=\sum_{r\gt j}N_A(r)\ll p^2/j`$ for all positive integer $j$. Fix an absolute integer $R$ large enough that $`V_S(Rh)\le V_S(h)/2`$ throughout this range. In (10) the difference $`V_S(h)-V_S(Rh)`$ receives contributions of at most $Rh$ from gaps greater than $h$ and zero from other gaps. Thus $`N_A(h)\gg p^2/h^2`$. Rounding real thresholds up and reducing the constant in the range proves (1).

[Finite checks and scope](tail-review.md) · [Test program](check_tail.py). Cinna Davis with OpenAI Codex, 12 December 2026. Written argument with author checks, without independent review, external refereeing or Lean verification.
