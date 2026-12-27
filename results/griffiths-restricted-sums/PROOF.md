# A counterexample to Griffiths’s restricted sumset inequality

OpenAI Codex and Cinna Davis

For a set $`A`$ of $`n`$ distinct integers put
```math
 W_j(A)=\left|\left\{\sum_{a\in S}a:S\subseteq A,\ |S|=j\right\}\right|,
 \qquad P_j(A)=\frac{W_j(A)}{\binom nj}.
```
[Griffiths, Question 1.2](https://math.colgate.edu/~integers/m55/m55.pdf#page=2) asks whether $`P_{k+1}(A)\le P_k(A)`$ whenever $`n\gt 2k`$. His Theorem 1.1 proves this for $`n\ge(k^2+7k)/2`$. When $`n=2k+1`$ the two sides are equal by complementation.

**Theorem.** There is an absolute $`c\gt 0`$ such that for every sufficiently large multiple $`n`$ of eight there is a set $`A`$ of $`n`$ positive integers with
```math
 P_{n/2}(A)-P_{n/2-1}(A)\ge c n^{-1/2}.
```
Thus the answer is negative already at $`n=2k+2`$.

The construction uses pairs of integers. A sum reveals which pairs supplied one element, but different choices within those pairs can give the same sum. The number of pairs supplying one element has opposite parities in the two layers. We arrange for the proportion of distinct sums within the pairs to drop on a bounded number of consecutive steps. An integral shows that a suitable placement of this drop favors the middle layer.

## 1. Pairs and a deletion

Write $`n=4h`$, with $`h`$ even. Take $`2h`$ independent integers $`d_i`$ uniform on $`\{1,\ldots,L\}`$ and form the pairs
```math
 \{B3^i,\ B3^i+d_i\}\quad(0\le i\lt 2h),\qquad B=2hL+1.
```
Let $`A`$ be their union. All its elements are distinct. Dividing a sum by $`B`$ and taking the integer part recovers the pair occupancies as ternary digits. In fact the total of the offsets is less than $`B`$.

For $`s\ge0`$ let $`V_s`$ count the distinct sums of subsets of $`s`$ independent offsets with the same law, including the empty subset. Different indices are used even when two offsets coincide. Put
```math
 g_s=g_s(L)=2^{-s}\mathbb E V_s,\qquad b_s=g_s-g_{s+1}.
```
We have $`g_0=1`$ and $`b_s\ge0`$, since another offset at most doubles the number of sums. For each occupancy pattern with $`s`$ singleton pairs, the full pairs give a fixed summand. Among the $`2^s`$ subsets of that pattern the expected fraction of distinct sums is $`g_s`$. Distinct patterns give disjoint sets of sums. Consequently $`\mathbb E P_j(A)`$ equals the average of $`g_s`$ over a uniform $`j`$-subset of the $`4h`$ labeled positions.

For the middle layer, the probability of $`s`$ singleton pairs is
```math
 p_s=\frac{\binom{2h}s 2^s\binom{2h-s}{(2h-s)/2}}{\binom{4h}{2h}}
 \qquad(s=0,2,\ldots,2h).
```
Delete one position uniformly from that subset. The result is uniform on the preceding layer. With probability $`s/(2h)`$ the deletion removes a singleton, and otherwise it leaves a new singleton. Thus
```math
 \Delta_h:=\mathbb E\!\left(P_{2h}(A)-P_{2h-1}(A)\right)
 =\sum_{s\ {\rm even}}p_s
 \left(\frac{2h-s}{2h}b_s-\frac{s}{2h}b_{s-1}\right),                 \tag{1}
```
with $`0\le s\le 2h`$ and $`b_{-1}=0`$. From
```math
 \frac{p_{s+2}}{p_s}=\frac{(2h-s)^2}{(s+1)(s+2)}
```
we have $`p_s\le p_h`$ and $`p_{h+d}/p_h\to1`$ for each fixed even $`d`$. Stirling’s formula gives $`p_h\sim 2/\sqrt{\pi h}`$.

## 2. The proportion of distinct sums

Let $`U`$ be uniform on $`[0,1]`$ and $`Z`$ standard normal, independently. Write
```math
 Y=U e^{-Z^2/2},\qquad G(x)=\mathbb E e^{-xY}.
```

**Lemma.** If $`s,L\to\infty`$ with $`\sqrt{6/\pi}\,2^s/(L\sqrt{s})\to x\in(0,\infty)`$, then $`g_s(L)\to G(x)`$.

**Proof.** Pick a uniform random subset of the $`s`$ positions. Let $`R`$ be the number of other subsets with the same sum. Conditional on the offsets, every class of equal sums contributes one to the sum of $`1/(1+R)`$ over the subsets in the class. Hence $`g_s=\mathbb E[1/(1+R)]`$.

Change the sign of each chosen offset and leave the others positive. The resulting variables $`X_i`$ are independent and uniform on $`\{\pm1,\ldots,\pm L\}`$. Toggling a nonempty set of positions gives another representation precisely when the sum of the corresponding $`X_i`$ vanishes. In particular, for fixed positive integer $`r`$ the falling factorial moment is
```math
 \mathbb E (R)_{\underline r}
 =\sum_M \Pr(MX=0),                                               \tag{2}
```
where $`M`$ runs over binary $`r`$ by $`s`$ matrices with ordered, distinct, nonzero rows. We will prove
```math
 \mathbb E (R)_{\underline r}\longrightarrow \frac{x^r}{\sqrt{r+1}}.       \tag{3}
```

**Exceptional matrices.** A matrix of real rank $`q`$ contributes at most $`(2L)^{-q}`$ by conditioning on all but $`q`$ independent columns. If $`q\lt r`$, its column space $`H`$ is one of a bounded number of possibilities depending only on $`r`$, since it is spanned by binary vectors. Coordinate projection onto some $`q`$ coordinates is an isomorphism from $`H`$ to $`\mathbb R^q`$. Thus $`H`$ contains at most $`2^q`$ binary vectors. Equality would make each remaining coordinate a linear form taking only values zero and one on the full binary $`q`$-cube. Testing basis vectors and their pairwise sums shows that this form is zero or one of the projected coordinates. That would give a zero or repeated row. The sum of the rank $`q`$ terms in (2) is therefore at most
```math
 O_r\!\left((2^q-1)^s(2L)^{-q}\right)=o(1)
 \qquad(1\le q\lt r).
```

Call a matrix typical if the count of each of the $`2^r`$ possible columns differs from $`s/2^r`$ by at most $`s^{2/3}`$. For independent uniform binary columns, the binomial tail bound and a union bound give exceptional probability $`O_r(\exp(-2s^{1/3}))`$. Multiplying by $`2^{rs}(2L)^{-r}`$ shows that the atypical full-rank matrices contribute $`o(1)`$. All typical matrices have full rank for large $`s`$, as each unit vector occurs.

**Typical matrices.** Write $`v_i`$ for column $`i`$ of $`M`$, and let
```math
 \phi_L(t)=L^{-1}\sum_{a=1}^L\cos(at).
```
By Fourier inversion on the integer lattice,
```math
 \Pr(MX=0)=(2\pi)^{-r}\int_{[-\pi,\pi]^r}
                  \prod_{i=1}^s\phi_L(v_i\cdot t)\,dt.
```
After the substitution $`t=u/(L\sqrt{s})`$ the integrand converges, uniformly for bounded $`u`$ and typical $`M`$, to
```math
 \exp\!\left(-\frac{u^{\mathsf T} Q u}{6}\right),
 \qquad Q=2^{-r}\sum_{v\in\{0,1\}^r}vv^{\mathsf T}
         =\frac{I+\mathbf 1\mathbf 1^{\mathsf T}}4 .
```
Indeed $`\sum_i v_i v_i^{\mathsf T}/s\to Q`$, $`\mathbb E X_i^2/L^2\to1/3`$, and the fourth-order Taylor remainders sum to $`O_r(\|u\|^4/s)`$ on bounded sets.

Here is tail control uniform even for exponentially growing $`L`$. Each unit column appears at least $`\eta s`$ times, where $`\eta=2^{-r-1}`$. Bound the absolute product by the product over coordinates of
```math
 f_s(w)=\left|\phi_L\!\left(\frac{w}{L\sqrt{s}}\right)\right|^{\eta s}
        \mathbf 1_{\{|w|\le\pi L\sqrt{s}\}}.
```
For $`|w|\le\sqrt{s}`$ this is at most $`\exp(-c_r w^2)`$, by positivity of cosine on $`[-1,1]`$ and $`1-\cos u\ge u^2/4`$ there. For $`\sqrt{s}\le |w|\le 2\pi\sqrt{s}`$ it is bounded by $`\rho^{\eta s}`$ for some $`\rho\lt1`$ and large $`L`$, because $`\phi_L(y/L)\to\sin(y)/y`$ uniformly on $`1\le |y|\le 2\pi`$. For $`2\pi\sqrt{s}\le|w|\le\pi L\sqrt{s}`$ the geometric sum gives
```math
 f_s(w)\le\left(\frac{\pi\sqrt{s}}{|w|}\right)^{\eta s}.
```
The last two regions have integrals tending to zero. These one-dimensional bounds give bounded integrals and vanishing tails outside growing boxes in $`r`$ dimensions.

The Gaussian integral, using $`\det Q=(r+1)/4^r`$, now gives uniformly for typical matrices
```math
 \Pr(MX=0)=
 (L\sqrt{s})^{-r}\left(\frac{(6/\pi)^{r/2}}{\sqrt{r+1}}+o(1)\right).
```
There are $`(1+o(1))2^{rs}`$ such matrices, proving (3).

**Passing to the reciprocal.** For any nonnegative integer $`R`$ the even and odd truncations of
```math
 (1-t)^R=\sum_{r\ge0}(-1)^r (R)_{\underline r}\,t^r/r!
```
give upper and lower bounds on $`[0,1]`$, respectively, by Taylor’s formula. Integrate from zero to one, take expectations and use (3) for each fixed truncation. Both resulting bounds converge as the truncation order tends to infinity to
```math
 \sum_{r=0}^\infty\frac{(-x)^r}{(r+1)!\sqrt{r+1}}=\mathbb E e^{-xY},
```
since $`\mathbb E Y^r=(r+1)^{-3/2}`$. This proves the lemma.

## 3. The parity difference

Fix $`x\gt0`$ and take
```math
 L=\left\lfloor \sqrt{6/\pi}\,\frac{2^h}{x\sqrt h}\right\rfloor .
```
For every fixed integer $`d`$ the lemma gives $`b_{h+d}\to D(2^d x)`$, where $`D(z)=G(z)-G(2z)`$. These limits are nonnegative and
```math
 \sum_{d\in\mathbb Z}D(2^d x)=1
```
by telescoping, since $`G(0)=1`$ and $`Y\gt0`$ almost surely. Extend $`b_s`$ by zero at negative indices. The sum of all $`b_s`$ is at most one. Hence the shifted sequences converge in $`\ell^1(\mathbb Z)`$, by first keeping a finite interval carrying all but an arbitrarily small part of the limiting mass.

In (1), divide by $`p_h/2`$ and collect the coefficient of $`b_{h+d}`$. This coefficient is bounded in absolute value by two. For fixed even $`d`$ it tends to one from the term $`s=h+d`$, and for fixed odd $`d`$ it tends to minus one from $`s=h+d+1`$. Here we used that $`h`$ is even. It follows that
```math
 \frac{2\Delta_h}{p_h}\longrightarrow
 F(x):=\sum_{d\in\mathbb Z}(-1)^d D(2^d x).                        \tag{4}
```

The function $`F`$ satisfies $`F(2x)=-F(x)`$. To show it is nonzero somewhere let $`\tau=\pi/\log 2`$. The integral of its first alternating frequency unfolds as
```math
 \int_1^2 F(x)x^{i\tau}\frac{dx}{x}
 =\int_0^\infty D(z)z^{i\tau}\frac{dz}{z}.
```
Indeed the substitution $`z=2^d x`$ cancels the sign of each term. The absolute integral before summing is bounded by $`\log 2`$ by the telescoping identity. Since
```math
 D(z)=\mathbb E\int_1^2 zY e^{-uzY}\,du ,
```
the same absolute bound permits exchanging expectation and integration. The last integral over $`z`$ evaluates to
```math
 \Gamma(1+i\tau)\,\mathbb E Y^{-i\tau}\int_1^2 u^{-1-i\tau}\,du
 =\Gamma(1+i\tau)(1-i\tau)^{-3/2}\frac{2}{i\tau}\ne0.
```
The moment follows by integrating the uniform and normal variables separately, with the principal square root. The gamma factor is nonzero by Euler’s reflection formula.

Thus some fixed $`x\gt0`$ has $`F(x)\gt0`$, replacing $`x`$ by $`2x`$ if necessary. Equations (1) and (4) give $`\Delta_h\sim F(x)/\sqrt{\pi h}`$. For every sufficiently large even $`h`$, some realization attains at least this expectation. This proves the theorem.
