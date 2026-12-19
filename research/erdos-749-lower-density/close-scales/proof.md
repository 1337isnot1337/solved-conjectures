# Separating a family of exponent intervals

[Theorems](README.md) · [Source comparison](audit.md) · [Numerical checks](check.py)

## The low digit estimate

We use the [power saving lemma and transfer](../scales.md), based on [Astronage, Sections 2–5](https://hexagonmath.org/pdf/2612.00888v1). For $`0\lt\epsilon\le1/2`$ put $`\rho=2^{-35}\epsilon`$. Given a large real $X$, there is a prime $p$ with

```math
\rho X\le L=p^{32}\le (\epsilon/8)X.
```

Given an integer $`h\ge1`$ and an old set $`D\subset[1,L)`$ of size at most $`L^{1/2-1/(32h)}`$, we can choose $`U\subset[0,L)`$ such that modulo $L$ the self-counts of $U$ are between one and an absolute $C$, and $`r_{D,U}\le Ch`$.

We need the prime threshold **uniform in** $h$. In the [proof](../scales.md) all constants through the first four planes are absolute. At each of the next five steps the displayed threshold divided by a one-prefix bound is at least a constant times $`p^{1/2}`$, uniformly for $`0\lt\sigma=1/h\le1`$. Thus the factors in those thresholds and a common lower bound on $p$ can be fixed independently of $h$. In the last step the positive term $`(e^t-1)\mu`$ is $`O(p^{-\sigma/4})=O(1)`$, while $`tz=256\log p`$. The bound $`p^{32}\exp((O(1)-256\log p)/6)`$ is below one for all sufficiently large $p$, independently of $h$. The carry set is fixed in size. This gives the claimed uniformity.

Let $`H\ge1`$ and $`E\ge1`$. If a set $B$ of positive integers has

```math
[\max(2,\epsilon H),(E/\rho)H]\subseteq B+B,
```

then $`P=U+LB`$ covers $`[\epsilon XH,EXH]`$ by its self-sums. Indeed after choosing a low pair for the desired residue the high sum lies between $`8H-2`$ and $`(E/\rho)H`$. For any nonempty $B$,

```math
\min P\ge \rho X,\qquad
\max r_P\le C\max r_B,\qquad
\max r_{D,P}\le Ch.
```

In the last estimate each modular pair specifies the old summand exactly, since it is below $L$. In the second estimate each modular pair specifies the high sum including any carry. We may use one $U$ for a whole family of sets $B$, applying the upper bound to their union. At any target at most $EXH$ the contributing summands are strictly less than $EXH$, so truncation at that endpoint preserves the given coverage.

## The exponents we retain

Fix integers $`b\ge2`$, $`\ell\ge1`$, $`d\ge1`$ and a real $`s\ge1`$. Take the exponents from $`0\le a\lt\ell b^d`$. For each

```math
W\in\{\ell,\ell b,\ldots,\ell b^{d-1}\}
```

keep only the exponents with

```math
a\bmod W \le W-g(W),\qquad g(W)=\lceil W/s\rceil.
```

In a period we lose $`g(W)-1\le W/s`$ exponents, all at its end. Every initial segment loses at most the same proportion because it ends with a partial period whose deletions are also terminal. Summing over the levels, the proportion lost from any initial segment is at most $`d/s`$. For $`\ell=1`$ the first condition is automatic, saving one level.

## Building the sets

Let $`R\ge2`$. We construct sets for any subset of the retained exponents. At height $r$ above the leaves the exponents are in $`[0,\ell b^r)`$ and only the first $r$ tests apply. At that height we want sets $`B_a`$ of positive integers with

```math
\max B_a\le E_r R^a,\qquad
[\max(2,\epsilon R^a),E_rR^a]\subseteq B_a+B_a,\qquad
E_r=\rho^{-(d+1-r)}.
```

At height zero take any such family for $`0\le a\lt\ell`$ with union cap $`G_0\ge1`$. The two applications will specify these sets.

Write $`h=\lceil bs\rceil`$ and define

```math
G_r= C G_{r-1}+2Ch.
```

Increase $C$ to at least two if necessary. We claim that the cap at height $r$ is at most $`G_r`$, provided

```math
g(\ell)\log R \ \ge
C_\epsilon\big(1+d+\log(G_0+h)\big) \qquad (1)
```

with a sufficiently large constant depending only on $`\epsilon`$. Indeed $`G_d\le (3C)^d(G_0+h)`$.

To pass to height $r$, group the desired exponents as

```math
a=J+u,\qquad J=tW,\quad W=\ell b^{r-1},\quad
0\le t\lt b,\quad 0\le u\le W-g(W).
```

The lower tests hold for $u$ since their periods divide $W$. For each nonempty group use the construction at height $`r-1`$ on its set of offsets $u$. For $`t=0`$ simply truncate these sets at the new endpoints. Process the other groups in increasing $t$.

For $`t\gt0`$ let $D$ be the union already constructed at this height. Take $`X=R^J`$. All earlier exponents are at most $`J-g(W)`$, so

```math
\max D\le E_r X R^{-g(W)},\qquad
\#D\le (2G_r E_r X R^{-g(W)})^{1/2}.
```

Here and below a maximum bound on an empty past is vacuous. The second inequality counts pairs by their sums using the inductive cap over the groups already processed. Since $`J/h\le W/s\le g(W)`$, we have

```math
\frac{\#D}{(\rho X)^{1/2-1/(32h)}}
\le (2G_r E_r/\rho)^{1/2} R^{-15g(W)/32}.
```

By (1) this is at most one, $`2\max D\lt\rho X`$ and $X$ is large enough for the low digit estimate. Apply that estimate to the entire group with common $U$ and take $`H=R^u`$ and $`E=E_r`$ in the transfer. Truncate each resulting set at $`E_rR^a`$. The identity $`E_{r-1}=E_r/\rho`$ gives the required coverage.

The sums using the new group lie strictly above all earlier sums, so the new cap is the maximum of the earlier cap and at most $`C G_{r-1}+2Ch`$. This proves the induction over groups and heights. A single index has no mixed charge at any height. Its cap is at most $`C^r`$ times its leaf cap.

## Finite families

Take $`\ell=1`$, $`b=\lceil(K+1)^{1/d}\rceil`$ and $`R=\log\log M`$. At height zero use $`[1,E_0]`$, which has cap at most $`E_0`$ and covers the required sums. Condition (1) holds for all sufficiently large $M$. Apply the initial-segment bound to the $K$ indices, including the extra zero when starting at one. This costs at most $`2K(d-1)/s`$ indices.

Use a final transfer with $`X=M`$, empty past, $`H=R^i`$ and $`E=1`$ for the surviving family at height $d$. Truncate strictly below $`M R^i`$. Its individual cap is at most $`C^{d+1}E_0`$ and the union cap at most $`C(3C)^d(E_0+h)`$. Since $`h\le 5sK^{1/d}`$, both claims follow for a suitable $`F_\epsilon`$. The choices on the [theorem page](README.md) now give the stated rates.

## Passing to one set of integers

Set $`\epsilon=1/2`$, $`R=2`$, so $`\rho=2^{-36}`$. For each sufficiently large integer $j$, set

```math
N=2^j,\qquad m=\lfloor\sqrt j\rfloor,\qquad
b=s=2^m,\quad \ell=b^2,\quad
d=\lceil j/m\rceil-2,\quad h=b^2.
```

Use the preceding construction for $`0\le a\lt N`$, which fits since $`\ell b^d\ge N`$. Impose the extra condition $`a\le N-N/b`$. This will separate successive stages.

For the leaves use [Astronage's Theorem L](https://hexagonmath.org/pdf/2612.00888v1#page=1), a basis with $`r(n)=O(\log n/\log\log n)`$ eventually. Adjoin a fixed finite initial interval to cover every integer at least two. This increases the counts by a fixed constant at most. Truncate this enlarged basis at $`E_0 2^a`$ for each leaf exponent $a$. The union of all the leaf sets before the higher steps has cap $`G_0=O(\ell+d+1)`$ since it suffices to consider sums up to $`2E_0 2^\ell`$. Now $`d=O(\sqrt j)`$ and $`g(\ell)=b`$, so (1) holds and $`G_d\le\exp(O(\sqrt j))`$.

Take one more low digit set at $`X=2^N`$, using $`H=2^a`$ and $`E=1`$. Here the past $D$ is the entire union of the integer stages constructed for smaller $j$. We check the step without assuming a bound for the resulting infinite set. At stage $j$ the self-cap after this transfer will be at most $`CG_d`$ and the mixed charge at most $`2Ch`$. Both together are at most $`\exp(B\sqrt j)`$ for a fixed absolute $B$. Use this increasing bound inductively for the cap of the past.

In the preceding stage the extra condition and the final truncations gave $`\max D\le X 2^{-N/(2b)}`$ since the preceding radix is at most $b$. The exponents in still earlier stages are smaller. For $`\Delta=N/(2b)`$ we have $`N/h\le\Delta`$. Hence

```math
\frac{\#D}{(\rho X)^{1/2-1/(32h)}}
\le (2\exp(B\sqrt j)/\rho)^{1/2} 2^{-15\Delta/32}\lt1,
\qquad 2\max D\lt\rho X
```

for all sufficiently large $j$. Start there with empty past. The transfer and the separation of old sums from new sums prove the induction. This defines one infinite set $A$. Any sum involving stage $j$ is at least $`\rho 2^N`$. Thus for $`n\le x`$ the relevant $j$ satisfy $`j\le \log_2\log_2(x/\rho)`$, proving the pointwise bound.

### Size of the exceptional set

For every retained $a$ we cover $`[2^{N+a-1},2^{N+a}]`$. In the epoch of $N$ exponents the number of exceptions is at most $`N(d+1)/b`$ by the initial-segment estimate and the extra condition. This is at most $`2^j\exp(-c_0\sqrt j)`$ for an absolute $`c_0\gt0`$ and large $j$. Through exponent $J$ sum the estimates with $`2^j\le J`$. For $`j\le(\log_2 J)/2`$ use the trivial $`O(\sqrt J)`$ total. The other terms have the required exponential saving times a geometric sum of size $`O(J)`$. This proves the claim on dyadic intervals. Each interval has bounded harmonic weight, giving the second estimate with $`J=\lceil\log_2 x\rceil`$.

At the beginning of stage $j$, take the integer just below $`\rho X`$. Only earlier pairs can contribute and all their sums are at most $`2X2^{-\Delta}`$. This proves zero lower density. For upper density, the vanishing fraction of exceptional exponents gives arbitrarily long consecutive strings of covered dyadic intervals. At the top of each such string of length $k$ the proportion covered is at least $`1-2^{-k}`$. This proves upper density one.
