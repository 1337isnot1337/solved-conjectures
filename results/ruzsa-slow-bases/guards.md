# Slow changes to large auxiliary moduli

**Improved range.** For each fixed $`0\lt\alpha\lt1`$ there is a set $`A`$ of positive integers with

```math
 r_A(n)\asymp_\alpha\frac{\log n}{(\log\log n)^\alpha}
```

through all sufficiently large integers. This extends the [first range](rates.md). It is partial progress on [the particular example in Problem 2.8](https://github.com/1337isnot1337/solved-conjectures/issues/1533).

The proof uses the [field construction](fields.md) and [nearby graphs](near.md). We change the auxiliary coordinates. We need a large cyclic modulus to make the random tests effective, but a **small change** to the modulus at any single step in order to keep the descriptions of the graphs short. A prime power can grow gradually, work as an auxiliary modulus for a long interval, and shrink gradually. Several such moduli together let us handle the times of entry and exit. We call them guards while they have random shifts.

This page specifies the changes. The main estimates are [sparsity in short intervals](sparse.md) and [the final graph bounds](extended.md).

## 1. Parameters

Use the conventions of [the original construction](setup.md), in particular base two for logarithms. Put

```math
 \begin{aligned}
 \eta&=(1-\alpha)/32,\qquad d=(\log j)^{1-\eta},\qquad z=j/d,
 \\ \gamma&=\alpha/(1-\eta)\lt 1-30\eta,\qquad g=j/d^\gamma,
 \\ h&=z d^{4\eta},\qquad B_0=z d^{0.80},\qquad
 T=\exp(d^{1+\eta/2}).
 \end{aligned}
```

As before $`D`$ in an estimate denotes an upper bound $`\exp(O_\alpha(d\log d))`$, allowed to increase between occurrences. Any fixed power of $`D`$ is $`o(T)`$, and $`T^{O(1)}=j^{o(1)}`$. In particular $`j^{O(1)}`$ factors will be indicated separately where necessary. Write $`X=2^j`$. Use subscripts to indicate another stage's parameters. Throughout $`j/3\le k\le j`$ the respective parameters $`z,h,B_0,g`$ are comparable at the two stages. Throughout $`j-k=O(B_0)`$ their ratios tend to one.

## 2. One rule for all prime powers

The entire low modulus is now

```math
 L=R\prod_p p^{2a_p},\qquad H=X/L,\qquad
 \log H=h+O_\alpha(z).
```

There is **no** separate product of the old auxiliary primes. The number of distinct odd primes at a stage is bounded by an absolute constant. Each has $`\log p\asymp_\alpha z`$ and $`a_p=O_\alpha(d)`$. Use the same rows modulo $`R\asymp j`$, alternating digits, field translations, nonzero horizontal inputs, labels, matrices $`B_p`$ and quadratic maps as in [Part 1 of the construction](setup.md). Choose the periods $`J_p\asymp d^4`$ pairwise coprime among coexisting primes, including those in a nearby comparison. For example choose primes in this range at birth, excluding those used by the bounded number of other relevant primes. We continue to use the data $`s_p\asymp d^{10}`$ and $`S=\prod_b s_{p(b)}`$ over **all** groups.

Use three possible states for each prime power.

- **Ordinary.** Test its digits just as before. To form an index for random shifts, take its two translated-back vectors $`x,y`$, omitting the last pair of coordinates if that pair is marked. In particular the omitted pair is always marked.
- **Detached.** Test the digits just as before but supply no coordinates to the index. Hold the exponent, matrix and one field group fixed, with no marks.
- **Live.** As for a detached prime, but first subtract a random shift **cyclically modulo the whole prime power**, and only then form the digits and do the row translation.

The shift index is the tuple supplied by the ordinary primes, in a fixed order. It has no row coordinate. Choose independent uniform shifts for different indices, for different live powers and at different stages. Their tables are independent of all the other mask data.

Keep the same keys and corrections as in [Part 3 of the construction](setup.md), deleting the former auxiliary coordinates. In particular, record the bins of the digits **after cyclic subtraction and before the row translation**, the row, every label and each marked horizontal vector. Use

```math
 w=\lfloor n/L\rfloor+c_j([n]_L),\qquad
 \rho=\frac{\sqrt{g}}{S\sqrt{RH}}
```

for the corrected index and the probability of a Bernoulli variable indexed by stage, key and $`w`$. We have $`0\le c_j\le 2^{O_\alpha(z)}`$. Keep the physical interval $`[X,8X]`$.

## 3. Arranging the powers

Keep the two main ordinary primes in an epoch $`[N,AN)`$, $`A=2^{20}`$, as in the [original schedule](schedule.md), subject to the size adjustment below. In parallel use epochs $`[N',2N')`$ for the guards, with $`N'`$ successive powers of two. Divide each such epoch into $`K=4096`$ equal slots. At its beginning have $`K`$ live powers from the preceding epoch. Replace one of these in each slot. At the first epoch one can initialize the preceding powers directly. Finitely many initial stages are irrelevant.

Choose the full degree $`a`$ of each new power to be the largest power of $`M=2^{\lceil 1024/\eta\rceil}`$ at most $`d_{N'}^{0.80}`$. Take

```math
 \log p=B_0(N')/(2a)+O(1).
```

Thus the full log size is $`(1+o(1))B_0(N')`$ and the prime has the required size. Distinct lifetime primes can be chosen by using boundedly many doubling intervals. Indeed the main and auxiliary prime logarithms lie between fixed positive multiples of $`z`$ at birth, and $`z`$ grows geometrically along the epoch endpoints of either type. Hence at most a bounded number of other choices can conflict with any one choice.

Use fractions of the current slot for the following times.

| Time | Event |
|---|---|
| 0 to 1/5 | Grow the new prime as an ordinary power, one pair at a time, linearly in log size up to rounding |
| 1/4 | Detach the new prime at full size |
| 3/8 | Start its independent live shifts |
| 5/8 | End live shifts on the old prime, leaving it detached |
| 3/4 | Make the old prime ordinary again |
| 4/5 to 1 | Decrease the old prime as an ordinary power to zero, one pair at a time |

All changes of state are isolated by distances $`\gg j`$ with a small fixed constant. The same is true of their separation from any growth or decrease of the affected power. Thus in a comparison with $`0\le t=j-k\le C_0 B_0`$, for **any fixed** $`C_0`$, use the following decomposition for sufficiently large $`j`$.

1. Let $`G`$ be the product of all powers live on both sides, and $`b_G=\log G`$.
2. There is at most one further power $`Q`$ detached on at least one side. It has equal size on both sides. It can be detached on both, ordinary on one and detached on the other, or live on one and detached on the other. Put $`Q=1`$ if there is none.
3. All remaining powers are ordinary on the sides where present. Put $`W_i=L_i/(GQ)`$ with indices $`i=1,2`$ for $`k,j`$.

We will use the generous bounds

```math
 500 B_0\le b_G\le 10^4 B_0,\qquad \log Q\le b_G/500 .
 \tag{1}
```

Indeed there are at least $`K-1`$ common live powers. Each live or detached power has log size between $`B_0/5`$ and $`2B_0`$ eventually by its birth time. Nothing in $`W_i`$ depends on any cyclic shift. In solving for a prescribed sum one can first solve the ordinary part $`W_i`$, next the power $`Q`$ if present, and last the powers in $`G`$. If a shift in $`G`$ uses the point at $`Q`$, the latter has **no shift on either side**.

## 4. Fitting the changes together

Subtract the total ideal log size of the guard powers, including those growing or shrinking, from $`j-h`$ to get the ideal total for the two main primes. The amount subtracted is $`O(B_0)=o(j)`$, continuous and piecewise linear with slopes $`o(1)`$. Interpolate the previous main prime's share from this adjusted total at $`N`$ linearly to zero at $`AN`$. The new main prime takes the remainder, with slope between $`1/2`$ and $`2`$ eventually. Round each contribution down to multiples of $`2\log p`$. This gives log size $`j-h+O_\alpha(z)`$ even after including the rows. Delay row doublings to $`8/7`$ of the nominal power of two so that all reserved times are separated by fixed positive fractions of their epochs. A time shared as an endpoint of adjacent slots or epochs is a single reservation.

Separate the changes of exponent by $`\gg_\alpha z`$ from one another and the reservations. For instance reserve intervals of radius $`c z_N`$ about these endpoints and times in the main epoch, move each exponent event out of the reserved intervals to the nearest available end within its prescribed piece, and use bins of lengths between $`c z_N`$ and $`2c z_N`$ on the remaining pieces, with $`c`$ sufficiently small. Each bin receives boundedly many events since each original list separately has gaps $`\gg_\alpha z_N`$ and there are boundedly many lists. Space them equally in the interiors, respecting order. Moving times by $`O_\alpha(z)`$ preserves the stated precision.

The total variation of log moduli over $`t=O(B_0)`$ steps is $`O_\alpha(t+z)`$. The sum of decreases is at most

```math
 \big(2/(A-1)+o(1)\big)t+O_\alpha(z)
```

by the previous main share and the small slopes for the guard powers. In particular, for $`t\le10h`$, using $`U=L_2/\gcd(L_1,L_2)`$, $`V=L_1/\gcd(L_1,L_2)`$, we have

```math
 \log V\le h/100,\qquad \log H_i=h+O_\alpha(z),
 \qquad \log U=t+\log V+O_\alpha(z).
 \tag{2}
```

Here $`h-h_k=O_\alpha(h^2/j)=o(z)`$. For $`t=O(B_0)`$ we still have $`\log H_i=h+o(h)`$. In fact $`hB_0/j=o(z)`$ since $`4\eta\lt0.2`$, so the error remains $`O_\alpha(z)`$.

## 5. Groups, matrices and quotient corrections

Use [Parts 3–5 of the schedule](schedule.md) with the new $`M`$, exponent $`6\eta`$ instead of $`0.80`$ for the marked suffix, and $`T^3`$ in the spacing and plateau requirements. The marked suffix on a changing prime has size comparable to $`d^{6\eta}`$ or consists of the whole power if shorter. All length differences at distance at most $`10h`$ are covered by it since $`h/z=d^{4\eta}`$. During a full-size pause before detachment release the marks after the prime has been constant for more than $`10h`$ steps. Merge into a single group by the same carries in base $`M`$, possible since the final size is a power of $`M`$. Reverse this after reattachment, well before any decrease. Change the mark of only a single block at a time, releasing small blocks before merging into a larger unmarked one. Thus throughout there are $`O_\alpha(d^{6\eta})`$ marked positions in all, and a length change always occurs with the last pair marked on the longer side.

At most three ordinary powers need the variable decompositions at any stage. All others have one group each. Hence the group count $`r`$ is at most $`300\log_M d+O_M(1)`$, so $`2^r\le d^\eta`$ eventually. Use the same fresh group coefficients and simultaneous minor tests of [the field estimates](fields.md), including the full-size groups of the guards. The number of tests is at most $`j^{O(1)}D`$ with degrees $`2^{O_\alpha(d)}`$, negligible compared with the digit primes.

Run the same full matrix refreshes while ordinary. Use one last pass before detaching and restore the single group. Hold this entire independent uniform matrix for the detached and live interval. Resume passes after reattachment. All operations used by a pass, a regrouping or a size change take only polynomially many slots of length $`T^3`$, hence $`o(z)`$ steps. Keep the intervals between passes while ordinary $`o(z)`$, except for the hold itself. In particular a power ordinary at both of two stages separated by $`\gg z`$ has independent matrices there if both stages lie in the same ordinary portion of its lifetime. At each stage at most the row and column of a last pair under preparation can be exceptional, as before. The two ordinary portions of a guard separated by a hold have distance $`\gg j`$. We will take special care of that case in [the distant bound](sparse.md).

Use the original quotient corrections for a change by $`p^2`$, with $`c=0`$ about a row doubling. Since $`\log p=O_\alpha(z)`$, the fixed speeds of the ramps can be chosen to fit between exponent events, with the required plateaux. A window of $`T`$ steps still meets at most one elementary change other than these ramps and the independent numerical values of live tables.

The [sparsity estimate](sparse.md) treats stages outside the nearby window. The [graph argument](extended.md) checks the effects of the shifts inside that window.
