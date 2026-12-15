# Many prescribed scales with one representation bound

**Partial progress on [Erdős 749](README.md), [issue 1353](https://github.com/1337isnot1337/solved-conjectures/issues/1353).** Write $`r_{A,B}(n)`$ for ordered counts, diagonal included, and $`r_A=r_{A,A}`$. Intervals in a sumset assertion contain the integers between the displayed real endpoints. All summands below are positive integers.

## Two results

**Sparse binary exponents.** Fix $`0\lt\epsilon\lt1`$ and an integer $`d\ge1`$. Let $`X_0\ge2`$ and $`X_{i+1}\ge X_i^2`$ be arbitrary real scales. There is one infinite set $A$ such that

```math
\sup_n r_A(n)\le C_{\epsilon,d},
\qquad
[\max(2,\epsilon T),T]\subseteq A+A
\quad\text{whenever}\quad
T=\prod_{i\in I}X_i,\quad \#I\le d.
```

In particular, with $`X_i=R^{2^i}`$ the conclusion holds simultaneously at **every** $`T=R^m`$ for which $m$ has at most $d$ ones in binary. The bound is uniform in $`R\ge2`$. Even with $R=2$, in every range $`[N,N^4]`$ this gives $`\gg_d(\log\log N)^{d-1}`$ distinct prescribed cutoffs for large $N$. Indeed let $`2^i`$ be the least power of two at least $`\log_2 N`$ and choose $`d-1`$ smaller powers to add to it. For disjoint intervals of coverage one may require that all bit positions exceed a fixed constant depending on $`\epsilon`$.

**Equally spaced logarithms.** Fix $`0\lt\epsilon\lt1`$ and $`K\ge1`$ an integer. For every sufficiently large $M$ (depending on $`K,\epsilon`$), put $`R=\log\log M`$ and $`M_i=MR^i`$, $`0\le i\le K`$. There exist $`P_i\subset[1,M_i)`$ satisfying

```math
[\epsilon M_i,M_i]\subseteq P_i+P_i,\qquad
\sup_n r_{P_i}(n)\le C_\epsilon,\qquad
\sup_n r_{\bigcup_i P_i}(n)\le C_\epsilon K.
```

Here $`C_\epsilon`$ does **not** depend on $K$. The sets can be taken disjoint. One infinite set with the same linear bound can contain such families for infinitely many $M$ tending to infinity. We also give a version with **unboundedly many scales per family and a fixed representation bound** when the index $i$ is restricted to have at most $d$ ones in binary. In that version a single family includes all such indices up to $`\log M/\log R`$.

[Tao's second finite question](https://www.erdosproblems.com/forum/thread/749) asks for a constant independent of $K$ at **all** the equally spaced indices, requiring only pairwise bounds and positive proportional self-coverage. The linear estimate controls the whole union but misses the requested uniformity. The sparse version misses indices. Neither gives the lower-density conclusion of Erdős.

## A block with a power saving in the size of the past

The input is a quantitative variation of [Asaka Astronage, *A thin asymptotic basis with sublogarithmic representation function*, version 1, 4 December 2026, ``2–5](https://hexagonmath.org/pdf/2612.00888v1). We retain his planes, prefix estimates, triangular tables and carry correction. The change is to keep a power saving through each prefix estimate and spend it at the last three planes. This makes the dependence on the reciprocal power gap linear.

**Lemma.** There is an absolute $C$ such that for every integer $`h\ge1`$ and sufficiently large prime $p$ depending on $h$, with $`L=p^{32}`$, any $`D\subset[0,L)`$ of size at most $`p^{16-1/h}`$ admits $`U\subset[0,L)`$ with

```math
U+U=\mathbb Z/L\mathbb Z,\qquad
\max r_{U,U}\le C,\qquad
\max r_{D,U}\le Ch,
```

where **all three** statements are taken modulo $L$.

Write $`\sigma=1/h`$ and work first in $`V=(\mathbb F_p^2)^{16}`$ with the old set pulled back by the base-$`p`$ digit bijection. Put $`w=\#D`$. By Astronage's Lemmas 2.1 and 2.2 one can choose at most three nonzero slopes such that a plane formed of their parabolas $`y=ax^2+c`$ has, against any other vertical translate of the same plane set, between one and eighteen representations per vector. A triangular table chooses the vertical shift in each plane from the preceding plane coordinates. Thus every full table set $`T`$ has $`1\le r_{T,T}\le18^{16}`$, and a line meets $T$ in at most six points by looking at its first varying plane.

Denote the first $i$ planes by $`\pi_i`$. Choose invertible coordinates $G$ so that the depth-four fiber sizes $`m_4(q)`$ on $GD$ and the numbers $`J_i`$ of ordered noncollinear triples in a common depth-$`i`$ fiber satisfy

```math
\sum_q (m_4(q)-w/p^8)^2\le 40w,\qquad
J_i\le 40p^{48-4i}\quad(0\le i\le16).
```

For completeness, the empty case is immediate. For a uniform linear endomorphism the expected sum of squares here is at most $w$ by the pair collision probability $`p^{-8}`$. Two independent differences land in a common projection kernel with probability $`p^{-4i}`$, giving the triple estimate in expectation before its factor 40. The expected kernel size is at most two. By a union bound and Markov's inequality we can meet all the displayed tests with kernel size at most 80. For $`p\gt80`$ this implies invertibility.

All those bounds hold for $`G(v-D)`$ for every $v$ since the fibers are permuted by reflection and translation. In particular the depth-four maximum is $`O(p^{8-\sigma/2})`$. At depth $i$ for $`4i+3e\ge48`$, $`e\ge1`$, each fiber has size $`O(p^e)`$. Indeed a fiber of size $`m\gt2p`$ gives at least $`m(m-1)(m-p)`$ noncollinear triples. At depth thirteen every fiber lies on a line since $`J_{13}\lt1`$.

Let $`N_i(v)`$ count points of $`G(v-D)`$ passing the first $i$ planes. Set the first four shifts to zero. There are at most $`(3p)^4`$ acceptable prefixes, so $`N_4(v)=O(p^{12-\sigma/2})`$. We maintain

```math
N_i(v)=O(p^{16-i-\sigma/2})
```

simultaneously. For a block of $k$ planes starting at depth $i$, choose independently at each depth-$`i`$ prefix one uniform vector of $k$ shifts. The contribution at a given target is a sum of independent variables in $`[0,b]`$, one per prefix. Its mean is at most $`\mu=(3/p)^k\max_v N_i(v)`$ since at most three shifts accept any point in each plane. The probability that **any** target reaches $z$ is at most

```math
p^{32}\exp\left(\frac{(e^t-1)\mu-tz}{b}\right)
\quad(t\ge0).
```

This is Astronage's Lemma 4.1, or expand the exponential bound using convexity on $`[0,b]`$.

Use the following five blocks from his Lemma 4.2. A constant times $`p^e`$ bounds one prefix contribution by its whole fiber, using the separate depth-four estimate in the first row.

| $i$ | $k$ | $e$ | $`16-i-k`$ |
|---|---|---|---|
| 4 | 3 | 8 | 9 |
| 7 | 1 | 7 | 8 |
| 8 | 1 | 6 | 7 |
| 9 | 2 | 4 | 5 |
| 11 | 2 | 2 | 3 |

Take $t=1$ and $z$ a sufficiently large absolute constant times $`p^{e+1-\sigma/2}`$. This dominates the mean with a fixed factor at each step. The exponential saves $`\exp(-\Omega(p^{1/2}))`$ since $`\sigma\le1`$. We can fix each block before choosing the next.

For the last three planes a single prefix contributes at most six by the line bound, even after fixing its last shifts. Now $`\mu=O(p^{-\sigma/2})`$. Set

```math
b=6,\qquad t=\frac{\sigma}{4}\log p,\qquad z=1024h.
```

The positive term $`(e^t-1)\mu`$ is bounded, while $`tz=256\log p`$. The failure probability is below one. This yields the mixed bound against $`G^{-1}T`$ in $V$.

Finally let $E$ encode digits in base $p$ modulo $L$. The correction $`E(x)+E(y)-E(x+y)`$ belongs to a fixed set $F$ of at most $`2^{32}`$ digit overflows, including zero. Use $`U=E(G^{-1}T)-F`$. One correction on one summand gives modular coverage. Guessing both corrections and the overflow fixes a vector sum, costing at most $`\#F^3`$ in the self-bound. Only one correction and the overflow are needed against $D$. This proves the lemma.

## Attaching any family above a common modulus

We give the transfer explicitly. Suppose a finite set $B$ of positive high digits covers the scales $`H\in\mathcal H\subset[1,Y]`$ in the sense that

```math
[\max(2,\epsilon H),b' H]\subseteq B+B,\qquad
B\subseteq [1,b'Y],\qquad \max r_B\le g.
```

Here $`b\ge1`$ is a desired enlargement factor, and we use

```math
\lambda=\epsilon/8,\qquad \rho=2^{-32}\lambda,\qquad b'=b/\rho.
```

At a sufficiently large real $X$ choose by Bertrand's postulate a prime $p$ with $`\rho X\le L=p^{32}\le\lambda X`$. Suppose the previous summands $D$ lie in $`[1,L)`$ and have size at most $`p^{16-1/h}`$. Choose the lemma's $U$ in standard representatives and put

```math
P=U+LB.
```

Then $`P\subseteq[\rho X,(1+b'Y)X]`$ and

```math
\begin{aligned}
[\epsilon XH,bXH]&\subseteq P+P &&(H\in\mathcal H),
\\ \max r_P&\le Cg,\qquad &\max r_{D,P}&\le Ch .
\end{aligned}
```

In fact choose low digits for the desired residue. Their carry $u$ is zero or one. The required high sum is $`\lfloor n/L\rfloor-u`$, between $`8H-2`$ and $`b'H`$, so it is available. Conversely a fixed target permits at most $C$ ordered low pairs, each prescribing **one** high sum. For a mixed target each permitted low pair specifies the old integer uniquely since it lies below $L$. It then specifies the new integer as well. In particular the mixed bound is independent of the size and representation bound of $B$.

When we add a sequence of such blocks with $`2\max D\lt\min P`$ at each step, the sums involving the new block are strictly above all earlier sums. Their support may meet the new block's own sums, so we charge $`Cg+2Ch`$ at this stage. Taking the maximum of these charges suffices over the whole sequence.

## Proof for sparse binary exponents

Prove the assertion with the stronger upper endpoint $bT$ for arbitrary fixed $`b\ge1`$, allowing constants to depend on $b$. Induct on $d$. At $d=0$ the only scale is 1 and a finite initial interval works.

For the step from $`d-1`$ to $d$, use the induction hypothesis on the same sequence with enlargement $b'$. Let $g$ be the resulting bound. Group nonempty index sets by their largest index $i$. Write $`T=X_i H`$, where $H$ runs over products of at most $`d-1`$ earlier factors, including the empty product. Since $`X_{i-j}\le X_i^{2^{-j}}`$ we have

```math
1\le H\le Y_i=X_i^{1-2^{-(d-1)}}.
```

Truncate the induction set at $`b'Y_i`$ to get $B$. Positivity preserves all required sums. Apply the transfer at $`X=X_i`$ with $`h=2^d`$, successively for indices with $`X_i`$ above a sufficiently large fixed threshold. To check that this is possible, take $`\delta=2^{-d}`$. Each preceding block, by the same location estimate and $`X_{i-1}\le\sqrt{X_i}`$, has maximum at most

```math
(1+b')X_i^{1-\delta}.
```

Thus twice the old maximum is below $`\rho X_i`$ once the threshold is large. By induction over the blocks already attached, their union $D$ has representation bound $`Cg+2Ch`$. Counting its ordered pairs by their sums gives

```math
\#D\le \sqrt{2(1+b')(Cg+2Ch)}\,X_i^{(1-\delta)/2}
\le (\rho X_i)^{1/2-\delta/32}
\le p^{16-1/h}.
```

Here the second inequality holds uniformly above a threshold depending only on $`\epsilon,b,d`$, since $g$ has already been fixed. The first stage has empty past. This proves the induction over the blocks without any prior assumption on the size of their infinite union.

Products skipped at the beginning are bounded by the square of the threshold. Adjoin a finite initial interval to cover those and the empty product. Adjoining $q$ elements costs at most $2q$ ordered representations at any sum. This proves the assertion, including uniformity in the sequence. The infinite set has **zero lower sumset density** in this construction. Just below $`\rho X_i`$ only the old integers and the finite patch can contribute, and all their sums are $`O_{\epsilon,b,d}(X_i^{1-\delta})`$.

## Proof for equally spaced logarithms

First work only at the high scales $`H_i=R^i`$, $`0\le i\le K`$, with enlargement $b'$ for $b=1$. We need sets $`B_i`$ covering $`[\max(2,\epsilon H_i),b'H_i]`$ in their self-sums. Start with $`B_0=[1,\lceil b'\rceil]\cap\mathbb N`$. At each $`i\ge1`$ use the transfer with $`X=H_i`$, enlargement $b'$, the single internal scale 1, and the fixed high digit interval from 1 through $`\lceil b'/\rho\rceil`$. This interval can be truncated at $`b'/\rho`$ as required. Use $`h=K`$. Each resulting $`B_i`$ has a self-bound depending only on $`\epsilon`$. We may truncate each $`B_i`$, including $`B_0`$, at $`b'H_i`$ without affecting the requested coverage.

Indeed prior summands are at most $`b'R^{i-1}`$ and have combined bound $`O_\epsilon(K)`$ inductively. Their number is at most $`O_\epsilon(\sqrt K R^{(i-1)/2})`$, which is at most

```math
(\rho R^i)^{1/2-1/(32K)}\le p^{16-1/K}
```

for all sufficiently large $R$ depending on $`K,\epsilon`$, since $`1/2-i/(32K)\ge15/32`$. Twice the prior maximum is below $`\rho R^i`$. The transfer therefore gives all blocks and the combined bound $`O_\epsilon(K)`$ by taking a maximum. All implicit constants here come from the fixed digit interval and the absolute constant in the lemma.

With $`B=\bigcup_i B_i`$ apply the transfer at $X=M$ with $h=1$, first with empty past. Each coverage assertion uses only the corresponding $`B_i`$. Thus take

```math
P_i=(U+LB_i)\cap[1,M_i).
```

The disjointness of the $`B_i`$ implies that of the $`P_i`$, and positivity ensures the truncation retains the asserted sums even at an integral right endpoint. The transfer gives both representation bounds. Repeat with $M$ arbitrarily large compared with the previous finite union, keeping $K$ fixed. The past then satisfies the size and separation conditions with $h=1$, giving the same order of bound for one infinite set.

For the variant with a fixed digit budget $d$, simply take $B$ from the sparse binary theorem with enlargement $b'$ and $`R=\log\log M`$, truncated at $`b'M`$. Take $`P_i=(U+LB)\cap[1,M_i)`$ at all specified indices with $`R^i\le M`$. These sets may overlap. The uniform bound for $B$ is independent of $R$ and the number of indices, so the same repetition with fixed $d$ gives one infinite set with a bound depending only on $`\epsilon,d`$.

## Scope, sources and checks on 12 December 2026

The [primary question, Erdős (1994), §1.3, pp. 262–263](https://mathematica-pannonica.ttk.pte.hu/articles/mp05-2/mp05-2-261-269.pdf#page=3) and [Bloom's lower-density formulation](https://www.erdosproblems.com/749) concern all sufficiently large cutoffs for the asymptotic assertion. [Bhalla's upper-density construction](https://drive.google.com/file/d/1ygE9Gqiev9TsEsYZ1ZY5ba5ZS9mJOO6Y/view) and [two-scale observation](https://drive.google.com/file/d/1EaD7gTN0aLN-97JwATrUycpzg2bs6NZW/view) supply the common-modulus idea. The [forum discussion](https://www.erdosproblems.com/forum/thread/749) raises both the equal-spacing challenge and the utility of a power gap. [Astronage](https://hexagonmath.org/pdf/2612.00888v1) covers every large integer with a growing upper bound. The [earlier tower in this repository](tower.md) controls indefinitely many transitions but has isolated good scales. The present argument retains a quantitative power saving in the mixed estimate and uses this for recursively specified products of scales. It does not need the tower as an input.

I checked the same target against both repository branches and the issue and PR records, including the nearby work on [two representations](../erdos-158-b22-liminf/README.md), [thin bases](../erdos-turan-additive-basis/README.md) and [the logarithmic limit](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/erdos-66-logarithmic-bases/limit/README.md). I also checked the [formal conjecture statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/749.lean), the [upper-density submission](https://github.com/TheJustinSunPrize/awards/pull/431) and related proof claims. None of these supplies the requested lower-density result with a fixed cap.

The bounded prior-art screen included the [venue list](../../docs/prior-art-venues.md), the titles citing [Ruzsa's *A just basis*](https://doi.org/10.1007/BF01302934) returned by Semantic Scholar, and searches for the problem number, dense sumsets, bounded representation functions, Bhalla, Astronage, and the finite scale question. The screen used DataCite including Valency, arXiv, the Omega tracker and problem files, Principia, Mathlib, personal and other GitHub results, Hexagon, Palomar, Lee Marshall, the OpenAI index, math discovery and problem trackers, and indexed web searches. OpenAlex and Crossref rate-limited some searches, and the guessed ULAM problem PDF returned 404. This is limited evidence, with no claim of priority or exhaustive coverage.

Run `python3 research/erdos-749-lower-density/check_scales.py` from the repository root. It checks the transfer with every covering low set at moduli two through five, every nonempty subset of high digits one through four and every possible past below the modulus. There are 390 self tests and 9,420 mixed tests, including both carries. It checks the exponents in the table, 20,470 binary examples and the linear-bound exponent comparison through $K=500$. These finite checks do not verify the asymptotic probability argument. Written author proof only, without independent review or Lean verification.
