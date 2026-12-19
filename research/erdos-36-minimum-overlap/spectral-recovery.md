# A first-difference estimate for the minimum overlap constant

**Candidate partial theorem, independent mathematical review pending.** Every measurable balanced profile on an interval of length two has peak signed overlap greater than $`P=0.38063645`$. Thus the limit in Erdős #36 is at least $`P`$. In every balanced partition of the first $`2m`$ integers, some signed difference occurs at least $`\lceil Pm\rceil`$ times. The overlap of its step profile is affine between consecutive grid shifts, where its values are the corresponding counts divided by $`m`$. The exact value of the limit remains open. [Original problem, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Continuous formulation](https://arxiv.org/pdf/2201.05704) · [Exact checker](check_spectral_recovery.py)

Let $`f:[0,2]\to[0,1]`$ have integral one. Extend $`f`$ and its on-board complement $`g=1-f`$ by zero off the interval. Set $`C(t)=\int f(x)g(x+t)\,dx`$ and $`S_j=(T_\Delta*C)(j\Delta)`$, where $`T_\Delta(t)=(1-\lvert t\rvert/\Delta)_+/\Delta`$. Use $`n=500`$, $`\Delta=2/n`$ and $`s=S_0`$. After reflection we may assume $`h=-\int_0^2(x-1)(2f(x)-1)\,dx\ge0`$. Eighteen intervals of Samar's v4 certificate already have lower bounds greater than 0.3806376225. Their union covers the range outside the first interval, $`0\le h\le3/8000`$. We use Samar's December 7 certificate on that first interval. [Earlier 19-interval cover](https://github.com/jsamar/erdos-min-overlap-record/tree/82613bdc4a0e85db099864fa772aac2811fbbe6d/c1b_lower_v4_joint) · [December 7 data](https://github.com/jsamar/erdos36-lower-bound-lean4/blob/6cd32947f50778308988f564845b4fe4eabb715a/Erdos36LowerBound/Certs/Leaf0Data.lean)

## Reading the positive squares

Write $`Z_i`$ for the spin mass of cut cell $`i`$ divided by $`\Delta`$, and $`c_i`$ for its length in the same units. The random grid displacement is uniform over one cell. Index the $`n+1`$ cut cells from zero. In source coefficient units, write $`\mathcal Q`$ for the sum of the two projected certificate quadratic forms divided by $`48n^4`$. Samar uses its nonnegativity. The stronger inequality needed here holds at every displacement. Take $`Z_{-1}=Z_{n+1}=0`$.

```math
\mathcal Q \ \ge\ 1950\sum_{i=0}^n Z_i^2
       -500\sum_{i=-1}^{n}(Z_{i+1}-Z_i)^2. \tag{1}
```

To prove (1), use the source's integer matrices $`M`$ and lower triangular factors $`B`$. Its verified row inequalities show that $`2^{76}M-48n^4\,2^{40}BB^t`$ is symmetric and strictly diagonally dominant with positive diagonal in each block. Consequently each source block, in our units, dominates $`2^{-36}BB^t`$ as a quadratic form. The packed row digits have base $`2^{92}`$ and offset $`2^{40}`$. [Integer constants](https://github.com/jsamar/erdos36-lower-bound-lean4/blob/6cd32947f50778308988f564845b4fe4eabb715a/Erdos36LowerBound/CertKernel.lean#L41-L52) · [Factor decoding and row proof](https://github.com/jsamar/erdos36-lower-bound-lean4/blob/6cd32947f50778308988f564845b4fe4eabb715a/Erdos36LowerBound/PureHSoundness.lean#L646-L756) · [Matrix comparison](https://github.com/jsamar/erdos36-lower-bound-lean4/blob/6cd32947f50778308988f564845b4fe4eabb715a/Erdos36LowerBound/KroneckerPSD.lean#L270-L305)

The even and odd physical coordinates for $`0\le i\lt250`$ are $`e_i=(Z_i+Z_{500-i})/2`$ and $`o_i=(Z_i-Z_{500-i})/2`$. Set $`e_{250}=Z_{250}`$ and $`o_{250}=0`$. The coordinate at row zero of each source block is auxiliary. Discard column zero of each factor, which discards one square. Lower triangularity makes row zero vanish in every remaining column. Let $`B'`$ be the submatrix with row zero and column zero removed. The two remaining sums of squares use only the physical vectors of lengths 251 and 250. [Source coordinates](https://github.com/jsamar/erdos36-lower-bound-lean4/blob/6cd32947f50778308988f564845b4fe4eabb715a/Erdos36LowerBound/PureHSoundness.lean#L5647-L5665)

In each block let $`W`$ be diagonal with entries 2, except for the even center where the entry is 1. These are the weights of $`\sum Z_i^2`$. The squared differences contribute $`2(y_0^2+\sum_{i=0}^{249}(y_{i+1}-y_i)^2)`$ from each of $`y=e,o`$, including the fixed odd center. Thus their matrix $`L`$ has diagonal $`2W_{ii}`$ and first off-diagonals $`-2`$. For each block the checker verifies positive definiteness of the integer matrix

```math
H=B'B'^{\,t}+2^{36}(500L-1950W). \tag{2}
```

It constructs an integer lower triangular matrix $`A`$ and checks every entry of $`2^{32}H-AA^t`$. Its diagonal exceeds the sum of the absolute off-diagonal entries in each row. The smallest differences are 73,717,443,351,867,777,630 in the even block and 73,720,490,452,107,146,537 in the odd block. Symmetry gives positive definiteness, since $`2\lvert x_ix_j\rvert\le x_i^2+x_j^2`$. Adding the two estimates (2) gives (1). [Integer witness construction and checks](check_spectral_recovery.py)

## Paying for the differences with the first lag

Write $`D_i=\mathbb E(c_i^2-Z_i^2)`$. Cut-cell averaging gives the identities

```math
\sum_i D_i=2ns,\qquad
S_1+S_{-1}=\frac{1}{n}\mathbb E\sum_{i=0}^{n-1}(c_ic_{i+1}-Z_iZ_{i+1}).
```

Indeed the two color masses in cell units are $`(c_i+Z_i)/2`$ and $`(c_i-Z_i)/2`$. Their within-cell and adjacent-cell products, averaged over grid displacement and multiplied by $`\Delta`$, give the tent-smoothed overlaps. The capacities are $`u,1,\ldots,1,1-u`$ with $`u`$ uniform on $`[0,1]`$. Their expected squared sum is $`n-1/3`$ and their adjacent products sum to $`n-1`$. Expansion gives

```math
\begin{aligned}
\mathbb E\sum Z_i^2 &= n-\tfrac13-2ns,
\\ \mathbb E\sum_{i=-1}^{n}(Z_{i+1}-Z_i)^2
 &=\tfrac43-4ns+2n(S_1+S_{-1})\le\tfrac43+8ns .
\end{aligned}
```

The last bound uses flash631's signed lag inequality $`S_j+S_{-j}\le6js`$ for $`j\ge1`$. Combining these identities with (1) yields the recovery
$`E(s)=1950(n-1/3-2ns)-500(4/3+8ns)`$ as a lower bound on $`\mathbb E\mathcal Q`$. [Signed lag inequality](https://github.com/flash631/unsolved-science/blob/83d2c4fc87114209e88684c0e25f2a7adbd0f649/submissions/solutions/MATH-10332/artifacts/flash631-continuum-lower/README.md#L65)

## The scalar contradiction

Use the source integer lag coefficients $`\mu_j`$, diagonal coefficients $`\lambda_i`$, and variance coefficient $`\alpha`$. Write $`N_+=\sum(\mu_j)_+`$, $`\lambda_*=\min_i\lambda_i`$, $`\nu=(-\mu_0)_+`$ and $`m_j=\max(0,\min(\mu_j,\mu_{-j}))`$. Both outer lag coefficients are negative. Let $`b`$ be the smaller scalar endpoint before the lag and diagonal recoveries, as computed from `baseNum` in the source. Keeping the source quadratic in the integrated identity gives

```math
4\sum_j\mu_jS_j\ge
4b+\alpha G(s)+\sum_i\lambda_iD_i+\mathbb E\mathcal Q,\qquad
G(s)=\frac{2s(2-2s)}{3n^2}.
```

Here $`G(s)`$ follows from Uyar's sharp variance estimate. The unused cut slacks are nonnegative. The source derivation from the individual lag products, the definition of $`b`$, and the approximation by balanced binary profiles for measurable $`f`$ are given with equation (4) of the earlier note. This use of the source identity is independent of its subsequent transition-count argument. [Derivation and normalization](transition-counts.md#using-the-source-certificate-on-a-finite-board) · [Samar's integrated identity](https://github.com/jsamar/erdos36-lower-bound-lean4/blob/6cd32947f50778308988f564845b4fe4eabb715a/Erdos36LowerBound/PureHSoundness.lean#L5723-L5836) · [Uyar's primary proof](https://github.com/aliuyar1234/verified-math-bounds/blob/88501d78ed35ec76f3cc6642a5d8820a95585bd0/124-erdos-minimum-overlap/PAPER.tex)

Suppose $`\sup C\le P`$. Each $`S_j`$ is between zero and $`P`$, including $`s`$. In the positive lag sum, recover $`m_j(2P-6js)_+`$ for $`j=1,9`$ using the signed lag inequality. The central negative coefficient contributes $`-\nu s`$. Using $`D_i\ge0`$ and (1) then forces the following expression to be nonpositive.

```math
R(s)=\frac{b}{N_+}-P+
\frac{\alpha G(s)+2n\lambda_*s+E(s)}{4N_+}
+\frac{\nu s+\sum_{j\in\{1,9\}}m_j(2P-6js)_+}{N_+}.
```

On each interval between $`0,P/27,P/3,P`$ this expression is concave. The smallest of the four endpoint values is
$`28472850947446008957489131/4809394731393774000000000000000000>5.9\cdot10^{-9}`$. Hence the first interval of the source cover also excludes the trial peak. This proves the candidate bound, subject to independent review of the argument and its use of the source.

## Reproduction and attribution

Run from this directory with the pinned December 7 `Leaf0Data.lean` and the pinned earlier `c1b_lower_v4_joint` directory linked above.

```sh
python3 -I -O -B check_spectral_recovery.py /path/to/Leaf0Data.lean /path/to/c1b_lower_v4_joint
```

The standard-library checker authenticates the source data, checks the two shifted matrices in integer arithmetic, replays the v4 cover and compares the four scalar endpoints in exact fractions. A nonsymmetric fractional example checks both projection weights, both end cells and the signed first-lag normalization. Dropping the entire matrix recovery gives a negative residual at $`s=P/27`$, which is a rejection control for this scalar argument. The original source matrix certificate is a cited input. The extension has an author replay and awaits independent mathematical review and formal verification.

Sonny supplied the random-offset framework, flash631 the lag inequality, and Samar the source matrices, cuts and certified catalogue bound 0.38063623. Uyar previously extracted a uniform positive spin-block margin from an earlier matrix and proved the sharper variance estimate. The contribution tested here is the shift by the first-difference quadratic form in (2), whose cost can be bounded by the observed signed first lag. This supplies a stronger candidate lower bound on the original unrestricted problem. [Campaign audit](review.md) · [Bounds catalogue](https://teorth.github.io/optimizationproblems/constants/1b.html)
