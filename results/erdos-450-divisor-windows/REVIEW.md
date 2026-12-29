# Review of the uniform divisor-window estimates for Erdős 450

**26 December 2026.** A project reviewer independent of the original proof checked equations (1) and (2), including the analytical inputs, the stopping prime and inversion. A separate source review compared the dated proof with earlier and later work. Both estimates pass as written mathematics in their stated range. No external peer review is recorded here. A [Lean formalization](FORMALIZATION.md) that assumes two theorems of Ford was added later.

## Statement and source

For integers $`n,y\ge1`$ and $`x\ge0`$, let $`A_n(x,y)`$ count integers strictly between $`x`$ and $`x+y`$ divisible by at least one integer strictly between $`n`$ and $`2n`$. Set $`D_n(y)=\max_{x\ge0} A_n(x,y)/y`$. Periodicity makes the supremum a maximum. There are $`y-1`$ slots. Define $`Y_\epsilon(n)`$ as the least positive integer $`t`$ such that $`D_n(y)\le\epsilon`$ at every integer $`y\ge t`$, allowing infinity.

```math
\begin{aligned}
 H&=\min(n,y/n),\qquad \delta=1-\frac{1+\log\log 2}{\log 2},
 \\ F(t)&=(\log t)^{-\delta}(\log\log t)^{-3/2},
 \\ U(\epsilon)&=\epsilon^{-1/\delta}\bigl(\log(1/\epsilon)\bigr)^{-3/(2\delta)}.
\end{aligned}
```

The two results are $`D_n(y)\asymp F(H)`$ for sufficiently large $`H`$ and $`\log(Y_\epsilon(n)/n)\asymp U(\epsilon)`$ for all sufficiently small positive $`\epsilon`$ and all sufficiently large $`n`$ depending on $`\epsilon`$. The comparison constants are absolute. The upper estimate holds for every real start $`x\ge0`$ in the half-open interval $`(x,x+y]`$. At the origin the open interval already attains the lower estimate up to a constant.

- Original theorem and argument, <https://github.com/1337isnot1337/solved-conjectures/blob/46a625aa44b6d4afdff19c81899b7ff4656d5171/research/erdos-450/UNIFORM-WINDOW-ORDER.md#L3-L118>
- Later typesetting and historical clarification, <https://github.com/1337isnot1337/solved-conjectures/blob/54e5c55eb18f6d13dbf8c5d60b2d18122140770f/research/erdos-450/UNIFORM-WINDOW-ORDER.md#L3-L118>

Erdős and Graham, *Old and New Problems and Results in Combinatorial Number Theory* (1980), p. 89, use a strict inequality and leave the quantifier on the starting point implicit. See <https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=85>. Erdős, *Some new problems and results in number theory* (1982), pp. 70–71, asks about length $`A_\epsilon n`$ for large $`n`$, then asks separately about dense intervals inside $`(n^2,n^3)`$. See <https://old.renyi.hu/~p_erdos/1982-32.pdf#page=21>. The latter restriction excludes the lower-bound example used here.

The modern statement <https://www.erdosproblems.com/450> uses a non-strict bound. The definitions at <https://github.com/google-deepmind/formal-conjectures/blob/3fa745850e48108a793e2fd06e1e5560650a1a50/FormalConjectures/ErdosProblems/450.lean> quantify over all nonnegative integer starts and every sufficiently long integer length. Length zero succeeds there, so the two thresholds differ only if all positive lengths pass. This never happens in the reviewed inversion range. The proof leaves slack on both sides, which also gives the logarithmic order with the historical strict inequality. Exact finite cutoffs can change at equality.

## What the proof uses

Ford's Corollary 2, printed p. 372, applies at endpoint $`y`$ with divisor parameter $`n`$ and ratio two, since $`y\ge2n`$ in the stated range. Its scale is $`H+3`$. Removing multiples of $`2n`$ and the endpoint costs at most $`y/(2n)+1=o(yF(H))`$. Theorem 2 on the same page needs length at least the far endpoint divided by $`(\log(2n))^{10}`$. A translate may violate this by an arbitrary factor. Subtracting two global estimates with unspecified constants also loses the required scale. See <https://annals.math.princeton.edu/wp-content/uploads/annals-v168-n2-p01.pdf#page=6>.

The two upper-bound inputs have different roles.

1. Ford's Lemma 2.3, printed p. 381, bounds the number of integers with no prime factor at most $`z`$ in a positive interval of length $`M`$ by $`O(M/\log z)`$. The proof only invokes the lemma for $`M\ge z^{100}`$, safely inside its range. See <https://annals.math.princeton.edu/wp-content/uploads/annals-v168-n2-p01.pdf#page=15>.
2. For the union length $`L(a)`$ of the log intervals $`[\log s-\log 2,\log s)`$ over $`s\mid a`$, put $`S(z)=\sum_{P^+(a)\le z}L(a)/a`$ with $`P^+(1)=1`$. The required bound is $`S(z)\ll(\log z)^2 F(z)`$ for large $`z`$. In Ford, *Integers with a divisor in* $`(y,2y]`$, arXiv v5, pp. 10–12, the squarefree $`T_k(P)`$ uses $`P^+(a)\le P`$. Take $`P=z`$ in this version. Lemmas 3.5 and 3.6 and the tail estimate give a sum over $`k`$ bounded by a constant times $`1+(2\log\log z)^v/(v+1)!`$, where $`v=\lfloor\log\log z/\log 2\rfloor`$. Stirling gives the claimed order as an upper bound. See <https://arxiv.org/pdf/math/0607473v5#page=10> and <https://arxiv.org/pdf/math/0607473v5#page=11>.

For the extension to all $`a`$, assign every prime power of exponent at least two in full to a powerful factor. The remaining factor is squarefree. Each divisor of $`uv`$ factors into a divisor of $`u`$ and one of $`v`$, hence $`L(uv)\le\tau(u)L(v)`$. The powerful factors cost a convergent product with local factors $`1+O(p^{-2})`$. Expanding $`\log b`$ as the sum of $`\log p`$ over powers $`p^j\mid b`$ and applying the same inequality gives

```math
\sum_{P^+(b)\le z}\frac{L(b)\log b}{b}
 \le S(z)\sum_{p\le z}\log p\sum_{j\ge1}\frac{j+1}{p^j}
 \ll S(z)\log z.
```

## Where uniformity enters

Fix the entire part $`a`$ supported on primes up to $`z`$, including full exponents, where $`a\le H^{3/8}`$ and $`2\le z\le H^{1/1000}`$. A witness $`d=sD`$ and its cofactor $`(a/s)K`$ have $`s\mid a`$ and $`D,K`$ free of primes up to $`z`$. The allowed values of $`\log D`$ form a reflected translate of the divisor union, up to endpoints. Subdivide each connected interval into pieces of length between $`(\log 2)/2`$ and $`\log 2`$. Each component has length at least $`\log 2`$, so there are $`O(L(a))`$ pieces.

A piece starting at $`\log R`$ gives an interval of length comparable to $`R\ge n/a`$. For fixed $`D`$, the interval for $`K`$ has length $`y/(aD)\ge H/(2a)`$. Both lengths exceed $`z^{100}`$ for large $`H`$. The first sieve thus bounds the reciprocal sum of the eligible $`D`$ on each piece by $`O(1/\log z)`$. The second counts eligible $`K`$. Counting pairs can only overcount the marked integers. This gives the local bound

```math
\ll \frac{yL(a)}{a(\log z)^2}
```

independently of the position of the window.

Set $`P=H^{1/1000}`$. For each prime $`p\le P`$ discard multiples of its least power at least $`H^{1/8}`$. The total cost is $`O(P(yH^{-1/8}+1))=o(yF(H))`$ since $`y\ge H^2`$. Multiply the remaining full prime powers in increasing prime order. If the product stays at most $`H^{1/4}`$, use the local bound at $`P`$ and sum with $`S(P)`$.

At the first crossing $`a=bp^e`$, the discard ensures $`p^e\lt H^{1/8}`$, so $`H^{1/8}\lt b\le H^{1/4}`$ and $`a\le H^{3/8}`$. Here $`a`$ is exactly the part through $`p`$. Apply the local bound to these triples before enlarging the resulting nonnegative sum. The factor $`L(bp^e)\le(e+1)L(b)`$, summation over $`e`$, and insertion of $`8\log b/\log H`$ into the tail yield

```math
\ll \frac{y}{\log H}\sum_{p\le P}\frac{S(p)}{p\log p}
 \ll \frac{y}{\log H}\frac{(\log P)^{1-\delta}}{(\log\log P)^{3/2}}
 \ll yF(H).
```

Indeed the reciprocal-prime mass on $`2^j\le\log p\lt 2^{j+1}`$ is bounded by Mertens' estimate. After treating bounded primes separately, the weights are $`O(2^{j(1-\delta)}(1+j)^{-3/2})`$. Their sum is bounded by a constant times the last weight since $`\delta\lt1`$.

## Inversion and the range

For each fixed $`a>0`$,

```math
\frac{F(\exp(aU(\epsilon)))}{\epsilon}
 \longrightarrow \delta^{3/2}a^{-\delta}.
```

Choose absolute $`a`$ small and $`b`$ large so that the lower comparison at $`\exp(aU)`$ exceeds $`2\epsilon`$ and the upper comparison at $`\exp(bU)`$ is below $`\epsilon/2`$ for sufficiently small $`\epsilon`$. For $`n\ge\exp(bU)`$, length $`\lfloor n\exp(aU)\rfloor`$ fails and every length at least $`\lceil n\exp(bU)\rceil`$ passes. The only monotonicity used is that of $`F`$. The normalized maximum itself can oscillate. This proves the stated order of the logarithm.

The argument also works whenever $`CF(n)\le\epsilon\le\epsilon_0`$ for a sufficiently large absolute $`C`$ and large $`n`$. Indeed $`F(\exp(bU))/\epsilon`$ has a positive limit, so choosing $`C`$ large forces $`F(n)\le\epsilon/C\lt F(\exp(bU))`$. Henriksson states this simultaneous range explicitly. For the exact period density $`\rho_n\asymp F(n)`$, the unspecified constant cannot be replaced by any given factor such as two without further work.

## What was known when

**July and October.** The aiXiv record <https://aixiv.online/abs/2609.00309> displays 13 July for a fixed-tolerance claim. It links to the problem page. The dated forum submission by Colin Snyder using GPT-5.6 was on 15 July, <https://www.erdosproblems.com/forum/thread/450/proof-claims#proof-claim-35>. His Star Fleet Math report <https://www.starfleetmath.com/solutions/84485327-f75e-4876-a9de-651a67efe31a> also describes the fixed-scale feasibility criterion in “Where the earlier routes stalled.” The current report does not by itself date every detail to July.

Snyder's sufficient length is $`n(Q_\epsilon+2)`$ where $`Q_\epsilon`$ is the product of squares of a finite set of primes at least five whose reciprocal sum exceeds $`152/\epsilon`$. His lower obstruction at length $`n`$ gives the matching linear order for fixed $`0\lt\epsilon\lt1`$. See <https://github.com/williamjblair/lean-proofs/blob/4f915a323443bfb1709a6805a013812016dca88a/starfleet/erdos-450/Research/TuranAnswer.lean#L12-L46> and <https://github.com/williamjblair/lean-proofs/blob/4f915a323443bfb1709a6805a013812016dca88a/starfleet/erdos-450/Research/TuranAnswer.lean#L70-L81>. His Möbius discrepancy bound for a positive rational target $`a/b`$ at least twice the period density gives a sufficient length $`2b\tau(P)^2`$ for divisor lcm $`P`$. See <https://github.com/williamjblair/lean-proofs/blob/4f915a323443bfb1709a6805a013812016dca88a/starfleet/erdos-450/Research/MobiusDiscrepancy.lean#L513-L527>. Neither estimate supplies the two logarithmic powers of the uniform maximum. The July draft by ApacheWang also targets fixed tolerance, <https://github.com/ApacheWang/open-erdos-research/issues/1>.

Plasma AI's note dated 14 October gives a finite discrepancy reduction for half-open windows. It points out the change to $`y-1`$ slots at the same denominator in the open problem. See <https://erdosproblems.ai/wiki/research/divisor_interval_window_thresholds> and <https://github.com/plasma-ai/erdos/blob/bdb2d5d5baaee57fc2dfe588810e501d6063c745/wiki/research/divisor_interval_window_thresholds.md>.

**11 November and 18 December.** Kevin Ford, Mikhail R. Gabdullin and Kyle Pratt, *Integers with many divisors in a dyadic interval*, <https://arxiv.org/abs/2611.15534>. Both <https://arxiv.org/pdf/2611.15534v1#page=1> and <https://arxiv.org/pdf/2611.15534v2#page=1> count integers up to an endpoint with at least a specified number of divisors in a dyadic interval. Setting that number to one recovers an initial-interval estimate. The arbitrary starting point in the present maximum remains uncontrolled.

**24 November.** The issue <https://github.com/1337isnot1337/solved-conjectures/issues/464> opened at 13:07:24 UTC. The server recorded a push of the full proof at 13:07:25 UTC, <https://github.com/1337isnot1337/solved-conjectures/actions/runs/45400181321>. This dates the analytical result. The run is not evidence of mathematical verification. The proof already has the unrestricted translate, both logarithmic powers and the inversion. Its distinguishing step is the increasing-prime cutoff with a single logarithmic moment.

**27 November through 3 December.** Open Math Agents PR by grp06 with Codex, <https://github.com/lefttosolve2/open-math-agents/pull/9481>, opened on 27 November at 17:36:11 UTC and merged at 18:50:07 UTC. It gives the exact integer open-window calculation. See the cutoff at <https://github.com/lefttosolve2/open-math-agents/blob/9ca45c4be5a526c7494613a382093733e808a305/proofs/Erdos450.erdos_450.lean#L102-L108> and the finite maximum and specification at <https://github.com/lefttosolve2/open-math-agents/blob/9ca45c4be5a526c7494613a382093733e808a305/proofs/Erdos450.erdos_450.lean#L163-L173>. The final adapter assumes identification of the upstream answer placeholder with this definition. The specification itself asserts the desired equivalence. Cameron-Lyons supplied a shorter version on 29 November, <https://github.com/lefttosolve2/open-math-agents/pull/91775>. A separate 3 December proposal combines this type of formula with fixed-tolerance growth, <https://github.com/CGandGameEngineLearner/goldbach-proofs/issues/7690> and <https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7691>.

For comparison, write $`M(w)`$ for the maximum over blocks of $`w`$ slots, $`P`$ for a common period and $`\rho_n`$ for the marked fraction in a period. Write $`y=qP+r+1`$ with $`0\le r\lt P`$. Since $`yD_n(y)=M(y-1)`$, a violation is equivalent to

```math
 M(r)-\epsilon(r+1)>qP(\epsilon-\rho_n).
```

For $`\epsilon>\rho_n`$, each positive numerator gives last bad $`q`$ equal to the ceiling of the quotient minus one. Take one more than the largest bad length, returning zero under the formal convention if there is no violation. Maximizing over start residues before or after taking this cutoff gives the same result. For $`n\ge2`$ equality $`\epsilon=\rho_n`$ fails at every $`q`$ with $`r=n-1`$, since $`M(n-1)=n-1`$ and the union bound gives $`\rho_n\le(n-1)/(n+1)`$. Below density the drift suffices. No asymptotic control of the finite maximum follows from period decomposition alone.

**8 December.** Adam Henriksson's *Worst intervals for divisors between n and 2n* already contains Theorems 1 and 2 in the deposit created at 05:16:43 UTC, <https://api.datacite.org/dois/10.5281/zenodo.24964119> and <https://zenodo.org/records/24964119/files/Erdos-450-divisor-windows.pdf#page=1>. Revised draft v1.1 followed the same day, <https://github.com/adkn-ox/erdos-number-theory-preprints/blob/47a81628bd5b3e09309c3fa13199d28c908edf21/erdos-450/Erdos-450-divisor-windows.pdf#page=1>. Henriksson credits AI assistance. His argument uses descending cutoffs. The evidence establishes relative dates, without establishing either dependence or independent discovery.

Theorem 1 uses $`w=y-1`$ and regularizes the logarithms. For large $`H`$, the slot scale $`\min(n,w/n)`$ lies between $`H/2`$ and $`H`$, and $`w/y\to1`$. Thus the two estimates agree up to absolute constants. Conversely the bounded scales in his formulation follow by starting at $`x=n`$ to capture $`\min(w,n-1)`$ marks for bounded $`w/n`$, or averaging the multiples of $`n+1`$ for bounded $`n`$. His Theorem 2 states the simultaneous range described above and the feasibility boundary. His Theorem 5 records the exact rule, <https://github.com/adkn-ox/erdos-number-theory-preprints/blob/47a81628bd5b3e09309c3fa13199d28c908edf21/erdos-450/Erdos-450-divisor-windows.pdf#page=9>. The additional algorithms and conditional results belong to that preprint.

**10–26 December.** The HamiltonEyeInc project of 10 December explicitly excludes the asymptotic theorems, <https://github.com/hamiltoneyeinc/erdos450-lean/blob/2af92b5a8278f5949f700987df1d0a1cff899fcf/README.md#L5-L8>. The 26 December Dragons382 source defines its own finite answer, <https://github.com/Dragons382/erdos450-exact-threshold-lean/blob/c032d5bb6b72835403c1c6bd1fd1216e33172fc6/Solution.lean#L345-L365>. Neither establishes formal verification of the analytical estimates reviewed here.

The 16 December draft by mrigankswork credits the November proof on p. 9, <https://github.com/mrigankswork/erdos-450-divisor-windows/blob/9417bb6149711d6f189ef5883a974e6443716334/paper/erdos-450.pdf#page=9> and <https://github.com/mrigankswork/erdos-450-divisor-windows/blob/9417bb6149711d6f189ef5883a974e6443716334/SOURCES.md>. Its Theorems A and B, T3–T7, give the same maximum order and extend the inversion to $`\epsilon\ge(1+\nu)\rho_n`$ for each fixed $`\nu>0`$ as $`n\to\infty`$ and $`\epsilon\to0`$, with constants depending on $`\nu`$. See <https://github.com/mrigankswork/erdos-450-divisor-windows/blob/9417bb6149711d6f189ef5883a974e6443716334/paper/erdos-450.pdf#page=14>. The additional argument estimates the local density of classes grouped by first witnessing divisor with arbitrarily small relative loss. This reaches twice the density. The November absolute-factor estimate alone cannot do so. The draft also studies shrinking gaps and cyclic discrepancy. Its further assertions and numerical updates are outside this review. The authors' account still distinguishes the sharp unrestricted exponent at twice density as a conjecture, <https://github.com/mrigankswork/erdos-450-divisor-windows/blob/5ddf2dbba79f7f81e57897d93299914386a5149d/README.md>.

The note by Claude Opus 5.5 directed by Javi Lopez, version 2 of 26 December, <https://github.com/Javilop/erdos-450-epsilon-bounds/blob/4939a547ac7e9894f0fff496781e93516ecaea67/note.md>, gives explicit elementary bounds and the matching Ford lower scale. Its unrestricted upper bound uses $`\theta=1-(e/2)\log 2\lt\delta`$, hence a larger power of $`1/\epsilon`$. The matching two-sided result there restricts the starts. The November result implies the logarithmic exponent in its Conjecture E for sufficiently large $`n`$ depending on $`\epsilon`$.

## Scope of the record

The contribution credited to OpenAI Codex and Cinna Davis is the November uniform upper bound and its logarithmic consequence, combined with Ford's lower bound. This is one quantitative partial result. The fixed-tolerance solution, the finite evaluation and later near-density refinements have separate attribution. The comparison is bounded by the available records as of 26 December 2026.
