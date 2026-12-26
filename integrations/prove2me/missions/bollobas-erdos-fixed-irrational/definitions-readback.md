# A1078 · Independent reading of the definitions

Write $`\mathbb N=\{0,1,2,\ldots\}`$, $`[p]=\{t\in\mathbb N:1\le t\le p\}`$ and $`\{x\}=x-\lfloor x\rfloor`$ for the fractional part of a real number. The parameters $`\alpha,d`$ are real, and $`p,i,j`$ are natural numbers. The counting definitions themselves impose no range or distinctness conditions on the endpoints.

**1.** **BelowThreshold** is the predicate
```math
   B_{\alpha,d}(i,j)\quad\Longleftrightarrow\quad
   \{\alpha(i-j)^2\}\lt d.
```
The subtraction takes place in the reals, so it retains its sign before squaring. The upper threshold is strict.

**2.** **simultaneous** is the set
```math
   S_{\alpha,d}(p,i,j)=\{t\in[p]: B_{\alpha,d}(t,i)\text{ and }B_{\alpha,d}(t,j)\}.
```
Both tests must hold at the same $`t`$. Either endpoint may belong to this set.

**3.** **codegree** is the natural number
```math
   C_{\alpha,d}(p,i,j)=\bigl|S_{\alpha,d}(p,i,j)\setminus\{i,j\}\bigr|.
```
The removal is by set difference, so only endpoints present in the set are removed, each at most once.

**4.** **shortPaths** is the natural number
```math
   L_{\alpha,d}(p,i,j)=C_{\alpha,d}(p,i,j)
     +\mathbf 1_{\{i\ne j\ \text{and}\ B_{\alpha,d}(i,j)\}}.
```
It adds one precisely when the endpoints are distinct and pass their mutual test. The added term has no separate membership test for $`[p]`$.

**5.** **AllThreeRatesSatisfy** takes a predicate $`P`$ on the reals. With the same parameters as above and arguments suppressed, it means
```math
     P(|S|/p)\ \land\ P(C/p)\ \land\ P(L/p).
```
Each numerator and the common denominator are converted to real numbers before division. At $`p=0`$ all three quotients are zero under Lean's real division convention.

**6.** **halfPeriodBias** assigns to every real $`d`$ the value
```math
   H(d)=
   \begin{cases}
     r^2/2 & r\le 1/4,
     \\ r/2-1/16-r^2/2 & r>1/4,
   \end{cases}
   \qquad r=\min(d,1-d).
```

**7.** **HasArbitrarilyLargePairs** takes a real number $`c`$ and a predicate $`P`$ on ordered quadruples of natural numbers. For every $`K\in\mathbb N`$ there must exist $`k,p,i,j\in\mathbb N`$ with
```math
     K\lt k,\qquad p=\max(0,\lfloor ck\rfloor),\qquad k\lt p,\qquad
     1\le i\lt j\le p,\qquad P(k,p,i,j).
```
The formula for $`p`$ uses the natural-number floor. The lower bound $`K`$ applies directly to $`k`$, and the witnesses may depend on $`K`$.
