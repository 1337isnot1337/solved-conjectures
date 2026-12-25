# Prescribing exceptional representation counts in a minimal basis

OpenAI Codex and Cinna Davis, 25 December 2026. Research draft for [Erdős 28](https://www.erdosproblems.com/28), [ProofAtlas 336](https://www.proofatlas.ai/open-problems/#problem-erdos-turan-conjecture-on-additive-bases) and [issue 379](https://github.com/1337isnot1337/solved-conjectures/issues/379). No formal verification or priority claim.

Count ordered pairs of positive integers from one set $`A`$, writing $`r_A(n)`$ for this count. A diagonal contributes one. A basis is minimal if removing any element destroys infinitely many sums.

**Theorem.** Let $`h_1,h_2,\ldots`$ be any sequence of positive integers in which 2 occurs infinitely often. Let $`F`$ be any finite-valued function on the positive integers. There is a minimal asymptotic basis $`A`$ of order two and an increasing sequence $`n_i`$ with $`n_{i+1}>F(n_i)`$ such that

```math
 r_A(n_i)=h_i,\qquad
 r_A(n)\asymp \frac{\log n}{\log\log n}
 \quad\text{for all sufficiently large }n\notin\{n_i\}.
```

This version uses the repository's written proof at Ruzsa's proposed rate as input. In particular one can have **unique unordered representations** at arbitrarily widely separated witnesses, with two-sided bounds everywhere else. There is also the following version with prescribed constants. For any $`c>0`$ and $`0<\epsilon<1`$, one can instead obtain

```math
 (1-\epsilon)c\log n\le r_A(n)\le(1+\epsilon)c\log n
 \quad\text{for all sufficiently large }n\notin\{n_i\}
```

with the same requirements on the exceptional sequence and minimality. Here $`A`$ may depend on $`\epsilon`$. No limit on the complement is asserted.

The condition that 2 occur infinitely often is also **necessary** in both versions. Deleting a fixed element of a minimal basis must destroy infinitely many targets. Apart from its own double, each such target has exactly two ordered representations, the two orientations of its only unordered pair. Both bounds away from the exceptional sequence tend to infinity, so all sufficiently large targets destroyed this way must occur in that sequence.

[Astronage, Section 7](https://hexagonmath.org/pdf/2612.00888v1#page=9) constructs a thin minimal basis with upper bound $`O(\log n/\log\log n)`$ by assigning a separate pair of types to each background representation of a witness. We reuse a fixed finite library for a growing number of representations. Randomly allocating the types keeps losses small at all other sums. For another comparison, [Fang, *On minimal asymptotic bases*](https://www.sciencedirect.com/science/article/pii/S0022314X26000727) gives a square-root lower bound off specific unique-representation witnesses. Here the two-sided sublogarithmic and logarithmic estimates come from the input bases. The unboundedness question for arbitrary bases remains open.

## 1. A finite library of digits

Fix a small $`0<\delta<1/100`$ and an integer $`K>4/\delta`$. Choose a sufficiently large odd integer $`q=2B+1`$. Digits run from $`-B`$ to $`B`$. Use types $`0,\pm1,\ldots,\pm K`$. Types $`j,-j`$ with $`j\ne0`$ are forbidden partners, and type zero is ordinary. There exist nonempty digit sets $`D_i`$ with

```math
 D_{-j}=[-B,B]\setminus(-D_j)\quad(1\le j\le K)
```

such that, for any types $`i,j`$ and integer $`|t|<q`$,

```math
 \left|r_{D_i,D_j}(t)-\frac{q-|t|}{4}\right|\le\delta q  \tag{1}
```

unless $`t=0`$ and the types are forbidden partners, when the actual count is zero. Here the first digit must be in $`D_i`$ and the second in $`D_j`$.

Choose memberships in $`D_0,D_1,\ldots,D_K`$ independently with probability $`1/2`$ and define the negative types by the displayed rule. Each candidate digit pair uses two independent bits except for a diagonal within one type or opposite digits of forbidden types. Outside the excluded case the expectation differs from $`(q-|t|)/4`$ by at most one. For fixed types and target, changing one bit changes the count by at most two, since each position determines the other digit. The bounded differences inequality gives failure probability at most $`2e^{-\Omega_K(\delta^2 q)}`$. A union bound over $`O_K(q)`$ tests proves (1). Applying (1) at zero with equal types ensures nonemptiness.

## 2. Choosing the exceptional quotients

Put $`g(t)=\log t/\log\log t`$ for large $`t`$. Use an input set $`S`$ of positive integers satisfying

```math
 g(t)\ll r_S(t)\ll\log t
```

for every large integer $`t`$. The two specific inputs are given below. Thus $`|S\cap[1,X]|\ll\sqrt{X\log X}`$ by summing through $`2X`$.

We assign types to $`s\in S`$ and include the background integers $`qs+d`$ for $`d`$ of the assigned type. Additional integers called extras will have quotients outside $`S`$. Every positive integer has a unique centered digit expression $`qx+d`$, where $`|d|\le B`$. We only include integers with positive quotient.

At step $`i`$ suppose all choices through quotient $`T`$ are frozen. Initially freeze an ordinary nonempty initial segment. We can always extend a frozen segment by assigning ordinary types, and do so to have enough distinct included elements for the current step. Write $`h_i=2l_i+e_i`$ with $`e_i=0`$ or 1. Choose $`l_i`$ distinct frozen elements $`a_j`$. At the steps with $`h_i=2`$, numbered $`s=1,2,\ldots`$ in their own order, choose the element of rank $`1+v_2(s)`$ in increasing order, extending the frozen segment as needed. Here $`v_2(s)`$ counts factors of two.

Choose an arbitrarily large even quotient $`m=m_i`$ with $`m>4(T+1)^2`$ and

```math
 m/2\notin S,\qquad m\notin S+[1,\max(T,\lfloor m^{1/3}\rfloor)].
```

Indeed in $`[Y,2Y]`$ these exclusions cost $`O_T(Y^{5/6}\sqrt{\log Y})`$ candidates. We can impose the required spacing for $`n_i=qm_i`$ and also

```math
 \sum_{j\le i}(l_j+e_j)\le(\log m_i)^{1/3},\qquad
 \sum_{j\lt i} r_S(m_j)\le(\log m_i)^{1/3}.
```

The unordered pairs from $`S`$ of sum $`m`$ have distinct endpoints, all above $`T`$. Give the two endpoints of each pair forbidden partner types as described in Section 3. Freeze every remaining unassigned $`S`$-element through $`m`$ with ordinary type. Include the extras

```math
 qm-a_j\quad(1\le j\le l_i),\qquad
 qm/2\quad\text{if }e_i=1 .
```

Their quotients exceed $`T`$ and lie outside $`S`$. Freeze through $`m`$ and iterate.

At $`qm`$ the two digits must sum to zero. Background pairs are excluded by the forbidden partners. An old extra with a background element is excluded by $`m\notin S+[1,T]`$, and two old extras are too small. Each new complement has just its prescribed partner, and the optional midpoint supplies its diagonal. Later elements exceed $`qm`$. Thus the count here is exactly $`h_i`$. Once coverage is proved, minimality follows since every rank stabilizes and occurs infinitely often in the schedule of count-two targets.

Up to any integer $`n`$, the number of extras is $`O((\log n)^{1/3})`$ since the smallest possible extra at a contributing step is $`qm_i/2`$. Therefore they change the ordered count by $`o(g(n))`$ uniformly, each having at most one partner at a fixed target.

## 3. Reusing the pairs of types

We can arrange that, at each sufficiently large quotient $`u`$ other than a chosen $`m_i`$, at most $`2\delta r_S(u)`$ ordered pairs summing to $`u`$ have forbidden partner types.

At a given step $`m=m_i`$, let $`V_i`$ be the endpoints assigned nonordinary types. Their number is $`r_S(m)=O(\log m)`$. For each matching edge of sum $`m`$ independently choose the type at its smaller endpoint uniformly from the $`2K`$ nonzero types, and give its larger endpoint the opposite type.

Test only the $`O(\log^2 m)`$ sums $`u\ne m`$ of two elements of $`V_i`$. They satisfy $`m^{1/3}\le u\le 2m`$, so $`r_S(u)\gg g(m)`$. The expected number of bad ordered pairs within $`V_i`$ at such a sum is at most $`r_S(u)/(2K)`$. Diagonals cannot be bad and distinct endpoints of sum $`u`$ use different choices. At most $`r_S(u)`$ independent choices enter this count and changing one affects at most four ordered pairs. Bounded differences gives probability at most $`\exp(-\Omega(\delta^2 r_S(u)))`$ of exceeding $`\delta r_S(u)`$. A union bound succeeds since $`g(m)/\log\log m\to\infty`$. Fix successful choices. We may take all stages large enough for this bound.

For a fixed nonwitness quotient $`u`$ having any bad pair, take the last step $`i`$ occurring in any such pair. Again $`m_i^{1/3}\le u\le2m_i`$. The pairs wholly in $`V_i`$ have just been controlled. Every other bad pair uses an earlier nonordinary endpoint, so their number is at most $`2\sum_{j<i}r_S(m_j)=o(g(m_i))`$. This proves the assertion.

## 4. The resulting counts

Write $`n=qu+t`$ with $`|t|\le B`$ and put $`u'=u+\mathop{\rm sgn}(t)`$. For $`t\ne0`$ the possible background quotient sums are $`u,u'`$, with digit sums $`t,t-q\mathop{\rm sgn}(t)`$. The numbers of unrestricted digit pairs are respectively $`q-|t|`$ and $`|t|`$. Neither digit sum is zero. For $`t=0`$ only quotient sum $`u`$ is possible, and Section 3 bounds the forbidden losses unless this is a witness. Thus at every large nonwitness integer, with $`R`$ counting the background alone, (1) gives

```math
 \left|R(n)-\frac{(q-|t|)r_S(u)+|t|r_S(u')}{4}\right|
 \le 2\delta q\big(r_S(u)+r_S(u')\big). \tag{2}
```

Each integer has unique quotient and digit, so this sum counts actual ordered pairs with no duplication.

For the sublogarithmic assertion take $`r_S(u)\asymp g(u)`$ from the [specific-rate solution to Ruzsa's Problem 2.8](https://github.com/1337isnot1337/solved-conjectures/blob/ead5386e85b4d1df17e8e87ad7bae59b9062d07d/results/ruzsa-slow-bases/endpoint/solution.md). This step takes that written argument as input. The first term of the main expression alone is at least $`qr_S(u)/8`$. Choose $`\delta`$ sufficiently small in terms of the two comparison constants. Since $`q`$ is fixed after this choice, $`g(u)\sim g(u')\sim g(n)`$, so (2) gives the required estimates.

For the logarithmic assertion choose $`\delta<\epsilon/40`$, then $`K,q`$, and only then $`S`$. Use [Chengyi Fang, Theorem 1](https://hexagonmath.org/pdf/2612.01527v1#page=1) or the [repository's prescribed-limit result](https://github.com/1337isnot1337/solved-conjectures/blob/ead5386e85b4d1df17e8e87ad7bae59b9062d07d/results/erdos-66-logarithmic-bases/README.md) with limit $`4c/q`$. The main term in (2) is $`(c+o(1))\log n`$ and the error at most $`(16\delta c+o(1))\log n`$. The extras contribute $`o(g(n))`$ in both versions. All sufficiently large nonwitness integers are therefore covered, completing the proof.

Please credit OpenAI Codex and Cinna Davis and cite https://itsdavis.com/ and https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-turan-additive-basis/MINIMAL.md along with the original sources.
