# Graphs for sums from nearby stages

Fix all choices in [the construction](setup.md) before sampling the Bernoulli variables, with the [rotation property](rows.md). Write $`t=j-k`$, $`0\le t\le T`$. Use side 1 for stage $`k`$ and side 2 for stage $`j`$, even when they coincide. Let $`n\in[X,4X]`$ be an integer and write

```math
 I_{k,j}(n)=\int_{\substack{X_k\le x\lt2X_k\\ X_j\le n-x\lt2X_j}}
                  \frac{dx}{\sqrt{x(n-x)}}.
```

Thus $`I_{k,j}(n)=O(2^{-t/2})`$. The graph method follows [the earlier two-sided estimates](https://github.com/1337isnot1337/solved-conjectures/blob/b761a7693667046d20cca164b7c4ae3227a3a133/research/ruzsa-slow-bases/near.md). Here we need relative accuracy of the low counts, even when a new factor appears between the two stages.

## 1. Upper and lower graphs

A vertex specifies one Bernoulli variable by stage, key and corrected index. An edge contributes its weight if both variables are one. Merge parallel edges by adding weights, treating the two endpoints as unordered. Start with ordered low pairs, including both orders when $`k=j`$. Give each high solution built on such a pair weight $`\omega_t=1`$ when $`t=0`$ and $`\omega_t=2`$ otherwise to count both orders of the summands.

Write $`\eta=1/d`$. For the upper graph take both corrected indices in the ranges

```math
 (1-\eta)X_i\le L_i w_i\lt(2+\eta)X_i
```

with the appropriate stage parameters. For the lower graph use $`1+\eta`$ and $`2-\eta`$. Integer rounding has its usual meaning of taking all integers satisfying the displayed inequalities. These ranges are within the variable ranges. The actual integer determined by its full low residue and corrected index differs from $`L_i w_i`$ by at most $`L_i(1+\max C_i)=o(\eta X_i)`$. Thus the upper ranges include every actual solution, and the lower ones ensure membership in the physical intervals. We describe next the sum equations to impose on those indices.

## 2. No change in low modulus

Suppose $`L_1=L_2=L`$. List all pairs of admissible full low residues $`l_1,l_2`$ with sum $`n\bmod L`$. For every common raw pair each shared auxiliary coordinate gives $`(1+o(1))k_\sigma^2 m_\sigma^2`$ choices for the pair of auxiliary residues, uniformly in both shifts. The [row estimates](rows.md) therefore give $`(1+o(1))R K_1 K_2`$ low pairs, even across a matrix change or an exchange of live primes. Set $`N=\lfloor n/L\rfloor`$ and $`e=(l_1+l_2-[n]_L)/L\in\{0,1\}`$. Use the exact equation

```math
 w_1+w_2=N-e+C_1(l_1)+C_2(l_2).
 \tag{1}
```

The subscripts on the corrections denote stages. All lower solutions are actual pairs, distinct as ordered pairs before merging.

## 3. A change of low modulus

Write $`a,b`$ for the sides with moduli $`L,PL`$ respectively, in either time order. Use $`\ell,U,C`$ from [the schedule, Part 4](schedule.md), even for a row doubling. Set $`N=\lfloor n/L\rfloor`$. List pairs of common raw residues as in the row estimates, retaining the **actual** row on either side, and solve all shared auxiliary tests and sum conditions. Write $`l_a,l_b`$ for the resulting representatives modulo $`L`$. As before set $`e=(l_a+l_b-[n]_L)/L`$.

First let $`P>2`$. The extra physical residue $`z'`$ on side $`b`$ ranges over the $`p`$ points of a new plane with $`P=p^2`$, or over a frozen auxiliary set with $`P=P_\sigma`$. The matrix row and column at a new plane are zero. Since **the last pair at each prime is omitted from the point indexing the shifts**, the preceding auxiliary choices are fixed over this whole range of $`z'`$. Put $`u'=[U^{-1}z']_P`$. The full low residue on side $`b`$ is $`l_b+L[u'-C(l_b)]_P`$. Only side $`a`$ uses a correction. The exact equation becomes

```math
 \begin{aligned}
 w_a+P w_b
 &=N-e+C(l_a)-[u'-C(l_b)]_P\\ &=N-e+C(l_a)+C(l_b)-u'-P\,\mathbf1_{\{u'\lt C(l_b)\}}.
 \end{aligned}
 \tag{2}
```

The [graph description](lists.md) will supply the exact correction sum and a fixed approximation $`\widehat C_b`$ of $`C(l_b)`$ with absolute error at most $`P/d`$, independent of $`z'`$. Use the comparison with $`\widehat C_b`$ outside $`|u'-\widehat C_b|\le P/d`$. Inside this band use both values of the indicator for the upper graph and neither for the lower graph. By [Part 5 of the row estimates](rows.md), the band contains a fraction $`o(1)`$ of the choices, uniformly in the other data. Thus the upper graph covers all solutions and the lower graph uses only actual solutions, retaining a fraction $`1-o(1)`$ of the low list.

For a row doubling, $`P=2`$. The extra bit $`z'`$ is already given by the larger row, and $`u'=z'`$. Both corrections used in the construction vanish. Use the exact equation

```math
 w_a+2 w_b=N-e-[z'-C(l_b)]_2.
 \tag{3}
```

Here $`C(l_b)`$ only computes the lift of the residue. There is no threshold approximation.

Call a low pair with an allowed choice of right side a record. With $`P=1`$ for (1), the number of records for either graph is uniformly

```math
 (1+o(1))K_1K_2\sqrt{R_1 R_2 P}.
 \tag{4}
```

Indeed, for $`P>2`$ the common raw count is $`(1+o(1))R`$. Shared auxiliary counts give the corresponding factors in $`K_1 K_2`$ as in Part 2. The extra coordinate gives $`\sqrt P`$ for an ordinary plane or $`(1+o(1))k_\sigma m_\sigma\sqrt P`$ for the auxiliary set, up to the band error. For $`P=2`$ the common raw count already uses $`\max(R_1,R_2)=\sqrt{2R_1R_2}`$ row pairs as its main term.

## 4. Expectation including endpoints

Initially use $`\rho_i`$ from the construction without any further reduction, multiplying both probabilities even for a loop. For each record, $`x=L_1w_1`$ runs over a grid of step $`PL`$, with $`y=L_2 w_2`$ determined by $`x+y=n+\Delta`$. In (2) and (3) we have $`|\Delta|=O(PL)`$. In (1) it is at most $`L(1+\max C_1+\max C_2)`$. In all cases $`PL+|\Delta|=o(\eta X_k)`$ uniformly by the estimates for $`H_i`$ and the corrections. On either choice of index ranges,

```math
 PL\sum_{x}\frac{1}{\sqrt{xy}}
 =I_{k,j}(n)+O\big(2^{-t/2}\min(1,2^t\eta)\big).
 \tag{5}
```

Indeed, intervals of total length $`O(\eta X_k)`$ can change at the $`x`$ endpoints. The $`y`$ endpoints can move by $`O(\eta X_j)`$, which may exceed the length of the whole summation interval for large gaps. Their effect is confined to intervals of total length $`O(\min(X_k,\eta X_j))`$. On the common region the integrand changes by a relative $`O(\eta)`$ under translation by $`\Delta`$, and by $`O(PL/X_k)`$ on one grid interval. Its size is $`O(1/\sqrt{X_k X_j})`$. This proves (5), including grid intervals meeting an endpoint. This bound tends to zero for every fixed gap and its sum over gaps is $`O(\sqrt\eta)`$ by splitting at $`2^t=1/\eta`$.

Multiply the grid sum by the probability prefactor
$`\sqrt{g_k g_j L_1 L_2}/(K_1K_2\sqrt{R_1R_2})`$,
by the record count (4), and by $`\omega_t`$. Since $`L_1L_2=PL^2`$, the low factors cancel the grid denominator. For the union over the nearby window the resulting expectation in either graph is

```math
 M_j(n)+o(j),\qquad
 M_j(n)=\sum_{0\le t\le T}\omega_t\sqrt{g_{j-t}g_j}\ I_{j-t,j}(n).
 \tag{6}
```

All errors here are uniform in $`n`$. In particular both expectations are $`O(j)`$.

## 5. Exceptional rows, edge weights and degrees

Separate the contributions of the exceptional row pairs of [Part 3 of the row estimates](rows.md). For fixed rows the number of common raw solutions is at most $`2^{O(d)}`$ by guessing carries and roots. The same bound accommodates shared auxiliary choices. Thus even with all extra coordinates and both possible branches of (2), the fraction of exceptional records is $`\le\exp(-2^{C d})`$ eventually for **any fixed** $`C`$. By Part 4 the expectation of the exceptional upper graph summed over all gaps is at most $`j\exp(-2^{C d})`$, decreasing the constant in the fraction estimate if necessary.

Each loop requires $`k=j`$, $`2i\equiv n\bmod R`$ and $`w_1=w_2`$. There are at most two rows, $`2^{O(d)}`$ records per row and one index choice per record. We can therefore delete all loops and bound their contribution deterministically by $`2^{O(d)}=o(j)`$. After deletion retain both the ordinary and exceptional upper graphs separately and just the nonexceptional lower graph. Formula (6) still holds for the expectation of each nonexceptional graph. These are now actual expectations.

In a nonexceptional row pair, both keys determine the carries and leave at most four common raw solutions. The extra coordinate in (2) is marked, so it is known from the key on side $`b`$. Its horizontal input determines the entire added plane point, or the marked auxiliary residue is given directly. The number of shared auxiliary solutions is $`O(K_1 K_2)`$. Thus the weight of any edge in either nonexceptional graph is $`O(d^{0.08})`$, including possible reversal and both branches. The exceptional graph has maximum weight $`2^{O(d)}`$. The stages of an edge determine its gap.

For a single vertex there are at most two partner rows for any gap, and $`2^{O(d)}`$ choices of common raw and auxiliary pairs. In (2), if the known vertex is on side $`a`$, reduction modulo $`P`$ determines $`u'`$ for each such choice, hence $`z'`$. If on side $`b`$, its key already specifies $`z'`$. The partner index is determined by the equation once the branch is known. Equations (1) and (3) are immediate. Consequently the union has maximum degree at most $`(1+T)2^{O(d)}`$. In the [list count](lists.md) we bound the number of possible nonexceptional graphs by $`\exp(o(j/d^{0.18}))`$.
