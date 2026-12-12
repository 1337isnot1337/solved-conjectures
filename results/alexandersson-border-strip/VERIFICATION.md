# Exact checks for the all-degree proof

The checks below are part of the [proof](ALL-DEGREES.md). They use exact integers and rationals. They require a C++20 compiler with GNU-compatible 128-bit integer and overflow builtins, and Python 3.12 or newer with the standard library. From this directory run

```sh
set -eu
out=$(mktemp -d)
g++ -std=c++20 -O2 -Wall -Wextra -Werror pairs.cpp -o "$out/pairs"
"$out/pairs"
g++ -std=c++20 -O2 -Wall -Wextra -Werror derangements.cpp -o "$out/derangements"
"$out/derangements"
python3 -IB interior_bounds.py
python3 -IB edge_bounds.py
```

The checks throw exceptions on failure. They do not depend on assertions being enabled.

## Two-diagram recurrence

[Source](pairs.cpp). For two diagrams of size $n$, let $C_j(\lambda,\nu)$ be the sum defining $C_{\lambda,\nu}$ restricted to weights with all parts at least $j$. The coefficient for the empty pair is one for every $j$. For nonempty pairs,

```math
C_j(\lambda,\nu)=C_{j+1}(\lambda,\nu)+
\sum_{\lambda/\kappa,\ \nu/\eta\ \mathrm{ribbons\ of\ size}\ j}
(-1)^{\mathrm{ht}(\nu/\eta)} C_j(\kappa,\eta).
```

A last ribbon of size $j$ is distinguished by its position. No factor for its multiplicity occurs. The code processes $j$ downward and $n$ upward, so a single table suffices. If $j\lt n\lt2j$, the sum on the right is empty since the remaining size is positive and smaller than $j$. Signed contributions use the number of crossings of the moved bead on the character side. The singleton moves also give $f$ by standard branching.

The enumeration keeps the following pairs.

* For $1\le n\le21$ it keeps every ordered pair.
* For $22\le n\le180$ it keeps every pair with defect sum at most 12.
* For $22\le n\le53$ it also keeps all pairs where both defects are at most eight.

For larger diagrams in these ranges the individual defect is at most 12. Enumerate all partitions with first part at least $n-12$ and include their transposes, removing duplicates. Deletion cannot increase either the number of cells off the first row or the number off the first column, so these pair sets are closed under every recurrence call to a smaller size. The signed 128-bit additions and multiplications are checked for overflow.

**Result.** All 3,932,997 ordered pairs have nonnegative coefficients. In degrees 3 through 20 they satisfy $`3C_{\lambda,\nu}\ge f^\lambda f^\nu`$. From degree 21 on the retained pairs satisfy $`3C_{\lambda,\nu}\ge2 f^\lambda f^\nu`$.

## Unsigned derangement totals

[Source](derangements.cpp). Use one diagram and the recurrence

```math
H_j(\lambda)=H_{j+1}(\lambda)+
\sum_{\lambda/\kappa\ \mathrm{ribbon\ of\ size}\ j} H_j(\kappa).
```

The boundary is $H_j(\varnothing)=1$, with $H_j(\lambda)=0$ for $0\lt|\lambda|\lt j$. Thus $H_2$ is the sum of unsigned counts over derangement types. Since $b_\nu\le f^\nu$ we have $E_{\lambda,\nu}\le H_2(\lambda)/f^\lambda$, and the symmetric bound also holds.

Enumerate partitions as weakly increasing lists of positive parts. A part of size $a$ with $k$ earlier parts sets bit $a+k$. These are the beta numbers with the number of rows added. The largest bit index is at most the number of cells. Each removal moves one bit left to an unoccupied position. Dropping the run of ones starting at bit zero deletes the resulting zero rows. The dimension comes from all one-step moves. At degree $n$ the table need only save $H_j$ for $j\le\min(n,53-n)$, since a use in higher degree requires at least $j$ more boxes. The number of shapes at each size is checked against the ordinary partition recurrence.

The totals use checked 64-bit sums and dimensions use checked unsigned 128-bit sums. The scaling multiplication uses a 64-bit total times $10^5$ in 128 bits. At each $n$ from 22 to 53 take the largest value of $`\lceil10^5 H_2(\lambda)/f^\lambda\rceil`$ for defect at least nine. This includes all orientations. Dividing by $10^5$ gives the $e_n$ in the proof.

**Result.** The sum of these integer ceilings is $18242$, below the budget $18300$.

## Derangement estimates

[Source](interior_bounds.py). The check covers $54\le n\le3600$ and uses [equations (D1)–(D7)](DERANGEMENTS.md).

* Through 900, compute (D1) by the geometric-series recurrence on allowed part sizes. Each degree's subset polynomial is stored as its value at $2^w$. The sum of all its coefficients is at most $p_2(n)2^{\lfloor n/2\rfloor}$, strictly below $2^w$ by construction. Thus each group of $w$ bits recovers one coefficient without carries.
* For (D5), work in units of $2^{-20}$. Round each square root up using integer square root and each product up by ceiling division. The accumulated values majorize the exact norm sums by induction.
* From degree 901 onward use (D7) and square the norm comparison to clear the square root of $n!!$. All binomial partial sums use integer addition.
* At each degree check (D4) through $`\lfloor n/2\rfloor`$ for every $M$ exceeding 12 up to degree 180, or exceeding $m(n)$ thereafter.
* For $54\le n\le180$, evaluate (D3c) by growing the numerator and denominator in (D3a) one factor at a time, rounding each weighted count upward to the next integer if necessary. At each feasible $L$ up to $3n/4$, take the smaller of this first-row bound and (D6). Combine with the previous bullet by taking the **maximum** of the bounds at this degree, rounding up in units of $10^{-5}$.
* For $n\ge181$ the budget is $8/(n(n-1))$. Scan the possible $L$ down from $`\lfloor3n/4\rfloor`$ to $`\lceil\sqrt n\rceil`$. Stop at the first failure of (D3) to meet the budget and require (D6) there. This covers every smaller $L$ because $V$ increases with $L$ in this range.

**Result.** The sum from 54 through 180 is at most $9190/100000$, below the budget $95/1000$. The subsequent comparisons use the same budget as the analytic tail.

## Coefficient and discrepancy bounds

[Source](edge_bounds.py). This checks (S2), the two marked-term products and the finite part of (S9). See [the small-defect proof](SMALL-DEFECTS.md) and [the scalar estimates](SMALL-BOUNDS.md).

1. Compute ordinary partition numbers by Euler's pentagonal recurrence. Compute the distinct-odd partition series by [Gauss's triangular-number identity](https://www.mathstat.dal.ca/FQ/Scanned/40-4/robbins.pdf#page=1). In product form, dividing $\prod_{i\ge1}(1-X^{2i})/(1-X^{2i-1})$ by $\prod_{i\ge1}(1-X^{4i})$ gives $\prod_{i\ \mathrm{odd}}(1+X^i)$. Thus the second coefficient array is obtained by summing $`p((n-k(k+1)/2)/4)`$ over nonnegative $k$ with a nonnegative integer argument.
2. For both arrays start with $Q_0=D$ and use $`Q_j(n)=\sum_{s\lt n}Q_{j-1}(s)`$. Before overwriting a value compare it to the new value by (S2) for all $181\le n\lt65536$ with $j\le m(n)$. Equivalently the lower endpoint at fixed $j$ is $`\max(181,15j,\lceil4j^2/9\rceil)`$. The two product estimates after (S5) use rational arithmetic.
3. Through degree 3600 keep the running minimum of $`Q_j(n)/\binom nj`$ for the distinct-odd array. At each $M$ compare it with the upper bound (B3) as in (S9). The integers $T_h$ come from (D1). For $x=\lceil n/M\rceil$, $`H_h(x)=\binom{x+h}h/(x+1)`$. The marked series is computed after multiplying its coefficient of degree $i$ by $i!$. Adding a part of size $j$ then has multiplier $`x\binom ij(j-1)!`$. A prefix sum with the factorial scaling gives $h!J_h(x)$. Only parts of size at most $h$ can contribute. For fixed $x,M$ use the smallest possible $n$ in $N=n-M+1$ and round every summand up to a multiple of $10^{-6}$.
4. For $3601\le n\lt65536$ and fixed $j$, take the intervals in (B6) with $k=\lfloor\sqrt n\rfloor$. Use the lower bound $`k^2 Q_j(k^2)/((k+1)^2\binom{k^2}j)`$ and the exponent bound below, with $l=k+1$.

```math
\log\frac{U(n,j)}9
\le\frac54\min(l/\sqrt j,2\sqrt l)+\max(0,l/4-j).
```

Round the right side up to a multiple $a+r/64$ of $1/64$ by integer square root, where $a$ is integral and $0\le r\lt64$. The code uses $`e^{a+r/64}\le(68/25)^a(1-r/1024)^{-16}`$, from $e\lt68/25$ and $e^{-t}\ge1-t$. All comparisons in (B5) are then integer comparisons.

**Result.** Both ratio bounds and all discrepancy comparisons pass to the stated upper endpoint. Beyond it the [infinite-range proof](SMALL-BOUNDS.md) applies.
