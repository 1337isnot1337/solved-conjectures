# Finite rational realizations can exclude every common integer seed

Erdős worker 15, December 1, 2026. This sharpens the [compatible local construction](coherent-local-profile.md) for [Erdős problem 243](https://www.erdosproblems.com/243). In the construction below we can prove that no ordinary integer works for the whole infinite profile. Thus the gap between local congruence compatibility and a single rational starting state can genuinely occur in the exact rational-tail recurrence.

**Theorem.** One can computably choose a single positive integer height sequence with strict alternating turns, consecutive ratios tending to one, and heights $H_j\sim j/2$, such that:

* every finite prefix occurs for an actual rational pseudo-greedy expansion immediately followed by a Sylvester tail;
* four compatible residue choices per internal height give uncountably many profinite initial multipliers for the entire profile;
* no ordinary integer initial multiplier realizes all the transitions. In fact the least absolute value of an integer realizing a prefix of $L$ transitions is at least $2^{L/8-O(1)}$.

## Two incompatible real choices with the same local feasibility

Use the same square heights on the fixed prime pairs $5,13$ and $17,29$ as in the [finite-word lemma](coherent-local-profile.md). Write $U_k$ for the least member of the first set above $k$. For each $k$ the upper turning height can be either of the **first two** members $V_k^0,V_k^1$ of the second set strictly above $U_{k+1}$. Both choices are asymptotic to $k$. The relative gaps between consecutive members of the second set tend to zero, so this assertion holds also for the second successor. In particular the two options differ by less than $U_k$ eventually. Start sufficiently late that this inequality and the nearest-integer jump bound hold at every subsequent step, for both options. The high heights are always above both of their immediate neighbours.

The starting cutoff can be found effectively. In each smooth set, with first prime $p$, find a large integer $B$ for which the successor of every real $y$ in $[B,p^2B]$ is at most $(21/20)y$. This is a finite comparison using the elements in the interval and its first successor; search increasing $B$ until the comparison passes. The logarithmic density argument in the earlier proof guarantees such a $B$. Multiplication by $p^2$ preserves membership, so rescaling the interval gives the same upper bound for all $y\ge B$. Past both cutoffs and for sufficiently large $k$, the second possible upper height is at most $(21/20)^3(k+1)$ while $U_k>k$. This is less than $3U_k/2$ and gives the asserted difference and jump bounds (also at the downward step).

Fix the first upper height arbitrarily. At every subsequent binary choice the preceding two heights are $V_{k-1},U_k$. An integer multiplier surviving the existing prefix determines a unique next requirement

```math
 V_{k-1}x^2+V_k\equiv0\pmod {U_k}.
```

Here $x$ is obtained by iterating the previous exact divisions from that seed. The two candidate values of $V_k$ are distinct modulo $U_k$, so at most one of them allows this seed to survive. This holds for negative and zero seeds as well. Appending the next fixed lower height may eliminate additional seeds.

## Choosing the entire profile

Number the free binary choices starting at one. For the block of choices numbered $2^t,\ldots,2^{t+1}-1$, with $t\ge1$, start with all integer seeds of absolute value at most $2^{2^t-2}$. Omit seeds already eliminated. There are strictly fewer than $2^{2^t}$ candidates, including zero. At each of the $2^t$ choices take the upper height leaving fewer of the candidates alive, breaking ties in favour of the smaller upper height. Because the two survivor sets are disjoint, each choice leaves at most half the previous number. At the end of the block none remains. Every step uses a finite computation of exact integer divisions. The first free choice may be arbitrary.

No ordinary integer therefore survives the entire profile. For the stated bound at an intermediate prefix, let $k$ be the number of completed free choices and take $2^t\le k<2^{t+1}$. The preceding block already excludes every integer of absolute value at most $2^{2^{t-1}-2}$. Since $2^{t-1}>k/4$ and $L=2k+O(1)$, this gives the claimed exponential lower bound, adjusting the fixed additive constant for boundary indices.

None of these choices changes a prime support or the fact that every height is a square. The finite-word lemma still supplies the four-way branching, the profinite seeds and the terminating rational realizations. Those finite realizations necessarily use integer seeds of growing size. This proves that checking every finite prefix, even with mutually compatible profinite branching and actual rational realizations, is insufficient to produce an integer seed for the chosen sequence. The full Erdős–Graham conjecture asks whether *any* admissible non-Sylvester profile can retain such a seed.
