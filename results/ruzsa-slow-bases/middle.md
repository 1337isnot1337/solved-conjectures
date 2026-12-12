# Intermediate gaps

Here $`T< t=j-k\le10h`$. Use the exact graph on the variables defined in [the construction](setup.md), with one edge per admissible pair of integers before Bernoulli sampling. Subscripts 1 and 2 refer to $`k,j`$. Write $`L_*=\gcd(L_1,L_2)`$, $`U=L_2/L_*`$, $`V=L_1/L_*`$. By the [schedule](schedule.md),

```math
 \log V\le h/100,\quad \log(UV)=O(t+z d^{0.60}),\quad
 \log H_i=h+O(z d^{0.60}).
```

For fixed $`n\in[X,16X]`$ we show that the graph union over these gaps satisfies

1. expectation at most $`2^{-\Omega(T)}`$,
2. maximum edge weight $`D`$,
3. maximum degree ignoring multiplicities at most $`2^{h/4}`$.

The two stages differ, so no loops occur.

## 1. Shared digit equations

There are at most $`j^{O(1)}D\sqrt{UV}`$ pairs of full low residues compatible with the sum modulo $`L_*`$. Indeed choose the rows, common carries and labels. For each ordinary prime present with different exponents choose just the extra **horizontal** digits of the longer vector. By [the common equations](fields.md) there are at most $`2^a`$ solutions on $`a`$ shared pairs, including when a longer group straddles the boundary. All extra vertical digits follow. The factor from choosing horizontal digits is the square root of the corresponding ratio of moduli. This also works with no common digits. Shared cyclic coordinates have bounded counts after fixing the raw points, and each unshared one has at most a constant times the square root of its modulus in choices.

For a fixed pair of vertices the rows, labels and extra horizontal digits are already given. In fact every length difference is contained in the marked suffix, and every unshared auxiliary coordinate is marked. Each full low residue and its corrected quotient determine the integer uniquely. The same argument thus gives the edge weight bound $`D`$.

## 2. Gaps through $`z d^{0.65}`$

Fixing both low residues restricts the earlier summand to a single class modulo $`L_* UV`$. The number of lifts in its physical interval is

```math
 O(1+2^k/(L_*UV))=O(H_1/U)
```

because $`\log(UV)=o(h)`$ in this range. Multiplying Part 1 by this count and $`\rho_1\rho_2`$ bounds the expectation by $`j^{O(1)}D\,2^{-t/2}`$, using $`H_1V/(H_2U)=2^{-t}`$.

Fixing a vertex restricts its integer to an interval of length $`2^{O(z d^{0.60})} L_i`$ by the size of the correction. For each compatible residue pair this gives at most $`2^{O(z d^{0.60})}`$ choices since the common multiple is at least $`L_i`$. Thus its degree is at most $`2^{O(z d^{0.65})}`$.

## 3. Larger intermediate gaps

Apply [the interval bound](ranks.md) to the full range of the earlier summand and ignore all auxiliary tests. Multiplication by $`\rho_1\rho_2`$ gives at most

```math
 2^{O(z d^{0.60})}\left(2^{-h}+2^{-t/2}\right)
```

for the expectation. Here we used $`L_i=W_i G_i`$, $`\log G_i=O(z d^{0.60})`$ and $`2^k/\sqrt{L_1L_2H_1H_2}=2^{-t/2}`$. The two expectation estimates sum to $`2^{-\Omega(T)}`$ because $`\log j=d^4`$, $`D=\exp(O(d\log d))`$ and $`z d^{0.65}\gg T`$.

For a vertex in the earlier stage use the same interval bound on length $`2^{O(z d^{0.60})} L_1`$. The ratio $`L_1/L_2\le 2^{-t+O(z d^{0.60})}`$ gives degree at most $`2^{O(z d^{0.60})}`$. For a vertex in the later stage use Part 1 again. The extra horizontal and auxiliary coordinates on its side are fixed, leaving at most $`j^{O(1)}D\sqrt V`$ compatible pairs of full residues. Each allows at most $`2^{O(z d^{0.60})}`$ lifts with this vertex. The bound on $`V`$ proves the required degree estimate even after summing over all $`k`$.
