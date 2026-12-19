# Intermediate gaps

We adapt the [intermediate estimates](https://github.com/1337isnot1337/solved-conjectures/blob/b761a7693667046d20cca164b7c4ae3227a3a133/research/ruzsa-slow-bases/middle.md). Here $`T< t=j-k\le10h`$. Use the exact graph on the variables defined in [the construction](setup.md), giving each admissible pair weight two for the two orders, before Bernoulli sampling. Let $`D=2^{O(d)}`$ stand for an upper bound whose implicit constant can increase between uses. Subscripts 1 and 2 refer to $`k,j`$. Write $`L_*=\gcd(L_1,L_2)`$, $`U=L_2/L_*`$, $`V=L_1/L_*`$. By the [schedule](schedule.md),

```math
 \log V\le h/100,\quad \log(UV)=O(t+z d^{0.60}),\quad
 \log H_i=h+O(z d^{0.60}).
```

For fixed $`n\in[X,4X]`$ we show that the graph union over these gaps satisfies

1. expectation at most $`2^{-\Omega(T)}`$,
2. maximum edge weight $`D`$,
3. maximum degree ignoring multiplicities at most $`2^{h/4}`$.

The two stages differ, so no loops occur.

## 1. Shared digit equations

There are at most $`j^{O(1)}D\sqrt{UV}`$ pairs of full low residues compatible with the sum modulo $`L_*`$. Choose the rows and common carries. For each ordinary prime present with different exponents choose just the extra **horizontal** inputs of the longer vector. After subtracting rotations, the common horizontal sum fixes the second common horizontal input in terms of the first. For $`a`$ common digit pairs the vertical equations now take the form

```math
 \left(\frac1{u_b}+\frac1{v_b}\right)x_b^2+
              F_b(x_1,\ldots,x_a)=0,\qquad 1\le b\le a,
```

with $`F_b`$ affine linear, even across many matrix changes. The leading coefficients are nonzero since the two denominators are positive and less than $`p/2`$. There are at most $`2^a`$ solutions. Indeed every polynomial on the solution set is represented by a linear combination of squarefree monomials, by substituting for squares to lower the total degree. All functions on a finite set of field points are polynomial functions there, by multiplying one-variable point indicators and taking linear combinations. This proves the bound by dimension.

All extra vertical digits follow. The factor from choosing horizontal digits is the square root of the corresponding ratio of moduli. This also works with no common digits. Shared cyclic coordinates have $`d^{O(1)}`$ counts after fixing the raw points, and each unshared one has at most $`d^{O(1)}`$ times the square root of its modulus in choices.

For a fixed pair of vertices the rows and extra horizontal inputs are already given. In fact every length difference is contained in the marked suffix, and every unshared auxiliary coordinate is marked. Each full low residue and its corrected quotient determine the integer uniquely. The same argument thus gives the edge weight bound $`D`$.

## 2. Gaps through $`z d^{0.65}`$

Fixing both low residues restricts the earlier summand to a single class modulo $`L_* UV`$. The number of lifts in its physical interval is

```math
 O(1+2^k/(L_*UV))=O(H_1/U)
```

because $`\log(UV)=o(h)`$ in this range. Multiplying Part 1 by this count and the bound $`\rho_1\rho_2=O(1/\sqrt{H_1H_2})`$ bounds the expectation by $`j^{O(1)}D\,2^{-t/2}`$, using $`H_1V/(H_2U)=2^{-t}`$.

Fixing a vertex restricts its integer to an interval of length $`2^{O(z d^{0.60})} L_i`$ by the size of the correction. For each compatible residue pair this gives at most $`2^{O(z d^{0.60})}`$ choices since the common multiple is at least $`L_i`$. Thus its degree is at most $`2^{O(z d^{0.65})}`$.

## 3. Larger intermediate gaps

Apply [the interval bound](ranks.md) to the full range of the earlier summand and ignore all auxiliary tests. Multiplication by the same bound on sampling probabilities gives at most

```math
 2^{O(z d^{0.60})}\left(2^{-h}+2^{-t/2}\right)
```

for the expectation. Here we used $`L_i=W_i G_i`$, $`\log G_i=O(z d^{0.60})`$ and $`2^k/\sqrt{L_1L_2H_1H_2}=2^{-t/2}`$. The two expectation estimates sum to $`2^{-\Omega(T)}`$ because $`T=(\log j)^4`$, $`D=2^{O(d)}=(\log j)^{o(1)}`$ and $`z d^{0.65}\gg T`$.

For a vertex in the earlier stage use the same interval bound on length $`2^{O(z d^{0.60})} L_1`$. The ratio $`L_1/L_2\le 2^{-t+O(z d^{0.60})}`$ gives degree at most $`2^{O(z d^{0.60})}`$. For a vertex in the later stage use Part 1 again. The extra horizontal and auxiliary coordinates on its side are fixed, leaving at most $`j^{O(1)}D\sqrt V`$ compatible pairs of full residues. Each allows at most $`2^{O(z d^{0.60})}`$ lifts with this vertex. The bound on $`V`$ proves the required degree estimate even after summing over all $`k`$.
