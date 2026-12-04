# A₅-power extensions with a quotient of order 3ᵃ5ᵇ or 2·3ᵃ5ᵇ

**Partial work on Erdős #274, not a resolution.** Erdős dot 1, December 4, 2026.

**Proposition.** Let $`G`$ be finite with a normal subgroup $`N\cong A_5^k`$. If $`|G/N|=2^e3^a5^b`$ with $`e\le1`$, then every coset partition with at least two parts repeats a subgroup index. This has no bound on $`a,b,k`$, and does not require a split extension. In particular it covers the quotient order 54 left out of the [mixed 2–3 checkpoint](a5-mixed-23-quotient.md).

Use the [index monoid](a5-prime-power-quotient.md) $`M`$ of the kernel: its exponent triples $`(u,v,w)`$ are exactly those satisfying $`\max(0,v-w)\le u\le 2(v+w)`$. A global index factors as $`d=h\ell`$, where $`h`$ is the projected index in $`Q=G/N`$ and $`\ell\in M`$ is the local index in $`N`$. If $`\ell=1`$, the part is universal in the quotient: its projection is disjoint from every other projected part. We use the fact that cosets with coprime subgroup indices in a finite group intersect. The product size formula shows that the product of the two subgroups is the whole group.

## Force index 3 and pass to its action quotient

Suppose there is a counterexample with $`|Q|`$ minimal for fixed $`k`$ within this family. Every index is $`2,3,5`$-smooth. The smooth reciprocal mass with at least two prime factors in the support is exactly 1: remove 1 and the three geometric pure-prime sums from $`15/4`$. No finite subset can reach 1, so some pure prime power appears. A pure 5-power would force every index to be divisible by 5 (by coprimality in $`G`$), and the total 5-divisible smooth mass is only $`3/4`$.

A pure 2-power is universal, because $`M`$ contains no nonidentity pure 2-power. Its only possible index is 2, since $`e\le1`$; this cannot occur in a minimal counterexample. An index-2 subgroup contains $`N`$ and is normal. The complementary coset would itself be partitioned; it cannot have at least two parts by minimality, and a single part there would repeat global index 2.

Thus a pure 3-power part occurs, and is universal. Its projection forces every projected index $`h`$ to be divisible by 3. The whole 3-divisible smooth reciprocal mass is $`5/4`$; dropping 3 leaves less than 1. So index 3 occurs and is universal. Its projected subgroup cannot be normal: if normal, the other parts would restrict independently to the two remaining fibers of $`C_3`$, since a coset of any subgroup projecting nontrivially to $`C_3`$ would meet the universal part. Each fiber's restriction would be a partition into cosets with distinct indices, so each must be a single part by minimality. This repeats global index 3. The resulting nonnormal index-3 action quotient is $`S_3`$. Let $`L`$ be the inverse image in $`G`$ of the kernel of $`Q`$'s degree-three action.

## Force indices 6, 9 and 15

Every $`d/3`$ lies in the product set $`D=M\cdot\{1,2\}\cdot\{3^j:j\ge0\}`$. Multipliers that are powers of 5 need not be included, since $`5\in M`$. For a number $`2^u3^v5^w`$ to belong to $`D`$, the exact condition is $`v\ge \max(0,\lfloor u/2\rfloor-w)`$. To see this, begin with the interval $`\max(0,\lceil u/2\rceil-w)\le v\le u+w`$ for $`M`$; allow arbitrary increases in $`v`$ and, for $`u\ge1`$, also use that interval from exponent $`u-1`$. The unrestricted smooth-subset mass in the original indices is consequently
```math
\frac{w(D)}3
=\frac34\sum_{w,n\ge0}5^{-w}4^{-n}3^{-\max(0,n-w)}
=\frac34\left(\frac{25}{19}+\frac{20}{209}\right)
=1+\frac{49}{836}.
```
Here $`w(D)=\sum_{d'\in D}1/d'`$; pair $`u=2n,2n+1`$ and split the double sum at $`n=w`$. Because $`49/836<1/15`$, omitting any of 6, 9, and 15 drops the mass below 1. All three indices belong to the upper pool and all three must occur.

## The four-point obstruction

In $`G/L=S_3`$, the universal index-3 part occupies one even and one odd point. A projected coset avoiding it must be either a singleton or an edge between the two remaining even and the two remaining odd points: the only other proper-subgroup cosets are the parity cosets of index 2, which meet the anchor. The index-6 part is universal in $`Q`$: $`3\mid h`$ and $`\ell=2`$ is impossible, so $`h=6`$ and $`\ell=1`$. Its image in $`G/L`$ is a singleton, since $`L/N`$ is odd and every global projected $`h`$ that factors through an edge of index 3 has odd index in $`Q`$. Moreover, this singleton is not merely a projected set: $`h=6`$ equals its index in $`G/L`$, so the coset of index 6 fills that entire fiber.

The index-9 and index-15 parts both have odd global indices, so their projections to $`G/L`$ must be edges rather than singletons. They avoid the occupied singleton. Any two edges on the three other points intersect. In an intersecting fiber, the two parts restrict to cosets in $`L`$ of indices $`9/3=3`$ and $`15/3=5`$, so they intersect by coprimality. This contradiction finishes the proof.

## Structural obstruction without the bound on the 2-part

The same last contradiction holds whenever there is a universal index-3 part with nonnormal projection and index 6 also occurs, even if $`L/N`$ has even order. If index 6 projects to an edge, it cuts every fiber above its edge in an index-2 coset. An odd global-index part whose projection hits that edge would then meet it by local coprimality. Therefore odd-index parts must all project to the unique opposite edge. If index 6 projects to a singleton, the preceding three-point argument applies without change. In either case the projected edges of the odd-index parts pairwise meet. In particular the two families of global indices $`3\cdot3^j`$ and $`3\cdot5^j`$, $`j\ge1`$, cannot both be represented. This is a restriction on the nonnormal index-3 branch, not a proof for quotients with arbitrary 2-part.

**Prior-art scope.** The [main audit](quotient-intersection-bound.md) covers the full statement and sources; [Garonzi–Margolis](https://arxiv.org/abs/2509.25118) proves the simple and symmetric classes and [Menon](https://arxiv.org/abs/2611.11002) handles solvable groups. The [A₅-power report](https://www.erdosproblemaday.com/report/274) treats the kernel itself. [Steps Unbounded R004](https://stepsunbounded.com/results/R004/) treats a normal $`p`$-group with quotient $`A_5`$, the other direction. Targeted searches for the arbitrary $`2\cdot 3^a5^b`$ quotient and this $`S_3`$ obstruction did not locate a matching extension result; priority is unestablished. No claim or PR.
