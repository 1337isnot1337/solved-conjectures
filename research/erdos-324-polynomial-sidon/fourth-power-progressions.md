# Every arithmetic progression of fourth powers has a collision

[Erdős #324 research](README.md) · [issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202)

**Proposition.** For every pair of positive integers $`M,r`$, the polynomial $`(MX+r)^4`$ has infinitely many distinct collisions on pairs of distinct nonnegative integer inputs. Thus restricting fourth powers to a fixed positive arithmetic progression always preserves a collision.

Use the four pairwise different monic integer polynomials $`A,B,C,D`$ of degree $`13`$ printed in [Garaev–Garayev–Konyagin, §9](https://arxiv.org/pdf/2602.08807v2#page=17). They obtain these from Euler's parametrization and satisfy

```math
A(T)^4+B(T)^4=C(T)^4+D(T)^4.
```

All four values are positive and pairwise distinct for sufficiently large real $`T`$, since their leading coefficients are positive and each difference polynomial is nonzero. Choose an arbitrarily large positive integer $`n`$ congruent to $`1`$ modulo $`M`$, set $`T=n/M`$, and let

```math
(A',B',C',D')=M^{13}(A(T),B(T),C(T),D(T)).
```

Each entry is an integer congruent to $`n^{13}`$ modulo $`M`$, since only its monic term survives reduction modulo $`M`$. Thus each entry is $`1`$ modulo $`M`$. Multiplying all four by $`r`$ preserves the fourth-power identity and changes the residues to $`r`$ modulo $`M`$. The new entries are at least $`r`$ and are pairwise different. They therefore give a collision for $`(MX+r)^4`$. The entries grow without bound with $`n`$, so this gives infinitely many distinct collisions.

The coefficient identity was verified by exact convolution of the four published coefficient lists through degree $`52`$. The congruence deduction uses only their common degree and common leading coefficient. In geometric terms the monic parametrization puts the all-ones projective point at the infinite-parameter end of Euler's collision curve. The progression obstruction arises from actual rational points on that curve. The [high-degree genus estimate](README.md#a-conditional-polynomial-from-a-single-surface) rules out this particular mechanism for exponents at least $`13`$.
