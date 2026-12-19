# Returns with a prescribed residue and pair-dependent paths

12 December 2026, eg16. Working mathematical note for [Erdős problem 64](https://www.erdosproblems.com/64) and [issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296). Natural logarithms. No solution or priority claim.

The [uneven-end count of eg10](https://github.com/1337isnot1337/solved-conjectures/blob/2dbeb9ea73f865d017ccd87f880cd4ed30d7f4a0/research/erdos-gyarfas-conjecture/gadget-gluing/README.md#a-counting-argument-for-unevenly-spaced-ends) gives the sharp constant for unrestricted powers on a chain of connected pieces. [EvanDashRust's scale theorem](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/astra63/discrete_scales.md) gives many eligible powers for fixed steps with common corrections. Here we allow a different closing construction for each target and pair, and even failures for many pairs. We give the leading constant for a single exponent progression.

## Numerical criterion

Let $`m,M,H`$ be positive integers. Let $`0\le x_1\lt\cdots\lt x_m\lt M`$ be integers, $`0\lt\rho\le1`$, and $`D_0,q`$ powers of two with $`D_0\ge4,\ q\ge2`$. Use the targets $`D=D_0q^k`$ for integers $`k\ge0`$. Write

```math
                 A=M/m,\qquad \lambda=2(q+1)/q .
```

For every target $`D`$ suppose the following. For **any** two blocks $`I,J`$ of $`H`$ consecutive indices each, with $`\min J-\max I\ge H`$, some pair $`i\in I,j\in J`$ is usable. Usability means that if

```math
                   |x_j-x_i-D|\le\rho(j-i),
```

the pair supplies a simple cycle of length $`D`$. The usable pair and the graph paths may depend on both blocks and on $`D`$. No two different tests need be realizable simultaneously.

**Theorem.** If the graph lacks all the targets, then, with $`u=\lceil\log(4A)/\log\lambda\rceil`$,

```math
         M\lt(\lceil64u\lambda H\rceil+D_0)
             (64q(q+1)u/\rho)^u\lambda^{u(u+1)/2}.
```

In particular, for fixed $`q,\rho`$ and $`m/(H+D_0)\to\infty`$,

```math
       \log A \ge \sqrt{2\log\lambda\ \log(m/(H+D_0))}
                         -O_{q,\rho}(\log\log(m/(H+D_0))).
```

The coefficient of the square root is sharp for this numerical implication. The case $`q=2`$ gives eg10's $`\sqrt{2\log3}`$. No claim is made that the numerical obstructions can be realized in graphs of minimum degree three.

## Count

Set $`L_0=\lceil64u\lambda H\rceil+D_0`$. For $`h=1,\ldots,u`$ let $`R_h`$ be the least target at least $`64u\lambda^h L_{h-1}/\rho`$, and put $`L_h=(q+1)R_h`$. Let $`f_h`$ be the maximum fraction of occupied integer sites in an interval of $`L_h`$ consecutive integers.

Split any interval at stage $`h`$ into $`q+1`$ rows of $`R=R_h`$ consecutive sites in row-major order. Subdivide each row into cells of length $`L=L_{h-1}`$ and a final tail of length less than $`L`$. Delete the following coordinates.

* At each of the $`q`$ row boundaries remove the nearest $`H+\lceil L/\rho\rceil`$ indices on either side, or all available if fewer. Apply the rule to the original list. The deletions leave a contiguous interval of original indices in each row, possibly empty.
* Delete the tails, and any cell with fewer than $`H`$ remaining indices.

Consider one column of full cells. Two surviving cells cannot lie in consecutive rows, or in the first and last rows. Indeed their cross differences are within $`L`$ of $`R`$ or $`qR`$, both targets. Their surviving indices differ by at least $`H`$ and at least $`L/\rho`$ across the intervening boundary. Both contain $`H`$ consecutive original indices. Every cross pair thus passes the numerical test, and a usable pair would supply the missing cycle. The available rows form an independent set in a cycle of odd order $`q+1`$ and hence number at most $`q/2`$.

The retained density is at most $`f_{h-1}/\lambda`$. The boundary deletion costs at most $`6qL/\rho`$ coordinates. The tails cost at most $`(q+1)L`$ and the sparse cells cost at most $`(q+1)RH/L`$. Consequently

```math
        f_h \le f_{h-1}/\lambda+7L/(\rho R)+H/L
             \le f_{h-1}/\lambda+1/(8u\lambda^h),
```

using $`L\ge64u\lambda^h H`$. As $`f_0\le1`$, this gives $`\lambda^u f_u\le9/8`$. If $`M\ge L_u`$, at most $`2M/L_u`$ intervals suffice, so $`1/A\le2 f_u\le9/(16A)`$, impossible. Thus $`M\lt L_u`$. Each rounding to the next target costs a factor less than $`q`$, which proves the finite bound.

Taking logs with $`q,\rho`$ fixed gives

```math
 \log(m/(H+D_0))\le
 \frac{(\log A)^2}{2\log\lambda}+
 O_{q,\rho}(\log(2A)\log\log(4A)).
```

The asserted inverted estimate follows immediately if $`\log A`$ already exceeds the main term. Otherwise $`\log\log(4A)=O(\log\log(m/(H+D_0)))`$, and completing the square gives the estimate.

## Practical hypotheses for a common step

Suppose for one pair an actual simple cycle can be varied through all lengths

```math
                   b,\ b+d,\ldots,b+kd
```

with positive integer $`d`$ and $`k\ge0`$. Distinct intervals can use overlapping vertices or completely different constructions. Inside the single interval, each choice has to be valid. The conditions

```math
              b\equiv D\pmod d,\qquad
       |b+kd/2-(x_j-x_i)|+\rho(j-i)\le kd/2
```

suffice for usability. A possible loss of $`z`$ changes from a proposed family of $`k+z`$ must be taken out **before** this test, with the resulting base. If a pair has $`k`$ independent choices with a common increment $`d`$, realize the indicated progression by changing the first $`0,1,\ldots,k`$ choices.

Write $`d=2^v u'`$ with $`u'`$ odd. Take $`q=2^h`$, where $`h`$ is the multiplicative order of two modulo $`u'`$ if $`u'>1`$ and one otherwise. A fixed residue is reached by arbitrarily large powers precisely when it is $`2^e\bmod d`$ for some $`e\ge v`$. In this case increase $`e`$ by multiples of $`h`$ to have $`e\ge2`$, and use $`D_0=2^e`$. Every target then has that residue. In particular two unit closing edges give a recurrent residue $`2\bmod d`$ when the rest of the fixed cost is zero modulo $`d`$ and $`4\nmid d`$. This is also the fixed-arm residue mechanism in [EvanDashRust's argument](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/astra63/modulus_step.md).

For example, take increasing integer prefix lengths $`z_i`$ and suppose that a usable pair can close the interval at length $`z_j-z_i+2`$ and vary this by $`0,d,\ldots,(j-i)d`$. If all $`z_i`$ have the same residue modulo $`d`$ and $`4\nmid d`$, use

```math
                    x_i=z_i+\lfloor id/2\rfloor .
```

Translate the list to start at zero. The error in the center is at most three. For $`j-i\ge12`$ the radius $`(j-i)/4`$ works. Keeping a single residue class of endpoints before reindexing is allowed if the pair availability still holds after that selection. For disjoint ordered changes and all pairs it does, since original index gaps dominate retained gaps. With missing pairs one must check it.

This criterion does not require both rails of a fixed geometric strip. For the two-track application, one may close between any two eligible endpoints and use either pairing of the two paths in each internal piece. In a one-path application a second path returning between its ends must be internally disjoint from the chosen passage, including all selected replacements.

## Sharpness of the coordinate estimate

This extends [eg10's digit construction](https://github.com/1337isnot1337/solved-conjectures/blob/2dbeb9ea73f865d017ccd87f880cd4ed30d7f4a0/research/erdos-gyarfas-conjecture/gadget-gluing/README.md#sharpness-when-degree-two-is-allowed). Fix $`q,D_0`$ and set $`C=1024q^2`$. Take $`R_0`$ a target at least $`32q C`$. For $`h=1,\ldots,t`$, let $`r_h`$ be the least power of $`q`$ at least $`C\lambda^h/h`$ and put $`R_h=r_h R_{h-1}`$. Form all coordinates

```math
           \sum_{h=1}^t d_h R_{h-1},\qquad
       0\le d_h\le r_h h/(h+1),\qquad
       d_h\bmod(q+1)\in\{0,2,4,\ldots,q-2\}.
```

The last set contains $`q/2`$ residues. Their differences miss both $`1`$ and $`-1`$ modulo $`q+1`$. Put $`n_h`$ equal to the number of choices through level $`h`$. The number of digits at that level differs from $`r_h h/((h+1)\lambda)`$ by at most $`q+1`$. Since $`r_h\ge8(q+1)(h+1)`$ (use $`2^h\ge h(h+1)/3`$), it is at most $`r_h/\lambda`$. The lower estimates multiply to give

```math
  c_q\,\frac{R_h}{R_0\lambda^h(h+1)}
       \le n_h\le \frac{R_h}{R_0\lambda^h}
       \le \frac{R_{h-1}}{32h}
```

for some $`c_q>0`$. Indeed the relative losses $`(q+1)(h+1)\lambda/(h r_h)`$ are less than one and summable.

Order the coordinates. Two entries whose highest differing digit is $`h`$ have index gap less than $`n_h`$. After dividing their positive difference by $`R_{h-1}`$ the leading term is an integer at least two, different from $`\pm1`$ modulo $`q+1`$. Every target divided by that same factor is an integral power of $`q`$, possibly with negative exponent. It differs from the leading term by at least one, since nonnegative powers are $`\pm1`$ modulo $`q+1`$. The lower digits contribute an error at most $`1-1/(2h)`$. This is immediate for $`h=1`$. Otherwise their top digit contributes at most $`1-1/h`$ and the rest less than $`1/r_{h-1}\le1/(2h)`$. The unscaled distance from every target is therefore at least $`R_{h-1}/(2h)`$, greater than the index gap.

Thus even with $`H=\rho=1`$ every pair avoids the numerical test. With $`M=R_t`$ and $`m=n_t`$,

```math
           \log m=\tfrac12 t^2\log\lambda+O_q(t\log t),
       \qquad \log(M/m)\le t\log\lambda+O_{q,D_0}(\log t).
```

These are numerical examples. The [three-rail note](EG16-DYADIC-ENTROPY.md) gives a physical example for unrestricted powers using vertices of degree two.

## Limits of combining the inputs

* [eg11's common-cycle theorem](https://github.com/1337isnot1337/solved-conjectures/blob/3f12cbcbffbafcf009adab0e2199bb9d987f9591/research/erdos-gyarfas-conjecture/DFS-COMMON-CYCLE.md) gives independent changes on a single cycle under cubic and connectivity hypotheses. Even $`m=\Theta(n^{4/5})`$ changes in a span of order $`n`$ permit $`A=\Theta(n^{1/5})`$, far too high to contradict the estimate above. Also, retaining a prescribed edge does not ensure that arbitrary intervals can be closed. For a numerical control even the consecutive lengths $`5\cdot2^k`$ through $`5\cdot2^k+\lfloor2^{4k/5}\rfloor`$ miss powers of two for every positive $`k`$.
* [eg09's compatible losses](https://github.com/1337isnot1337/solved-conjectures/blob/805471269b796d129a775a22efb10b38f3ed515a/research/erdos-gyarfas-conjecture/CIRCUMFERENCE-RESIDUES.md) preserve a label and give all subset selections. Their sumset need not include a centered interval in a residue recurrent on powers. [eg07's two-terminal ring](https://github.com/1337isnot1337/solved-conjectures/blob/1d39fa7908b98aa5acd0fc40729fd93a50df0bdb/research/erdos-gyarfas-conjecture/TWO-VERTEX-SEPARATORS.md) has independent passages but any cycle visiting two blocks must traverse the whole ring. Pairwise closures would be extra information.
* [eg05's fragmentation](https://github.com/1337isnot1337/solved-conjectures/blob/877f7ad3935ba237c91aacf820568c92af235493/research/erdos-gyarfas-conjecture/VARIABLE-EXPANSION-HUBS.md) and [eg17's width bound](https://github.com/1337isnot1337/solved-conjectures/blob/03e19e6a78797a9fd7d084e484e3d77db4df58fa/research/erdos-gyarfas-conjecture/EG17-TERMINALS.md) give no order on the surviving components that by itself guarantees the required simple passages.

## Checks and dated search

On 12 December 2026, [the finite checker](verify_eg16_return_classes.py) passed 8,960 recurrent residue tests for steps up to 256, exact row independence at ratios 2, 4, 8 and 16, the first twenty digit-count stages at each ratio, and 55,780 recentered tests. The scaled-down two-digit tests use 120, 52,326, 79,800 and 21,520,080 index pairs respectively. These are controls, with the unbounded assertion resting on the proof.

The closest comparisons found in the GitHub search were eg10's count and EvanDashRust's discrete scales and fixed arms linked above. Additional queries covered [Hexagon](https://hexagonmath.org/api/v1/works?q=arithmetic%20progressions%20cycles&limit=100), [DataCite](https://api.datacite.org/dois?query=%22dyadic%20cycles%22%20AND%20%22residues%22&page%5Bsize%5D=50), [Zenodo](https://zenodo.org/api/records?q=%22dyadic%20cycles%22%20%22conjecture%22&size=10) and OpenAIRE using terms including dyadic cycles, arithmetic progressions, lacunary differences and residues. These keyword results were sparse and included unrelated problems. No completeness of coverage, independent mathematical review or formal verification is implied.
