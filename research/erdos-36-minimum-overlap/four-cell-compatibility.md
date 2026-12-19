# A four-cell compatibility inequality for lag averages

Pair constraints can exclude the [cell means of the four-band minimizers](joint-cell-moments.md). They still admit a rational set of data with a smaller eight-band maximum than the known trial profile, even when every pair satisfies the full convex constraint on its two individual first moments and ordered integrals. An inequality involving four cells excludes those data.

## Comparing four independent phases

For nonnegative integrable phase densities on $`[0,1]`$ write $`\lVert A\rVert_1=\int A`$ and $`T(A,B)=\int_{u\lt v}A(u)B(v)\,du\,dv`$. Then
```math
T(A,B)T(C,D)\le
\lVert B\rVert_1\lVert C\rVert_1 T(A,D)
+\lVert A\rVert_1\lVert D\rVert_1 T(C,B).
```
Indeed, if $`u\lt v`$ and $`w\lt z`$, either $`u\lt z`$ or $`w\lt v`$. Multiply the corresponding indicator inequality by $`A(u)B(v)C(w)D(z)`$ and integrate the four variables. The product on the left uses two independent pairs of phase samples. This elementary order argument also works with repeated densities if their phase samples are drawn independently.

Apply it to $`(A,B,C,D)=(1-f_1,f_3,f_0,1-f_2)`$, with the definitions of $`a_i,m_i,X_{ij},Y_{ij}`$ in the [band equations](eight-bands.md). The result is
```math
Y_{13}X_{02}\le
a_3a_0\bigl(1/2-m_2-X_{12}\bigr)
+(1-a_1)(1-a_2)\bigl(a_0-m_0-X_{03}\bigr).
```
The first parenthesis is $`T(1-f_1,1-f_2)`$ and the second is $`T(f_0,f_3)`$. The argument applies to any choice of four cells and either color for each of the four samples.

## Data that separate the four-cell and pair constraints

Let $`a=(3,17,17,3)/20`$. Consider the first moments
```math
m=(111/800,\ 380069/996800,\ 467211/996800,\ 9/800).
```
Take the following ordered integrals $`X_{ij}`$ for $`ij=01,02,03,12,13,23`$, respectively.
```math
(21807,\ 6429,\ 22428,\ 62378,\ 918423,\ 759517)/1993600.
```
All six triples $`(m_i,m_j,X_{ij})`$ belong to their exact fixed-mean pair convex hulls. The following receipt uses the four mask labels $`0=00,1=01,2=10,3=11`$. An entry $`(\pi,k)`$ means four contiguous blocks in order $`\pi`$, with mass $`d=k/160`$ on mask $`11`$ and the other three masses determined by the means. Put $`s=481/1869`$ and $`r=19975/104664`$. Each row lists its block orders and the weights of a convex combination of their data. [Permutation formula](joint-cell-moments.md)

| Pair | Block orders and parameters | Weights in the same order |
| --- | --- | --- |
| 0, 1 | (0132, 3), (0132, 6) | $`1-s,\ s`$ |
| 0, 2 | (0132, 18), (0132, 21) | $`s,\ 1-s`$ |
| 0, 3 | (1023, 0) | 1 |
| 1, 2 | (0321, 112), (0231, 112), (0213, 112) | $`r,\ 1-2r,\ r`$ |
| 1, 3 | (1320, 21), (1320, 18) | $`1-s,\ s`$ |
| 2, 3 | (1320, 6), (1320, 3) | $`s,\ 1-s`$ |

The shared moments agree in every row. Using the reverse and diagonal identities gives the eight prospective averages
```math
(11214,578304,702041,702041,702041,702041,578304,11214)/1993600.
```
Their maximum is about 0.35214737, strictly below the [trial value](eight-bands.md) of about 0.35216869. The exact comparison follows from $`\sqrt{11}\lt3317/1000`$. Thus enforcing all independent pair convex hulls and linking their means, individual moments and band equations cannot establish that the trial value is optimal.

For these data both parentheses on the right of the four-cell inequality vanish, while $`Y_{13}=X_{02}=6429/1993600>0`$. No single profile can realize them. The rational counterexample gives a test for proposed relaxations at larger resolutions. Whether the four-cell inequalities suffice to prove the sharp eight-band minimum remains open. [Exact verifier](check_joint_moments.py)
