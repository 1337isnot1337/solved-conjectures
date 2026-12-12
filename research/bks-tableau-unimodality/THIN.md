# The small values of aft

We check that the [eventual theorem](PROOF.md) has exactly the right infinite exceptions in [BKS 8.1](https://arxiv.org/pdf/1905.00975#page=24). This is an end-case verification for that classification. The authors already report proofs concerning the three even-parameter families in 8.3 and give Proposition 8.2 for $`(L,2,2)`$.

Assume the longest line is the first row of length $`L`$, and write $`\lambda=(L,\nu)`$. If $`m=|\nu|`$ is zero or one, $`F`$ is one or $`1+q+\cdots+q^{L-1}`$ respectively. If $`m=2`$, (1) gives degree $`2L-2`$. Through degree $`L-1`$ the coefficients of $`(1-q)F`$ are one at even indices and zero at odd ones, with one subtracted at $`L-1`$ only for $`\nu=(2)`$. This gives precisely the even-$`L`$ exception for that family (with $`L=2`$ already rectangular).

## Exact sign certificate at three and four

Use $`m=3,4`$ and $`L\ge16`$. Put $`c_i=i-\nu_i`$ for $`1\le i\le m`$ and let $`H`$ be the multiset of hooks of $`\nu`$ with one length-one hook removed. Define

```math
 b=\sum_i c_i-1-\sum_{h\in H}h,\qquad D=mL+b,\qquad
 B(j)=[q^j]\prod_{h\in H}(1-q^h)^{-1}.
```

Write $`B(j)=0`$ for $`j\lt0`$. In these eight diagrams $`-3\le c_i\le4`$ and $`-4\le b\le0`$. For $`0\le k\le D/2`$,

```math
 d_k=[q^k](1-q)F
  =B(k)-\sum_i B(k-L-c_i)+\sum_{i\lt j} B(k-2L-c_i-c_j).
```

Indeed $`3(L-3)\gt2L`$. All $`k\lt L-3`$ are immediate. Change coordinates to

```math
 u=k-L\ge-3,\qquad v=D-2k\ge0,\qquad
 L=(2u+v-b)/(m-2).
```

The [integer certificate](check_thin.py) verifies that $`d_k\lt0`$ exactly in the following cases.

| Diagram below the first row | Condition on the row | Value of $`v`$ |
| --- | --- | --- |
| $`(2,2)`$ | all | 0 |
| $`(2,1,1)`$ | even | 0 |
| $`(4)`$ | even | 2 |

Here is why its finite test suffices. With $`e=m-2`$ and $`P=2e\mathop{\mathrm{lcm}}(H)`$, keep all $`u\lt20`$ individually, and for each $`20\le u_0\lt20+P`$ take the ray $`u_0+iP`$ for $`i\ge0`$. Do the same in $`v`$ with threshold 44 and variable $`j`$. On each resulting product of points or rays:

1. Integrality and parity of $`L`$ are fixed. If either coordinate varies then $`L\ge16`$ already at the starting point. The asserted sign is constant.
2. The singles have arguments $`u-c_i`$. For $`m=3`$ the pairs vanish since $`k\le3L/2`$ and $`L\ge16`$. For $`m=4`$ the pairs have arguments $`(b-v)/2-c_i-c_j`$ and vanish for $`v\ge44`$. Thus the status of each argument as negative or nonnegative is fixed, as is its residue modulo $`\mathop{\mathrm{lcm}}(H)`$.
3. By partial fractions, on nonnegative arguments in any fixed residue, $`B`$ is polynomial of degree at most $`|H|-1=e`$. It follows that $`d_k`$ is polynomial of degree at most $`e`$ in each ray variable.
4. For the three negative cases the code checks $`-1-d_k`$, otherwise $`d_k`$. It evaluates the polynomial at $`0,\ldots,e`$ along each ray, takes all mixed forward differences of orders up to $`e`$ at the starting point and checks that every one is nonnegative. These are exactly the coefficients in the basis $`\binom{i}{a}\binom{j}{b'}`$, proving nonnegativity everywhere on the product. The same argument with a point uses just order zero in that variable.

For $`L\lt16`$ the cases have size at most 19, included in the direct check through 30. Thus every shape with $`m\le4`$ is covered. These checks leave the unknown finite range of the [main theorem](PROOF.md) for $`m\ge5`$ open.

## Consistency checks

The same file tests the forty displayed exceptions up to transposition and all shapes through size 30, and the rectangular assertion through area 100. It evaluates the normalized hook quotient at a power of two exceeding the number of tableaux, so the coefficients are its digits. These direct tests use neither the asymptotic estimates nor floating point arithmetic.
