# Iterating the seven-variable construction

Claude and Cinna Davis, 27 December 2026.

Call a multilinear integer polynomial $`\varphi`$ in $`P`$ variables a **$`(P,N)`$-polynomial** if it takes only the values 0 and 1 on $`\{0,1\}^P`$, vanishes at $`(1,\ldots,1)`$, has coefficient exactly 1 on the full monomial, and has negative coefficients only in degrees at most $`N`$. [Elphick, Kumar, Pragada and Spier, Theorem 3.1](https://arxiv.org/pdf/2609.06319v1#page=4) turn such a polynomial into graphs with $`n^+=\Theta((n^-)^{P/N})`$, provided some coefficient of degree $`N`$ is negative.

**Proposition.** Let $`N\le P`$. If a $`(P,N)`$-polynomial exists, then a $`(3P+N,\,P+N)`$-polynomial exists.

Starting from $`(1-y_1)(1-y_2)`$, which is a $`(2,1)`$-polynomial, this gives

```math
(2,1),\ (7,3),\ (24,10),\ (82,34),\ \ldots
```

with ratios $`2,\ 7/3,\ 12/5,\ 41/17,\ldots`$ The second step is exactly the [source's seven-variable polynomial](https://arxiv.org/pdf/2609.06319v1#page=5).

**Limitation.** With $`\rho=P/N`$ the ratio becomes $`(3\rho+1)/(\rho+1)`$. This map is increasing and its positive fixed point solves $`\rho^2-2\rho-1=0`$, so the ratios increase to $`1+\sqrt2=2.4142\ldots`$ and never reach it. The source reports finding $`(32,12)`$-polynomials, ratio $`8/3`$, [without printing one](https://arxiv.org/pdf/2609.06319v1#page=9). Its definition allows any positive full coefficient. If that is correct, the iteration does not improve the best exponent. What it adds is a written construction for every exponent below $`1+\sqrt2`$, where the printed proof reaches $`7/3`$. A [three-copy step](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/torgasev-inertia-growth/THREE_COPIES.md) reaches the slightly larger exponent $`201/82=2.4512\ldots`$.

## Proof

Let $`\varphi_1,\varphi_2`$ be copies of $`\varphi`$ on disjoint sets of $`P`$ variables, with full monomials $`c_1,c_2`$. Take $`P+N`$ new variables and two sets $`Z_1,Z_2`$ of $`P`$ of them whose union is everything. This is possible since $`P\le P+N\le2P`$. Let $`z_1,z_2`$ be the products over $`Z_1,Z_2`$ and let $`z_{12}`$ be the product of all new variables. Define

```math
F=1-z_{12}-(1-z_1)\varphi_1-(1-z_2)\varphi_2+(\varphi_1\varphi_2-c_1c_2)+z_{12}c_1c_2 .
```

**Values.** At 0–1 points $`z_{12}=z_1z_2`$. If $`c_1c_2=1`$, then $`\varphi_1=\varphi_2=0`$ and $`F=0`$. In particular $`F(1,\ldots,1)=0`$. If $`c_1c_2=0`$, then $`F`$ is given by this table, and every entry is 0 or 1.

| $`\varphi_1`$ | $`\varphi_2`$ | $`F`$ |
|---|---|---|
| 0 | 0 | $`1-z_1z_2`$ |
| 1 | 0 | $`z_1(1-z_2)`$ |
| 0 | 1 | $`z_2(1-z_1)`$ |
| 1 | 1 | $`z_1+z_2-z_1z_2`$ |

**Full monomial.** Its degree is $`2P+(P+N)=3P+N`$. Only $`z_{12}c_1c_2`$ contributes to it, with coefficient 1.

**Negative coefficients.** A monomial can have a negative coefficient in $`F`$ only if it has one in at least one of the following terms.

- $`-z_{12}`$ has degree $`P+N`$.
- $`-\varphi_1`$ and $`-\varphi_2`$ have degree at most $`P`$.
- In $`z_1\varphi_1`$ and $`z_2\varphi_2`$ the negative terms have degree at most $`P+N`$.
- In $`\varphi_1\varphi_2-c_1c_2`$ the two factors have disjoint variables, so every coefficient of the product is a product of one coefficient from each. The coefficient of $`c_1c_2`$ is $`1\cdot1-1=0`$. A negative coefficient needs a negative factor, of degree at most $`N`$, and a positive one, of degree at most $`P`$. Its degree is at most $`P+N`$.

The other terms, $`1`$ and $`z_{12}c_1c_2`$, are positive. So all negative coefficients have degree at most $`P+N`$. The coefficient of $`z_{12}`$ is exactly $`-1`$: the only other terms without variables of $`\varphi_1,\varphi_2`$ are constants times $`1,z_1,z_2`$, and $`Z_1,Z_2`$ are proper subsets because $`N\ge1`$, as shown below. So the degree $`P+N`$ occurs. Finally $`P+N\le3P+N`$, so the proposition applies again. $`\square`$

Using two different polynomials does not raise the limit. Let $`P_i`$ be the number of variables of $`\varphi_i`$ and $`N_i`$ the largest degree of its negative coefficients. Here $`N_i\ge1`$: the constant term is a value of $`\varphi_i`$, hence not negative, and with no negative coefficient at all the value at $`(1,\ldots,1)`$ would be positive. Multiply the full monomial of one polynomial by a negative monomial of degree $`N_i`$ of the other. No other term of $`F`$ cancels this product, so $`F`$ has negative degree at least $`\max(P_1+N_2,P_2+N_1)\ge\tfrac12(P_1+P_2+N_1+N_2)`$. The number of new variables is also at most the new negative degree, because of $`-z_{12}`$. So the new ratio is at most $`(3\rho+1)/(\rho+1)`$ with $`\rho=(P_1+P_2)/(N_1+N_2)`$.

The [checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/torgasev-inertia-growth/composition_check.py) expands the first three steps with integer arithmetic. It confirms the degrees, the full coefficient and the value at $`(1,\ldots,1)`$ for all three, and $`F^2=F`$ modulo $`x_i^2=x_i`$ for the first two. For the third it relies on the proof above. It needs only the Python standard library and runs in a few seconds.
