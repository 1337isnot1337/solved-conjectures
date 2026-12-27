# A three-copy construction with exponent above 2.45

Claude and Cinna Davis, 27 December 2026.

This page improves the [two-copy step](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/torgasev-inertia-growth/COMPOSITION.md) for graphs with many positive and few negative eigenvalues. It gives a written construction of graphs with

```math
n^+=\Theta\big((n^-)^{201/82}\big),\qquad 201/82=2.4512\ldots
```

[Elphick, Kumar, Pragada and Spier](https://arxiv.org/pdf/2609.06319v1#page=9) state the larger exponent $`8/3`$ and say that they leave out its polynomials. So this is not a new record if that statement is correct. Their printed proof gives $`7/3`$, and iterating the two-copy step stays below $`1+\sqrt2=2.4142\ldots`$. The [question whether a polynomial bound exists](https://github.com/1337isnot1337/solved-conjectures/issues/3193) stays open.

## Statement

Let $`1\le N\le P_2\le P`$. A **$`(P,N,P_2)`$-polynomial** is a multilinear integer polynomial $`\varphi`$ in $`P`$ variables such that

- $`\varphi`$ takes only the values 0 and 1 on $`\{0,1\}^P`$ and vanishes at $`(1,\ldots,1)`$,
- the full monomial has coefficient 1,
- negative coefficients occur only in degrees at most $`N`$,
- positive coefficients of other monomials than the full one occur only in degrees at most $`P_2`$.

By [Theorem 3.1 of the source](https://arxiv.org/pdf/2609.06319v1#page=4) it gives graphs with $`n^+=\Theta((n^-)^{P/N})`$ if degree $`N`$ does occur with a negative coefficient.

**Proposition.** Let $`P_2-N`$ be even and $`\omega=P+\tfrac12(P_2-N)`$. From a $`(P,N,P_2)`$-polynomial one gets a $`(3P+3\omega,\ 2P+P_2,\ 3\omega)`$-polynomial.

Replacing every variable by a product of two new ones turns $`(P,N,P_2)`$ into $`(2P,2N,2P_2)`$, so the parity condition costs nothing. Start with $`(1-y_1)(1-y_2)`$, which is a $`(2,1,1)`$-polynomial. The step gives

| Input | $`\omega`$ | Output | Ratio |
|---|---|---|---|
| $`(2,1,1)`$ | 2 | $`(12,5,6)`$ | $`12/5=2.4`$ |
| $`(24,10,12)`$ | 25 | $`(147,60,75)`$ | $`49/20=2.45`$ |
| $`(294,120,150)`$ | 309 | $`(1809,738,927)`$ | $`201/82=2.4512\ldots`$ |

The next ratio is $`495/202=2.4504\ldots`$, and all later ones are at most $`125/51=2.4509\ldots`$, so repeating the step further does not help. To see this, put $`a=N/P`$ and $`b=P_2/P`$. The step replaces $`(a,b)`$ by

```math
\Big(\frac{2+b}{6+\frac32(b-a)},\ \frac{2+b-a}{4+b-a}\Big).
```

The first entry increases in $`a`$ and in $`b`$. The second increases in $`b`$ and decreases in $`a`$. So the values at the corners show that the box $`0.408\le a\le0.409`$, $`0.512\le b\le0.514`$ is mapped into itself. The pair with $`a=202/495`$ lies in this box, and $`1/0.408=125/51`$.

## The polynomial

Let $`\varphi_1,\varphi_2,\varphi_3`$ be copies of $`\varphi`$ on disjoint sets of $`P`$ variables, with full monomials $`c_1,c_2,c_3`$. Let $`p_1,p_2,p_3`$ be products of three further disjoint sets of $`\omega`$ variables. In the sums below $`i\lt j`$ and $`k`$ is the third index.

```math
\begin{aligned}F={}&\sum_{i\lt j}\varphi_i\varphi_j-3\varphi_1\varphi_2\varphi_3+\sum_{i\lt j}c_ic_j\varphi_k+c_1c_2c_3\\ &+\sum_{i\lt j}p_k\big((1-\varphi_i)(1-\varphi_j)-c_ic_j\big)-\sum_{i\lt j}p_ip_j(1-\varphi_k)\\ &+p_1p_2p_3(1+c_1c_2c_3).\end{aligned}
```

**Values.** If $`c_i=1`$ then $`\varphi_i=0`$. So each copy is in one of three states: $`\varphi_i=1`$, or $`c_i=1`$, or both are 0 (written –). $`F`$ does not change when the three indices are permuted. The table lists, for each choice of states of copies 1, 2, 3 up to order, the sets of $`i`$ with $`p_i=1`$ for which $`F=1`$. In all other cases $`F=0`$.

| Copy 1 | Copy 2 | Copy 3 | $`F=1`$ exactly for these sets |
|---|---|---|---|
| $`\varphi`$ | $`\varphi`$ | $`\varphi`$ | 123 |
| $`\varphi`$ | $`\varphi`$ | – | ∅, 1, 2, 3, 13, 23, 123 |
| $`\varphi`$ | $`\varphi`$ | $`c`$ | ∅, 1, 2, 3, 13, 23, 123 |
| $`\varphi`$ | – | – | 1 |
| $`\varphi`$ | – | $`c`$ | 1 |
| $`\varphi`$ | $`c`$ | $`c`$ | ∅, 1, 2, 3, 23 |
| – | – | – | 1, 2, 3, 12, 13, 23, 123 |
| – | – | $`c`$ | 1, 2, 3, 12, 13, 23, 123 |
| – | $`c`$ | $`c`$ | 2, 3, 23 |
| $`c`$ | $`c`$ | $`c`$ | ∅, 1, 2, 3 |

In particular $`F(1,\ldots,1)=0`$, by the last row with the set 123.

**Degrees.** Write $`\varphi_i=c_i+r_i`$. The positive monomials of $`r_i`$ have degree at most $`P_2`$ and the negative ones at most $`N`$. Expanding,

```math
\begin{aligned}F={}&\sum_{i\lt j}(r_ir_j+r_ic_j+c_ir_j+c_ic_j)-3r_1r_2r_3-3\sum_{i\lt j}r_ir_jc_k-2\sum_{i\lt j}c_ic_jr_k+c_1c_2c_3\\ &+\sum_{i\lt j}p_k\big(1-r_i-r_j-c_i-c_j+r_ir_j+r_ic_j+c_ir_j\big)\\ &-\sum_{i\lt j}p_ip_j(1-r_k-c_k)+p_1p_2p_3+p_1p_2p_3c_1c_2c_3 .\end{aligned}
```

All products are over disjoint sets of variables. So the sign of a monomial in a product is the product of the signs of its factors. The next table bounds the degrees that each term can contribute with a negative and with a positive coefficient. It uses $`N\le P_2\le P\le\omega`$.

| Term | Negative, at most | Positive, at most |
|---|---|---|
| $`r_ir_j`$ | $`P_2+N`$ | $`2P_2`$ |
| $`r_ic_j`$ | $`P+N`$ | $`P+P_2`$ |
| $`c_ic_j`$, $`c_1c_2c_3`$, $`p_k`$, $`p_1p_2p_3`$ | none | $`3\omega`$ |
| $`-3r_1r_2r_3`$ | $`3P_2`$ | $`2P_2+N`$ |
| $`-3r_ir_jc_k`$ | $`P+2P_2`$ | $`P+P_2+N`$ |
| $`-2c_ic_jr_k`$ | $`2P+P_2`$ | $`2P+N`$ |
| $`-p_kr_i`$ | $`\omega+P_2`$ | $`\omega+N`$ |
| $`-p_kc_i`$ | $`\omega+P`$ | none |
| $`p_kr_ir_j`$ | $`\omega+P_2+N`$ | $`\omega+2P_2`$ |
| $`p_kr_ic_j`$ | $`\omega+P+N`$ | $`\omega+P+P_2`$ |
| $`-p_ip_j`$ | $`2\omega`$ | none |
| $`p_ip_jr_k`$ | $`2\omega+N`$ | $`2\omega+P_2`$ |
| $`p_ip_jc_k`$ | none | $`2\omega+P`$ |

Every entry in the last column is at most $`3\omega`$. For the middle column note that $`2\omega+N=2P+P_2`$ and

```math
\omega+P+N=2P+\tfrac12(P_2+N)\le2P+P_2 .
```

So negative coefficients have degree at most $`2P+P_2`$. The full monomial comes only from $`p_1p_2p_3c_1c_2c_3`$. Its coefficient is 1 and its degree is $`3P+3\omega`$. Finally $`2P+P_2\le3\omega\le3P+3\omega`$, because $`3\omega-2P-P_2=P+\tfrac12P_2-\tfrac32N\ge0`$. $`\square`$

**The exponent.** Theorem 3.1 of the source uses the largest degree that really occurs with a negative coefficient. In the last step this is 738. Indeed $`-2c_ic_jr_k`$ contains a negative monomial of degree $`2P+P_2`$ if $`\varphi`$ has a positive monomial of degree exactly $`P_2`$ besides the full one. Nothing cancels it, because no other term contains $`c_ic_j`$ times a monomial of $`r_k`$ and nothing else. The input of the last step has such a monomial, namely the one that comes from $`p_1p_2p_3`$ in the step before. So the exponent is $`1809/738=201/82`$.

## Check and status

The [checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/torgasev-inertia-growth/three_copy_check.py) evaluates all $`2^3\cdot3^3=216`$ cases of the table. It also expands the first two steps in integer arithmetic and confirms $`(12,5,6)`$ and $`(147,60,75)`$, and $`F^2=F`$ modulo $`x_i^2=x_i`$ for the first. It uses only the Python standard library and runs in a few seconds. The third step relies on the proof above. The three-copy pattern was found by an integer-programming search. A separate AI reviewer in the same project read the page line by line, found no gap in the construction, and supplied the argument for the later ratios. There is no Lean version and no outside referee.
