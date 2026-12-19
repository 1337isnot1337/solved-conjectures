# A block construction and an exceptional-set count

*Written research by Cinna Davis and GPT-6.3 Astra, 12 December 2026. [Erdős 810](https://www.erdosproblems.com/810) · [Issue 879](https://github.com/1337isnot1337/solved-conjectures/issues/879) · [Upper bound and notation](RANDOM-LATIN.md)*

Let $`R(L)`$ be the largest number of cells selectable in an order-$`n`$ Latin square $`L`$ so that every fully selected rectangle is rainbow. Let $`I(L)`$ count its intercalates, the rectangles repeating **both** diagonals.

**Theorem.** For a uniformly random Latin square, with probability tending to one,

```math
 n^{7/4}\exp(-C\sqrt{\log n})\ \le\ R(L)\ \le\ Cn^{9/5}
```

for an absolute constant $`C`$. The lower bound holds for **every** square with $`I(L)\le n^{11/4}`$. The upper bound is the [simultaneous bad-rectangle estimate](RANDOM-LATIN.md). The exponents differ by $`1/20`$.

## 1. Independent labels on rows, columns and symbols

Choose an odd integer $`t`$ and a set $`D\subseteq\mathbb Z/t\mathbb Z`$ of size $`d`$ with no solutions $`a+c=2b`$ in $`D`$ except $`a=b=c`$. Give every row, column and symbol an independent uniform label in this cyclic group. Write the labels as $`u_i,v_j,w_s`$ respectively. Keep the cell $`(i,j)`$ with symbol $`s`$ precisely when

```math
 v_j-u_i=w_s\in D .
```

A single cell survives with probability $`d/t^2`$. Suppose that a bad rectangle on rows $`i,i'`$ and columns $`j,j'`$ survives. Reorder so that $`(i,j)`$ and $`(i',j')`$ have the same symbol. The two label differences both equal some $`b\in D`$. The cross differences are $`b+(u_{i'}-u_i)`$ and $`b-(u_{i'}-u_i)`$. Both must be in $`D`$, so $`u_{i'}=u_i`$ and $`v_{j'}=v_j`$. In particular all symbols appearing on the rectangle have label $`b`$.

There are exactly $`td`$ successful assignments to the label variables attached to a fixed bad rectangle. Choose the common row label and $`b`$, then the column labels and all symbol labels are forced. There are seven variables if the rectangle has three symbols and six if it has two. The survival probabilities are therefore exactly $`d/t^6`$ and $`d/t^5`$, respectively.

There are at most $`n\binom n2`$ rectangles with a repeated diagonal, as each pair of equal entries specifies one. Delete one cell from each surviving bad rectangle still present. By linearity of expectation some choice gives

```math
 R(L)\ \ge\ \frac{dn^2}{t^2}
 \left(1-\frac{n-1}{2t^4}-\frac{I(L)}{n^2t^3}\right).
```

Take the least odd $`t\ge 2 n^{1/4}`$. Under the stated intercalate bound the parenthesis exceeds $`1/2`$. By [Behrend's construction, reviewed by Elkin](https://arxiv.org/abs/0801.4310), one can take $`d\ge t\exp(-C_1\sqrt{\log t})`$ for all sufficiently large $`t`$. Indeed, use a progression-free subset of the integers from 1 through $`\lfloor t/3\rfloor`$, so the congruence implies equality over the integers. This proves the lower estimate. [Kwan, Sah and Sawhney, Theorem 1.1](https://arxiv.org/pdf/2106.11932#page=2) prove that a uniform Latin square has $`(1+o(1))n^2/4`$ intercalates with high probability. This is well within the range just proved.

The selection is a subset of a prescribed square. It does not recolor any entry. For comparison, the [linear hypergraph lower bound](RANDOM-LATIN.md#a-lower-bound-for-every-square) applies even when there are on the order of $`n^3`$ intercalates.

## 2. Counting exceptional squares

There is a sharper probability estimate for the event of **no** bad rectangle on a large selection. For $`1\le m\le n^2`$,

```math
 \Pr(R(L)\ge m)\ \le
 \ \exp\big(O(n\log^2 n)\big)
 \left(\frac{C_2 n^{9/2}}{m^{5/2}}\right)^m .
```

In particular for any fixed $`0<\delta\le 1`$ the probability of a selection of at least $`\delta n^2`$ is at most

```math
 \exp\left(-\frac{\delta}{2} n^2\log n + O_\delta(n^2)\right).
```

**Proof.** It suffices to count selections of size exactly $`m`$ since deleting cells preserves the property. Fix a support of size $`m`$ and a vector of symbol counts $`k_1,\ldots,k_n`$ summing to $`m`$, each at most $`n`$. By the **unordered** count in [Lemma 1](RANDOM-LATIN.md#1-encoding-one-set-of-cells), the number of possible prescriptions on this support is at most

```math
 \prod_{i:k_i>0}\left(\frac{C_3 n^2}{k_i^{3/2}}\right)^{k_i}
 \ \le\ \left(\frac{C_3 n^{7/2}}{m^{3/2}}\right)^m .
```

Here we allowed the independent sets for different symbols to intersect when bounding their number, and used $`\sum k_i\log k_i\ge m\log(m/n)`$ with $`0\log 0=0`$. Multiply by at most $`(en^2/m)^m`$ supports and $`(n+1)^n`$ size vectors, then apply [Lemma 2](RANDOM-LATIN.md#2-cost-of-prescribing-entries) to each prescription. Taking $`m=\lceil\delta n^2\rceil`$ gives the fixed-density assertion.

The counting step before applying Lemma 2 also works with no distributional assumptions. There are at most

```math
 (n+1)^n\left(\frac{C_4 n^{11/2}}{m^{5/2}}\right)^m
```

labeled partial Latin squares of order $`n`$ with $`m`$ filled cells and every filled rectangle rainbow, whether or not they extend to a full square. This count does not preclude a single dense example. The unrestricted question remains open here.

## Checks

[Exact label enumeration](check_block_labels.py) checks each of the two survival probabilities, the single-cell probability and the failure of the block conclusion without the progression restriction. It is a finite check. The proof uses exact counting for all orders. [Search, comparison and scope](RANDOM-LATIN-AUDIT.md) apply to both notes. There is no independent review or Lean certificate.
