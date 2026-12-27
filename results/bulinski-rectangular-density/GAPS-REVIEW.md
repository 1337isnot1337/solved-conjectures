# Checks on the bottom-gap theorem

The [gap theorem](GAPS.md) gives the proposed geometric mean at all orders in two rows if no bottom gap, including the terminal one, exceeds $`1/\sigma(A)`$. This is an additional hypothesis on the starts. The unrestricted question remains open here.

## An example with starts throughout the box

Take $`k=2`$, $`r=1`$, let $`M\ge128`$ be a multiple of four and put $`n=2M^2`$, $`a=n/4`$, $`j=a/2-1`$. Use

```math
 \begin{aligned}
 A_0&=\{0,a,2a,3a\}, & A_1&=j+A_0,
 \\ B_0&=\{2i:0\le i\lt M\}\cup\{2Mi:0\le i\lt M\},
 & B_1&=\{1+2Mi:0\le i\lt M\}.
 \end{aligned}
```

In the bottom row the gaps all have length $`a`$. In the combined order the start with index $`i`$ counting from zero lies at or before column $`ia/2`$. Thus $`\alpha=1/a`$. Division with remainder by $`M`$ shows that $`2B`$ fills the even columns on the bottom and the odd columns on top, with no other points in the box. Consequently $`\beta=1/2`$, $`\eta=\sqrt{\alpha\beta}=1/M`$ and the separate row minima are $`1/2`$ and zero.

The ratio is $`M^2/4`$, outside the [uniform midpoint range](TENTS.md), and the [separate-minima estimate](https://github.com/1337isnot1337/solved-conjectures/blob/bef289244efc7a2cc443c2aa503d7c76398fab1f/research/bulinski-rectangular-density/IMBALANCE.md) uses $`1/4`$ in place of $`\beta`$. Containment of $`B`$ gives too little since $`\sigma(B)\le3M/(2n)\lt\eta`$. The starts extend past three quarters of the box, so the [left-edge theorem](TWO-ROWS.md) does not apply.

For the test with two lower-set minima in [the earlier cut argument](https://github.com/1337isnot1337/solved-conjectures/blob/bef289244efc7a2cc443c2aa503d7c76398fab1f/research/bulinski-rectangular-density/LAYERS.md), take bottom and top widths $`n,j`$ for $`A`$. Only the four bottom starts occur there. For $`C=A+B`$ use the full rectangle and $`|C\cap([n]\times[2])|\le4(2|B_0|+|B_1|)\le20M`$. The sum of the two minimum densities divided by $`\alpha`$ and $`\beta`$, respectively, is at most

```math
 \frac n{n+j}+\frac{20M}{n}\le \frac{10}{11}+\frac{10}M\lt1 ,
```

using $`j\ge n/10`$. The gap hypothesis holds exactly.

## Proof inputs and independent checks

The conventions and question are on [pages 28–29 of Bulinski’s paper](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p34/pdf/#page=28). The proof uses the [previous ratio criterion and one-row path estimate](https://github.com/1337isnot1337/solved-conjectures/blob/bef289244efc7a2cc443c2aa503d7c76398fab1f/research/bulinski-rectangular-density/LAYERS.md), together with [Macaulay's theorem as stated by Eliahou and Mazumdar, Theorem 2.4](https://arxiv.org/pdf/2310.10241#page=4) and [the condensed version in their Theorem 3.7](https://arxiv.org/pdf/2006.08998#page=8). The latter paper applies the method to ordinary iterated sumsets. Here the algebra is truncated in both variables. We checked the two theorem statements and the necessary numeric cases directly.

Two other Codex sessions read the full proof at SHA-256 `4f7c0e12e8ea083b6e13b1ad688fa7385f0b323ab2f332c10fa54a737c6d69f1` on 27 December 2026 UTC.

* The first reader checked both Macaulay inputs, the Hilbert function and the monotonicity of the quotient, the small values and the path-cut applications. In (3), the mixed pairs used for the additional loss are separate from the pairs on top and the pairs with zero. The inequality $`\rho\le l-b`$ gives $`2E\ge m\rho`$. The reader checked the derivative in (5), the small-order cases, the extra horizontal point even in a shortened final interval, and summation using the total number of starts.
* The second reader also compared the two Macaulay statements, taking the earlier path proof as an input. The reader confirmed the role of multiplication by $`t`$, the quotient bound $`25/54`$, the treatment of small second levels, the charge for repeated mixed sums and the value at the short endpoint of (5). The reader checked the $`k=4`$ exception, where one positive increment is short enough in normalized units to finish the argument across all intervals.

Neither reported a gap. These are internal mathematical reviews. A third reader independently checked the example. In particular the top prefix ending just before its first start is empty, the terminal gap has the required length and the upper bound on the count in the sumset is valid. The readings do not provide machine verification or settle priority.

## Scope of the search

The [earlier search](ENDPOINT-COUNTS-REVIEW.md#sources-and-bounded-priority-check) covers the source, the related two-row estimates and the sumset literature consulted. We also searched for Bulinski’s question with bounded gaps, syndetic sets, Macaulay’s theorem, two rows, and geometric means, and checked the available Kiwi and alvinhhh project indexes for the source and density terms. We found no previous solution with this gap condition in that search. It could miss work indexed under other terminology.

[Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1411)
