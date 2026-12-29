# The asymptotic range of finite additive 2-bases

**Related work.** The [earlier Discovery Lab result](https://github.com/yukari-C-byte/restricted-additive-2-bases/blob/7e6d7095bf8c2e5163e844cbd27347dd651d3528/README.md) gives convergence under a restriction on the largest denomination and a lower bound in the ordinary case. The result here gives convergence in the **ordinary** case. [Moenius](https://github.com/doubleMcyber/erdos-791/blob/f7804398dc6cea3d546606fc0556192863b0ccbf/README.md#L51-L58) subsequently reported $`0.809210721082052<\beta<0.8299`$. Divide those endpoints by two to compare with the range constant below.

The distinction is which sums must occur. In [Discovery Lab’s restricted problem](https://github.com/yukari-C-byte/restricted-additive-2-bases/blob/7e6d7095bf8c2e5163e844cbd27347dd651d3528/paper/sections/limits.tex#L19-L30) a basis in $`[0,n]`$ must cover all of $`[0,2n]`$. In the ordinary problem one requires coverage through $`n`$ and allows sums beyond it. A restricted basis gives an ordinary example, but an optimal ordinary basis need not meet the restriction. [The authors explicitly leave ordinary convergence open](https://github.com/yukari-C-byte/restricted-additive-2-bases/blob/7e6d7095bf8c2e5163e844cbd27347dd651d3528/paper/sections/postage.tex#L81-L87).

**Later numerical bound.** [Jamie Aten’s 26 December Lean release](https://doi.org/10.5281/zenodo.25645893) reports an upper bound of $`82989/200000`$ for the limsup of the range divided by the square of the basis size. The result here gives convergence and a variational description of the limit. Its exact numerical value is a separate question.

**Estimate in [Erdős Problem 791](https://www.erdosproblems.com/791).** Let $`g(N)`$ be the minimum size of $`A\subseteq\{0,\ldots,N\}`$ such that $`A+A`$ contains every integer from zero through $`N`$. Let $`n(k)`$ be the largest $`N`$ for which $`k`$ nonnegative integers suffice. Repeated summands are allowed.

Define the continuous constant

```math
 \beta=\max\left\{b:\ \mu*\mu\ge b\,\mathbf1_{[0,1]}\,dx
 \ \text{for a probability measure }\mu\text{ on }[0,1]\right\}.
```

The inequality is domination of measures, so atoms are allowed. The maximum exists by weak compactness of probability measures on the interval, continuity of convolution under weak convergence here and closedness of the domination condition (test against nonnegative continuous functions). Clearly $`\beta\le1`$.

**Theorem.** The two limits exist and are given by

```math
 \lim_{N\to\infty}\frac{g(N)^2}{N}=\frac{2}{\beta}\lt\frac52,\qquad
 \lim_{k\to\infty}\frac{n(k)}{k^2}=\frac{\beta}{2}\gt0.40316 .
```

The numerical bounds use an [exact rational witness](witness.md) with a single atom and a piecewise constant density. Two-sided [finite brackets](brackets.md) determine the coefficient to arbitrary precision in principle. See the [sources and self-audit](REVIEW.md) for the scope and finite checks. [Lean checks the theorem and the assertion about Ford’s proposed value](../../lean/Conjectures/RohrbachMain.lean), including zero in the cardinality. For the covering step the formalization smooths the weights and uses the [fixed-order construction](../../lean/Conjectures/PostageLifting.lean). It also checks the [finite approximations](../../lean/Conjectures/RohrbachBrackets.lean). See the [scope and reproduction command](../../docs/verification/shared-lean-20261218.md#rohrbachbrackets). There has been no independent mathematical review.

For a simpler preliminary bound take density $`1/(2\sqrt{x})`$ on $`(0,1)`$. Its convolution with itself at $`0\lt y\le1`$ equals

```math
 \frac14\int_0^y\frac{dx}{\sqrt{x(y-x)}}=\frac\pi4 .
```

This gives range ratio at least $`\pi/8`$, about $`0.39270`$. The rational witness shows that this initial test density is suboptimal. The exact analytic value of $`\beta`$ remains open.

[Rohrbach (1937)](https://doi.org/10.1007/BF01160061) introduced the problem. See [Erdős, printed pp. 130–131](https://users.renyi.hu/~p_erdos/1973-21.pdf) and [Bloom's entry](https://www.erdosproblems.com/791). Mrose had already disproved the proposed $`g(N)\sim2\sqrt N`$. [Kohonen, arXiv v2](https://arxiv.org/abs/1606.04770v2) gives a constructive range ratio of $`85/294`$. The target here is the leading asymptotic and the passage from continuous domination to **complete** integer coverage.

The [28 November screening entry](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af8fd609e0eba57bddfec4482f4bd5/research/erdos-open-problem-screening/verdicts.tsv#L175) marked the proposed constant as settled by Mrose. It also noted that the constant problem remained. The theorem above proves convergence for ordinary bases and identifies the limit by a continuous optimization. It does not give a closed form for the optimum.

### Ford’s proposed value

[Sultan Alzahrani, printed pp. 1–3](https://etd.ohiolink.edu/acprod/odb_etd/ws/send_file/send?accession=kent1479595346428957&disposition=inline#page=6) records an unpublished conjecture of Kevin Ford that

```math
 \sigma=\limsup_{N\to\infty}\frac{N}{g(N)^2}=\frac{\pi}{8}.
```

The thesis counts zero in the cardinality. The [certificate](witness.md) and the theorem give $`\sigma=\beta/2\gt0.40316\gt\pi/8`$, disproving the stated equality. For example, $`\pi\lt22/7`$ suffices for the comparison. We have not seen Ford's unpublished note.

For the ordinary problem, Discovery Lab proved the lower bound $`\liminf R(k)/k^2\ge\pi/8`$ in its [30 November release](https://github.com/yukari-C-byte/restricted-additive-2-bases/releases/tag/v1.0.0) ([corollary](https://github.com/yukari-C-byte/restricted-additive-2-bases/blob/67b8542f7452ec9ed3fb3269e972d467c9b1060e/paper/sections/postage.tex#L11-L16)). The [3 December release](https://github.com/yukari-C-byte/restricted-additive-2-bases/releases/tag/v1.1.0) makes the [restricted single-row limit](https://github.com/yukari-C-byte/restricted-additive-2-bases/blob/e8da321f8ee2505bd352d2613b3c4c3cf797f0ca/paper/sections/limits.tex#L19-L30) explicit. The ordinary limit remained open there. The [source audit](REVIEW.md) discusses the relation between the constructions.

## Necessity

An elementary radix construction takes $`0,\ldots,h-1`$ and the multiples of $`h=\lceil\sqrt N\rceil`$ through $`N`$, giving $`g(N)=O(\sqrt N)`$. Also $`\binom{g(N)+1}{2}\ge N+1`$. Pass to a subsequence along which $`g(N)^2/N\to c`$ and the uniform probability measures $`\mu_N`$ on the scaled optimal sets $`A/N`$ converge weakly to $`\mu`$. Every target sum has at least two ordered representations except possibly at the at most $`g(N)`$ sums $`2a`$. Hence for each continuous nonnegative function $`F`$ on $`[0,2]`$,

```math
 \int F\,d(\mu_N*\mu_N)
 \ge\frac{2}{g(N)^2}\sum_{j=0}^N F(j/N)-\frac{\|F\|_\infty}{g(N)} .
```

Taking limits gives $`\beta\ge2/c`$. This proves the required lower bound for $`g(N)^2/N`$.

## A density with room near the endpoints

Fix $`0\lt\eta\lt1/10`$ and a maximizing measure. Add an independent variable with continuous probability density supported on $`[0,\eta]`$ and divide the resulting random variable by $`1+\eta`$. Its density $`f_0`$ is continuous, supported on $`[0,1]`$, and

```math
 (f_0*f_0)(x)\ge(1+\eta)\beta
 \qquad\left(\frac{2\eta}{1+\eta}\le x\le\frac1{1+\eta}\right).
```

Indeed, before the scaling, the two independent noises have sum in $`[0,2\eta]`$, so the original domination applies throughout $`[2\eta,1]`$. Approximate $`f_0`$ uniformly by its averages $`f`$ on $`L`$ equal cells of $`[0,1]`$, extending by zero. The convolutions differ uniformly by at most $`2\|f-f_0\|_\infty`$ since the densities have unit mass. Fix $`L`$ large enough to have $`f*f\ge\beta`$ on $`[2\eta,1-\eta]`$.

## Sufficiency

1. The [graph construction](graph.md) gives a fixed finite graph with integer marks in $`[0,M)`$ and a positive integer $`g`$ with $`|V|/\sqrt{Mg}\le\sqrt{2/((1-2\eta)\beta)}`$. We can take $`M\ge 3/\eta`$. At most $`8\eta M`$ indices in $`[0,M)`$ are exceptional.
2. The [covering lemma](cover.md) supplies integers $`P`$ with successive ratios tending to one. It gives $`|V|(1+o(1))\sqrt{P/g}`$ or fewer integers, all at least $`-o(P)`$, whose sums fill **each entire block** $`[mP,(m+1)P)`$ indexed by a nonexceptional $`m`$.
3. For every sufficiently large $`N`$ choose the largest available $`P`$ with $`MP\le N`$. For the fixed graph we have $`N/(MP)\to1`$, in particular $`N-MP\lt P`$ eventually. Add $`P`$ to each of the constructed points to make them nonnegative. The covered blocks move up by two. Among the blocks meeting $`\{0,\ldots,N\}`$ at most $`k\le 8\eta M+3\le9\eta M`$ need repair, including the two initial blocks. Here we count every block without the given coverage guarantee.

To repair $`k\ge1`$ blocks take $`h=\lceil\sqrt{kP}\rceil`$. Add the integers $`0,\ldots,h-1`$ once and for each block index $`m`$ to be repaired add

```math
 mP+hr,\qquad 0\le r\lt \lceil P/h\rceil .
```

Division with remainder fills the whole block. These additions cost at most $`2\sqrt{kP}+k+1`$ elements. Discard all elements above $`N`$ at the end. Every summand is nonnegative, so this loses no required representation.

With $`\eta`$ fixed and then tending to zero we obtain

```math
 \limsup_{N\to\infty}\frac{g(N)}{\sqrt N}
 \le \frac{|V|}{\sqrt{Mg}}+2\sqrt{\frac{k_{\max}}M}
 \le \sqrt{\frac{2}{(1-2\eta)\beta}}+6\sqrt\eta ,
 \qquad k_{\max}=9\eta M .
```

This proves the first formula. Finally $`g(N)\le k`$ exactly when $`n(k)\ge N`$, since one may discard elements above $`N`$ or pad a set with more elements. Apply the first limit at $`n(k)`$ and $`n(k)+1`$, using $`g(n(k))\le k\lt g(n(k)+1)`$, to get the second.
