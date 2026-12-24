# Quantitative mixed representations for a fixed set

Write $`r_{D,A}(s)`$ for the number of **ordered** pairs in $`D\times A`$ with sum $`s`$. All sets consist of nonnegative integers. An order-two asymptotic basis represents every sufficiently large integer as the sum of two of its elements.

## Result

There is one infinite set $`D`$ with $`\max_s r_{D,D}(s)=4`$. For every order-two asymptotic basis $`A`$ and all sufficiently large real $`X`$,

```math
\max_{s\lt X}r_{D,A}(s)\ \ge\ \frac{\sqrt{\log X}}{29}.
```

The logarithm is natural. This is the conclusion of [Section 4](REFLECTED-PATTERNS.md#4-a-quantitative-version) with an explicit constant and a different encoding.

**Simultaneous form.** Fix an asymptotic basis $`A`$ of order two. For every $`X`$ beyond a cutoff depending on $`A`$ there is a single integer $`h\ge\sqrt{\log X}/29`$ such that

```math
1\le q\lt 2^h,\quad 0\le b\lt 2^h
\quad\Longrightarrow\quad
\exists s\lt X,\quad r_{qD+b,A}(s)\ge h.
```

Here $`qD+b=\{qd+b:d\in D\}`$ for integers $`q,b`$. The sum may depend on the copy. One may impose any fixed lower bound on $`h`$ by increasing the cutoff. Therefore a basis containing any one such fixed affine copy satisfies the same square-root logarithmic lower bound on its **self** counts. The unrestricted [Erdős–Turán conjecture](https://doi.org/10.1112/jlms/s1-16.4.212) remains open.

## Construction and self counts

Use radix $`Q=2^{24}`$ and width $`R=2^{19}`$. Let $`S_m(u)`$ read the base-$`m`$ digits of $`u`$ in radix $`Q`$. Payloads are the numbers $`S_R(u)`$.

At each scale $`h`$ take all sets of $`h`$ payloads below $`Q^h`$ with increasing gaps. This means $`y-x\lt z-y`$ for every triple $`x\lt y\lt z`$ in the set. Rank the sets among all $`h`$-subsets of the interval, starting at zero, and add $`Q^{h^2}`$ to each rank. The resulting labels $`t`$ lie in disjoint ranges $`[Q^{h^2},2Q^{h^2})`$. Translate each pattern by its tag

```math
T(t)=2R\big(S_2(t)+3S_2(t^2)\big)
```

and let $`D`$ be the union of all translated patterns.

In a sum of two points the payload digits sum to less than $`2R`$. The tag digits after division by $`2R`$ sum to at most eight. Thus each complete digit is below $`18R\lt Q`$. Dividing out the payloads and reading the two ternary positions recovers the sums of the binary digits of the two labels and of their squares. In particular we know $`t+u`$ and $`t^2+u^2`$, which determine the unordered label pair.

There are at most two orders of the patterns. For each order the [reflection lemma](REFLECTED-PATTERNS.md#1-reflection-and-extraction) gives at most two representations. Four are attained using the translated patterns $`\{0,1\}`$ and $`\{2,3\}`$. Pairing opposite ends gives two equal sums and both orders count. This equality concerns the constructed set only.

## An interval estimate

[Payload.lean](Payload.lean) and [MixedTransfer.lean](MixedTransfer.lean) prove the following for any input set $`U`$ and any nonnegative integer $`a`$. If the interval $`[a,a+Q^h)`$ contains more than $`2048^h`$ elements of $`U`$, then some sum $`s`$ satisfies

```math
a\le s\lt a+2^{1152h^2+72},\qquad r_{D,U}(s)\ge h.
```

For each point subtract $`a`$ and group the resulting numbers by the top five bits of every radix digit. At most $`32^h`$ groups occur. Within a group, replace each digit’s low 19 bits by ones to obtain a common center $`c\lt Q^h`$. Reflection about the sum $`a+c`$ produces payloads by digitwise subtraction.

Some group has more than $`64^h`$ points. For $`d=24h`$ the Pascal sum of the [extraction lemma](REFLECTED-PATTERNS.md#1-reflection-and-extraction) satisfies

```math
24^d\sum_{i\lt h}\binom di\ \le\ 24^h25^d\ \le\ 24^d64^h.
```

For the first inequality compare terms with the expansion of $`24^h(1+24)^d`$. The second follows from $`24\cdot25^{24}\lt64\cdot24^{24}`$. Extract a decreasing-gap subset and keep $`h`$ points. Their reflections form one of our patterns. Adding its tag gives $`h`$ distinct ordered representations of $`a+c+T(t)`$.

The label satisfies $`t\lt 2^{1+24h^2}`$, so its square needs at most $`2+48h^2`$ bits. [Tags.lean](Tags.lean) bounds the tag plus the center by less than $`Q^{3+48h^2}=2^{1152h^2+72}`$. Applying the estimate to all nonnegative integers gives unbounded mixed counts and hence infinitude of $`D`$.

## From residue classes to every cutoff

If $`A`$ is a basis, then for some $`N`$ and every $`M`$ its prefix below $`M`$ has size whose square is at least $`M-N`$. Set $`M=Q^h=(2^h2048^h)^2`$. Once $`h\ge N`$, the prefix has more than $`q\,2048^h`$ elements for every positive $`q\lt 2^h`$. Indeed $`N\lt 2048^h`$ and $`q+1\le 2^h`$.

Choose a residue $`r`$ modulo $`q`$ containing more than $`2048^h`$ points. Apply the interval estimate at zero to $`U=\{x:qx+r\in A\}`$. Each pair $`d+x=t`$ gives a distinct pair

```math
(qd+b)+(qx+r)=qt+b+r.
```

[AffineCopies.lean](AffineCopies.lean) shows this sum is below $`L(h)=2^{1152h^2+h+73}`$ uniformly for the stated offsets. For sufficiently large $`X`$, choose $`h\ge64`$ with $`L(h)\le X\lt L(h+1)`$. Using $`\log 2\lt 7/10`$ gives $`\log X\le (29h)^2`$. This proves the simultaneous form.

## Sources, scope and verification

The original target is [Erdős and Turán (1941), p. 215, (2)](https://old.renyi.hu/~p_erdos/1944-02.pdf#page=5). The mixed estimate, gap extraction and reflected-pattern method are from [#2556](https://github.com/1337isnot1337/solved-conjectures/pull/2556) in the [collection](https://github.com/1337isnot1337/solved-conjectures) by OpenAI Codex and [Cinna Davis](https://itsdavis.com/). [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) formalized Sections 1–3 in [#2691](https://github.com/1337isnot1337/solved-conjectures/pull/2691), which credits Claude Code. The [published scope](https://github.com/1337isnot1337/solved-conjectures/blob/881379f2e434ec64d831e08d3cca420ffdb59c87/results/erdos-turan-additive-basis/FORMALIZATION.md) lists Section 4 separately.

Searches for `rep`, `pair_count_le_two`, `extraction`, `incGaps_reflect` and `basis_lower` led to the [published module](https://github.com/1337isnot1337/solved-conjectures/blob/881379f2e434ec64d831e08d3cca420ffdb59c87/lean/Conjectures/ErdosTuranReflectedPatterns.lean). These results and the definitions of increasing and decreasing gaps are reused. [SingleSet.lean](SingleSet.lean) proves `quantitative_reflected_patterns`, `simultaneous` and `containing_copy`. The proof uses a new choice of radix and tags, so it leaves the original greedy labelling argument and Section 5 outside its scope. A bounded search for prescribed subsets, mixed representations and dilates of additive bases found no matching uniform affine estimate. No priority claim. Independent review is pending.

From the repository root with the pinned dependencies installed and commit `881379f2e434ec64d831e08d3cca420ffdb59c87` available locally, run

```sh
python3 research/erdos-turan-additive-basis/check_single_set.py
cd lean
lake env python3 ../research/erdos-turan-additive-basis/verify_single_set.py
```

The [finite checks](check_single_set.py) use colexicographic ranks as one concrete ordering. Lean uses `Finset.equivFin`. The checks cover 2,401 boundary-digit combinations, the Pascal bound through scale 64, a 544-point self-count sample and a six-representation example for $`q=4`$, $`b=7`$. The [verifier](verify_single_set.py) rebuilds the published dependency and five local modules, checks the axioms of the 38 local theorems and replays all six modules with `leanchecker`.
