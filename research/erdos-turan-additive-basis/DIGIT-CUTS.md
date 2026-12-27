# How many digit splits can have low rank?

Wade Davis and OpenAI Codex, 26 December 2026. Research note for [Erdős 28](https://www.erdosproblems.com/28), [ProofAtlas 336](https://www.proofatlas.ai/open-problems/#problem-erdos-turan-conjecture-on-additive-bases) and [issue 379](https://github.com/1337isnot1337/solved-conjectures/issues/379). Written argument and finite checks. Independent review pending.

[Erdős and Turán, question (2), p. 215](https://old.renyi.hu/~p_erdos/1944-02.pdf#page=5) ask whether the ordered representation counts of an asymptotic basis of order two must be unbounded. This remains open. Here is a necessary property of any counterexample. Write its members below $`b^n`$ as words of length $`n`$ in an integer base $`b\ge2`$, padding with zeros. Read the positions in **any** fixed permutation, which may change with the length. At each cut, make a zero-one matrix with rows indexed by initial strings, columns by final strings and a one for each member.

**Theorem 1.** Suppose an asymptotic basis has eventually bounded ordered counts. For each $`0\lt\delta\lt1`$ there is a $`c>0`$ such that, for all sufficiently large $`n`$, at all but $`\delta n`$ cuts, the squared Frobenius error of **any complex approximation of rank at most** $`\exp(cn)`$ is at least $`(1-\delta)`$ times the squared Frobenius norm of the original matrix. The exceptions may depend on the permutation. The bound is uniform over permutations and the approximations at different cuts need not agree.

In particular a construction predicting these matrices at a positive fraction of cuts with subexponential rank and capturing a fixed positive fraction of squared norm would force unbounded counts. We also prove a width bound under a weaker moment assumption in Theorem 2 below.

The proof uses two facts. A low-rank approximation can capture much of the matrix only if many of its ones lie in both a populous row and a populous column, in a precise product sense. If the same words do this at several separated cuts, the resulting blocks have little mutual dependence on that set of words. This gives many pairs for which all block interchanges work. Complementary choices of blocks add to the same integer.

## Notation and a bound on fixed digits

Let $`A\subseteq[0,b^n)`$ be a nonempty set of integers, $`N=|A|`$ and

```math
 r(t)=|\{(x,y)\in A^2:x+y=t\}|,\qquad
 E=\sum_t r(t)^2,\qquad M=E/N^2.
```

The diagonal is counted once. All probabilities on $`A`$ or $`A^2`$ are uniform unless specified. At cut $`j`$ in the chosen order, $`1\le j\lt n`$, let $`B_j`$ be the matrix above. Put

```math
 p_j(R)=\frac{1}{N}\sum_{i=1}^R \sigma_i(B_j)^2
 =1-\frac{1}{N}\inf_{\mathop{\mathrm{rank}} C\le R}\|B_j-C\|_F^2
```

for integer $`R\ge1`$, with singular values in decreasing order and padded by zeros. The equality follows by projecting onto the leading left singular vectors. Indeed any rank-$`R`$ orthogonal projection yields a weighted sum of squared singular values with weights at most one and sum at most $`R`$.

Let $`\rho_s`$ be the largest fraction of $`A`$ obtained by prescribing the digits at any $`s`$ positions. We claim

```math
 \rho_s^4\le \frac{2b^n E}{N^4}\exp(-s/162). \tag{1}
```

This includes scattered binary positions where simply counting possible carries might give no saving.

Use natural logarithms for entropy. For independent identically distributed $`U,V`$ in $`\{0,\ldots,m-1\}`$, we first show

```math
 H(U+V)\le \log(2m)-1/162.
```

For $`m=1`$ this holds directly. Otherwise put $`z=\exp(\pi i U/m)`$. Since $`0\le\Im z\le1`$ and $`\Re z^2=1-2(\Im z)^2`$, either $`|\mathbb E z|\ge1/3`$ or $`\Re\mathbb E z^2\ge1/3`$. By independence, the law of the sum on the cyclic group of order $`2m`$ has a nontrivial Fourier coefficient of modulus at least $`1/9`$. No wrap occurs. Its $`\ell^1`$ distance from uniform is at least $`1/9`$. The entropy deficit is at least half the square of that distance. For the last inequality, group the outcomes where the first law exceeds uniform and group their complement. The log-sum inequality bounds divergence below by the binary divergence. As a function of its first parameter the latter has second derivative at least four and vanishes with its first derivative on the diagonal. The change of the grouped probability is half the original $`\ell^1`$ distance.

Now take two independent uniform members of a nonempty fibre $`F`$ of the prescribed digits. In the original numerical order the remaining positions form $`s+1`$ intervals, allowing empty intervals. Their radices $`m_i`$ have product $`b^{n-s}`$. The integer sum is determined by the fixed digits and the $`s+1`$ individual interval sums. Subadditivity bounds its entropy by

```math
 \log(2^{s+1} b^{n-s})-(s+1)/162
 \le \log(2b^n)-s/162 .
```

If its masses are $`q_t`$, Jensen gives $`H\ge-\log\sum_t q_t^2`$, and $`\sum_t q_t^2\le E/|F|^4`$. This proves (1). In particular if $`N\ge\eta b^{n/2}`$ and $`M\le K`$, then

```math
 \rho_s\le (2K/\eta^2)^{1/4} e^{-s/648}. \tag{2}
```

## From approximation to a set of words

For a word $`x\in A`$ let $`a_j(x)`$ and $`d_j(x)`$ denote the numbers of ones in its row and column. For $`0\lt u\le1`$ define

```math
 G_j=\{x\in A:a_j(x)d_j(x)\ge u N\}.
```

We have

```math
 p_j(R)\le |G_j|/N+2\sqrt{Ru}. \tag{3}
```

To see this, normalize $`B_j`$ by $`\sqrt N`$ and split its entries according to membership in $`G_j`$. The part on $`G_j`$ has Frobenius norm $`\sqrt{|G_j|/N}`$. The remaining matrix has operator norm at most $`\sqrt u`$. Indeed its bilinear form against unit vectors $`v,w`$ has modulus bounded by

```math
 \sqrt u \sum_{(i,k)\ \mathrm{remaining}}
 \frac{|v_i|}{\sqrt{a_i}}\frac{|w_k|}{\sqrt{d_k}}\le\sqrt u ,
```

where $`a_i,d_k`$ are the row and column counts of the original matrix. Apply Cauchy–Schwarz, counting each row at most $`a_i`$ times and each column at most $`d_k`$ times. Projecting onto at most $`R`$ left singular vectors of the full matrix therefore gives $`\sqrt{p_j(R)}\le\sqrt{|G_j|/N}+\sqrt{Ru}`$. Both square roots of fractions are at most one, proving (3).

## Many cuts on the same words

Fix $`h\ge2`$. Take $`h-1`$ cuts giving $`h`$ nonempty consecutive blocks in the chosen order. Suppose $`S`$ is the intersection of their $`G_j`$ and $`\lambda=|S|/N>0`$. Let $`P`$ be uniform on $`S`$. Denote the block variables by $`X_1,\ldots,X_h`$ and put $`Q=\prod_i P_{X_i}`$, the product of their marginal laws. Relative entropy satisfies

```math
 D(P\|Q)=\sum_{i=2}^h I_P(X_1,\ldots,X_{i-1};X_i)
 \le (h-1)\log\frac1{\lambda u}. \tag{4}
```

Here $`I_P`$ is mutual information. The equality is the entropy chain rule. At each cut the information between the prefix and the next block is at most that between the prefix and the entire suffix, by conditioning. For the latter, let $`L,T`$ be the prefix and suffix marginals of the uniform law on **all** of $`A`$. At a word of $`S`$ their product is at least $`u/N`$. Hence $`D(P\|L\times T)\le\log(1/(\lambda u))`$. Expanding that divergence gives the mutual information plus the two nonnegative marginal divergences, proving (4).

For an ordered pair of block strings $`x,y`$ form its box by choosing either $`x_i`$ or $`y_i`$ at every block. Equal choices are allowed. We need a lower bound on the probability that two independent words from $`S`$ have their entire box in $`S`$.

**Box estimate.** For any nonempty finite $`S`$ in a product of $`h`$ sets, with $`P,Q`$ as above, this probability is at least

```math
 \exp\bigl(-(2^h-2)D(P\|Q)\bigr). \tag{5}
```

Draw two independent words from $`Q`$, and for each $`\epsilon\in\{0,1\}^h`$ let $`Z_\epsilon`$ be the corresponding corner. For any nonnegative function $`f`$,

```math
 \mathbb E\prod_\epsilon f(Z_\epsilon)
 \ge (\mathbb E_Q f)^{2^h}.
```

Indeed start with one copy of each coordinate and double them one at a time. Conditional on all other coordinates the expected product after doubling a coordinate is the square of the previous conditional expectation. Jensen gives the asserted iteration.

Use $`f=(P/Q)^{2/2^h}`$ on the support of $`Q`$. If all corners lie in $`S`$, the product is $`1/(|S|^2 Q(x)Q(y))`$, since each sampled coordinate occurs in half of the labelled corners. Otherwise it is zero. Thus the left side is exactly the desired probability for two uniform members of $`S`$. On the right,

```math
 \mathbb E_Q f
 =\mathbb E_P \exp\left(-(1-2/2^h)\log(P/Q)\right)
 \ge \exp\left(-(1-2/2^h)D(P\|Q)\right)
```

by Jensen. This proves (5), including boxes with repeated corners.

## A finite bound and the proof of Theorem 1

Let $`J`$ be a set of cuts with gaps at least $`s\ge1`$, including gaps to the two ends. Write $`m=|J|`$ and

```math
 L_h=(h-1)(2^h-2),\qquad
 \tau_h=\frac1{N^2}\sum_{t:\,r(t)\ge 2^h} r(t).
```

Then for any $`h\ge2`$, $`R\ge1`$ and $`0\lt u\le1`$,

```math
 \sum_{j\in J}p_j(R)
 \le h-2+2m\sqrt{Ru}
 +\binom m{h-1}
 \left(\frac{\tau_h+h\rho_s}{u^{L_h}}\right)^{1/(L_h+2)}. \tag{6}
```

Indeed, for any $`h-1`$ of the cuts, (4) and (5) give probability at least $`\lambda^2(\lambda u)^{L_h}`$ that two uniform members of $`A`$ have their box in the intersection $`S`$. This also holds for empty $`S`$. With probability at most $`h\rho_s`$ the two agree on at least one whole block, by conditioning on the first word. Otherwise a full box gives $`2^h`$ distinct first words. Each can be paired with its complementary word to give the original integer sum, because the digit sums agree position by position before carrying. Thus $`\lambda^2(\lambda u)^{L_h}\le\tau_h+h\rho_s`$. If a word belongs to $`k`$ of the sets $`G_j`$, then $`k\le h-2+\binom{k}{h-1}`$. Average and use (3) to obtain (6).

Now suppose $`N\ge\eta b^{n/2}`$, $`M\le K`$ and $`\tau_h\le C b^{-n}`$, with $`h,\eta,K,C`$ fixed. We obtain the stronger bound

```math
 \sum_{j=1}^{n-1}p_j(R)\ll_{b,h,\eta,K,C} \log(2nR). \tag{7}
```

Here are details of the choice of parameters. Set $`u=1/(Rn^2)`$, $`L=L_h`$ and

```math
 s=\left\lceil648\bigl(2L+h(L+2)\bigr)\log(2nR)\right\rceil .
```

If $`s\ge n`$, (7) follows from $`p_j\le1`$. Otherwise the cuts within distance strictly less than $`s`$ of either end cost at most $`2s`$. Group the rest by residue modulo $`s`$. Within each group (2) and $`b^{-n}\le e^{-s/648}`$ give

```math
 (\tau_h+h\rho_s)u^{-L}\ll
 (2nR)^{-h(L+2)},
```

using $`Rn^2\le(2nR)^2`$. In (6) the binomial coefficient is at most $`n^{h-1}`$ and $`m\sqrt{Ru}\le1`$. Each group contributes a bounded amount, proving (7).

For a basis, take $`A`$ to be its prefix below $`b^n`$. All but a bounded number of integers in this range have a representation within the prefix, so $`N^2\ge b^n-O(1)`$. If the ordered counts of the basis are eventually bounded by $`B`$, take $`2^h>B`$. The finitely many exceptional targets contribute bounded total first and second moments. Hence $`\tau_h=O(b^{-n})`$ and $`M\le B+o(1)`$. Apply (7) with $`R=\lfloor\exp(cn)\rfloor`$. If the implicit constant is $`C_0`$, choose $`0\lt c\lt\delta^2/(2C_0)`$. For large $`n`$, at most $`\delta n`$ cuts have $`p_j(R)>\delta`$. This proves Theorem 1.

## A second bound using only the mean square

**Theorem 2.** Suppose $`N\ge\eta b^{n/2}`$ and $`M\le K`$. If $`p_j(R)\ge a>0`$ at $`\gamma n`$ or more cuts with fixed $`\gamma>0`$, then

```math
 R\log(2R)\gg_{\eta,K,a,\gamma} n.
```

Also, any layered rule recognizing $`A`$ exactly in the chosen digit order, with at most $`W`$ states per layer, satisfies $`W\log(2W)\gg_{\eta,K}n`$ for $`n\ge2`$. The rule can be nondeterministic, with arbitrary transitions labelled by the digit at that layer and arbitrary allowed start and end states. These conclusions apply to prefixes of any order-two basis with bounded upper mean square, since the energy of a prefix is at most the sum of the full squared counts below $`2b^n`$.

For a uniform ordered pair in $`A^2`$, let $`q_j`$ be the probability that exchanging the two prefixes at cut $`j`$ leaves both words in $`A`$. Counting rectangles, including degenerate ones, gives

```math
 q_j=\frac{\|B_j B_j^*\|_F^2}{N^2}
 =\frac{\sum_i\sigma_i(B_j)^4}{N^2}
 \ge \frac{p_j(R)^2}{R}.
```

In the layered case fix one accepting path per word. At any cut the two paths meet with probability at least $`1/W`$ by Cauchy–Schwarz. Concatenating opposite path segments at a meeting gives $`q_j\ge1/W`$ even with ambiguous acceptance.

For a list $`J`$ of distinct cuts in increasing order with gaps at least $`s`$ between successive cuts, we have

```math
 \sum_{j\in J}q_j\le M+|J|\rho_s. \tag{8}
```

For each input pair, two cuts give identical output pairs exactly when the two inputs agree between those cuts. All intermediate cuts then give that very output. Consequently the number of successful cuts is at most the number of distinct successful outputs plus the number of agreements between consecutive cuts of the list. Each distinct output contributes an ordered representation of the original sum, whose expected multiplicity is $`M`$. Each agreement has probability at most $`\rho_s`$. This proves (8).

If $`q_j\ge v>0`$ on at least $`\gamma n`$ cuts, choose the least positive integer $`s`$ for which the right side of (2) is at most $`v/2`$. Then $`s\ll_{\eta,K}\log(2/v)`$. Some residue class modulo $`s`$ contains at least $`\gamma n/s`$ such cuts. By (8), $`\gamma nv/(2s)\le M`$. Take $`v=a^2/R`$ for the matrix assertion and $`v=1/W`$, $`\gamma=1/2`$ for the layered assertion.

## Independent exchanges for layered rules

There is a stronger version for accepting paths. We use the block entropy argument of [Hong, Theorem 1](https://hexagonmath.org/pdf/2612.07888v1#page=1) with one change. Mark a block using only its **starting** state. The next mark supplies a common endpoint, even if intervening blocks have different states.

**Theorem 3.** In the layered model of Theorem 2, partition the positions in reading order into $`J`$ consecutive blocks of length at most $`L`$. Then

```math
 \log_2 M\ge
 \frac{(\log N-J\log(2W))_+^2}{JW(L\log b)^2}. \tag{9}
```

Here $`x_+=\max(x,0)`$. If the program is deterministic, even allowing the order to depend on the input as specified below, then

```math
 \log_2 M\ \ge\ \frac{(\log N)^2}{bnW}. \tag{10}
```

In particular for fixed base and $`N\ge\eta b^{n/2}`$, (9) gives $`\log_2 M\gg_{b,\eta} n/(W\log(2W))`$ when $`n`$ is sufficiently large compared with $`\log(2W)`$. Take $`L=\lceil 8\log(2W)/\log b\rceil`$ and $`J=\lceil n/L\rceil\le2n/L`$. Formula (10) gives $`W\gg_{b,\eta,K} n`$ in the deterministic case under $`M\le K`$ for large $`n`$.

**Proof of (9).** Fix one accepting path per word. For two independent uniform words, mark the start of a block when the paths are at the same state there and the two block strings differ. If there are $`k`$ marks, cut each path at those marks. Leave the part before the first mark fixed. Interchange or retain the two segments from each mark to the next, using the end of the paths after the last mark. Both outputs are accepted, since all joins have matching states and either terminal state is allowed. Each segment contains its entire first block, on which the strings differ. Thus the choices yield $`2^k`$ distinct ordered pairs of the original sum, also when $`k=0`$. Averaging gives $`M\ge\mathbb E 2^k\ge 2^{\mathbb E k}`$.

In block $`i`$ let $`\pi_z`$ denote the probability of starting at state $`z`$ and $`p_z`$ the conditional distribution of the block string there, ignoring unused states. Put $`e_i=\sum_z\pi_z(1-\max p_z)`$. The probability of marking this block is

```math
 \sum_z\pi_z^2\left(1-\sum_w p_z(w)^2\right)
 \ge \sum_z\pi_z^2(1-\max p_z)^2\ge e_i^2/W.
```

The entropy of the block string is at most $`\log W+\log 2+e_i L\log b`$, by recording the start state, whether the string is a fixed most likely one there and, if needed, its digits. The block strings determine the input. Hence $`\log N\le J\log(2W)+(L\log b)\sum_i e_i`$. Sum the marking probabilities and apply Cauchy–Schwarz to prove (9).

**Proof of (10).** There is one start state. Each nonterminal state queries a fixed position and has at most one outgoing edge per digit. Every path from start to acceptance reads each position exactly once. Thus a state on an accepting path has a fixed set of previously queried positions, by appending one fixed accepting suffix to every prefix reaching the state. In particular it has a well-defined layer. Width bounds the number of such states at each layer.

Mark a layer if the two paths meet and their next digits differ. The segment argument still applies. Between two meetings the paths assign the same set of positions, determined by the two states, and after the last meeting they assign the same remaining positions. In each marked segment the first position is common and receives different digits. This proves distinctness and sum preservation even though later queries may differ.

The sequence of answers determines the input by determinism and complete reading. Its entropy is $`\log N`$. At each layer $`i`$ the current state is determined by previous answers, so the conditional entropy $`H_i`$ of the next answer given the state satisfies $`\sum_i H_i\ge\log N`$. For any digit law $`p`$,

```math
 H(p)^2\le b\left(1-\sum_d p(d)^2\right).
```

Indeed $`t\log(1/t)\le\sqrt t(1-t)`$ for $`0\lt t\le1`$, by $`2\sinh v\ge2v`$ at $`v=\tfrac12\log(1/t)`$. Sum, apply Cauchy–Schwarz and use $`(1-t)^2\le1-t`$. With the same state notation the marking probability is therefore at least $`\sum_z \pi_z^2 H(p_z)^2/b\ge H_i^2/(bW)`$. Summing and applying Cauchy–Schwarz once more proves (10).

## Sources, scope and checks

* The [earlier program argument](https://github.com/1337isnot1337/solved-conjectures/blob/28d7851d71ff25b51720b281d3975f4f1babcff1/results/erdos-turan-additive-basis/FINITE-PREFIX-COMPLEXITY.md) proves exponential width under a cap even when the query order varies by path. Theorem 1 fixes the order at each length and allows unrelated complex approximations at different cuts. It makes no assumption that the approximations describe accepting paths.
* [Theorem 5 of the sumset note](https://github.com/1337isnot1337/solved-conjectures/blob/e7c7ccb0652cd18c0e3cf48d062366a77ff70f37/research/erdos-turan-additive-basis/SUMSETS.md) gives an obstruction to rank two at **each** interior radix split under a square-tail condition starting at ten. Our estimate allows exceptional cuts. The power-of-two threshold in (6) comes from complementary choices, as in [Nešetřil and Serra, §4](https://iti.mff.cuni.cz/series/2008/409.pdf#page=5).
* [C. M. Hong, Theorem 1 and Corollary 2](https://hexagonmath.org/pdf/2612.07888v1#page=1) give $`W^2\log(2W)\gg n`$ under bounded upper mean square for fixed order of addition at least two. For order two (9) uses one state in place of the pair in Hong’s Theorem 1. This replaces both occurrences of $`W^2`$ in that bound by $`W`$. The arguments here concern sums of two terms.
* A bounded search on 26 December checked the original question, [Li and Zhang](https://arxiv.org/abs/2605.30922), [Bell, Hare and Shallit](https://arxiv.org/abs/1710.08353), Hong, the two repository branches, issues and PRs, Mathlib paths, [Formal Conjectures 28](https://github.com/google-deepmind/formal-conjectures/blob/685248b9d6c7d694d8f07fa39723ebd7d4c32768/FormalConjectures/ErdosProblems/28.lean) and [a separate Lean investigation](https://github.com/WYBwyb-0709/erdos-turan-additive-basis/tree/a4cecdcd570c5cec989652a3addd95a9180071da). Searches included digit splits, approximate matrix rank, tensor trains, branching programs and bounded ordered multiplicity. I found no resolution of the general question or the estimates (6)–(10) in those checks. This is a limited comparison. No priority claim or Lean verification.
* From this directory run `python3 -IB check_digit_cuts.py`. The [checker](check_digit_cuts.py) uses exact integers for the fibre bound with exponential factor weakened to $`(162/163)^s`$, Gram counts, repeated outputs, complementary sums and the exponentiated entropy bounds on every nonempty common threshold set. It covers all nonempty three-bit sets in all six orders plus 80 reproducible binary and ternary cases. The optional `--svd` run with NumPy also compares the singular values and the norm estimate in (3) numerically. The two runs checked 1,610 inputs each, including 12,200 common thresholds and 5,230 lists of cuts. They also tested all the marked segment exchanges for 43,197 ordered input pairs counted across 90 partitions of sampled nonempty layered languages, with up to five marks and multiple accepting paths allowed. These are finite tests of the proof steps.
