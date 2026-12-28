# Greedy cylinders and the distribution of maximal entropy

OpenAI Codex and Cinna Davis · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3422)

The following facts about the greedy map are classical. We include proofs to fix the endpoint convention, including the case when the expansion of 1 terminates. We use the same decomposition into full words as in [the argument for Bugeaud's self-normality problem](https://github.com/1337isnot1337/solved-conjectures/blob/66c856622d1c5ac0346f50fbd1a616c74cbead02/research/bugeaud-cantor-self-normal/RIGIDITY.md). Here a reverse transition probability identifies the limit directly.

Fix $`b>1`$ and put $`T(u)=bu-\lfloor bu\rfloor`$. We code $`[0,1)`$ using the digits $`\lfloor bT^ju\rfloor`$, starting at $`j=0`$. A prefix of length $`m`$ cuts out a half-open interval. On that interval $`T^m`$ has slope $`b^m`$, so the length is at most $`b^{-m}`$ and the partition generates. In particular each remainder is determined by all its future digits.

## Full words

Write $`s_0=1`$, $`d_l=\lfloor b s_{l-1}\rfloor`$, $`s_l=b s_{l-1}-d_l`$ for $`l\ge1`$. Use 1 itself as the starting point here. Call a word full when its cylinder maps onto $`[0,1)`$. The words
```math
 d_1\ldots d_{l-1}j,\qquad 0\le j\lt d_l
 \tag{1}
```
are full and partition the interval. Indeed after matching $`d_1,\ldots,d_{l-1}`$, the remainder runs over $`[0,s_{l-1})`$. A digit below $`d_l`$ gives every possible remainder, and equality gives $`[0,s_l)`$. The interval with no decrease in the first $`l`$ places has length $`b^{-l}s_l`$, which tends to zero, and has right endpoint 1 if nonempty. This proves the assertions inductively. If $`b`$ is an integer, the first comparison digit is $`b`$ and all return words have length one.

Parse each realized prefix from the left, restarting after every word (1). What remains is a prefix of $`(d_l)`$. With $`l`$ symbols left over at depth $`m`$, its cylinder maps to $`[0,s_l)`$. Its left endpoint is the value of the digit sum with zero tail. For a fixed $`l`$ the complete part has cylinders of equal length $`b^{-(m-l)}`$ with disjoint interiors, and each has only one possible unfinished suffix of length $`l`$. An interval of length $`b^{-m}`$ therefore meets at most $`3(m+1)`$ closed depth-$`m`$ cylinders. This estimate uses no lower bound on the lengths of the unfinished cylinders.

## The remainder of a uniform point

For uniform $`y`$, successive words in (1) are independent, each particular length-$`l`$ word having probability $`b^{-l}`$. After each such word the remainder is uniform again. Let $`u_m`$ be the probability of a word boundary at time $`m`$, with $`u_0=1`$. The word length has probabilities $`p_l=d_l b^{-l}`$ and mean
```math
 D=\sum_{l\ge0} b^{-l}s_l .
```
This is the sum of the tail probabilities. The recursion $`u_m=\sum_{l=1}^m p_l u_{m-l}`$ gives $`u_m\to1/D`$. For detail, $`F(z)=\sum_{l\ge1}p_lz^l`$ is analytic for $`|z|\lt b`$. Its only solution of $`F(z)=1`$ on the closed unit disk is 1, by the triangle inequality and $`p_1>0`$. Since $`F'(1)=D`$, the difference
```math
 (1-F(z))^{-1}-(D(1-z))^{-1}
```
is analytic on a disk of radius strictly greater than one. The coefficients tend to zero.

Let $`S_m`$ be the length of the image under $`T^m`$ of the depth-$`m`$ cylinder containing $`y`$. The joint law of $`(T^my,S_m)`$ is
```math
 \sum_{l=0}^m u_{m-l}\, b^{-l}\mathbf1_{[0,s_l)}(v)\,dv\,\delta_{s_l}(ds).
 \tag{2}
```
For the last boundary at $`m-l`$, the remaining $`l`$ symbols must agree with the comparison digits. Restricting the uniform point at that boundary and changing variables gives the displayed term. By summable domination the laws converge in total variation to the same sum over all $`l\ge0`$ with $`u_{m-l}`$ replaced by $`1/D`$. In this limit $`0\lt v\lt s\le1`$ almost surely.

## Identification by entropy

Define
```math
 h(v)=\sum_{l\ge0} b^{-l}\mathbf1_{[0,s_l)}(v),\qquad
 P_b(dv)=D^{-1}h(v)\,dv.
```
In particular $`1\le h\le b/(b-1)`$ on $`[0,1)`$. For $`0\le v\lt1`$,
```math
 \sum_{0\le j\lt b-v} h((j+v)/b)=b h(v).
 \tag{3}
```
In the $`l`$th term there are $`d_{l+1}+\mathbf1_{[0,s_{l+1})}(v)`$ possible nonnegative integers $`j`$. Now use $`\sum_{l\ge0}b^{-l}d_{l+1}=b`$. This proves (3) pointwise and also proves invariance by a change of variables. Thus $`P_b`$ is the classical Rényi–Parry probability.

Let $`X`$ have any invariant law $`\nu`$ on $`[0,1)`$. Write $`[X]_n=\lfloor 2^n X\rfloor`$ and measure entropy in bits. We claim
```math
 H([X]_n)=n+o(n)\quad\Longrightarrow\quad \nu=P_b.
 \tag{4}
```
The first $`m`$ digits determine $`[X]_{\lfloor m\log_2 b\rfloor}`$ up to bounded ambiguity. Hence their entropy rate is at least $`\log_2 b`$. By the reverse chain rule and stationarity, this rate is the entropy of the first digit conditional on all later digits, equivalently conditional on $`T X`$. To see the limit, the length-$`m`$ entropy divided by $`m`$ is the Cesàro mean of the entropies of the first digit given the next $`i`$ digits for $`0\le i\lt m`$. These entropies converge by conditional expectation convergence on a finite alphabet.

For $`TX=v`$ compare the conditional digit probabilities with
```math
 q(j\mid v)=\frac{h((j+v)/b)}{b h(v)}
 \quad(0\le j,\ j+v\lt b).
```
These sum to one by (3). The conditional entropy is at most the mean cross entropy
```math
 \mathbb E[-\log_2 q(\lfloor bX\rfloor\mid TX)]
 =\log_2 b+\mathbb E[\log_2 h(TX)-\log_2 h(X)]
 =\log_2 b.
```
Equality follows. By nonnegativity of relative entropy with its equality case, the reverse probabilities are $`q`$ almost surely.

Normalize $`h^{-1}\nu`$ to a probability $`\tau`$. Using the reverse probabilities with a bounded Borel test $`g`$ gives
```math
 \int g\,d\tau=\int\frac1b\sum_{0\le j\lt b-v}g((j+v)/b)\,d\tau(v).
```
Indeed the factor $`h^{-1}`$ at a preimage cancels the numerator of $`q`$. Iterating and testing on a full cylinder of length $`m`$ gives it mass $`b^{-m}`$, since each terminal remainder has exactly one preimage in that cylinder. The cylinders of concatenations of (1) generate the Borel sets. They form refining countable partitions of mesh at most $`b^{-r}`$ after $`r`$ such words. Thus $`\tau`$ equals Lebesgue measure, proving (4).
