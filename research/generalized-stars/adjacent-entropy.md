# Two consecutive splits via conditional entropy

**Partial answer to [Bucić, Draganić, Sudakov and Tran, Question 6.4](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=28).** We improve the [consecutive-split upper bound](adjacent.md) from [PR 1920](https://github.com/1337isnot1337/solved-conjectures/pull/1920). In particular, when the only splitting levels are $`a,a+1`$, with respective degrees $`A,B>1`$, the earlier lower bound gives the order up to constants throughout
```math
 AB\lt n\le A^2B,
```
regardless of the split positions. We use the [notation of the question](README.md), $`n\ge2r`$ and fixed $`r`$. See the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1893) for the open general problem.

## Bound for all degrees

Write $`D=AB\lt n`$, $`c=r-a-1`$, $`m=c+1`$ and $`s=\min(a+2,m)`$. Let
```math
 G=\max\{n^{r-s}D^s,\ n^{a+1} B^c,\ n^c D^a A\}.
```
For the [maximum size of an obstructing relation](reduction.md) we have
```math
 G\ll_r M\le
 \max\left\{G,\ \frac{n^{r-2}B^2}{A^{m-3}},
                  n^{r-m/2}B^{m/2}\ \text{if }m\text{ is even}\right\}.
```
One can omit both extra terms if $`n\le A^2B`$ or $`m\le3`$. The [lower bound](adjacent.md) is unchanged. For $`m\ge5`$ the two possible error terms are each strictly smaller than the previous $`n^{r-2}B^2`$. They can still exceed $`G`$.

For example, fix $`a\ge3`$ and $`c=a+1`$. Take $`A=B=x`$ and $`n=x^3`$ for large integers $`x`$. Dividing by $`n^r`$, the previous error term is $`x^{-4}`$, whereas $`G/n^r=x^{-(a+2)}`$. Thus we improve that upper bound by $`x^{a-2}`$ and determine the order in this family.

## Finding the first suffix

Take a uniform tuple $`X`$ in an obstructing relation $`R`$ on $`V`$, and suppose $`|R|>G`$. Write $`H(y\mid S)`$ for the conditional entropy of $`X_y`$ given $`X_S`$. Call a set $`U`$ safe if
```math
 H(y\mid V\setminus U)>\log D\qquad(y\in U).
```
The [earlier entropy argument](small.md#applying-the-inequality) uses that conditional entropy is at most the logarithm of the maximum conditional support. Thus an entropy above a test threshold rules the test out. Safety is closed under unions since conditioning reduces entropy. Specifying coordinates successively at costs $`q_i`$, meaning the respective conditional entropies are at most $`\log q_i`$, gives $`|R|\le\prod_i q_i`$ by the chain rule. Without a constraint we use cost $`n`$.

We need a safe $`m`$-set. Here is the [consecutive-split selection argument](adjacent.md#proof) with entropy in place of support. It uses the [set selection fact](large.md#a-set-selection-fact), based on the Frankl–Katona intersection lemma as in [Bradač, Bucić and Sudakov, Proposition 6](https://people.math.ethz.ch/~sudakovb/sunflowers-turan-number.pdf#page=7).

Every $`s`$-set contains a nonempty safe subset, since otherwise we can specify its complement freely, then remove each remaining coordinate at cost $`D`$. The selection fact gives a safe set of size $`c`$ or $`m`$. Suppose there is none of size $`m`$. Applying the fact to that exact size, some set of size $`\min(a+1,m)`$ contains no nonempty safe subset. Hence $`c\ge a+1`$ and this size is $`a+1`$. In specifying these coordinates successively at cost $`D`$ after their complement, the last one, say $`x`$, must have
```math
 H(x\mid V\setminus\{x\})>\log A,
```
or the count is at most $`n^cD^a A`$.

In contrast, for every safe $`c`$-set $`W`$, each $`y`$ in its complement $`Z`$ has $`H(y\mid V\setminus\{y\})\le\log A`$. Otherwise order $`Z`$ first with $`y`$ last, then $`W`$. The test targeting $`y`$ fails by monotonicity, and all tests into $`W`$ fail by safety. Consequently $`x\in W`$. Also $`Z`$ contains a nonempty safe subset, since otherwise specifying it after $`W`$ would again allow final cost $`A`$. Take a minimal nonempty safe $`L\subseteq Z`$ of size $`l`$. We have $`2\le l\le a+1\le c`$, with equality $`l=c`$ impossible since $`x\notin L`$.

On $`V\setminus(L\cup\{x\})`$ use the union-closed family of sets $`K`$ such that $`L\cup K`$ is safe. Every set of size $`t=\min(a+1,m-l)`$ contains a nonempty member. Otherwise specify all coordinates outside that set and $`L`$ freely, then its $`t`$ coordinates at cost $`D`$ each. A failure of safety on $`L\cup K`$ must come from $`K`$, since the conditioning for a member of $`L`$ has only weakened. Specify one member of $`L`$ freely. Its remaining coordinates can now be specified at cost $`D`$ by minimality, with final cost $`A`$. This contradicts $`|R|>n^cD^a A`$ since $`t+l-2\ge a`$. By the selection fact there is such a $`K`$ of size from $`c-l`$ to $`m-l`$. This gives either a safe $`m`$-set or a safe $`c`$-set missing $`x`$, both excluded under the supposition.

## Charging the failed second tests

Fix a safe $`m`$-set $`U`$ and write $`O=V\setminus U`$. Put $`O`$ first. For each $`y\in U`$, putting $`y`$ next defeats all tests from $`a`$, by safety. Obstruction therefore requires some $`z\in U\setminus\{y\}`$ with
```math
 H(z\mid O\cup\{y\})\le\log B.
```
Draw an arrow $`y\to z`$ for one such choice. Set
```math
 \alpha=\log A,\qquad \delta=\log(n/D),\qquad
 \beta=\log(n/B)=\alpha+\delta.
```
In an entropy calculation after $`O`$, traversing an arrow forward saves at least $`\beta`$ from the free cost $`\log n`$. Traversing it backwards saves at least $`\alpha`$. Indeed the conditional mutual information in either direction is
```math
 H(z\mid O)-H(z\mid O\cup\{y\})>\log D-\log B=\alpha.
```
Extra conditioning only helps these upper bounds on the entropy of a new coordinate.

In each weakly connected component of size $`v`$, start freely and follow one forward arrow, then add vertices one at a time along any edge from the visited set, ignoring its orientation. The saving is at least $`\beta+(v-2)\alpha`$. If $`\alpha\ge\delta`$ this is at least $`v\delta`$. The total saving is then at least $`m\delta`$, contradicting $`|R|>n^{r-s}D^s`$. The same contradiction need not be used when $`m=2`$: the second test alone gives $`|R|\le n^{r-1}B\le G`$.

Now let $`\alpha\lt\delta`$. If all components are pairs we save at least $`m\beta/2`$, giving the even term. Otherwise at least one component contains a directed path on three distinct vertices. Indeed every vertex has one outgoing edge and no loop, so the absence of such a path would force every arrow to be reciprocated. Start that component along this path, saving an additional $`\beta-\alpha=\delta`$. For $`k\ge1`$ components, the total saving is at least
```math
 k\beta+(m-2k)\alpha+\delta
 =m\alpha+k(\delta-\alpha)+\delta
 \ge(m-1)\alpha+2\delta.
```
This gives $`|R|\le n^{r-2}B^2/A^{m-3}`$. At $`m=3`$ this is already bounded by $`G`$. This proves the assertion.

## Checks

Run `python3 adjacent_entropy_check.py` from this directory with Python 3.10 or newer. The [checker](adjacent_entropy_check.py) tries all 16,739 loopless maps on two through six vertices. A subset recurrence maximizes the number of charged vertices plus the number charged forward, breaking ties by more forward charges. It checks that a map made of pairs gives one forward charge per pair. Otherwise it achieves a sum of at least $`m+1`$ with at least two forward charges, sufficient in both parameter ranges. The script also checks 6,615 numerical comparisons and 30 instances of strict improvement. These are regression tests for a written argument.
