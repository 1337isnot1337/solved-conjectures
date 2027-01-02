# Erdős matching for unions of thresholds on a chain

[ProofAtlas rank 319](https://www.proofatlas.ai/open-problems/#problem-erdos-matching-conjecture) · [Campaign](https://github.com/1337isnot1337/solved-conjectures/issues/2357) · [Exact checks](check_nested.py)

Let $`p\ge2`$, $`r\ge1`$ and $`n\ge pr`$. A test $`(m,t)`$ accepts an $`r`$-subset of $`[n]`$ when it contains at least $`t`$ points of $`[m]`$.

**Theorem.** Let $`\mathcal F`$ be the union of any number of tests. If it has no $`p`$ pairwise disjoint members, then

```math
|\mathcal F|\le
\max\left\{\binom{pr-1}r,\ \binom nr-\binom{n-p+1}r\right\}.
```

The two single tests $`(pr-1,r)`$ and $`(p-1,1)`$ attain the respective bounds. Only containment of the cores in a chain matters, since they can be relabeled as initial segments. There is no total-cost hypothesis as in the [arbitrary cover theorem](COVERS.md). The theorem also bounds every subfamily of such a union **if the union itself has no matching of size** $`p`$.

Equivalently this treats the nonbases of a Schubert matroid, with the order reversed if needed. Write a set in increasing order $`x_1,\ldots,x_r`$. Avoiding every test means $`x_t\ge m+1`$ for each pair $`(m,t)`$. Taking the smallest permitted coordinate at each step subject also to strict increase gives a single minimal avoiding set. An avoiding set exists since $`n\ge pr`$. Conversely the sets failing to dominate a given increasing sequence form a union of such tests.

## Enlarging the cores

After discarding redundant and empty tests, write the sizes as $`m_i`$ and the thresholds as $`t_i`$, both strictly increasing, with $`1\le t_i\le r`$. We may suppose the list nonempty. Process the tests in order, packing as many disjoint $`t_i`$-sets as possible into the unused portion of $`[m_i]`$. If these numbers are $`a_i`$ and $`S_i=\sum_{j\le i}a_jt_j`$, then

```math
S_i\le m_i\le S_i+t_i-1 .
```

We have $`\sum a_i\le p-1`$, since otherwise any $`p`$ packed sets extend to disjoint $`r`$-sets by $`n\ge pr`$. Raise the last $`a_i`$ to make the sum exactly $`p-1`$, updating the last $`S_i`$. Enlarge every core to $`S_i+t_i-1`$. These sizes are at most $`pr-1`$. Zero entries may be dropped since the first such test is empty if it has no predecessor, and otherwise its size exceeds the preceding size by just the difference in thresholds, so it implies the preceding test.

In fact no enlarged union of this form admits a matching of size $`p`$. Assign each member of a matching to one test it passes and write $`b_i`$ for the counts. Then $`\sum_{j\le i}b_jt_j\le S_i+t_i-1`$. If $`i`$ were the first index with $`\sum_{j\le i}(b_j-a_j)>0`$, summation by parts gives

```math
\sum_{j\le i}(b_j-a_j)t_j
= t_i\sum_{j\le i}(b_j-a_j)
-\sum_{j\lt i}(t_{j+1}-t_j)\sum_{\ell\le j}(b_\ell-a_\ell)
\ge t_i ,
```

a contradiction.

## Transferring units between the final two tests

Keep all earlier tests fixed. Let $`S`$ be their total packed size, $`t\lt k`$ the two last thresholds and $`c`$ the sum of their two counts. Vary these counts as $`a,c-a`$, $`0\le a\le c`$. Write

```math
A=S+(a+1)t-1,\qquad W=S+at+(c-a+1)k-1.
```

Let $`f(a)`$ count the sets accepted by the union. We will prove

```math
f(a)\le\max\{f(0),f(c)\}. \tag{1}
```

At either endpoint one test can be dropped. Repeating (1) leaves one test of size $`pt_i-1`$, to which the [single threshold comparison](ENDPOINTS.md) applies.

Let $`g_d(j)`$ count $`j`$-subsets of $`[d]`$ that fail all earlier tests, for $`d`$ past or at the last earlier core. As a function of $`j`$ this has positive support starting at zero, without gaps, and is log-concave. Indeed build the rows one element at a time, starting at the unit mass at zero. Each step replaces $`z_j`$ by $`z_j+z_{j-1}`$, followed at each earlier core by truncation at its threshold. Both operations preserve the properties. For addition, expand the log-concavity difference and use the old inequalities together with $`z_jz_{j-1}\ge z_{j-2}z_{j+1}`$.

For $`d\le e`$ beyond the earlier constraints and $`l\ge j`$ in the support at $`d`$,

```math
\frac{g_{d+1}(l)}{g_d(l)}
=1+\frac{g_d(l-1)}{g_d(l)}
\ \ge\ 1+\frac{g_e(j-1)}{g_e(j)}
=\frac{g_{e+1}(j)}{g_e(j)} . \tag{2}
```

The adjacent ratio increases with the index by log-concavity and decreases when another free vertex is added, by the same inequality after cross multiplication. Use zero at negative indices. Here $`g_A(t-1)>0`$ since taking the last $`t-1`$ elements of $`[A]`$ meets each earlier core in at most its threshold minus one.

For $`0\le a\lt c`$ increase $`A`$ by $`t`$ first, then decrease $`W`$ by $`k-t`$. Put $`B=W-A`$, $`C=n-W`$. The counts gained and lost in these two operations are respectively

```math
\begin{aligned}
G(a)&=\sum_{x=0}^{t-1}\sum_{i=0}^{k-t-1}
g_{A+x}(t-1)\binom{B-x-1}i\binom C{r-t-i},
\\ L(a)&=\sum_{h=0}^{k-t-1}\sum_{j=0}^{t-1}
g_{A+t}(j)\binom{B-t-h-1}{k-1-j}\binom{C+h}{r-k}.
\end{aligned}
```

Indeed for a gain the $`t`$-th selected vertex is $`A+x+1`$ and there are $`i`$ further selections up to $`W`$. For a loss the $`k`$-th is $`W-h`$ and exactly $`j`$ selections are in $`[A+t]`$. Both counts exclude acceptance at any earlier core. We have $`B\ge 2k-t`$ and $`C\ge p(r-k)+1`$ in this range. In particular $`L(a)>0`$ by taking $`j=t-1`$ and $`h=0`$.

Compare **any** summand of $`G(a)`$ to **any** summand of $`L(a)`$ as $`a`$ increases by one within $`[0,c-1]`$. Their ratio is nondecreasing, understood by cross multiplication.

* The ratio of the first factors is nondecreasing by applying (2) for each of the $`t`$ new vertices.
* For the second factors, $`B`$ decreases by $`k`$. The numerator has larger top index and smaller bottom index. At each decrement it therefore retains at least as large a fraction, since $`\binom{b-1}u/\binom bu=1-u/b`$ when the original term is positive. If the denominator factor vanishes it stays zero.
* For the third factors, $`C`$ increases by $`k-t`$. The numerator has smaller or equal top index and larger bottom index. At each increment it grows by at least as large a factor, using $`\binom{b+1}u/\binom bu=(b+1)/(b+1-u)`$. An initially zero numerator satisfies the cross product inequality automatically.

Summing the cross product comparisons proves $`G(a+1)L(a)\ge G(a)L(a+1)`$. Thus $`G(a)/L(a)`$ is nondecreasing. Since $`f(a+1)-f(a)=G(a)-L(a)`$, the differences can only change sign from negative to positive. This proves (1) and the theorem.

## Consequences and limits

**Two arbitrary cores.** The same conclusion holds for the union of two tests even without nesting. Let their cores be $`U,V`$, thresholds $`t\le k`$ and individual costs $`a=\lfloor |U|/t\rfloor`$, $`b=\lfloor |V|/k\rfloor`$. The [cover theorem](COVERS.md) handles $`a+b\lt p`$. Otherwise $`a,b\lt p`$, and

```math
|U\cup V|\lt at+(p-a)k .
```

Indeed if this fails, first choose $`at`$ elements from $`U`$ favoring those outside $`V`$. At least $`(p-a)k`$ remain in $`V`$, giving disjoint blocks that extend to a matching. Enlarge $`V`$ to $`U\cup V`$. The resulting union still avoids such a matching since at most $`a`$ members can be assigned to the cheaper test and the displayed inequality precludes the required total consumption. Apply the chain theorem.

**Separation.** On nine vertices take the triples meeting $`[3]`$ at least twice together with all triples in $`[7]`$. The counts $`(1,1)`$ give exactly this union. No single test of cost two covers it. A one-point threshold needs at least five core points just to meet all triples in $`[7]`$, a two-point threshold needs six, and a three-point threshold would need all nine vertices. Two cost-one tests cannot cover it either. Each contains at most 15 of the 35 triples in $`[7]`$, by checking thresholds one, two and three.

The [six-vertex intersecting example](COVERS.md#scope-and-checks) admits no matching-free chain cover. Indeed for $`p=2`$ the enlargement above reduces any such cover to a single test of cost one. Thus even shifted families need more than this argument.

## Audit

This is partial for [Erdős 1965, equation (9)](https://users.renyi.hu/~p_erdos/1965-01.pdf#page=3). See the [source and prior-work screen](ENDPOINTS.md#audit-and-scope-14-december-2026) and [campaign follow-up](https://github.com/1337isnot1337/solved-conjectures/issues/2357#issuecomment-7717922156). Additional searches for Schubert matroid nonbases, principal filters, nested thresholds and unions of Frankl families did not locate this theorem or the unrestricted resolution. The search is bounded and does not establish priority.

Run `python3 -I -B -O results/erdos-matching-matroid-bases/check_nested.py`. The finite checks compare direct counts with the transfer identity and test its monotonicity, the sharp bound and the two-core reduction. The proof above is independent of computation.

OpenAI Codex under Cinna Davis’s direction, 14 December 2026. Author checks and an [internal review by a second Codex worker](https://github.com/1337isnot1337/solved-conjectures/pull/2470#issuecomment-7718646157). No external refereeing. The [Lean formalization](FORMALIZATION.md) covers these theorems.
