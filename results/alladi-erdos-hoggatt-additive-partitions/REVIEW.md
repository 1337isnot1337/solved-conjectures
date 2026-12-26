# Review of the criterion for unique additive partitions

OpenAI Codex and Cinna Davis · 26 December 2026

## The two questions on page 211

K. Alladi, P. Erdős and V. E. Hoggatt Jr., *On additive partitions of integers*, Discrete Mathematics **22** (1978), 201–211, <https://doi.org/10.1016/0012-365X(78)90053-5>. The graph in Definition 3.1 and Proposition 3.2 uses positive integers and distinct summands, <https://users.renyi.hu/~p_erdos/1978-16.pdf#page=5>. Under Definition 3.5 the maximality test applies to $`S\cup\{1,2\}`$, so $`S`$ itself may omit either harmless sum, <https://users.renyi.hu/~p_erdos/1978-16.pdf#page=7>.

The last paragraph of Section 5 asks first whether saturation forces uniqueness and then, if it does not, for conditions that characterize uniqueness among saturated sets, <https://users.renyi.hu/~p_erdos/1978-16.pdf#page=11>. Theorem 1 answers the second question for two unordered classes. The earlier questions in the section about more colors and more summands are separate.

R. J. Evans, *On additive partitions of sets of positive integers*, Discrete Mathematics **36** (1981), 239–245, <https://doi.org/10.1016/S0012-365X(81)80020-9>, settled the first question. He starts with

```math
W=\{1,2,3,4\}\cup\{4+2^n:n\ge2\},
```

obtains two partitions, and forms the saturated set $`V`$ by adjoining all sums avoided by both. See <https://mathweb.ucsd.edu/~revans/Additive.pdf#page=6> and <https://mathweb.ucsd.edu/~revans/Additive.pdf#page=7>.

As a check, the closed lengths for $`W`$ are $`0,1,2,3,7,11,19,35,\ldots`$. Consecutive tail lengths $`3+2^n,3+2^{n+1}`$ reflect to 3. Nonconsecutive tail lengths never overlap, and the initial pair 2, 3 gives 1. The component minima are 1 and 4, giving two partitions as expected. For the small odd sums 5 and 7 in Evans's final argument, the expression $`m-8`$ is negative. Directly, 2 and 3 both have color opposite to 1, and 1 and 6 both have color opposite to 2. Thus $`2+3`$ and $`1+6`$ cover these cases in both partitions.

## What follows from the earlier results?

T. Y. Chow and C. D. Long, *Additive partitions and continued fractions*, Ramanujan Journal **3** (1999), 55–72, <https://doi.org/10.1023/A:1009813309003>, give the count $`2^{k-1}`$ for an avoidable set with a finite number $`k`$ of components. Their connectivity criterion already answers the conditional question in graph terms. A saturated set gives uniqueness exactly when its graph is connected. Their Theorem 4 constructs saturated examples for every finite $`k\ge3`$, <https://timothychow.net/add.pdf#page=14>. Their proofs use doubling and analyze the resulting components, <https://timothychow.net/add.pdf#page=15> and <https://timothychow.net/add.pdf#page=16>. After these results, on p. 71 they ask for general characterizations of avoidable, uniquely avoidable and saturated sets, including saturation with a specified number of components, <https://timothychow.net/add.pdf#page=17>.

D. J. Grabiner, *Continued fractions and unique additive partitions*, <https://arxiv.org/pdf/math/9704220#page=6>, already composes two reflections to obtain a translation. Theorem 6 gives a sufficient condition for connectivity. Theorems 7 and 8 treat continued-fraction families. The proof of Theorem 7 uses free choices when all later gaps are large. A single large gap in an arbitrary list can lose those choices when later sums arrive.

**The unsigned criterion can be deduced from classical word results.** The additive-partition results just cited leave the component count to be determined for an arbitrary input. Once one encodes *component labels* by prescribed palindromic prefixes, Fischler's overlap lemma and the elementary extension argument in Theorem 2 give the criterion. The period results below give a second deduction. We found no statement of this arithmetic test for the final 1978 question in the sources checked.

The contribution here is to close the prescribed lengths before counting, prove that each remaining gap contributes exactly its indicated component minima even for an infinite input, and use this to answer the conditional question. Theorem 3 separately propagates color differences with a zero at every fixed midpoint. The overlap identity, finite period algorithms and the conversion from components to partitions all have earlier sources.

## From periods to the gap formula

S. Fischler, *Palindromic prefixes and episturmian words*, Journal of Combinatorial Theory A **113** (2006), 1281–1304, <https://doi.org/10.1016/j.jcta.2005.12.001>, gives exactly the implication from $`a,b`$ to $`2a-b`$ in Lemma 5.2 and Remark 5.3 with equal shorter lengths, <https://arxiv.org/pdf/math/0501420#page=13> and <https://arxiv.org/pdf/math/0501420#page=14>. Theorem 4.14 and Proposition 6.1 concern the sequence of actual palindromic prefixes with a bound of $`2a+1`$ on the next length, throughout or eventually, <https://arxiv.org/pdf/math/0501420#page=12> and <https://arxiv.org/pdf/math/0501420#page=17>. A prescribed list may omit actual prefixes and have arbitrarily large gaps. At $`2a+1`$ the central position already gives a new choice.

Even closing the list need not give every forced palindromic prefix. For example, $`0,1,2,4,8,\ldots`$ is closed. Each doubling copies the preceding palindrome, so every permissible label word is constant. Length 3 is forced although it never enters the list.

Here is the deduction using finite periods. Fix $`b\in T`$, $`b\gt1`$, and impose the closed lengths through $`b`$. In a palindrome of length $`b`$, a prefix of length $`t\lt b`$ is palindromic precisely when it equals the suffix of length $`t`$, or equivalently when $`b-t`$ is a period. In these coordinates the reflection rule is the forward propagation of periods of L. J. Guibas and A. M. Odlyzko, *Periods in strings*, <https://doi.org/10.1016/0097-3165(81)90038-8>. Indeed $`p=b-v`$, $`q=b-u`$ with $`u\lt v`$ give $`2q-p=b-(2u-v)`$. See also E. Rivals, Definition 2, <https://arxiv.org/pdf/2410.12077#page=4>.

The period graph joins positions at each prescribed distance. Label its components by distinct letters. Reversal permutes these components because it preserves distance. Identifying each letter with its reverse partner imposes the full palindrome of length $`b`$ and gives exactly the required labels. In fact, period $`b-1`$ joins 1 to $`b`$, so reversal fixes the component of 1. It follows that the quotient has just one component exactly when the period graph itself is connected. The finite word construction and reversal symmetry are in R. Tijdeman and L. Q. Zamboni, *Fine and Wilf words for any periods II*, Theorem 1, <https://doi.org/10.1016/j.tcs.2009.02.004> and <https://math.leidenuniv.nl/reports/files/2007-27.pdf#page=4>.

Let $`a`$ precede $`b`$ in $`T`$. The shortest positive period prescribed is $`m=b-a`$. Š. Holub, *On an algorithm for multiperiodic words*, Lemmas 1–2 and Corollary 1, <https://arxiv.org/pdf/1212.6609#page=2> and <https://arxiv.org/pdf/1212.6609#page=3>, gives the reduction to the first $`b-m=a`$ positions. Their period equivalence is obtained by retaining $`m`$ and subtracting $`m`$ from each larger period. These differences are exactly $`a-t`$ for the shorter required lengths $`t\lt a`$. The retained $`m`$ is vacuous if $`m\ge a`$, and otherwise is already present because $`a-m=2a-b\in T`$.

For $`1\le i\le a`$ the reverse position $`b+1-i`$ is at distance $`m`$ from $`a+1-i`$. Thus identifying reverse partners induces precisely reversal on the shorter prefix. The last $`a`$ positions are copies of the first $`a`$. When $`b\gt2a`$ the intervening $`b-2a`$ positions are isolated in the period graph and reversal pairs them from the ends inward. Their new minima are exactly $`a\lt i\le\lceil b/2\rceil`$.

This proves that restrictions to shorter closed prefixes keep their full equivalence relation. Each derived reflection preserves the original components by the three steps in Theorem 3, ignoring colors. Conversely every original edge occurs in some closed prefix. Every path is finite, so taking the union over $`b\in T`$ preserves precisely the minima just counted. The order of operations matters here. A small derived length may use original sums much larger than the prefix under study.

## An independent check by descent

For $`t\in T`$ put $`R_t(i)=t+1-i`$ on $`1\le i\le t`$. A decreasing move from $`n`$ exists exactly when some $`t\in T`$ lies in $`[n,2n-2]`$. Thus between consecutive lengths $`a\lt b`$ the positions $`a\lt n\le b`$ with no decreasing move are precisely those with $`n\le\lceil b/2\rceil`$. To certify that the first $`N`$ vertices lie in one component, it suffices to exhibit a finite derivation of one such $`t`$ for each $`2\le n\le N`$. These certificates may use different input sums as $`N`$ grows.

Each sequence of decreasing moves terminates. We can check directly that all choices from $`n`$ reach the same terminal vertex, and in the absence of profile conflicts have the same total color difference. In the argument for components alone set all signs to zero. For colors use the unique profiles of Theorem 3.

Induct on $`n`$. If two first moves use $`n\le a\lt b\le 2n-2`$, put

```math
x=a+1-n,\qquad y=b+1-n,\qquad z=n+a-b,\qquad r=2a-b.
```

Then $`r\in T`$, and $`x,y,z`$ are positive and smaller than $`n`$. Since $`x+z=r+1`$ and $`y+z=a+1`$, the path $`x,z,y`$ stays below $`n`$. For any reflection between smaller vertices the larger one can descend to the smaller, so induction gives the same terminal vertex and the prescribed difference. At equal vertices the difference is zero. Write $`\delta`$ for the total difference to the terminal vertex. Formula (1) at $`x`$ gives

```math
\delta(x)\oplus\delta(y)
=h_r(x)\oplus h_a(y)=h_a(n)\oplus h_b(n).
```

This proves independence of both choices. Every original edge preserves the terminal vertex, and each descent stays in the original component. The terminal vertex is therefore its minimum. Assigning a bit to each minimum and adding $`\delta(n)`$ modulo two to the bit of the minimum reached from $`n`$ realizes every required difference.

## Checks on the color constraints

Take $`S=\{5,6\}`$. Positions 1 and 2 have a common neighbor 4, so they must have the same color. The lengths 4 and 5 force 3, and 3 and 4 force 2. At length 2 the derived profile has $`h_2(1)=0`$. Treating this reflected length as a new forbidden sum 3 would impose the opposite condition and create a triangle. The set itself is avoidable, with colors $`00111`$ on the first five positions. Thus the arithmetic closure used for counting cannot simply enlarge the forbidden set in the existence test.

For $`S=\{6,10\}`$ color $`1,2,3,6`$ zero and $`4,5,7,8,9`$ one, with the rest arbitrary. This avoids both sums. All old edges preserve parity, so every pair summing to 7 crosses components. Adjoining all these pairs still makes avoidance impossible. The cycle $`6,1,5,2,4,6`$ has sums $`7,6,7,6,10`$. Looking only for an obstruction inside one old component would miss it.

## Scope of the review

Finite inputs already admit polynomial-time tests by I. Agol, J. Hass and W. Thurston, *The computational complexity of knot genus and spanning area*, Theorem 12, <https://arxiv.org/pdf/math/0205057#page=14>. Through the largest length $`N`$, each sum gives one reversed interval pairing of its distinct pairs. The orbits are the components. To test bipartiteness use two copies of the interval, pairing $`i`$ in the first to $`s-i`$ in the second for $`1\le i\lt s`$, omitting the midpoint. Each component lifts to two components if bipartite and one otherwise, since an odd closed walk changes sheets. Thus the lifted count doubles exactly in the bipartite case. We claim no new complexity bound.

The literature review on 26 December 2026 covered additive partitions, saturated and uniquely avoidable sets, continued fractions, palindromic prefixes, prescribed periods and interval orbits. Citation searches included the original paper, Chow and Long, and Grabiner. Some related papers were screened by title and abstract. The search cannot exclude an earlier equivalent formulation. Separate OpenAI Codex reviews checked the underlying proofs and source comparisons. These are internal checks. A later [Lean formalization](FORMALIZATION.md) checks the theorems. There has been no external refereeing.
