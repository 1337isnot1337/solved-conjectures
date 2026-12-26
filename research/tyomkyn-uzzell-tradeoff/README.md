# Tyomkyn–Uzzell’s question on the number of vertices with twins

**Partial result.** We determine the integer minimum for triangle-free graphs and the asymptotic proportion for every fixed forbidden clique size. The general integer minimum is open.

**Verification.** The integer formulas are written proofs with finite checks. Lean verifies the [representative lemma](TwinRepresentatives.lean) used in the [two-active-part argument](DOUBLE.md) and [many-part estimates](MULTI.md), as well as [four finite inequalities and equality conditions](STAR.md#lean-verification-of-the-finite-inequalities) for words and recipient maps. See [sources, scope and review](REVIEW.md).

[Tyomkyn and Uzzell, Question 5.3, p. 22](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i3p9/pdf#page=22) asks about equal open neighborhoods in maximal $`K_{r+1}`$-free graphs on $`n`$ vertices with at least $`t_r(n)-cn\log_2 n`$ edges. Here $`t_r(n)`$ is the balanced Turán edge count. We write $`T_r(n,c)`$ for the minimum number of vertices with a twin and $`S=n-T_r(n,c)`$ for the largest number without a twin. The preprint calls this [Question 3.14](https://arxiv.org/pdf/1409.8665v1#page=11).

## What the estimates determine

Take $`r`$ and $`0\le c\le c_r`$ fixed as $`n`$ tends to infinity, using the [sharp threshold coefficients](https://github.com/1337isnot1337/solved-conjectures/blob/f88295be75745c75d8817dff9e40e5f7991a7632/research/tyomkyn-uzzell-twins/PROOF.md).

* **Two parts.** The [first](EXACT.md), [middle](HALF.md) and [last](LAST.md) formulas together with the [endpoints](TWO.md) give the integer minimum for every fixed $`0\le c\le1`$ and all sufficiently large orders. $`S/n`$ tends to $`\lfloor2c\rfloor/2`$. The [quantitative theorem](TWO.md) gives the smaller scales as well. Below a half the order of $`S`$ is $`n^{2c}`$ for positive $`c`$. Whether both sides can use the available binary choices changes at a quarter. Above a half, the surplus over $`n/2`$ comes first from changing the part sizes and then, past three quarters, from a second growing family of choices. The proof includes the narrow range where the cost of just one more binary coordinate is decisive.
* **Three parts.** [The inverse of a piecewise linear function](THREE.md) gives $`S/n`$ to error $`O_c(1/\log n)`$. Its two jumps occur at $`2c_3/3`$ and $`c_3`$. At a jump the larger value is possible. The first two parts can split the work of distinguishing vertices, with three choices on one side of a triangle and two on the other.
* **Four or more parts.** For $`\alpha=c/c_r>0`$ one has $`T_r(n,c)=(1-\alpha)n+\Theta_{r,c}(n/\log n)`$. The [second-term theorem](HIGH.md) gives the exact lower limit of the normalized correction and proves that it fluctuates. It uses a structural fact about near equality. A positive fraction of distinct neighborhoods in a part requires a vertex that occurs in profiles of that part and almost never in other parts. Near the orders attaining the lower limit, the [transition theorem](WINDOW.md) determines how the next family of choices begins. When one part is active, the [cycle construction](CYCLE.md) gives the integer minimum on intervals of positive relative width in every such rank. The [two-active-part formula](DOUBLE.md) does the same for $`1/r\lt\alpha\le2/r`$ near powers of $`r-1`$. In this range sharing coordinates between the two parts saves exponentially many edges in the number of coordinates. At the upper endpoint a [test for one more single vertex](ENDPOINT.md) compares the remaining budget with the cost of making a part smaller.

**Endpoint.** At $`c=c_r`$ the minimum is zero at ranks two and three, and of order $`n/\log n`$ at every higher fixed rank. This decides whether the supremum in Problem 5.1 is attained. At $`c=0`$ the Turán equality case gives $`T_r(n,0)=n`$ for large $`n`$.

## Exact intervals for every fixed coefficient in rank four

For $`0\lt\alpha=c\log_2 3\le1`$ set $`k=\lceil4\alpha\rceil`$. There is a constant $`\xi\gt0`$ depending on $`\alpha`$ such that the following formula holds for every sufficiently large order with $`3^{m-\xi}\le\alpha n/k\le 3^m`$ for an integer $`m`$. Set $`B=\lfloor\alpha n\log_3 n\rfloor-t_4(n)+t_4(n-k)`$. Then

```math
 S=k+\left\lfloor\frac{B+G_k(m)}{m-1}\right\rfloor
       +(k-1)\mathbf1_{\{\alpha=k/4\}}.
```

| Active parts | $`G_k(m)`$ | Structure |
| --- | --- | --- |
| [1](CYCLE.md) | $`3m+3\binom m2`$ | A directed cycle on the three other labels |
| [2](DOUBLE.md) | $`m(m-1)+7m+2\cdot 2^m+1`$ | Two parts share marks |
| [3](TRIPLE.md) | $`m(m-1)+14m+3\cdot 2^m+3`$ | One part receives users from two pivots |
| [4](PAIRS.md) | $`2m(m-1)+14m+4\cdot 2^m+6`$ | Two mutual pairs |

This table combines the four linked formulas by moving the counts of marked vertices inside the floor. The [count of marks](RANKFOUR.md) explains why the last two rows require different configurations. Each interval has positive relative width. The [capacity tests](RANKFOUR.md#interior-coefficients-above-powers) also cover some orders above powers for interior coefficients with three or four active parts. For four active parts a [finite test](FOURCAP.md) reaches $`H\le4\cdot3^m+12`$ under its stated size hypothesis, including $`\alpha=1`$. The test compares the cost of changing part sizes with the cost of giving up some users to leave additional single nonusers. For three active parts a [separate test](THREECAP.md) reaches $`Q=3\cdot3^m+m+\binom m2`$ and locates the [first loss above that capacity](THREECAP.md#5-the-first-loss-beyond-capacity). The general integer minimum between intervals remains open.

For fixed $`r\ge5`$ and $`2/r\lt\alpha=c\log_2(r-1)\le1`$ with $`k=\lceil r\alpha\rceil`$, the [first](MULTI.md), [second](STAR.md) and [third](NEXT.md) savings give three terms beyond the basic budget calculation near powers of $`r-1`$. Here the maximum saving requires all but one pivot to send their principal additional users to the same part. The third term accounts for additional vertices that share a word but omit different edges. At rank five this leaves an error of order $`O(m)`$ in the count near powers of four.

## Proofs, scope and checks

1. [Core and conditioning](CORE.md) explains how the [earlier threshold proof](https://github.com/1337isnot1337/solved-conjectures/tree/f88295be75745c75d8817dff9e40e5f7991a7632/research/tyomkyn-uzzell-twins) applies after conditioning on any set of outside coordinates. It uses the large-core theorem of [Popielarz, Sahasrabudhe and Snyder](https://arxiv.org/pdf/1608.04675v3#page=2).
2. [Two parts](TWO.md) and [binary examples](BINARY.md) give the estimates in the triangle-free case. The [integer count](EXACT.md) then uses an inequality for intersecting pairs of profiles and the number of maximum independent sets. The [next range](HALF.md) uses a large twin class to reduce the calculation to matching and star constructions and one saturated family of binary words. The [final interval](LAST.md) requires two auxiliary graphs, one for each growing family of binary choices. When one family reaches capacity, the price of extra words includes a logarithm dictated by saturation. The triangle-free arguments are self-contained apart from elementary standard results.
3. [Three parts](THREE.md) counts minimal covers while keeping track of how much a repeated neighborhood must cost. [Four or more](HIGH.md) identifies necessary outside vertices from the slack in the simultaneous cover bound. [Constructions](EXAMPLES.md) supplies the matching examples in both ranges.

The [threshold audit](https://github.com/1337isnot1337/solved-conjectures/blob/f88295be75745c75d8817dff9e40e5f7991a7632/research/tyomkyn-uzzell-twins/REVIEW.md) records the source versions, the earlier project's contributions at two and three parts, the citation and registry screens and their limits. The same search covered the number of vertices with twins. The follow-up is [issue 1659](https://github.com/1337isnot1337/solved-conjectures/issues/1659). The search found no prior solution of this question. These are self-checked arguments from [Cinna Davis's project](https://itsdavis.com/) with OpenAI Codex. That earlier work had no independent review or Lean verification.

Run `python3 check_counts.py` and `python3 check_examples.py` from this directory with assertions enabled. All six original scripts use the standard library. The clique routine here was compared against direct clique numbers for all 32,768 induced subsets of all five-vertex graphs. On December 12, 2026 on homelab the [counting tests](check_counts.py) checked all 6,212 antichains of pairs and triples on five vertices and the maximum-independent-set estimate on all 32,768 labeled six-vertex graphs, including 1,308 equalities. Rational arithmetic checked the strict rank-four estimates and the costs and capacities at both rank-three jumps.

The [graph tests](check_examples.py) checked 23 examples at ranks two through five. These include five star sizes, four two-sided binary choices, three disjointness graphs, all six rows of the jump tables and five examples with optional coordinates. They check the set of single vertices, absence of forbidden cliques and blocking of missing edges incident to the core, then greedily saturate the outside and check all missing edges. The proofs supply the general bounds.

The additional [integer checker](check_exact.py), run as `python3 check_exact.py`, evaluates the block formula and checks the intersection inequality for all 2,449,868 applicable ordered pairs of families on four coordinates. It also tested 697 pairs of profile supports on three coordinates, 102 constructed graphs for the first candidate, and the switch to the second candidate. These are finite checks of the proof components. The formula is asymptotically qualified and can fail at small orders.

The [middle range checker](check_middle.py) runs with `python3 check_middle.py`. It checked the bound on possible singles in 2,554 labeled six-vertex auxiliary graphs above the stated maximum-set density cutoff. It compared the candidate evaluator against direct enumeration at 23 orders and three coefficients, and checked the 69 resulting graphs for saturation and single counts. These tests do not establish optimality at small orders.

The [last interval checker](check_last.py) runs with `python3 check_last.py`. Its `best(n, m, budget)` evaluates the candidates with integer arithmetic. It passed 165,915 comparisons for the neighborhood shortfall bound, 24 tests of the two-star construction and 96 comparisons with direct maximization of the candidates. In 66 of those 96 cases the graph test also applied, including 11 with extra words. The other 30 inputs were too small for the second alphabet to fit in the construction. The formula does not apply uniformly at small orders.

The [transition checker](check_window.py), run as `python3 check_window.py`, tests the extra constructions at ranks four through six. It checked 371,330 ordered word and coordinate comparisons, 24 graphs with the cycle construction and 72 graphs with secondary users, including both additional smaller cliques and shared cliques. As with the other graph tests these are checks of the constructions and arithmetic, without a claim of optimality on small inputs.

For the two-active-part extension, [the checks](DOUBLE.md#verification-and-scope) give the graph and coordinate tests and the Lean replay command. The proof uses the earlier written [rigidity lemma](WINDOW.md#1-rigidity-of-the-main-choices).

For the many-part estimates, run the following additional checks in this directory. They test the constructions, the possible choices of recipients and the accounting of missing edges. The proofs establish the large-order claims.

```sh
python3 -I -B check_multi.py
python3 -I -B check_star.py
python3 -I -B check_rank4.py
python3 -I -B check_triple.py
python3 -I -B check_pairs.py
python3 -I -B check_fourcap.py
python3 -I -B check_threecap.py
python3 -I -B check_next.py
```

The integer minima for general coefficients in ranks three and higher remain open here. At ranks four and higher even identifying the upper limit of the normalized second term remains a separate task.
