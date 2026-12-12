# How many vertices must have twins?

**Research result with proofs and finite checks. The exact general minimum is open.**

[Tyomkyn and Uzzell, Question 5.3, p. 22](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i3p9/pdf#page=22) asks about equal open neighborhoods in maximal $`K_{r+1}`$-free graphs on $`n`$ vertices with at least $`t_r(n)-cn\log_2 n`$ edges. Here $`t_r(n)`$ is the balanced Turán edge count. We write $`T_r(n,c)`$ for the minimum number of vertices with a twin and $`S=n-T_r(n,c)`$ for the largest number without a twin. The preprint calls this [Question 3.14](https://arxiv.org/pdf/1409.8665v1#page=11).

## What the estimates determine

Take $`r`$ and $`0\le c\le c_r`$ fixed as $`n`$ tends to infinity, using the [sharp threshold coefficients](../tyomkyn-uzzell-twins/PROOF.md).

* **Two parts.** The [first exact formula](EXACT.md) and the [middle range formula](HALF.md) give the minimum for every fixed $`0\lt c\le3/4`$ and all sufficiently large orders. $`S/n`$ tends to $`\lfloor2c\rfloor/2`$. The [quantitative theorem](TWO.md) gives the smaller scales as well. Below a half the order of $`S`$ is $`n^{2c}`$ for positive $`c`$. Whether both sides can use the available binary choices changes at a quarter. Above a half, the surplus over $`n/2`$ comes first from changing the part sizes and then, past three quarters, from a second growing family of choices. The proof includes the narrow range where the cost of just one more binary coordinate is decisive.
* **Three parts.** [The inverse of a piecewise linear function](THREE.md) gives $`S/n`$ to error $`O_c(1/\log n)`$. Its two jumps occur at $`2c_3/3`$ and $`c_3`$. At a jump the larger value is possible. The first two parts can split the work of distinguishing vertices, with three choices on one side of a triangle and two on the other.
* **Four or more parts.** For $`\alpha=c/c_r>0`$ one has $`T_r(n,c)=(1-\alpha)n+\Theta_{r,c}(n/\log n)`$. The [second-term theorem](HIGH.md) gives the exact lower limit of the normalized correction and proves that it fluctuates. It uses a structural fact about near equality. A positive fraction of distinct neighborhoods in a part requires a vertex that occurs in profiles of that part and almost never in other parts.

**Endpoint.** At $`c=c_r`$ the minimum is zero at ranks two and three, and of order $`n/\log n`$ at every higher fixed rank. This decides whether the supremum in Problem 5.1 is attained. At $`c=0`$ the Turán equality case gives $`T_r(n,0)=n`$ for large $`n`$.

## Proofs, scope and checks

1. [Core and conditioning](CORE.md) explains how the [earlier threshold proof](../tyomkyn-uzzell-twins/) applies after conditioning on any set of outside coordinates. It uses the large-core theorem of [Popielarz, Sahasrabudhe and Snyder](https://arxiv.org/pdf/1608.04675v3#page=2).
2. [Two parts](TWO.md) and [binary examples](BINARY.md) give the estimates in the triangle-free case. The [integer count](EXACT.md) then uses an inequality for intersecting pairs of profiles and the number of maximum independent sets. The [next range](HALF.md) uses a large twin class to reduce the calculation to matching and star constructions and one saturated family of binary words. This argument is self-contained apart from elementary standard results.
3. [Three parts](THREE.md) counts minimal covers while keeping track of how much a repeated neighborhood must cost. [Four or more](HIGH.md) identifies necessary outside vertices from the slack in the simultaneous cover bound. [Constructions](EXAMPLES.md) supplies the matching examples in both ranges.

The [threshold audit](../tyomkyn-uzzell-twins/REVIEW.md) records the source versions, the earlier project's contributions at two and three parts, the citation and registry screens and their limits. The same search covered the number of vertices with twins. The follow-up is [issue 1659](https://github.com/1337isnot1337/solved-conjectures/issues/1659). The search found no prior solution of this question. These are self-checked arguments from [Cinna Davis's project](https://itsdavis.com/) with OpenAI Codex. No independent review or Lean verification.

Run `python3 check_counts.py` and `python3 check_examples.py` from this directory with assertions enabled, keeping the [threshold checker](../tyomkyn-uzzell-twins/check_twins.py) in its sibling directory. Both scripts use the standard library. On December 12, 2026 on homelab the [counting tests](check_counts.py) checked all 6,212 antichains of pairs and triples on five vertices and the maximum-independent-set estimate on all 32,768 labeled six-vertex graphs, including 1,308 equalities. Rational arithmetic checked the strict rank-four estimates and the costs and capacities at both rank-three jumps.

The [graph tests](check_examples.py) checked 23 examples at ranks two through five. These include five star sizes, four two-sided binary choices, three disjointness graphs, all six rows of the jump tables and five examples with optional coordinates. They check the set of single vertices, absence of forbidden cliques and blocking of missing edges incident to the core, then greedily saturate the outside and check all missing edges. The proofs supply the general bounds.

The additional [integer checker](check_exact.py), run as `python3 check_exact.py`, evaluates the block formula and checks the intersection inequality for all 2,449,868 applicable ordered pairs of families on four coordinates. It also tested 697 pairs of profile supports on three coordinates, 102 constructed graphs for the first candidate, and the switch to the second candidate. These are finite checks of the proof components. The formula is asymptotically qualified and can fail at small orders.

The [middle range checker](check_middle.py) runs with `python3 check_middle.py`. It checked the bound on possible singles in 2,554 labeled six-vertex auxiliary graphs above the stated maximum-set density cutoff. It compared the candidate evaluator against direct enumeration at 23 orders and three coefficients, and checked the 69 resulting graphs for saturation and single counts. These tests do not establish optimality at small orders.

For $`r=2`$ and $`3/4<c<1`$, the general integer minimum is still unresolved here. In the higher ranks even identifying the upper limit of the normalized second term remains a separate task.
