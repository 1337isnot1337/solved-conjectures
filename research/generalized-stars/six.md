# A sharp product formula in uniformity six

**Computer-assisted partial answer to [Bucić, Draganić, Sudakov and Tran, Question 6.4](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=28).** This extends the [four- and five-uniform estimates](small.md) to every prescribed list of five branching degrees, including degree-one levels and degrees varying with the number of vertices. The [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1893) concerns arbitrary uniformity.

## Theorem

Use the [generalized star and Turán number](README.md) from the question. If all degrees are one, a single edge is forbidden and the answer is zero. Otherwise let $`F`$ be [formula (1)](small.md) evaluated at $`r=6`$. Start with $`F`$ and take the maximum with each applicable row below. Denote the answer by $`M`$, capped at $`n^6`$.

| Required splits | Additional term |
| --- | --- |
| $`d_2,d_3\gt 1`$ | $`n^4\min(d_2,d_3)^2`$ |
| $`d_3\gt 1`$ and $`d_1d_2\gt 1`$ | $`n^3(d_1d_2d_3)d_3^2`$ |
| $`d_2,d_3,d_4\gt 1`$ | $`n^3 U V d_3`$, with $`U=d_2d_3\min(d_1,d_4)`$ and $`V=\min(U,d_3d_4)`$ |

Then uniformly over the degrees,
```math
 \mathop{\mathrm{ex}}(n,St_6(d_1,d_2,d_3,d_4,d_5))\asymp M.
```

The constants are absolute. The proof uses the [conditional support reduction](reduction.md) from [PR 1920](https://github.com/1337isnot1337/solved-conjectures/pull/1920). It suffices to determine the largest size of an obstructing relation $`R\subseteq[n]^6`$ up to such constants. For each ordering, some position $`j`$ must have at most $`D_{ij}=\prod_{k=i}^{j-1}d_k`$ possible values given the first $`i`$ positions, for some $`i\lt j`$ with $`d_i\gt 1`$. The bound must hold for every value of that prefix. If $`\prod_i d_i\ge n`$, the full relation works by testing the last position from the first split and $`F=n^6`$. Assume below that $`\prod_i d_i\lt n`$.

## Three constructions

The [December 12 research archive](https://github.com/1337isnot1337/solved-conjectures/blob/414f508ce259524957876fbee6b8f4e97c178e1a/research/c2-03-archive/NEXT.txt) proposed these three designs as leads, including the revised four-coordinate parameters in [extra3.py](https://github.com/1337isnot1337/solved-conjectures/blob/414f508ce259524957876fbee6b8f4e97c178e1a/research/c2-03-archive/mult/star/extra3.py). Here we check the constructions, give their integer sizes and prove the matching upper bound. The lower bound for $`F`$ already holds in [all uniformities](small.md).

**Two triples.** Divide the coordinates into two triples. In each triple require the sum modulo $`n`$ to lie in a fixed set of $`\min(d_2,d_3)`$ residues. There are exactly $`n^4\min(d_2,d_3)^2`$ tuples. If the first two coordinates belong to the same triple, test its third coordinate from position two. Otherwise the third position completes a pair in one triple and we test its remaining member from position three.

**Three pairs.** Put $`P=d_1d_2d_3`$. Partition $`P`$ residues modulo $`n`$ into $`d_1d_2`$ disjoint classes of size $`d_3`$. Require the three pair sums to belong to a common class. Each class contributes $`n^3d_3^3`$ tuples, giving $`n^3 P d_3^2`$ altogether. If the first three positions include a complete pair, its sum identifies the class. Test the mate of the single remaining coordinate from position three. If all three are from distinct pairs, take the earliest split among levels one and two. The mate of the first coordinate is after position three and has at most $`P`$ options given the prefix through this split.

**Four coordinates and two free positions.** Of the four coordinates, mark two as special. All four carry a common index with $`\lfloor n/U\rfloor`$ choices. The other two members of the four each carry an independent symbol with $`U`$ choices. The special pair carries a second common index with $`\lfloor V/d_3\rfloor`$ choices, and each special coordinate also has its own independent symbol with $`d_3`$ choices. Each alphabet has size at most $`n`$ since $`d_3\le V\le U\lt n`$. Including both free positions gives
```math
 n^2\lfloor n/U\rfloor U^2\lfloor V/d_3\rfloor d_3^2
 \ge n^3 U V d_3/4.
```

* If one of the four occurs in the first two positions and another after the fourth, test the latter from position two, using $`U\le d_2d_3d_4`$.
* If one occurs in the first two and none after the fourth, all four positions come first. Test position four from the earliest active split, using $`U\le d_1d_2d_3`$.
* Otherwise the two free coordinates occur first. If the third position is special, test the other special coordinate from position three. Only its private symbol is unknown. If the third position is ordinary, at least one special coordinate is after the fourth. Test it from position three, using $`V\le d_3d_4`$.

## Counting projections

Let $`I=\{i:d_i\gt 1\}`$, write $`D_J=\prod_{i\in J}d_i`$ for a nonempty interval in the ordered set $`I`$, and let $`S`$ be a set of coordinates. A support test $`C(S,x,J)`$ means $`\Delta_R(x\mid S)\le D_J`$, where $`x\notin S`$. Enlarging $`S`$ without adding $`x`$, or increasing the numerical bound, preserves this test.

Write each term above or in $`F`$ as $`n^{6-p}\prod_{q\in W}c(q)`$, where $`W`$ is a multiset of $`p`$ nonempty lists of intervals and $`c(q)=\min_{J\in q}D_J`$. Drop factors equal to $`n`$ from the list, absorbing them into its prefactor. We call $`W`$ a word. For the old terms, [intervals](order.py) enumerates the choices in [formula (1)](small.md), omitting levels of degree one from the products. For example the first construction uses two copies of the minimum of $`d_2`$ and $`d_3`$.

Write $`N(S)`$ for the size of the projection of $`R`$ onto $`S`$. For a submultiset $`L`$ of a word, use the assertion
```math
 P(S,L)\colon\quad N(S)\le n^{|S|-|L|}\prod_{q\in L}c(q).
```
Only states with $`|L|\le |S|`$ are used. The empty state $`P(\varnothing,\varnothing)`$ holds. A true state gives the following two implications for any new coordinate $`x`$.

1. We have $`P(S\cup\{x\},L)`$ since a projected tuple has at most $`n`$ extensions.
2. If $`C(S,x,J)`$ holds for every $`J\in q`$, then $`P(S\cup\{x\},L\cup\{q\})`$ holds, adding one copy of $`q`$. Each projected tuple has at most $`c(q)`$ extensions.

On the full set of coordinates, a true state for an entire word bounds $`|R|`$. The [Lean module](SupportCount.lean) proves these counting rules with a multiset of numerical costs, for arbitrary finite coordinate sets.

## Extra products for the upper bound

Some products from the counting rules are dominated by the maximum of several constructions together. For example, in the active set $`\{2,3,4\}`$, write $`A=d_2,B=d_3,C=d_4`$. The word `234-3-4` denotes the upper bound $`n^3AB^2C^2`$. The [checker](six_order.py) verifies all such comparisons in `EXTRA` before using them. Its strings enumerate the factors of a product, with each digit giving a level in the factor.

For this example $`F`$ includes $`n^2(ABC)^4`$ and $`n^4C^2`$ by taking $`p=6`$ with $`k_6=2`$ and $`4`$, respectively. Their geometric mean $`n^3A^2B^2C^3`$ dominates the proposed bound.

**Integer check.** Put $`z=n/\prod_{i\in I}d_i`$ and write $`T(W)`$ for the term of a word. We have
```math
 \frac{n^6}{T(W)}
 =\prod_{q\in W}\max_{J\in q}\left(z\prod_{i\in I\setminus J}d_i\right).
```
Thus the ratio is the maximum of monomials obtained by choosing one $`J`$ per factor. Their exponent vectors list the number of factors followed by the numbers omitting each active level. Each extra term has just one such vector $`v`$.

The checker finds $`k\le3`$ construction vectors with sum at most $`kv`$ coordinatewise, using only vectors that attain their construction's maximum. Since $`z`$ and all degrees are at least one, the product of those $`k`$ ratios is at most the extra ratio to power $`k`$. At least one construction ratio is therefore at most the extra ratio, as required. With single-vector constructions alone, 42 comparisons use one vector, 25 use two and one uses three. For each remaining comparison the checker adds a single construction with several vectors and verifies the same criterion for every possible maximizing vector. This covers all four remaining cases by integer addition and comparison.

**Optional cross-check.** Put $`H=\log n`$ and $`b_i=\log d_i`$. The loss of a word is the logarithm of the ratio of $`n^6`$ to its term, that is,
```math
 \lambda(W)=\sum_{q\in W}\max_{J\in q}
 \left(H-\sum_{i\in J}b_i\right).
```
If an extra term exceeded every retained construction, its loss would be smaller than the minimum of the construction losses. The latter is positive since each word has at least one factor and all branch products are less than $`n`$. Divide all rates by that minimum. For each proposed extra word the checker rules out
```math
 b_i\ge0,\qquad H\ge\sum_i b_i,\qquad
 \lambda(W)\ge1\text{ for every retained construction},\qquad
 \lambda(W_{\mathrm{extra}})\lt1.
```
These are finite linear real arithmetic tests with exact comparisons for maxima. For speed the script discards redundant factors from minima by divisibility and uses only a subset of construction words. Retaining fewer valid lower bounds can only make the required upper bound harder to prove.

## Finite ordering argument

Suppose $`R`$ is obstructing and $`|R|>M`$. We obtain a satisfying assignment to the following Boolean clauses, constructed by `clauses` in [six_order.py](six_order.py).

* Order the distinct interval masks by increasing numerical product, breaking ties by increasing mask value. Bit $`i`$ represents level $`i`$. The comparison literals obey transitivity and proper inclusion. Cancelling a common intersection in two incomparable intervals preserves their order, including the tie break since the same bits are removed. The two remainders are intervals.
* For each tested coordinate order, include a disjunction of all its support tests with $`J=I\cap[i,j)`$. Obstruction satisfies it. The script uses increasing labels inside each run with no internal split. It would suffice to use any subset of orders. Also include the two monotonicity rules for support tests, using the comparison literals for products.
* Include the empty state and the counting implications above. The script starts charging factors only after the first active split. At the full set require a false state for each retained or extra word. These negative clauses follow from $`|R|>M`$ and the product comparisons.
* Choose a relabelling maximizing the first 64 entries of a fixed vector of support test bits in lexicographic order, using the entire vector when shorter. The script lists tests by prefix size, conditioning set, decreasing end position with repeated products removed, and target. Comparing this vector with each transposition cannot increase it. As long as preceding bits agree, the next pair must satisfy $`l\ge r`$. The auxiliary prefix bit is true when equality continues. The three clauses then express $`l\lor\neg r`$, $`e\lor l`$, and $`e\lor\neg r`$, guarded by preceding equality. Identical variables are skipped. This relabelling is legitimate since obstruction was assumed for every order before any orders were discarded.

All 31 resulting clause systems are unsatisfiable. This contradicts the supposed relation. Together with the constructions and the reduction this proves the theorem.

## Checks and scope

All three extra terms can improve the order of $`F`$. For an integer $`x\ge2`$, take $`n=x^h`$ and $`d_i=x^{e_i}`$. The last four columns record exponents of $`x`$. A dash means the row does not apply.

| $`h`$ | $`(e_1,e_2,e_3,e_4,e_5)`$ | $`F`$ | Two triples | Three pairs | Four coordinates |
| --- | --- | --- | --- | --- | --- |
| 5 | (0, 1, 1, 0, 0) | 20 | **22** | 19 | – |
| 7 | (1, 0, 3, 0, 0) | 30 | – | **31** | – |
| 21 | (0, 3, 8, 1, 0) | 90 | 90 | 90 | **91** |

[The examples](six_examples.py) evaluate these powers at base two using integer arithmetic. All minima and maxima compare powers of the same base, so the same exponents work for every $`x`$.

From this directory, run the following in a fresh Python environment. The first two commands use only the standard library. The full checks used Python 3.12.

```sh
python3 six_examples.py
python3 six_order.py --products-only
python3 -m pip install python-sat==1.8.dev24
python3 six_examples.py --controls
python3 six_order.py
# Optional alternate solver checks
python3 -m pip install z3-solver==4.15.3.0 cvc5==1.3.1
python3 six_order.py --arithmetic z3
python3 six_order.py --sat glucose42 --arithmetic cvc5
```

Each full run reported 31 unsatisfiable systems, with totals of 194 retained construction words, 72 auxiliary product comparisons, 4,682 tested coordinate orders and 522,651 clauses. CaDiCaL 1.9.5 and Glucose 4.2 checked the Boolean clauses through PySAT. Z3 and cvc5 checked the arithmetic independently of the integer method, with internal proof checking enabled in cvc5. The solvers share the Python enumeration. The controls also compared the retained formula with the direct evaluator on 242 nontrivial degree lists from $`\{1,2,3\}^5`$ at $`n=251`$. Removing the winning word and all auxiliary products in each example made its Boolean system satisfiable with both SAT solvers.

To check the [projection-counting module](SupportCount.lean) with the repository's Lean dependencies installed, run

```sh
cd ../../lean
lake env lean -DwarningAsError=true ../research/generalized-stars/SupportCount.lean
```

Lean covers support monotonicity, one-coordinate extension, and the initial, transition and final projection bounds. The constructions, solver encoding, unsatisfiability results and transfer to hypergraphs remain parts of the computer-assisted written proof.

**Credits.** Clear1nsight used OpenAI Codex for the six-uniform extension, including the projection argument, code and Lean proofs. A separate Codex review supplied the integer averaging argument. The archived constructions and earlier reduction are credited above.

For a single split at the root the pattern is a linear star. In particular, for fixed odd $`k\ge3`$ and sufficiently large $`n`$, [Hou and Wang](https://arxiv.org/abs/2610.15447v1) determine the exact Turán number and the unique extremal graph for $`St_6(k,1,1,1,1)`$. The result here gives the order up to absolute factors for all five branching degrees, which may vary with $`n`$.

For the background search see the [earlier source record](sources.md) and the [earlier contributor’s handoff](https://github.com/1337isnot1337/solved-conjectures/issues/1893#issuecomment-7657747254). A search of the repository, its issues and pull requests, and indexed work on six-uniform generalized and generalised stars found the archived leads above but no earlier matching bound for every prescribed list in six. The [six-uniform unavoidable hypergraph result](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/unavoidable-hypergraphs/six.md) optimizes over patterns for Question 6.1. This search is bounded. The constant-factor problem in arbitrary uniformity remains open here.
