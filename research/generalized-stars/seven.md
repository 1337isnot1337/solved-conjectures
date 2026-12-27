# Turán numbers of generalized stars in uniformity seven

**Computer-assisted partial answer to [Bucić, Draganić, Sudakov and Tran, Question 6.4](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=28).** The [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1893) asks for all uniformities. Here the degrees can depend arbitrarily on $`n`$. We extend the [six-uniform argument](six.md) using sums on disjoint groups and two constructions with shared indices.

## Theorem

Take $`n\ge14`$. Use the [generalized star and Turán number](README.md) in the question and write $`I=\{i:d_i\gt 1\}`$. With no split the answer is zero. Suppose now that $`I`$ is nonempty. Write $`P_{ij}=d_i\cdots d_j`$ with **both endpoints included**. For $`D=P_{16}\ge n`$ the order is $`n^7`$. Otherwise let $`M`$ be the maximum of [the polynomial formula](small.md#the-formula) $`F_7`$, the [common-index terms](common-index.md#construction) at $`r=7`$, and every applicable row below. A row applies if $`I`$ contains all its listed levels.

| Required levels | Term |
| --- | --- |
| $`3,4`$ | $`n^4P_{34}d_4\min(d_3,d_4)`$ |
| $`3,4`$ | $`n^4d_3^2d_4`$ |
| $`2,3,4`$ | $`n^5\min(d_2,d_3,d_4)\min(d_3,d_4)`$ |
| $`1,2,3,4`$ | $`n^5\min(d_1,d_2,d_3,d_4)d_4`$ |
| $`1,2,3,5`$ | $`n^3P_{23}^2 P_{15}\min(P_{13},P_{35})`$ |
| $`2,3,4,5`$ | $`n^3P_{34}^2 P_{35}\min(P_{14},P_{25})`$ |

Then, with absolute constants,
```math
 \mathop{\mathrm{ex}}(n,St_7(d_1,\ldots,d_6))\asymp M.
```

The lower bounds hold for every nonempty $`I`$. The [grouped sums](grouped-sums.md) give the first four rows, including extensions to arbitrarily large uniformities. The [two further constructions](seven-indices.md) give the last two rows. Each of those two rows can strictly dominate the others and all previous terms [even with all six degrees growing](seven-indices.md#strict-gains).

### Two and three splits

For exactly two split levels $`a\lt b`$ of degrees $`A,B\gt 1`$, put $`s=\min(b+1,7-a)`$ and $`t=\min(a+1,b-a)`$. By the [earlier simplification](common-index.md#strict-improvement-over-the-polynomial-formula),
```math
 F_7=\max\{n^{7-s}(AB)^s,\ n^b B^{7-b},\ n^{6-a}(AB)^{a+1-t}A^t\}.
```
For a common-index term with upper endpoint $`j`$ write $`c=7-j`$. If $`c\le a`$, the term is at most $`n^c(AB)^j\le n^a(AB)^{7-a}`$. If $`j\gt b`$, then $`j\ge s`$ and $`n^c(AB)^j\le n^{7-s}(AB)^s`$. In the remaining case applicability requires $`a\lt c\le b=j`$ and the term is $`n^c(AB)^{a-1}B^{j-a+1}`$. Since $`j\ge4`$ and $`a\lt c\le3`$, we have $`j-a+1\ge 7-b`$. Replacing the remaining factors by $`n`$ bounds the term by $`n^bB^{7-b}`$. Thus only $`(a,b)=(3,4)`$ needs anything beyond $`F_7`$, with both extra terms necessary by the [examples](grouped-sums.md). For integer $`x\ge2`$ the respective powers of $`x`$ are

| $`(n,A,B)`$ | $`F_7`$ | $`n^4AB^2\min(A,B)`$ | $`n^4A^2B`$ |
| --- | --- | --- | --- |
| $`(x^6,x,x)`$ | 27 | **28** | 27 |
| $`(x^{10},x^3,x)`$ | 46 | 46 | **47** |

For three splits $`I=\{2,3,4\}`$ take $`n=x^{10}`$ and $`(d_2,d_3,d_4)=(x,x^2,x^2)`$ for an integer $`x\ge2`$. The [two-group example](grouped-sums.md#independent-sums) gives $`M=x^{53}`$ against $`F_7=x^{51}`$. Fixing one coordinate does give a six-coordinate obstruction with degrees shifted left by one level, by placing that coordinate first in every order. But multiplying the resulting six-coordinate formula by $`n`$ gives at least $`n^5d_2^2d_3=x^{54}`$ already from its polynomial term at $`p=2`$, $`k_2=1`$ and every later $`k_j=0`$.

## The seven-coordinate upper bound

Use the [conditional support reduction](reduction.md) of [PR 1920](https://github.com/1337isnot1337/solved-conjectures/pull/1920). Let $`I`$ be the nonempty set of split levels, $`D=\prod_{i\in I}d_i`$, and $`M`$ the proposed maximum. When $`D\ge n`$, the polynomial formula gives $`n^7`$, so suppose $`D\lt n`$. Assume for contradiction there is an obstructing $`R\subseteq[n]^7`$ with $`|R|\gt M`$.

We use the [six-coordinate projection argument](six.md#counting-projections). For each $`J\subseteq I`$ write $`D_J=\prod_{i\in J}d_i`$, with $`D_{\varnothing}=1`$. A word $`W`$ is a multiset of nonempty lists $`q`$ of nonempty intervals of the ordered set $`I`$, with
```math
 c(q)=\min_{J\in q}D_J,\qquad
 T(W)=n^{7-|W|}\prod_{q\in W}c(q).
```
The [checker](seven_order.py) obtains construction words from [formula (1)](small.md), the [common index](common-index.md) and the six rows above. In the common-index word the factors are $`D_{\min(\ell,c)}`$ in the notation of that construction, for $`2\le\ell\le b+1`$. All these words have $`T(W)\le M`$. Dropping words only weakens the proof.

### Auxiliary products

In a string such as `2/4-12-124`, consecutive digits give a degree product, a slash takes a minimum and a hyphen separates factors. The checker proves $`T(W)\le M`$ for each auxiliary word before using it. For example, take $`I=\{1,2,4\}`$ and write $`A=d_1`$, $`B=d_2`$, $`C=d_4`$. The word above has term $`T=n^4\min(B,C)\cdot AB\cdot ABC`$. Since $`\min(B,C)^3\le BC^2`$,
```math
 T^3\le n^{12}A^6B^7C^5
 \le (n^5A^2B)^2\cdot n^2(ABC)^5\le M^3.
```
The last two factors are polynomial terms. Use $`p=2`$, $`k_2=1`$ and all later $`k_j=0`$, or $`p=5`$ with all $`k_j=0`$, respectively.

In general, with $`z=n/D`$, we have
```math
 \frac{n^7}{T(W)}
 =\prod_{q\in W}\max_{J\in q}
 \left(z\prod_{i\in I\setminus J}d_i\right).
```
This ratio is a maximum of monomials. Each exponent vector gives the word length followed by the number of chosen intervals omitting each split. Extend the [integer comparison in uniformity six](six.md#extra-products-for-the-upper-bound) by allowing several vectors on **both** sides. For some $`1\le k\le4`$, compare a sum of $`k`$ vectors attaining their construction maxima with a sum of $`k`$ vectors from the auxiliary word, allowing repetition. If the former sum is at most the latter coordinatewise, the same inequality holds for the corresponding products since $`z,d_i\ge1`$. The latter product is at most the $`k`$th power of the auxiliary ratio. Thus at least one construction ratio is at most that ratio, as required. The checker starts with single-vector constructions. When adding one more construction with several vectors it checks every possible maximizing vector separately.

### Finite ordering check

Use the [coordinate-order encoding](six.md#finite-ordering-argument) on seven coordinates. The test $`C(S,x,J)`$ means $`\Delta_R(x\mid S)\le D_J`$. Obstruction supplies at least one test per coordinate order, with $`S`$ the first $`i`$ positions, $`x`$ the coordinate in position $`j\gt i`$ and $`J=I\cap[i,j)`$ for some $`i\in I`$. The Boolean clauses keep increasing labels within each run with no internal split. They allow enlarging $`S`$ without adding $`x`$, or increasing the numerical bound. As before, compare products by value with ties broken by the integer mask of $`J`$. These comparisons are transitive and cancelling common factors preserves both the value comparison and the tie break.

For symmetry, the following greedy implications suffice except in the six-split case, where we use the stronger labelling rule below. Put $`a=\min I`$. Among all pairs $`(T,y)`$ with $`|T|=a`$ and $`y\notin T`$, choose one minimizing $`\Delta_R(y\mid T)`$. Label $`T`$ as the first $`a`$ coordinates and $`y`$ as the next. Thereafter append a remaining coordinate minimizing conditional support given the current prefix. Thus a true test at level $`a`$ implies the same numerical bound for the chosen pair. At each later prefix, a true test for any remaining coordinate implies the same numerical bound for the next one. These implications are valid simultaneously since obstruction held for every order before the relabelling.

Write $`N(S)`$ for the projection size onto $`S`$. Starting with $`N(\varnothing)=1`$, the checker records bounds
```math
 N(S)\le n^{|S|-|L|}\prod_{q\in L}c(q)
```
for submultisets $`L`$ of words. Extending a projection by one coordinate multiplies the bound by at most $`n`$, or by $`c(q)`$ if all tests in $`q`$ hold for that extension. On the full coordinate set, a bound for any complete word would imply $`|R|\le T(W)\le M`$, so each corresponding state must be false.

For $`I=\{1,2,3,4,5\}`$ and $`I=\{1,2,3,4,5,6\}`$ the checker uses the same extension inequality in reverse order. Let $`V`$ be the full set of coordinates. Use the states
```math
 N(V)\le N(S)\prod_{q\in L}c(q),\qquad |L|=7-|S|.
```
Start with $`S=V`$ and $`L`$ empty. From a state for $`S\cup\{x\}`$ and all the tests $`C(S,x,J)`$ with $`J\in q`$, obtain the state for $`S`$ with one more copy of $`q`$, since $`N(S\cup\{x\})\le c(q)N(S)`$. A complete word again gives a contradiction by $`N(S)\le n^{|S|}`$. This check needs no steps charging $`n`$ for a single coordinate. It suffices that every recorded implication is valid.

### All six splits

For $`I=\{1,\ldots,6\}`$ the checker adds [three sets of clauses](seven_full.py). Interpret the reverse states by the displayed numerical inequalities themselves. This assigns truth also to any bound that holds without being derived by the extension steps.

**The final two coordinates.** Suppose $`x\ne y`$ and both $`C(V\setminus\{x,y\},x,J)`$ and $`C(V\setminus\{y\},y,K)`$ hold. Then
```math
 n^6d_6\le M\lt |R|\le n^5D_JD_K,
 \qquad D_{J\cap K}\gt d_6D_{I\setminus(J\cup K)}.
```
Here $`n^6d_6`$ is the polynomial term $`p=7`$, $`k_7=6`$, and the product comparison follows by cancelling common factors and using $`D\lt n`$. Cancel level six from the intersection if present. Otherwise put it in the complement on the right, retaining a single copy even if already present. The left product is still strictly larger, so its interval must be nonempty. Each maximal interval on the right must precede it in the product order.

**Comparing states.** For $`n^7/T(L)`$ discard exponent vectors dominated coordinatewise by another vector. This preserves the maximum. States for the same $`S`$ with identical sets of remaining vectors are equivalent. Moreover, a true state gives $`T(L)\ge|R|\gt M\ge T(W)`$ for each complete word, including the auxiliary words. If the ratio for $`W`$ reduces to one vector $`\beta`$, the monomial of each remaining vector $`\alpha`$ for $`L`$ is strictly smaller than that of $`\beta`$.

When the exponent of $`z`$ satisfies $`\beta_0\le\alpha_0`$, put $`\delta_i=\beta_i-\alpha_i`$ for $`i\in I`$. Since $`z\ge1`$, we need $`\prod_i d_i^{\delta_i}\gt 1`$. Thus $`h=\max_i\delta_i`$ must be positive. Let $`H`$ be the smallest interval containing all positive entries. For every maximal interval $`J`$ outside $`H`$ on which $`\delta_i\le-h`$ we have
```math
 1\lt \prod_i d_i^{\delta_i}\le (D_H/D_J)^h,
```
so $`J`$ precedes $`H`$.

**Tied prefixes.** Use a single choice of labels for all symmetry clauses. For a permutation and each prefix $`T`$ of size $`k=1,\ldots,6`$, form the row of bits $`C(T,x,J)`$ over intervals $`J`$ in mask order, with $`x`$ next in the permutation. Choose a permutation maximizing the concatenation of its rows lexicographically, with true larger than false. Label its coordinates in order.

Mark $`T`$ if some permutation has this prefix set and its first $`k-1`$ rows agree with the chosen ones. All singletons and all chosen prefixes are marked. For any marked $`T`$ and any $`x`$ outside it, the row for $`(T,x)`$ is componentwise at most the chosen row at step $`k`$. Indeed all rows are nested since each tests a single support value against the same thresholds. A violation would therefore give a lexicographic improvement after the tied rows. This proves the earlier greedy implications too, even when unequal supports pass the same tests. For $`k\lt 6`$, either $`T\cup\{x\}`$ is marked or some bit is true in the chosen row and false in the candidate, giving the strictness witness in the clauses.

All the systems in the stated range are unsatisfiable. This contradicts the assumed relation, giving the desired upper bound.

### Reproduction

Run from this directory with Python 3.10 or newer.

```sh
python3 grouped_sums_check.py
python3 seven_pairs.py
python3 seven_indices.py
python3 seven_order.py --products-only
python3 -m pip install python-sat==1.8.dev24
python3 seven_order.py
```

The first four commands use only the standard library. Across the 63 nonempty split sets, CaDiCaL 1.9.5 through PySAT found every system unsatisfiable. There are 661 retained construction words, 784 auxiliary comparisons, 47,292 coordinate orders after symmetry reduction and 5,317,478 clauses. The default integer comparison suffices throughout. The optional argument `--only 124 1235` runs the ordering checker just for those two sets of levels.

The [two-split check](seven_pairs.py) enumerates the possible sums and their exact conditional supports in 100 instances and 18,480 group orders. The [index check](seven_indices.py) tests all $`7!`$ orders in sixteen instances. These finite examples supplement the written lower bounds. The [existing Lean module](SupportCount.lean) proves the support monotonicity and projection-counting lemmas for arbitrary finite coordinate sets. This is a computer-assisted written argument. The [general transfer to hypergraphs](StarTransfer.lean) has also been formalized separately. The constructions, correspondence with the clauses and arithmetic comparisons remain parts of the computer-assisted argument.

### Optional LRAT verification

The [replay script](seven_lrat.py) uses Python's standard library and Lean 4.35.0 with its bundled CaDiCaL 2.1.2. To check the arithmetic and then verify the ordering refutations independently of the PySAT run, use

```sh
python3 seven_order.py --products-only
python3 seven_lrat.py
```

For a shorter replay, `python3 seven_lrat.py --only 124 123456` selects a three-split case and the case with all six splits. The script compiles [the checker](SevenLRAT.lean) once. For each split set it regenerates the same clauses, writes them in DIMACS format and asks CaDiCaL for a binary LRAT refutation. It removes the temporary formula and proof before moving to the next case.

The full run accepted all 63 refutations for the 5,317,478 clauses across 47,292 coordinate orders. The checker requires a byte-for-byte round trip through `Std.Sat.CNF.dimacs` and acceptance by `Std.Tactic.BVDecide.LRAT.check`. The standard library proves soundness of that function in `LRAT.check_sound`. This replay executes the compiled checker, relying on the compiler, runtime and file handling. The correspondence between the generated clauses and the mathematical argument remains part of the written proof.

**Credits and scope.** Clear1nsight used OpenAI Codex for the constructions, proofs and checks. See [sources and checks](sources.md) for earlier work, including the one-split theorem of [Bradač, Bucić and Sudakov](https://doi.org/10.1090/proc/16160). The reduction, polynomial and common-index terms, and six-coordinate counting method are credited above. Separate Codex reviews checked the order clauses, product comparisons and constructions. The constant-factor problem in arbitrary uniformity remains open here.
