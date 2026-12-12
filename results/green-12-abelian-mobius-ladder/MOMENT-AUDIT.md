# Scope and checks for the local operator bound

The [theorem](MOMENT.md) is a partial result for
[Green's Problem 12, page 9](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=9).
The graph and all variables are labelled. Every bound counts repeated
labels, as in the question. The empty set satisfies the question
trivially. The nonempty case has $m=|A|$, $N=|G|$, $p=m/N$,
$E_j=\sum_h |A\cap(A+h)|^j$, $e=NE_2/m^4$ and $M=N^2E_3/m^6$.

## Relation to previous bounds

* The [Cartesian reduction](https://github.com/lefttosolve2/open-math-agents/pull/116782)
  gives $Nm^5$ by identifying rows. The
  [path-energy reduction](https://github.com/lefttosolve2/open-math-agents/pull/171137)
  credited to @perturbedmuffin gives $NE_2^4/m^5$ and hence Green's
  target for $N^6E_2^4\ge m^{20}$, equivalently $e\ge m/\sqrt N$.
  Both counts are at most $NE_3^4/m^7$. Indeed $E_3\ge m^3$ from the
  zero difference and $E_3\ge E_2^2/m^2$ by Cauchy. Multiplying gives
  $E_3^2\ge m E_2^2$.
* In the [merged split, lines 241–265](https://github.com/lefttosolve2/open-math-agents/blob/f6a46a87d45fc6fd405ec8689464b8b83f4bf334/reductions/Green12.green_12.R1.H2.R1.lean#L241-L265)
  the intermediate hypothesis `Green12.green_12.R1.H2.R1.H1` has
  $m^7\le N E_2^2$, or $pe^2\ge1$. Since $e\ge1$, the new condition
  $pe^4\ge1$ follows, proving this entire intermediate implication
  with constant one. The lower-energy hypothesis in that split
  remains unresolved in general.
* [Sidorenko's 1991 paper](https://www.mathnet.ru/eng/dm804) and
  [Conlon and Lee's introduction](https://www.its.caltech.edu/~dconlon/Holder.pdf#page=2)
  give the context for the four-row estimate. We use this established
  small-side result in the proof, including the normalization
  needed for the local link. The contribution here is its use in a
  rooted lower bound with optimized column weights and the resulting
  regimes for Green. We count no new solved conjecture.
* The [earlier spectral work](SOURCES.md) and its
  [source comparisons](https://github.com/1337isnot1337/solved-conjectures/issues/1414),
  [Peng and Wu's operator bounds](https://doi.org/10.5281/zenodo.25032663)
  and their [spectral counterexamples](https://doi.org/10.5281/zenodo.25018435)
  concern different tests. I checked the primary statement, the earlier
  reductions and their hypotheses, bibliographic and manuscript sources,
  both catalogues, the existing claim and PRs in the
  [December 12 screen](https://github.com/1337isnot1337/solved-conjectures/issues/1414#issuecomment-7650208396).
  I found no unrestricted resolution or matching local operator test.
  The search has limited coverage and does not establish priority.

## Strict separations

Take $`A=\{0,1,2,3,8,13,17\}`$ in the cyclic group of order 23.
Here $E_2=135$, $E_3=529$, $pe^4<1$ and $pM^2>1$. All these strict
inequalities of normalized quantities persist in every positive
Cartesian power, by multiplicativity. Hence the third moment certifies
examples of arbitrarily low density beyond the new energy-only
condition.

For the operator test take $`A=\{3,4,5,6,9,11,14,18,22\}`$ modulo 25.
For all 511 nonempty subsets $B$ of $A$ the indicator test gives
$`N^6\|U1_B\|_3^{12}<m^{15}|B|^7`$. In the displayed order on $A$ take

```math
 u=(49,48,49,49,49,49,50,48,50),\qquad f(a)=u(a)^7.
```

Now $`N^6\|Uf\|_3^{12}>1.004\,m^{15}(\sum_a u(a)^{12})^7`$.
This separates the two tests on this group. The proof of the
operator bound itself uses indicators in larger powers.

## Author checks

* There are four factors of the row normalizer because deleting a row
  leaves four degree-three rows. The five remaining columns have two
  degrees of three and three of two. The factors $|B|^5$ and
  $|B|^{-12}$ produce the exponent $-7$ on taking counting norms.
* In the truncation, retaining both pair conditions makes the same
  restricted function appear at $a$ and $d$ for each $b,c$. This
  justifies Jensen even when $P$ has many zero entries. The tensor
  power argument keeps the original alphabet fixed and takes the
  power to infinity only after the uniform constant bound.
* Rooting the tensor power at a constant row is necessary for the
  local statement. The homomorphisms still factor independently by
  coordinate. No injectivity constraint is imposed.

Run from this directory

```sh
python3 -I -O -B check_moment.py
```

The [checker](check_moment.py) uses integer arithmetic, including
all 511 indicator comparisons and the seventh-power weights.
It also checks 14,720 weighted inequalities for individual roots
across all 832 labelled binary matrices of sizes two by three,
three by three and four by two. It counts the original ladder by
enumerating column tuples, independently of the four-row argument.
These are author checks. No independent review or Lean verification
is claimed.
