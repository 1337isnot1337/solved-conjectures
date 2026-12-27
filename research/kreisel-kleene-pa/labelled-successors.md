# A size condition for Kreisel’s conjecture in Kleene’s PA

Research for <https://github.com/1337isnot1337/solved-conjectures/issues/2492> · [ProofAtlas 432](https://www.proofatlas.ai/open-problems/#problem-kreisel-bounded-step-conjecture-kleene-pa)

**Partial result.** Count all successor symbols in a proof as printed, including those in numerals. Write $`\bar n=S^n0`$. If every $`A(\bar n)`$ has a proof with at most $`k`$ lines and $`O(n+1)`$ successor symbols, then Kleene’s PA proves $`\forall x\,A(x)`$. Here $`x`$ is the only possible free variable. The proof below allows some superlinear growth and bounds only the symbols in certain positions.

For every fixed line cap the argument also gives a lower bound. Proofs of $`\bar m\cdot\bar m=\overline{m^2}`$ with that cap require at least a constant times $`(m^2)^{1+\epsilon}`$ successor symbols, for an explicit $`\epsilon>0`$ depending only on the cap. The same argument applies to finite consistency statements. These are lower bounds on size under a line cap. Kreisel allows unlimited size in each line.

## Where successive strings meet

I use the postulates numbered 1–21 on [Kleene’s page 82](https://www.cs.cornell.edu/courses/cs5860/2014fa/documents/Kleene-Introduction%20to%20Meta%20Mathematics-pg%2082.pdf). Fix one justification of every line. A run is a maximal string of consecutive successors in a term tree. The run at a variable occurrence consists of its consecutive successor parents and stops at the first other symbol. Its length may be zero.

In postulates 10 and 11 the substitution of a term $`t`$ for a variable in $`B`$ can join two runs. For each replaced occurrence having run length $`a>0`$, let $`b`$ be the number of leading successors of $`t`$. If $`b>0`$, record the ordered pair $`(a,b)`$. Thus the run in the instance has length $`a+b`$. Record the same pairs with $`b=1`$ for the successor instance in induction, postulate 13. Substitution of zero in its base joins no runs. Discard repeated pairs.

For example, substituting $`S^5 0`$ for $`x`$ in $`S^2x+x=S^2x`$ records just $`(2,5)`$. The bare $`x`$ contributes no pair. Equal lengths in different parts of a proof will always be varied together.

Let $`h\ge 1`$ be the maximum of 1 and all run lengths in the fixed formula $`A(x)`$. For $`n\ge1`$ also record the following pairs.

```math
(j,1)\quad (1\le j\lt h),\qquad (n+j,1)\quad(0\le j\lt h).
```

Let $`D`$ contain 1, $`n`$, and $`a,b,a+b`$ for every recorded pair, with no other elements. Write

```math
W=\sum_{d\in D} d,\qquad R=W/n.
```

Let $`k`$ bound the number of **distinct** second coordinates $`b>1`$. A bound on proof lines suffices since each instance of 10 or 11 supplies at most one such length. We may take $`k\ge1`$ throughout.

If $`L`$ is the number of successor symbols in the proof, then

```math
W\le 2L+(h+1)(n+h).
```

Indeed the lengths $`a`$ and $`a+b`$ occur as maximal runs in the actual lines, so their distinct values sum to at most $`L`$. Charge each distinct $`b`$ once to a run of length $`a+b`$ in its instance. Different second coordinates use different lines. The added lengths are covered by the lists from 1 to $`h`$ and from $`n`$ to $`n+h`$.

## Varying a proof

Suppose nonnegative integers $`w_d`$ satisfy

```math
w_1=0,\qquad w_{a+b}=w_a+w_b\quad\text{for all recorded pairs},\qquad w_n=p>0.
```

Then the same line count proves each $`A(\overline{n+pz})`$ for standard $`z\ge0`$. More importantly,

```math
\mathrm{PA}\vdash \forall z\, A(\bar n+\bar p\cdot z).
```

Give lengths outside $`D`$ weight zero. For the first assertion replace each maximal run of length $`d`$ by a run of length $`d+w_d z`$ in every line and in the chosen substitutions. For every substitution the new lengths agree on the two sides of each join. Lengths with a zero summand agree automatically. The added pairs keep lengths up through $`h`$ fixed and give $`w_{n+j}=p`$ for $`0\le j\le h`$.

For the second assertion take a fresh variable $`z`$. Translate the same terms recursively. For a maximal run $`S^d u`$ with $`w_d>0`$ use

```math
S^d(u^*)+\overline{w_d}\cdot z.
```

For weight zero use the original run on the translated argument. Translate the other function symbols and all logical operations componentwise. In any model of PA, at any value of $`z`$, a translated run adds $`d+w_d z`$ to its input. Thus translating a substituted term and substituting its translation give equal values. This follows by induction on the original term, using the displayed weight equation exactly when two positive lengths meet. It holds also for the substitutions into the end formula. Freshness of $`z`$ preserves free substitution and variable restrictions.

Now read the translated proof line by line in that model. Propositional rules and postulates 9 and 12 preserve validity because the logical structure and their variable restrictions are unchanged. The substitution calculation gives 10 and 11. In 13 the translated base and step express the base and step for the translated formula, so ordinary induction with parameters applies. The fixed arithmetic postulates 14–21 have only single successors on variables or zero. Their translations are unchanged. The last line therefore gives the desired progression at every value of $`z`$. Completeness gives its PA proof. No bound is needed on the length of this last proof. In particular the argument never uses bounded-cost congruence inside arbitrary terms.

## A bound for systems of run lengths

The following argument uses only the finite set $`D`$, its pairs, and a distinguished $`n\in D`$. Set

```math
B_j(R)=(65R^2)^{(3^j-1)/2}.
```

**Dichotomy.** Either $`W\le B_{k+1}(R)`$, or there are weights as above with $`1\le p\le B_k(R)`$.

List 1 and the distinct second coordinates above 1 as $`1=b_1\lt\cdots\lt b_s`$, where $`s\le k+1`$. For each $`j`$ there are $`m_j`$ pairs with second coordinate $`b_j`$. Their outputs $`a+b_j`$ are distinct and sum to at most $`W`$, so $`m_j\le W/b_j`$. For each $`1\le i\le s`$ put

```math
t=\sqrt{b_i W},\qquad P_i=\prod_{j>i}(1+m_j).
```

We will show that either $`p\le P_i`$ is possible or $`n\le 8tP_i`$.

### Contracting shorter increments

On the set of lengths draw an undirected edge from $`a`$ to $`a+b_j`$ whenever the pair occurs and $`j\le i`$. Merge all connected components with minimum at most $`t`$ into one vertex $`G`$. Write $`C(d)`$ for the resulting vertex of $`d`$. In particular $`C(b_j)=G`$ for $`j\le i`$.

Represent $`d=X_{C(d)}+\delta_d`$, where $`X_G=0`$ and $`X_C`$ is the minimum of $`C`$ for the other vertices.

* Every length in $`G`$ is at most $`2t`$. Take a simple path from the minimum of its original component to the given length. At an increasing step ending at $`v`$ the square increases by at most $`2b_i v`$. Sum along the path to bound the final square by $`t^2+2b_iW=3t^2`$.
* For the other components the sum of their diameters as sets of integers is at most $`t`$. Each diameter is at most $`b_i`$ times the number of elements in that component, and there are at most $`W/t`$ elements outside $`G`$ in total.

Introduce separate variables $`Z_j`$ for $`j>i`$. With the errors $`\delta_d`$ held fixed, the following linear system has a nonnegative solution given by the representatives above and $`Z_j=b_j`$.

```math
\begin{aligned}
 Z_j-X_{C(b_j)}&=\delta_{b_j},
 \\ X_{C(a+b_j)}-X_{C(a)}-Z_j&=\delta_a-\delta_{a+b_j}.
\end{aligned}
```

The first row is taken for each $`j>i`$ and the second for each pair with that second coordinate. Omit the column for $`G`$. A nonnegative integer solution of the homogeneous system gives valid weights by setting $`w_d=X_{C(d)}`$. Short pairs then satisfy their equations because their endpoints were contracted and their increment has weight zero.

### Two determinant estimates

Every square minor of the coefficient matrix has absolute value at most $`P_i`$. Replacing a column of such a minor by the corresponding right hand side gives absolute value at most $`6tP_i`$.

To see this, split each second row into the difference of the two component coordinates and the separate entry $`-Z_j`$. Put the whole right hand side on the difference part. Multilinearity gives at most $`P_i`$ potentially nonzero terms, since choosing the separate entry twice for the same $`j`$ gives two identical rows, or zero rows. In an ordinary minor each resulting row is a directed incidence row restricted to the chosen columns. The separate entry is an edge to $`G`$. Incidence minors are zero or have absolute value one by expansion along a column with at most one nonzero entry, or by the row sum relation when every row has two opposite entries.

For a replaced column, take one term of the expansion with $`r`$ rows and $`r-1`$ retained incidence columns. Identify all omitted vertices with $`G`$, including the vertex of the replaced column. The resulting graph has $`r`$ vertices, including $`G`$, and $`r`$ edges. Loops and parallel edges are allowed. Unless the graph is connected the incidence columns are dependent. In the connected case it has one cycle. Expanding in the replaced column, only edges of this cycle contribute because deleting any other edge disconnects the graph. The cofactors for cycle edges have absolute value one by the tree incidence determinant.

Charge each absolute right hand side on this cycle to its component endpoints. A difference row charges at most $`\delta_a`$ and $`\delta_{a+b_j}`$, a first row charges only $`\delta_{b_j}`$, and a separate entry charges nothing. Each of the at most two incidences at the merged vertex costs at most $`2t`$, even when the original vertex was omitted from the minor. A loop counts twice. Each remaining component costs at most twice its diameter, and the $`Z_j`$ vertices cost nothing. The sum is at most $`4t+2t`$. Summing over the expansion proves both estimates.

### From minors to weights

If $`C(n)=G`$, then $`n\le2t`$. Otherwise call its coordinate $`q`$.

Suppose the homogeneous system has a nonnegative real solution with $`q>0`$. Normalize to $`q=1`$ and choose such a solution of minimum support. The columns on its support are independent after adjoining the normalization row. Otherwise one could move in a kernel direction, choosing its sign and stopping when a positive coordinate first vanishes. Solve on an invertible square subsystem of these columns. Its determinant has absolute value at most $`P_i`$ by expansion along the normalization row, which must be present. Multiplying the solution by the absolute determinant gives integer weights with $`1\le p\le P_i`$.

If there is no such direction, start with the displayed nonnegative solution of the inhomogeneous system. As long as the columns on its support are dependent, choose a nonzero kernel direction on that support with nonnegative change in $`q`$ and a negative entry somewhere. This sign is available because a nonnegative direction with strictly positive change in $`q`$ was excluded. Move until a coordinate vanishes. This ends with independent columns and $`q`$ at least its starting value. If the support is nonempty, Cramer’s rule and the second determinant estimate bound the final $`q`$ by $`6tP_i`$, since a nonzero integer determinant has absolute value at least one. The same bound holds for empty support. Adding back $`\delta_n\le2t`$ proves $`n\le8tP_i`$.

### Passing through the increments

Put $`T_i=\prod_{j>i}(1+W/b_j)`$ for $`0\le i\le s`$. Thus $`T_s=1`$ and $`P_i\le T_i`$. Try the preceding alternatives for $`i=s,s-1,\ldots,1`$ in that order. Whenever the weights were not obtained,

```math
n\le8\sqrt{b_iW}\,T_i
\quad\Longrightarrow\quad
W/b_i\le64R^2 T_i^2
\quad\Longrightarrow\quad
T_{i-1}\le65R^2T_i^3 .
```

After $`j`$ such steps the bound is $`B_j(R)`$. Success at any index therefore gives $`p\le B_{s-1}(R)`$. If all steps use the numerical bound then $`W\lt T_0\le B_s(R)`$ because $`b_1=1`$. This proves the dichotomy.

## Consequences for PA

**A restricted Kreisel theorem.** Suppose each numeral instance has a proof with at most $`k\ge1`$ distinct joined lengths $`b>1`$ in the second position, and the corresponding sets satisfy

```math
W=o\!\left(n(\log n)^{1/(3^k-1)}\right).
```

Then PA proves the universal closure. In particular a fixed bound on proof lines and a linear bound on the total number of successors suffice.

Indeed for all large $`n`$, $`W\ge n>B_{k+1}(R)`$, since $`R`$ grows at most as a fixed power of a logarithm. Each such $`n`$ starts a PA-provable progression of step $`p\le B_k(R)=o(\log n)`$.

For a power of two $`u`$, let $`H`$ be the least common multiple of 1 through $`u`$. Then $`H\le 4^u`$. In fact doubling an endpoint $`v`$ increases the least common multiple by a factor dividing $`\binom{2v}{v}`$. Each prime exponent increases by at most one, and a prime power in $`(v,2v]`$ contributes one to the factorial valuation difference for that prime. Iterating and using $`\binom{2v}{v}\le4^v`$ gives the bound.

Choose $`u`$ so large that at every $`H\le n\lt2H`$ the step is at most $`u`$, using $`\log n\le \log 2+u\log4`$. Every such step divides $`H`$. Restrict each progression to step $`H`$. PA proves the resulting finite family covers the tail by division with remainder applied after subtracting $`H`$. The individual proofs below $`H`$ finish the universal statement. No assertion of uniform reflection for arbitrary PA proofs is used.

**Finite consistency.** Take $`A(x)`$ to say that no PA proof of a contradiction has code at most $`x`$, with the usual proof predicate for the second incompleteness theorem. Assuming consistency, PA proves each standard instance and cannot prove any progression of positive step. Such a progression is provably cofinal in PA and $`A`$ is downward closed, so it would prove consistency. Consequently, for every proof under the same cap on second coordinates,

```math
nR=W\le B_{k+1}(R),\qquad
R\ge c_k n^{1/(3^{k+1}-2)}
```

for a constant $`c_k>0`$. Since $`W\le 2L+(h+1)(n+h)`$, for all large $`n`$ the successor count is at least a positive constant depending on $`k,A`$ times $`n^{1+1/(3^{k+1}-2)}`$.

**Numeral squaring.** For a proof of $`\bar m\cdot\bar m=\bar n`$ with $`n=m^2`$ and $`m\ge1`$, take only the pairs from proof lines and include $`1,m,n`$ in $`D`$. There is no need for the auxiliary end-formula pairs. Here $`W\le 2L+1+m+n`$. Were $`w_n=p>0`$ possible, the literal proof transformation and soundness in the standard naturals would give

```math
(m+w_m z)^2=n+pz
```

for every standard $`z\ge0`$. The quadratic coefficient forces $`w_m=0`$, contradicting $`p>0`$. Thus the same lower bound holds for $`L`$ in terms of $`n=m^2`$. In particular any approach to a negative answer via uniformly bounded multiplication proofs must allow this superlinear size on the diagonal.

## Scope and sources

The question is [Friedman’s Problem 34](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/one-hundred-and-two-problems-in-mathematical-logic/016CF7D4C4BD893879C471F40827BE39) in the presentation specified by [Piazza](https://doi.org/10.1007/s00153-026-01029-z). Parikh’s relational argument and [Hrubeš’s minimum-principle theorem](https://users.math.cas.cz/~hrubes/PDFs/KCrev-JSL.pdf) change the system. [Hrubeš’s Theorem 2](https://users.math.cas.cz/~hrubes/PDFs/KCMinus-JSL.pdf) explains the significance of numeral multiplication. Here the proof uses successor induction and both binary functions. The restrictions concern run lengths at substitutions and their sum. No restriction is imposed on the depth of other terms or on the choice of induction formulas.

The estimate leaves a specific obstacle. A single induction instance can contain runs of every length from 1 to $`n`$ immediately above occurrences of the induction variable. Its joins alone can force $`w_{j+1}=w_j`$ up to $`n`$. Thus line count gives no size bound of the kind used here. The question is whether some proofs of the same instances must avoid these obstructions, or whether large families of such joins can certify genuinely nonuniform arithmetic.

## Review record

Session 16 independently checked the [version at 0babaa0d2](https://github.com/1337isnot1337/solved-conjectures/blob/0babaa0d27c93d90374780451a51c7bb4030d44c/research/kreisel-kleene-pa/labelled-successors.md) on 27 December 2026. The [issue update](https://github.com/1337isnot1337/solved-conjectures/issues/2492#issuecomment-8108203671) gives the computational checks. The proof text is unchanged here. This revision corrects two source URLs and records the review.

> Scoped independent written review of the text with SHA-256 ba30dac840a498d972c51f3f858e265e469aa7337839684e11d29b47084d76cc, 27 December 2026. I checked the postulate page and the proof, and found no mathematical gap. In 10, 11 and 13 only a successor run over a replaced free variable can merge with the root run of the replacement. In the semantic translation fresh z stays free and induction can use it as parameter. In the replaced-column determinant, assigning the right side only to the difference row leaves at most one separate occurrence per increment. Collapsing omitted vertices makes every contributing graph connected and unicyclic, including loops. Only the cycle cofactors survive, with endpoint charge at most 4t+2t. The support reduction keeps q nondecreasing, normalization bounds the denominator by P_i, and the recursion exponent is correct. The dyadic LCM estimate, finite residue covering, consistency/cofinality and numeral-squaring lower bounds all follow. This is a restricted criterion and size bound under an increment or line cap, not the unrestricted conjecture. No Lean check, literature priority finding or exhaustive verification of computations.
