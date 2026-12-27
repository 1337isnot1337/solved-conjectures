# A finite test for each bound on the last matroid h-number

**Finite reduction, 27 December 2026.** The test below is for Stanley's full question at each fixed bound on the last nonzero h-number. The bound on the size of a possible counterexample is explicit and very large. There is no bound here on the type of a first counterexample to the unrestricted conjecture.

[Tracking issue 336](https://github.com/1337isnot1337/solved-conjectures/issues/336) · [ProofAtlas rank 440, December 23 edition](https://www.proofatlas.ai/open-problems/#problem-stanley-conjecture-on-matroid-h-vectors-as-pure-o-sequences) · [Stanley, 1977, p. 59](https://math.mit.edu/~rstan/pubs/pubfiles/34.pdf#page=9)

## Statement

For a finite matroid $M$ of rank $r$, let

```math
 H_M(z)=\sum_{I\ \mathrm{independent}} z^{|I|}(1-z)^{r-|I|}.
```

Call the last nonzero coefficient its type. Stanley asks whether $H_M$ counts a finite divisor-closed set of monomials by total degree with all maximal monomials in one degree. Call such a set a pure realization.

**Theorem.** Given an integer $T\ge 2$, set

```math
\begin{aligned}
 P&=2T, &D&=T^2+P, &L&=D\cdot D!,
\\  K&=P!\,L^P, & A&=(L+1)^P K L, & C&=(1+PL)(1+PA)K,
\\  Q&=K!, & V&=(P+2)CQ, & R&=(P+1)(P+1)!\, V^{P+1}.
\end{aligned}
```

If a matroid of type at most $T$ has no pure realization, there is such a matroid with at most $`PQ(1+R)`$ elements. Its dual is obtained from a connected simple matroid of rank at most $T$ on fewer than $P$ points by replacing points with nonempty parallel classes.

More precisely, fix any simple matroid $N$ of rank $m$ on $p$ points. For $`w\in\mathbb Z_{>0}^p`$, let $N(w)$ replace point $i$ by $w_i$ parallel copies. The weights for which the dual of $N(w)$ has a pure realization form the positive part of a finite union of finitely generated additive submonoids of $`\mathbb Z_{\ge 0}^p`$. The proof gives the generators by bounded enumeration. In particular there is a decision procedure for all positive weights on each $N$.

Here the positive part means intersection with the strictly positive orthant. One must take integer points **before** projecting onto weight space. For instance, the nonnegative integer solutions of $2b=w$ project onto even weights although every nonnegative real weight admits a real lift. This example concerns projection in general.

## 1. Fixing the simplified dual

Coloops contribute a factor of one to $H_M$, so discard them. Put $N$ equal to the simplification of the resulting loopless dual and $`W=\sum_i w_i`$. For a flat $F$ of $N$ let $w(F)$ be the total weight in it. Write $E$ for the point set of $N$ and $\mu$ for the Möbius function of its flat lattice. Then

```math
 (1-z)^m H_{N(w)^*}(z)
   =\sum_{F\ \mathrm{flat\ of}\ N}
          \mu(F,E) z^{W-w(F)}. \qquad (1)
```

Indeed, a subset is independent in the dual exactly when its complement spans. Give each chosen element of a prospective spanning set weight $1-z$ and each omitted element weight $z$. The total over sets contained in the classes of $F$ is $`z^{W-w(F)}`$. Möbius inversion gives (1). In particular $H$ has degree $W-m$ and leading coefficient $`t=|\mu(\varnothing,E)|`$, independent of $w$. We justify the sign and nonvanishing below.

Here are elementary size bounds for $N$. Order the points. A broken circuit is a circuit with its least element removed. One has

```math
 \mu(\varnothing,E)=(-1)^m
 \#\{B:\ B\text{ a basis containing no broken circuit}\}.
```

For completeness, Möbius inversion expresses the left hand side as the sum of $`(-1)^{|S|}`$ over spanning sets $S$ of $N$. Indeed the sum over all subsets of a nonempty flat vanishes. For $S$ containing a broken circuit, take the largest point $e$ such that $e$ lies in the closure of the points of $S$ larger than $e$. Toggle $e$. This preserves the closure and the choice of $e$, so cancels opposite signs. A remaining spanning set is independent, since a circuit would also contain a broken circuit.

Order any basis $B$ first. It survives. For every $`e\notin B`$, let $C_e$ be the unique circuit in $`B\cup\{e\}`$. Each exchange $`B-b+e`$ with $`b\in C_e\setminus\{e,\min C_e\}`$ survives too. Indeed the omitted $b$ is not least in its fundamental circuit $C_e$ with respect to this new basis. The fundamental circuit of any other omitted point contains an element of $B$ by simplicity, so that omitted point is not least either. These exchanges are distinct. Thus

```math
 t\ge 1+\sum_{e\notin B} (|C_e|-2)\ge 1+p-m. \qquad (2)
```

When $N$ is connected, the bipartite graph joining each $`e\notin B`$ to $`C_e\setminus\{e\}`$ is connected. Otherwise each component is spanned by the basis elements in it and their ranks add to $m$, giving a direct sum. The graph therefore has at least $p-1$ edges. The first inequality of (2) gives $`t\ge 1+(p-1)-(p-m)=m`$, and hence $`p\le 2t-1`$.

The polynomial of a direct sum is a product, and pure realizations multiply on disjoint alphabets. Parallel replacement and duality respect direct sums. Thus a failure has a failing component coming from a connected $N$, and its type cannot increase. The empty matroid works. For a one-point simplification the polynomial is $`1+z+\cdots+z^{W-1}`$, realized in one variable. This also covers type one by (2) and connectedness. For the size bound it suffices to consider $`m\le T`$ and $`p\lt P`$.

## 2. Encoding every pure realization

A pure realization needs at most $m$ variables. Indeed the coefficient of $z$ is the number of nonloops minus the rank, at most $`W-(W-m)=m`$. Every variable that occurs contributes a distinct degree-one monomial. Pad the alphabet with unused variables. Every realization has exactly $t$ maximal monomials, of degree $W-m$.

Use a $`t\times m`$ matrix $b$ whose entry $b_{ij}$ is one more than the exponent of variable $j$ in maximal monomial $i$. Its row sums are $W$. Each row gives a box of exponent vectors with $`0\le u_j\lt b_{ij}`$. For a nonempty set $S$ of rows, the intersection has side lengths $`\min_{i\in S} b_{ij}`$. Inclusion-exclusion gives the numerator of the union as

```math
 \sum_{\varnothing\ne S\subseteq\{1,\ldots,t\}}
 (-1)^{|S|+1}
 \prod_{j=1}^{m}\left(1-z^{\min_{i\in S} b_{ij}}\right). \qquad (3)
```

Allow **nonnegative** entries, including zero. If (3) equals (1) for positive integer weights, every row is positive and all rows are distinct. A row with a zero gives an empty box. Each nonempty box has exactly one member of degree $W-m$, since its side lengths add to $W$. The coefficient at that degree in the union must be $t$. No box can be empty or repeated. Conversely equality now gives the desired pure realization, since the union is generated by monomials of equal degree.

The following construction produces finitely many closed rational polyhedral cones in $`d=p+mt`$ coordinates, the entries of $w$ and $b$.

1. Require nonnegative coordinates and every row sum equal to $W$. In each column choose a permutation of the rows and impose the corresponding weak order. This makes every minimum in (3) a specified coordinate, also in case of a tie.
2. Expand (3) minus (1) into a list of signed powers, repeating terms according to the absolute values of their coefficients. Pair all positive occurrences with all negative occurrences in every possible way. For each pairing impose equality of the exponents in its pairs. A choice with no pairing gives no cone.

All rows of the defining homogeneous systems have coefficients in $`\{-1,0,1\}`$. In particular each exponent from (3) uses at most one entry per column. At an integer point, equality of the polynomials holds exactly when such a pairing exists, since each individual exponent must cancel. There is no restriction here on the order of exponent values that come from distinct subsets of rows. The construction permits accidental coincidences.

## 3. Explicit generators

Use the following elementary bound. A cone in the nonnegative orthant of ambient dimension $d$ given by homogeneous linear equations and inequalities with integral coefficients bounded in absolute value by $U\ge 1$ has its nonnegative integer points generated under addition by points with coordinates at most

```math
 d\,d!\,U^d. \qquad (4)
```

For a nonzero cone intersect it with the hyperplane where the coordinates sum to one. The section is a compact polytope. Each vertex gives a ray determined by $d-1$ independent tight homogeneous rows. Their signed maximal minors give a nonzero integer vector on that ray after choosing its sign. Its coordinates are bounded by $`(d-1)!\,U^{d-1}`$ by determinant expansion, with the empty determinant one. By convexity and Carathéodory's theorem in the section, every nonzero point is a nonnegative combination of at most $d$ such ray vectors. For an integer point, subtract the integer parts of the coefficients times the vectors. The remainder is another integer point in the cone with all coefficients less than one. This proves (4), including the zero cone.

Apply (4) to each cone of Section 2 and project **its integer generators** to the weight coordinates. Every sum of these projections lifts by adding the corresponding matrices in the same cone. Conversely every feasible weight has such a representation by Section 2. This proves the submonoid assertion, with generator coordinates bounded by $`d\cdot d!`$. In the connected case of type at most $T$ this is at most $L$.

## 4. Finding a small missed weight

We prove the bound simultaneously for any finite union of additive submonoids in $p\le P$ coordinates whose generators have entries in $`\{0,\ldots,L\}`$. Suppose the union misses a positive integer point.

**Independent periods.** For one monoid discard zero and duplicate generators. Express any member using lexicographically least nonnegative integer coefficients, with generators in a fixed order. The vectors with coefficients at least $K$ are linearly independent. Otherwise a minimally dependent subset of size $s+1$ has a nonzero integral relation whose coefficients have absolute values at most $`s!L^s\le K`$, by taking signed minors on $s$ independent rows. Choose the sign making the first nonzero coefficient positive and subtract the relation. This preserves nonnegativity and decreases the coefficient tuple, a contradiction.

There are at most $`(L+1)^P`$ distinct generators. All contributions with coefficients smaller than $K$ add up to a vector $a$ with entries at most $A$. It follows that the monoid is the union of sets

```math
 a+\mathbb Z_{\ge 0}u_1+\cdots+\mathbb Z_{\ge 0}u_s, \qquad (5)
```

where $a$ is in the monoid, $`0\le a_i\le A`$, and the $u_j$ are independent generators. Every such set is contained in the monoid. We include the case $s=0$.

**Membership conditions.** Choose $s$ independent rows of the matrix with columns $u_j$, and write $q$ for the absolute value of their determinant, $`1\le q\le K`$. For $s=0$ take $q=1$. On those rows Cramer's rule gives the unique possible coefficients of $w-a$ as $`B_j(w)/q`$, with integral affine forms $B_j$. Each linear coefficient is bounded in absolute value by $K$ and the constant by $PKA$. Membership in (5) is equivalent to

```math
 B_j(w)\ge0,\qquad B_j(w)\equiv0\pmod q,\qquad
 q(w-a)-\sum_j B_j(w)u_j=0.
```

All scalar affine forms here have coefficients, constants included, of absolute value at most $C$. This follows by expanding each component of the last equality and using $`s\le P`$. Thus the signs of finitely many such forms and the residue of $w$ modulo $Q$ determine membership in the union. This step uses no bound on the number of cones or monoids.

**Preserving a failure.** Let $w$ be a missed positive point. Write $`w=r+Qx`$ with $`1\le r_i\le Q`$ and $x$ a nonnegative integer vector. For every affine form just used, impose its sign at $w$ on $`r+Qy`$. Use equality to zero or a weak signed inequality with right hand side one. The resulting integral conditions on $`y\ge0`$ hold at $x$. Their coefficients including constants are bounded in absolute value by $`PCQ+C+1\le V`$.

Homogenize by replacing the constant term of each condition with that constant times a new coordinate $`v\ge0`$. The cone contains the integer point $`(x,1)`$. By (4) it is a sum of nonnegative integer points of the cone with coordinates at most $R$. Exactly one summand has last coordinate one. Write it as $`(y,1)`$. Then $`r+Qy`$ has the original signs and residue, hence is missed, and each coordinate is at most $`Q(1+R)`$. Its coordinate sum is at most $`PQ(1+R)`$, proving the theorem.

## 5. Consequences and limits

The test for fixed $T$ can enumerate all matroids through the bound in the statement, checking their independence axioms and then all possible choices of maximal monomials. Alternatively one can test the finitely many simple connected duals and use Sections 2–4. Neither proposal is a practical enumeration at this bound.

On a single ray $kw$ the set of successful positive integers $k$ is the positive part of a finite union of additive submonoids of the nonnegative integers, by taking inverse images under $`k\mapsto kw`$. This set is eventually periodic. Indeed, for each nonzero such monoid use its least positive member as period and take the least member in every occupied residue class. All larger numbers of that residue belong to the monoid. Uniform scaling of one realization works directly by multiplying **side lengths** by $k$ in (3). The proof supplies no converse descent in scale.

[Constantinescu, Kahle and Varbaro](https://arxiv.org/pdf/1212.3426) prove Stanley's conjecture through type five and discuss enumeration with the number of variables, degree and type fixed. Here the degree is unbounded at the outset.

Alan Daitch’s project already gives a [semilinear reduction](https://github.com/alandaitch/stanley-corank3/blob/59ed2e2926f4310d686cf3c1bcfdb2731e7a0f57/continuacion-ponderada/geometry/SEMILINEAL.md) for **all** pure realizations on a fixed simple rank-three dual. It obtains decidability at bounded type in corank three. A [later argument](https://github.com/alandaitch/stanley-corank3/blob/14ce5964eb9d9e7420a74ec70cd1eee702d7b602/avances-2026-12-07/dos-pesos-mixtos/COTA_DEL_PRIMER_FALLO.md) gives an explicit mass bound for each such simplified dual. The test here permits arbitrary rank and corank together. It bounds the rank and size of a connected simplified dual and gives an explicit bound on the number of elements depending only on the last nonzero h-number. It does not establish coverage of all weights for all simple duals.

OpenAI Codex developed this reduction for Cinna Davis’s project. An independent Codex session [reviewed the written proof](https://github.com/1337isnot1337/solved-conjectures/blob/02f27c6d5df899452baf371a6df9e5b41bf10178/research/stanley-pure-o-sequence/weighted-rank-three-audit.md#review-and-replication) and reported no gap. The later edits here update the source comparison and review status. There is no external refereeing or Lean verification.

### A check on adding solutions

For $`N=U_{2,4}`$ and $`w=(1,1,1,2)`$, the rows $`(1,4),(2,3),(3,2)`$ give (1), as do $`(2,3),(3,2),(4,1)`$. Both arrays have the first column increasing and the second decreasing. In either case the four successive gaps between 0, the first coordinates, and 5 have multiset $`\{1,1,1,2\}`$. For rows $`(s_i,W-s_i)`$ in this order the boxes contribute a negative term at $W$ minus each gap and three positive terms at $W$, besides the constant. This follows by slicing at the successive first coordinates.

Adding the two arrays rowwise gives gaps $`3,2,2,3`$, whereas $2w$ needs $`2,2,2,4`$. Thus matching column orders alone does not justify addition. The sign pairing in Section 2 matters.

The companion Python check enumerates independent subsets by spanning complements and computes the flat Möbius sums separately. It also compares inclusion-exclusion against direct enumeration of box unions, including degenerate rows and repeated coordinates. On 27 December 2026 the 1,530 weighted matroid inputs and 6,852 box triples passed, along with the scaling and mixing example above. These checks test the identities on small examples. The size bound uses the proof in Sections 3–4.
