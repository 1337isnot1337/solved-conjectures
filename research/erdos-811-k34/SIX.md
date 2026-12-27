# Rainbow copies with two colors allowed in each block

OpenAI Codex and Cinna Davis, 27 December 2026

**Theorem.** Suppose $`d\to\infty`$ in balanced twelve-colorings of $`K_{12d+1}`$, with degree $`d`$ in every color at every vertex. Split the colors into six fixed pairs. Suppose we can partition all but $`o(d)`$ vertices into six classes and mark $`o(d^2)`$ exceptional edges so that for each vertex in the union, its unmarked edges into each class all have colors from one pair. The pair may depend on both the vertex and the class. Then there are $`\Omega(d^7)`$ rainbow copies of $`K_{3,4}`$.

This extends [the two-palette argument](https://github.com/1337isnot1337/solved-conjectures/blob/756f90c1f7fb191d6a19e957e5a146434eebfc36/research/erdos-811-k34/PAIRS.md) to every possible block pattern under the hypothesis. The statement concerns [issue 3072](https://github.com/1337isnot1337/solved-conjectures/issues/3072). It leaves the unrestricted problem open. Copies are pairs of disjoint sets of sizes three and four with all cross colors distinct.

## Reduction to a finite array

Assume for a contradiction that a sequence has $`o(d^7)`$ copies. Discard vertices incident to more than $`\sqrt{1+E}`$ marked edges, where $`E`$ is the number marked. This costs $`o(d)`$ vertices. Each remaining vertex has $`2d-o(d)`$ unmarked edges of each pair into the remaining union. Hence all six classes are used, one for each pair. Each class has size $`2d+o(d)`$, by the lower bound and the total size. All errors here and below can be taken uniform over the remaining vertices.

For any two vertices in the same class and any target class there is a vertex of the target joined to both by unmarked edges. The target vertex uses one pair back to their class, so the two vertices make the same assignment. The resulting table $`L`$ of pair labels is symmetric with every row a permutation. Pass to a subsequence fixing this Latin square. Label the colors within each pair by opposite signs.

We can work on a sequence of smaller graphs with the following properties.

1. Each class has exactly $`N`$ vertices, where $`N\to\infty`$.
2. Every edge has the prescribed pair label and every vertex sees each sign on a fraction $`1/2+o(1)`$ of each class.
3. There is no rainbow copy.

Indeed, for fixed $`N`$ choose $`N`$ independent uniform vertices from each class. Repetitions, marked edges and rainbow copies all have probability $`o(1)`$ as $`d\to\infty`$. The last assertion follows by summing over the bounded number of seven-position choices. For balance, condition on one chosen vertex and count its plus signs among the other samples in any target class. Their indicators are independent with means $`1/2+o(1)`$, assigning arbitrary signs to marked edges and loops for this estimate. The fourth moment of the centered sum is at most $`N+3N^2`$, by expanding and dropping products with a singleton index. A deviation of more than $`N^{7/8}`$ therefore has probability $`O(N^{-3/2})`$. A union bound over at most $`36N`$ tests suffices. Take $`N`$ large and then $`d`$ sufficiently large for each $`N`$.

Write $`f_{ij}(x,y)`$ for the sign between $`x`$ in class $`i`$ and $`y`$ in class $`j`$. The functions agree under transposition. Give loops arbitrary signs in averages, and exclude them when forming copies.

## Blocking

For a triple $`A`$ of distinct row classes, take a vertex $`x_i`$ from each. A column in class $`j`$ outside the chosen vertices gives three signs indexed by the three distinct pair labels in
$$
S(A,j)=\{L(i,j):i\in A\}.
$$
For any collection of column classes with the same set of labels, call the row sample **blocked** there if the union of its signature supports contains no opposite pair of sign triples. If there is an opposite pair, the two witnessing columns are distinct and give all six colors in those labels. Thus for any two complementary label sets occurring as $`S(A,j)`$, at least one of the two collections of column classes must be blocked.

For a blocked collection the product of the three signs is constant throughout the collection. In each class its four signatures of that parity have probabilities $`1/4+o(1)`$, uniformly in the row sample. Here is the short argument. The union contains at most four signatures. Take one of probability at least $`1/4`$ in a class and flip coordinates to make it $`(+,+,+)`$. A signature of opposite product must be a neighbor, say $`(-,+,+)`$, since the antipode is excluded. Excluding the two antipodes leaves no signature with both last signs negative. Their sum has mean at least $`1/2`$ in the chosen class, contradicting the sign balance. On a single parity class $`(1+s\cdot v)/4`$ indicates the signature $`v`$, giving the probability assertion. Excluding any bounded number of vertices alters the means by $`o(1)`$.

## The finite cases

There are six possible tables up to relabeling, with representatives below. Each string is a row, in order starting with row zero. The last column counts the reduced squares represented, with row zero fixed to the identity.

| Case | Rows | Count |
| --- | --- | ---: |
| 0 | `012345 103254 234501 325410 450123 541032` | 60 |
| 1 | `012345 103254 234501 325410 450132 541023` | 60 |
| 2 | `012345 103452 230514 345021 451203 524130` | 6 |
| 3 | `012345 103452 230514 345021 451230 524103` | 90 |
| 4 | `012345 103452 231504 345120 450231 524013` | 180 |
| 5 | `012345 103452 234501 345210 450123 521034` | 60 |

The [finite check](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-811-k34/paired.py) fills the upper triangle after fixing the first row, copying each entry to the lower triangle and excluding used symbols at both endpoints. This lists all 456 reduced squares. It applies all simultaneous permutations of rows and columns to each representative and renames symbols to restore the first row. The six resulting sets partition the list.

Cases 0 and 5 have a principal Latin subsquare of order three. The two off-diagonal three-by-three blocks then use the other three pair labels and the remaining principal block uses the original three. The two-palette theorem cited above applies for large $`N`$, contradicting property 3.

### Triple relations

Choose one vertex $`x_i`$ from **each** class. At a fixed column class $`j`$ let $`H_j`$ consist of the subsets $`I`$ of the six indices for which
$$
\prod_{i\in I} f_{ij}(x_i,y)
$$
is constant as $`y`$ ranges over class $`j`$ excluding $`x_j`$. These subsets form a binary vector space under symmetric difference, containing no singleton by sign balance. Whenever $`S(A,j)`$ and $`S(A,k)`$ are disjoint, the triple $`A`$ must belong to $`H_j`$ or $`H_k`$ by blocking. We call this the covering condition. It uses just the triples in each space.

Call a space special if it contains two complementary triples and a two-set with one point in each triple. The finite check gives the following facts.

* Cases 2 and 3 do not admit six spaces satisfying the covering condition.
* In case 4 every one of the six spaces in a cover must be special.

For completeness the check starts with the zero space and processes the twenty triples one at a time. For each space already obtained, adjoin the triple by taking the union with its translate, discarding any result containing a singleton. Keep the original space as well. There are 706 resulting spaces. This suffices, since replacing $`H_j`$ by the span of the triples it contains preserves all its triples, and being special in the span implies being special in $`H_j`$. At each position list the possible masks of triples. In the test for case 4 restrict one position in turn to nonspecial spaces. A mask contained in a larger allowed mask at the same position can be dropped because the condition is monotone. Try a mask in a position and restrict each other position to masks covering all its still-uncovered requirements with that position. Repeating until every position has been processed tests existence exhaustively.

## Products of two endpoint functions

A sign block is called approximately of rank one here if it agrees off $`o(N^2)`$ ordered pairs with a product $`u(x)v(y)`$ of signs. When all blocks have this property, we can write
$$
f_{ij}(x,y)=\gamma_{ij} h_{i,j}(x)h_{j,i}(y)
\quad\text{off }o(N^2)\text{ pairs in each block},
$$
where $`\gamma_{ij}=\gamma_{ji}`$ is a fixed sign. For distinct classes choose the representation in one direction and transpose it. On the diagonal symmetry implies $`u(x)v(x)=u(y)v(y)`$ for all but $`o(N^2)`$ pairs, so $`u`$ and $`v`$ agree up to a sign off $`o(N)`$ vertices. Every endpoint function has mean $`o(1)`$ by the original uniform sign balance and averaging the errors.

In case 4, for every choice of the six vertices the product of all six sign functions into each class $`j`$ is constant, by the two complementary triples. Fix all choices except $`x_i`$. Comparing two choices of $`x_i`$ for $`i\ne j`$ shows that the two functions of $`y`$ agree up to sign away from $`x_j`$. Fixing a reference row proves the required rank-one approximation for each off-diagonal block. Fixing all choices except $`x_j`$ in the sixfold product gives the same conclusion for the diagonal block, since for each $`x_j`$ the product of the five other factors is the same function of $`y`$ away from $`x_j`$.

### Case 1 and a six-cycle

Use the classes in cyclic order $`4,0,3,5,1,2`$, renumbering them from zero in that order. All subscripts in this section are modulo six. Put
$$
B_t=\{t-1,t,t+1\},\qquad D_t=\{t-1,t+1\}.
$$
On the rows $`B_t`$, the two columns indexed by $`D_t`$ give the same set of pair labels and the two columns indexed by $`D_{t+3}`$ give its complement. This is checked directly in the table.

Sample $`X`$ independently and uniformly in the three classes $`B_t`$. Let $`E_t(X)`$ denote joint blocking on $`D_t`$, and $`F_t(X)`$ joint blocking on $`D_{t+3}`$. Their union is certain.

**Both events have probability $`1/2+o(1)`$.** Write $`a=t-1,b=t+1`$. If $`E_t`$ is possible, fix any $`X`$ in it. For an independent sample $`Y`$ in the same three classes, $`E_t(Y)`$ implies
$$
R_X(Y)=\prod_{j\in B_t} f_{aj}(x_a,y_j) f_{bj}(x_b,y_j)=1,
$$
apart from coincidences of probability $`O(1/N)`$. Indeed the two products seen by $`Y`$ in column classes $`a,b`$ have the same parity. Given the fixed $`X`$, the factor indexed by $`j=a`$ is a fair sign up to $`o(1)`$ because the column has nearly uniform parity-class distribution. It is independent of the other two factors. Thus $`\Pr(E_t)\le 1/2+o(1)`$, also true if $`E_t`$ is impossible.

Now $`F_{t+3}`$ has positive probability. Fix a sample from $`B_{t+3}`$ in that event. Its columns at $`D_t`$ are blocked. Repeat the product test with the two fixed vertices in $`D_{t+3}`$ and random $`Y`$ in $`B_t`$. The event $`F_t(Y)`$ forces equality and again the random column at $`a`$ supplies a fair factor. This gives $`\Pr(F_t)\le 1/2+o(1)`$. The union assertion proves both estimates, with intersection of probability $`o(1)`$.

**The event separates into three signs.** Let $`q(Y)`$ be $`+1`$ on $`E_t`$ and $`-1`$ otherwise. The preceding equality test now gives
$$
R_X(Y)=q(Y)
$$
with probability $`1-o(1)`$, uniformly for every fixed $`X`$ in $`E_t`$. Fix one such sample $`X^0`$ and write its three factors as $`g_j(y_j)`$. Both $`g_a`$ and $`g_b`$ are fair up to $`o(1)`$. For any $`X`$ in $`E_t`$, each factor of $`R_X`$ agrees up to sign with its corresponding $`g_j`$ outside $`o(N)`$ values of $`y_j`$. Indeed, the product of the three correlations is $`\mathbb E[R_XR_{X^0}]=1-o(1)`$ by independence, so each correlation has absolute value $`1-o(1)`$.

Leave either $`x_a`$ or $`x_b`$ free. For all but $`o(N^2)`$ choices of the other two coordinates, both $`E_t`$ and $`F_t`$ have conditional probability $`1/2+o(1)`$. This follows by averaging the error in $`q(X)=\prod_j g_j(x_j)`$ over the fixed pair and using fairness of the free factor. The analogous assertion when fixing just $`x_t`$ or $`x_a`$ follows by averaging again.

**First the adjacent blocks.** In columns $`j=a,b`$, blocking on $`E_t`$ means that the factor $`f_{aj}(x_a,y)f_{bj}(x_b,y)`$ equals $`f_{tj}(x_t,y)`$ up to a constant sign away from the possible coincidence. For all but $`o(N)`$ choices of $`x_t`$ there is a sample in $`E_t`$ with that coordinate. Comparing with $`g_j`$ proves the rank-one approximation for the two blocks from $`t`$ to its neighbors. Vary $`t`$ around the cycle.

**Then all other off-diagonal blocks.** Put $`j=t+2`$, adjacent to $`b`$. For all but $`o(N)`$ choices of $`x_b`$, the function $`f_{bj}(x_b,\cdot)`$ agrees up to sign with a fixed function $`h`$ off $`o(N)`$ entries, by the adjacent-block conclusion. For all but $`o(N^2)`$ pairs $`x_a,x_t`$, we can choose such an $`x_b`$ with $`F_t(X)`$, by the conditional probability statement. The blocked column product at $`j`$ implies that
$$
f_{aj}(x_a,\cdot) f_{tj}(x_t,\cdot)
$$
agrees with $`h`$ up to sign off $`o(N)`$ entries. Fix one $`x_t`$ for which this holds for almost every $`x_a`$, and then independently one $`x_a`$ for which it holds for almost every $`x_t`$. This proves the rank-one approximation for both blocks. Their cyclic distances are three and two. Varying $`t`$ and transposing covers all remaining off-diagonal blocks.

**Finally the diagonal blocks.** At $`j=a`$ use $`E_t`$. For almost every $`x_a`$, a positive fraction of choices of $`x_t,x_b`$ give this event. Choose one with the corresponding two off-diagonal functions close up to sign to their fixed factors. The constant product in the column gives the same approximation for $`f_{aa}(x_a,\cdot)`$. This finishes case 1. Throughout this argument, exceptional proportions tending to zero can be made uniform outside further vanishing proportions by Markov's inequality.

## The remaining finite sign problem

For cases 1 and 4 use the endpoint representation above. Pass to a subsequence fixing all $`\gamma_{ij}`$ and giving a limiting probability distribution of
$$
(h_{j,0}(y),\ldots,h_{j,5}(y))
$$
for each class $`j`$. Each coordinate is fair. We claim that on each support there are two complementary triples with constant products and a two-set across them with constant product.

In case 4 choose six row vertices so that all their functions into all column classes agree with the endpoint representation off $`o(N)`$ entries. Such a choice exists by averaging. Each $`H_j`$ is special. Its two triple relations and the two-set relation then hold, up to constant signs, on the endpoint vectors outside $`o(N)`$ exceptions. Pass to a further subsequence fixing the relations and signs, so that they hold throughout the limiting support.

In case 1 every blocking event above has positive limiting probability. We can therefore choose a sample in each event with all its rows approximated as above. For a fixed column class $`j`$, the triples $`B_{j-2},B_{j-1},B_{j+1},B_{j+2}`$ all give constant products on its limiting support. The first and third are complementary. Comparing the third and fourth gives a constant product at indices $`j,j+3`$, one in each of these complementary triples.

After reordering coordinates and flipping fixed signs, the six functions on either kind of support thus have the form
$$
A,B,AB,A,C,AC.
$$
Indeed the two-set identifies one coordinate from each triple up to sign, and each triple product gives the remaining coordinate. Each of $`A,B,AB,C,AC`$ is fair. Given either value of $`A`$, both $`B`$ and $`C`$ are fair. In the conditional two-by-two support of $`B,C`$ we can retain a matching, either $`C=B`$ or $`C=-B`$, since both row and column marginals are uniform. Make that choice separately for the two values of $`A`$. Thus four endpoint vectors of positive limiting probability can be chosen on which $`A,B`$ vary freely and $`C`$ is, up to sign, either $`B`$ or $`AB`$.

Write signs as binary exponents of $`-1`$. On these four choices each coordinate is an affine function of two free bits. The three nonzero coefficient vectors occur twice each. Call the six coefficient vectors at class $`j`$ its profile $`P_j`$. Permuting the three vectors amounts to an invertible change of the two bits, so there are just fifteen profiles, one per partition of the six positions into pairs.

Any prescribed choices among the four vectors at seven vertex positions can be realized simultaneously with distinct vertices and all twelve edges following the endpoint representation. Indeed the choices each have positive limiting probability, whereas independent samples have a coincidence or a representation error with probability $`o(1)`$.

The profiles must satisfy the covering condition with a triple $`A`$ covered at $`j`$ if its three coefficient vectors there are distinct. Otherwise, if both complementary columns fail to cover $`A`$, take arbitrary row vectors. In each of the two column classes the three coefficients use at most two nonzero vectors, and there is a two-bit change having dot product one with all of them. The resulting pair of columns gives opposite signs in all three positions. Doing this in both classes makes a rainbow copy.

Finally, choose any three distinct row classes and a multiset of four column classes such that each pair label occurs twice in the resulting array. The two entries of any label must have opposite signs. This gives six affine equations in fourteen bits, two per vertex position. At a cell of row class $`i`$ and column class $`j`$, the coefficients are $`P_i(j)`$ on the row bits and $`P_j(i)`$ on the column bits. Add the two cell expressions for each label and require the result to be one. The constant terms, including the offsets $`\gamma_{ij}`$, do not matter when the six coefficient rows are independent.

The finite check enumerates the fifteen profiles in each class, pruning only violations of the covering condition. For each retained assignment it tries the arrays just described and uses binary elimination to find six independent rows. The original class order in the table is used for this check.

| Case | Arrays | Covering profile assignments | Assignments admitting rank six |
| --- | ---: | ---: | ---: |
| 1 | 96 | 19099 | 19099 |
| 4 | 80 | 168 | 168 |

Thus in every remaining case the equations are solvable and give a rainbow copy. This contradicts the sampled sequence and proves the theorem.

## Reproduction

Run [the Python source](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-811-k34/paired.py) with Python 3.10 or later and assertions enabled. The program uses only the standard library, exact integer operations and no input files. [The transcript](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-811-k34/paired.log) includes the orbit, space and profile counts.
