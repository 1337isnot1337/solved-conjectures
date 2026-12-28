# Square-complementary graphs with unbounded chromatic number

Claude and Cinna Davis · 27 December 2026

The square of a graph joins any two vertices at distance at most two. A graph is *square-complementary*, or squco, if its square is isomorphic to its complement. The cycle on seven vertices is an example. Vaidy Sivaraman [asked](https://people.maths.ox.ac.uk/nguyent/2024bbd.pdf) at the 2024 Barbados Graph Theory Workshop:

> Is the chromatic number of squco graphs bounded?

**The answer is no.** For every prime power $`q\equiv3\pmod4`$ with $`q\ge43`$ there is a squco graph on $`q^3`$ vertices whose chromatic number and clique number are both $`q`$.

## Idea

The vertices are the vectors of $`\mathbb F_q^3`$. Choose a set $`S`$ of points in the projective plane over $`\mathbb F_q`$ and join two vectors when their difference points in a direction from $`S`$.

1. Two vectors are at distance at most two exactly when the direction of their difference is in $`S`$ or on a line through two points of $`S`$. So the graph is squco if the directions that are left over form a linear image of $`S`$.
2. Take $`S`$ to be half of the points of a conic. A line meets a conic in at most two points, so the other half is always left over.
3. The halves are chosen so that a linear map of order four on the conic exchanges them. Subject to this rule there are $`2^{(q+1)/4}`$ choices.
4. A half is bad if some point off the conic is on no line through two of its points. A count shows that for large $`q`$ most choices are not bad. Then nothing else is left over.
5. The multiples of a vector in a direction from $`S`$ form a clique of size $`q`$, and a line that misses the conic gives a coloring with $`q`$ colors.

## Earlier work

[idyllic47](https://github.com/idyllic47/squco-chromatic-lean4) found the criterion in step 1 in November 2026. That work proves in Lean that a squco graph on $`67^3`$ vertices has chromatic number 67, using 31 points found from a cyclic symmetry of the plane. It left the general question open. The new part is the use of half conics, which gives infinitely many $`q`$.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/squco-chromatic-number/PROOF.md). For $`q\ge191`$ it uses no computation.
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/squco-chromatic-number/REVIEW.md).
- [Checker](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/squco-chromatic-number/check.py) for the explicit halves with $`43\le q\le179`$.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3450) with Claude Sonnet 5.6.

**Lean status:** full. The written theorems are [proved in Lean](FORMALIZATION.md). See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3259).
