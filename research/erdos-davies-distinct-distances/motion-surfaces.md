# Bounded-degree surfaces carry negligible rotation energy

Partial result for [Erdős problem 657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). Not a solution.

**Proposition.** Let A consist of n isosceles-free planar points. For every nonzero real polynomial of fixed degree at most D in the center and half-angle coordinates (x,y,t), the rotations in its zero set have total segment-pair weight o(n³), uniformly in the polynomial. No hypothesis on the number of distinct distances is needed. More precisely, writing M4 for the sum of squared segment-pair weights over all motions, the energy on a polynomial zero set of degree D≥1 is at most O(D²n²)+2DTn²+M4/T² for every integer T≥2.

Let W(g)=m(g)(m(g)−1), where m(g) counts the points of A mapped back into A. Use rotations only, and let t=cot(θ/2) with counterclockwise positive θ. For p,q in A, including p=q, the rotations carrying p to q form the line
~~~text
L(p,q): c=(p+q)/2+(t/2) J(q−p),    t real,
~~~
with center c=(x,y) and J the counterclockwise quarter-turn. These n² lines are distinct because the intercept and slope recover p and q. The count m(g) is the number of these lines through g. These are the [Guth–Katz motion lines](https://annals.math.princeton.edu/wp-content/uploads/annals-v181-n1-p02-p.pdf), Proposition 2.7, up to the choice of sign for t. Their Proposition 2.8 bounds the number of lines contained in any real plane by n and in any real regulus by O(n).

Factor the polynomial over the complex numbers. First count rotations with 2≤m≤T on each factor separately; overlaps only increase the resulting upper bound. For an irreducible factor of degree d, write V for its complex zero set and work at its real points. At each motion g on V, let a(g) count motion lines through g not contained in V, and b(g) count those contained in V. Then m=a+b. The restriction to any noncontained line is a nonzero univariate polynomial of degree at most d. Consequently sum_g a(g)≤dn², also when restricting to motions of positive weight.

For an integer T≥2, the motions with 2≤m≤T satisfy
~~~text
W(g) − b(g)(b(g)−1) = a(g)(a(g)−1+2b(g)) ≤ 2T a(g).
~~~
Thus the transverse contribution from this range is at most 2dTn². After summing over the factors, the contribution from all motion points with m>T is counted only once, and is at most M4/T² since W(g)≥T² there.

It remains to bound sum_g b(g)(b(g)−1). This counts ordered intersecting pairs of motion lines contained in V, each pair counted at most once.
- If d=1, the real locus is contained in a real plane or is empty. The plane cap gives O(n²) pairs. In particular the earlier [plane estimate](motion-planes.md) does not need a linear-distance hypothesis once the very-rich-motion bound is available.
- If V is not invariant under conjugation, each real line contained in V also lies in its distinct conjugate variety. There are at most d² such lines by [Bézout for common lines, Guth–Katz Lemma 3.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v181-n1-p02-p.pdf). This gives O_d(1) pairs.
- If V is invariant under conjugation, its defining factor can be scaled to have real coefficients. If it is not ruled over the complex numbers, [Sharir–Solomon, Proposition 13](https://arxiv.org/abs/1502.01670) bounds the number of contained lines by O(d²). If V is doubly ruled and contains real lines in both rulings, it is a real regulus, so the Guth–Katz cap gives O(n²) pairs. If real lines occur in at most one ruling, there are no intersections.
- The remaining case is a singly ruled surface. Delete its at most two exceptional lines from the pair count; their pairs cost O(n²). If the surface is a cone, the pairs through its apex cost at most n² because m≤n at any real motion. For each remaining generator, [Sharir–Solomon, Lemma 12](https://arxiv.org/abs/1502.01670) bounds by d the total number of other generators meeting it away from any apex, counting incidences with multiplicity. This gives O(dn²) ordered pairs in the remaining count.

In each case the contained-pair count is O(d²n²): for the nonruled and nonconjugate cases, count one member of the pair among O(d²) lines and the other among the n² total lines. The sum of squares of the degrees of the factors is at most D², which proves the quantitative bound. The [very-rich-motion estimate](very-rich-motions.md) gives M4=o(n⁵) uniformly. For fixed D, take T to be the integer part of ηn for fixed η>0, let n tend to infinity, then send η to zero. More generally the bound is o(n³) for growing D if D²/n and D²M4/n⁵ both tend to zero, by taking T=max(2,ceil((M4/(Dn²))^(1/3))). The nonzero constant polynomial has empty zero set and is immediate.

**What this leaves open.** In an O(n)-distance counterexample, every fixed-degree proper algebraic subset of motion space misses all but o(n³) of the repeated-distance energy. The permitted rate of growth of the degree is limited by the qualitative fourth-moment saving. Nor does the usual partitioning balance give a saving by itself: the line-cell bound O(n²/D²) over O(D³) cells cancels the degree in the critical (line count)^(3/2) expression, even before summing overlap scales. The next bottleneck is an estimate on the diffuse cellular contribution; merely replacing planes with general bounded-degree surfaces does not address it.

The accompanying [exact checker](verify_motion_surface_split.py) verifies the line formula, the transverse/contained split, and its clipping bound for planted and random polynomial zero sets using rational arithmetic. It passed 200 surface inventories, including 97 mixed-incidence motions. It does not test the asymptotic geometric theorems.
