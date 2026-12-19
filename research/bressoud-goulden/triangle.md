# Unimodality for every directed triangle, with arbitrary multiplicities

**Partial theorem for [issue 1263](https://github.com/1337isnot1337/solved-conjectures/issues/1263), 12 December 2026.** The tournamented major-index polynomial is reciprocal and unimodal if every strongly connected component of the tournament on the letters used has at most three vertices. There is no bound on the number of components or on the multiplicities. The unrestricted major-index question remains open here.

In [Bressoud and Goulden, Section 3, pp. 215–216](https://uwaterloo.ca/math/sites/default/files/uploads/documents/bresgtams1985.pdf#page=14), for every pair of letters we retain just these letters, in order. We add $`k`$ when the letter in position $`k+1`$ of that subword beats the one in position $`k`$. Sum over pairs to get the tournamented major index, and sum $`q`$ to that power over all words of the prescribed multiplicities. [Smara's inversion counterexample](https://doi.org/10.5281/zenodo.24799614) concerns the other statistic in the original conjecture. The earlier [nonreciprocity example](README.md) for the major index uses a larger strongly connected component.

The step here is to pair opposite shifts in the triangle formula and control each pair, even when the two shifts are far apart. We use two recent inputs. [Caleshu's directed-triangle note](https://github.com/Caleshu/math-conjectures/blob/c19ef28d72c32e369e687a31e4e52c8afa03e30d/ResearchNotes/BressoudGoulden/DirectedTriangles.md) gives the formula, reciprocity and the four cases where the smallest multiplicity is one through four. [Yassine Smara's Jin–Nebel paper](https://doi.org/10.5281/zenodo.24805344) gives the analytic ranges of a shifted Gaussian inequality. Its finite check is for two designated shifts with a parity-dependent multiplier. We need all shifts up to the longer side, without that multiplier.

## A uniform shift bound

Write $`[u]=(1-q^u)/(1-q)`$, $`[u]!=\prod_{j=1}^u[j]`$, and

```math
 G(m,n)=\frac{[m+n]!}{[m]![n]!}.
```

**Lemma.** For $`9\le m\le n`$ and every integer $`0\le s\le n+1`$, the polynomial $`(1+q^s)G(m,n)`$ is symmetric and unimodal.

For zero shift use classical Gaussian unimodality. For positive shifts, Smara's Propositions 4.3 and 5.1 apply to the unmultiplied shifted sum for every indicated shift at the following widths. The two sides in his notation are $`a=n,b=m`$.

| Short side $`m`$ | First covered width $`n`$ |
|---|---|
| 9, 10 | 161, 237 respectively |
| 11, 12, 13, 14 | 1089, 756, 624, 490 respectively |
| 15 through 17 | $`24m`$ |
| 18 through 35 | $`15m`$ |
| At least 36 | $`m`$ |

For a remaining rectangle, put $`D=mn`$, let $`g_j`$ be the coefficient of $`q^j`$ in $`G(m,n)`$ (zero outside), and put $`h_j=g_j-g_{j-1}`$. The product is symmetric of degree $`D+s`$. Through index $`D/2`$ it is nondecreasing by Gaussian unimodality. For $`D/2\lt j\le(D+s)/2`$, its first difference is

```math
 h_{j-s}+h_j=h_p-h_r,\qquad p=j-s,\qquad r=D+1-j.
```

Here $`p\lt r\le t=\lceil D/2\rceil`$ and $`p+r=D+1-s\ge D-n`$. The following single list of comparisons suffices for all the shifts together.

```math
 h_p\ge h_{\max(p+1,D-n-p)}
 \quad(D-n-t\le p\lt t).
 \tag{1}
```

Indeed the first comparison reaches an index at most $`r`$ and at least $`(D-n)/2`$. From there the comparisons proceed in unit steps up to $`r`$.

The [exact verifier](check_triangle.py) checks (1) by the recurrence

```math
 G(m,n)=G(m,n-1)+q^nG(m-1,n),\qquad G(0,n)=G(m,0)=1.
```

It stores the coefficient sequence as digits of a single integer. The base exceeds $`\binom{1089+35}{35}`$, which bounds the coefficient sum for every rectangle reached by the recurrence, so there is no carry between coefficients. On the remaining 11,070 rectangles, 2,922,937 comparisons passed, covering 2,931,016 positive shifts. This proves the lemma.

## Pairing the triangle terms

Discard absent letters. For a directed triangle with positive counts $`a,b,c`$ in cyclic order, put $`N=a+b+c`$, $`D=ab+bc+ca`$, and

```math
 P_a=\frac{[N-1]!}{[a-1]![b]![c]!},
```

with $`P_b,P_c`$ given by cyclic rotation. By the triangle formula cited above, or conditioning on the last letter using Theorem 3.2 of the original paper,

```math
 F=q^b P_a+q^c P_b+q^a P_c.
```

The polynomial is unchanged if we reverse all the arrows. Indeed, after extracting the common factor $`[N-1]!/([a]![b]![c]!)`$, the difference is $`(q^b-q^c)[a]+(q^c-q^a)[b]+(q^a-q^b)[c]=0`$. Thus

```math
 2F=(q^b+q^c)P_a+(q^c+q^a)P_b+(q^a+q^b)P_c .
 \tag{2}
```

Each summand is symmetric about $`D/2`$, since $`P_a`$ has degree $`D-b-c`$ and similarly for the others. We can order the counts $`a\le b\le c`$ by symmetry of (2). By Caleshu's four small-count cases it remains to consider $`a\ge5`$.

Suppose $`c\ge10`$. For the first two terms factor

```math
 P_a=G(c,a+b-1)G(a-1,b),\qquad
 P_b=G(c,a+b-1)G(a,b-1).
```

Both sides of the first Gaussian are at least nine. The shifts after extracting the smaller power of $`q`$ are $`c-b`$ and $`c-a`$, both at most $`c`$. For the third term use

```math
 P_c=G(c-1,a+b)G(a,b).
```

Again the two sides of the first Gaussian are at least nine, and the shift $`b-a`$ is at most $`c-1`$. The lemma applies in each case, interchanging the sides as needed. Multiplying by the remaining Gaussian preserves symmetric unimodality. This follows by writing each symmetric unimodal polynomial with nonnegative coefficients as a sum of constant intervals with the same center. The product of two intervals is symmetric unimodal about the sum of their centers.

For $`5\le a\le b\le c\le9`$ the verifier checks the three summands of (2) directly, using ordinary coefficient arrays. All 105 tests pass. This proves unimodality term by term in (2) throughout the remaining range. Summing at the common center finishes the triangle case.

## Combining components and checks

Strongly connected components of a tournament occur in a linear order, with every edge between two components pointing the same way. For components of total multiplicities $`N_1,\ldots,N_t`$, the [ordinal-sum factorization](https://github.com/Caleshu/math-conjectures/blob/c19ef28d72c32e369e687a31e4e52c8afa03e30d/ResearchNotes/BressoudGoulden/RecurrenceAndSupport.md) gives the product of their internal enumerators times the Gaussian multinomial $`[\sum N_i]!/\prod [N_i]!`$. Each component here is a singleton or directed triangle. The multinomial is a product of Gaussians, so the same product rule proves the stated theorem.

Run `python3 research/bressoud-goulden/check_triangle.py`. Besides the two finite parts of the proof, the verifier checks the six exceptional triples in the cited smallest-count-three argument and the numerical residue table in the smallest-count-four argument. The small-count arguments and the analytic propositions are imported written results. The additional finite checks and deduction here have no independent review or Lean verification.
