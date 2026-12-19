# Kelly–Ulam: involution numbers govern near-full smaller-deck overlap

**2026-12-18, #1643. Restricted research.** For the [unblown selector graphs](UNBLOWN-SELECTOR-CORE-CARDS.md), the number of unmatched ordinary r-deletion cards has a simple leading coefficient. This is not a resolution of ordinary reconstruction or a universal optimum.

Choose t≡0 mod 4 and the consecutive loads a_i=m+i−1 as in the all-orders construction. Let b be the bare core order, q the marker load, and n the total graph order. Thus t=log₂ n−(3/2)log₂ log₂ n+O(1), b=O(n/t²), 0≤q<t, and m∼n/t. Write I_r for the number of involutions of r letters, including the identity. If D_r is binom(n,r) minus the common multiplicity in the two ordinary decks, then uniformly for 1≤r≤t/(2 log₂ t),

    D_r / binom(n,r) = (I_r/t^r) · (1+O(r/t)).

In particular D_r / binom(n,r) ∼ I_r/(log₂ n)^r for each fixed r. The uniform statement uses t, not log₂ n, in the denominator.

## 1. Exact contribution when every port survives

In the [determinant formula](SMALLER-DECK-DETERMINANT.md), consider j=0. For d leaf deletions at ports, every nonzero determinant term has z-exponent d=∑a_i−∑y_i. The remaining determinant is det[binom(a_i,y_j)] for increasing y. Factoring the factorials gives

    det[binom(a_i,y_j)] = (∏ a_i! / ∏ y_i!) · det[1/(a_i−y_j)!],

with reciprocal factorial zero at negative arguments. By the type-A reflection principle, d! times the last determinant counts d-step walks of coordinate decrements from a to y that keep coordinates strictly increasing. For clarity, expand the determinant over permutations of y. Ignoring the chamber, each term counts the multinomial number of decrement walks to that endpoint. At the first equality of two coordinates, exchange the remaining tails of those coordinates. This is an involution preserving the first collision and reversing the endpoint permutation sign. In a walk without equality the final order cannot change, so only the increasing endpoint survives. This proves nonnegativity and makes the absolute value in this part of the deck formula unnecessary.

Write λ_i=a_i−y_i. Since the starts are consecutive, strict order of the coordinates is equivalent to the decrements λ_i forming a weakly decreasing sequence. A surviving walk adds one box at a time to a partition, so for fixed λ its count is f^λ, the number of standard tableaux of that shape. All partitions of d are eligible when d≤r≤t/2 and m≥r, conditions that hold here. Thus the port-leaf contribution for d deletions is exactly

    F_d = (1/d!) ∑_(λ partition of d) f^λ ∏_(i=1)^t (a_i)_(λ_i),

where parentheses denote falling factorials and empty factors equal one. The other deletions may occur arbitrarily among the B=b−t+q nonport vertices. Summing over state, marker, and marker-leaf deletion choices by the binomial theorem gives the exact part of the deficit from cards with every port present:

    D_r^(0) = ∑_(c=0)^r binom(B,c) F_(r−c).

The summation here is legitimate for an unmatched count because the determinant is nonnegative in every bucket with j=0; each nonport factor is itself a nonnegative choice count. Card buckets with different numbers of surviving ports cannot mix.

## 2. Uniform estimate and the omitted-port error

Robinson–Schensted identifies involutions with the diagonal pairs of standard tableaux, so ∑ f^λ=I_d. For d≤r all d falling factors belong to [m−r,m+t]. Uniformly this gives

    F_d = (m^d I_d/d!) · (1+O(r(t+r)/m)).

For sufficiently large n the error tends to zero, even at the upper end of the stated r range. The c=0 term is asymptotic to m^r I_r/r!. For the upper bound, use I_(r−c)≤I_r by adjoining fixed points; the c-term is at most the same main term times binom(r,c)(B/m)^c and the uniform falling-factor error. Therefore

    D_r^(0) = (m^r I_r/r!) · (1+O(rB/m+r(t+r)/m)).

Here B/m=O(1/t), so the relative error is O(r/t). Also mt/n=1−O(1/t²), from n=b+tm+binom(t,2)+q, and binom(n,r)=n^r/r! times 1+O(r²/n). After normalization the main term becomes (I_r/t^r)(1+O(r/t)).

For cards omitting ports, the normalized unmatched count is at most the fraction of r-subsets meeting the t ports, which is ≤rt/n by the union bound. Relative to I_r/t^r this is at most rt·t^r/n. In the stated range t^r≤2^(t/2) and n≥2^t for large t, so the error is exponentially small. This controls all omitted-port terms without taking absolute values inside their star-column determinants and without a uniform claim for r of order t. Combining the two contributions proves the formula.

## Attribution and audit

The chamber cancellation is the classical [Gessel–Zeilberger reflection principle](https://doi.org/10.1090/S0002-9939-1992-1092920-8); [Gessel–Viennot](https://doi.org/10.1016/0001-8708(85)90121-5) give the broader binomial determinant and lattice-path background. For the involution correspondence see [Knuth's primary paper](https://sites.math.washington.edu/~billey/classes/561.fall.2021/past.articles/Knuth.1970.pdf). [Ivanov](https://arxiv.org/abs/2608.11930v1) supplied the prior near-full parity mechanism for ordinary one-deletion cards. [Zinchenko](https://arxiv.org/abs/2611.13728) studies a different two-card-type regime, not the general conjecture. Targeted checks did not establish earlier occurrence of this rate for the exact constructed family or an accepted general resolution. No priority claim.

Direct audit: the factorial extraction uses nondiagonal permutation terms before reflection, the tableau count is for ordinary distinct residuals rather than ordered deletion histories of individual leaves, and the omitted-port fraction bounds unmatched occurrences in a single parent. No independent review, formal verification, or publication on main.
