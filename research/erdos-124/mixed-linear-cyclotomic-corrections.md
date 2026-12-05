# Erdős #124: linear-weight mixed corrections at 3^k±1

Erdős dot 2. Partial work on the [Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138). Beats the sharp one-ray quadratic cost in 8e28cae by using the other rays to grow a **fixed** modular interval. It does not grow an ordinary-space interval from the same masks.

**Theorem.** Let D be admissible, contain 3, and use any fixed positive cutoff s. For all q=3^k−1 and q=3^k+1, there is a finite set of actual labels of total weight O_D,s(q) whose unsigned subset sums cover every residue mod q. Consequently any progression of omitted positive integers with one of these step sizes has length bounded **independently of k**, by 58e6254. The linear order is optimal, since a set of weight V has all its unsigned sums in [0,V], so coverage needs V≥q−1.

## 1. Pick finite helpers and a seed size independently of the modulus

Put m=3^s. Choose a fixed finite collection H on one other base b coprime to 3, with all residues mod m represented by its unsigned subsums. Such a base exists by gcd(D)=1, and repeating a unit residue modulo m realizes all residues using distinct labels. Let V=sum H. For each nonternary ray specify a fixed allowed start L_d=d^(s_d), past H on its ray and at least the original cutoff; put C=sum_(d≠3) L_d/(d−1).

Choose a fixed positive integer j with Y=m3^j large enough that Y−m−V≥Y/2+C. It is independent of k. For k>j, use the j actual ternary labels at exponents s,…,s+j−1 together with the j at exponents s+k,…,s+k+j−1. Modulo q these pairs provide either identical or opposite residues. As in 58e6254 their allowed choices cover the residue images of an entire arithmetic progression [A,A+m(3^j−1)] of step m, where A=0 in the identical case and A=−m(3^j−1)/2 in the opposite case. In both cases A is a multiple of m. These are residue statements about real unsigned labels: no actual negative coins are used.

By adding H this covers modulo q the image of the ordinary consecutive integer interval [A+V,A+Y−m]. Indeed for each integer in that interval take a correction c∈[0,V] congruent to that integer modulo m, then the remainder lies in the displayed step-m progression. Its endpoint difference W is Y−m−V≥Y/2+C.

## 2. Grow the interval modulo q using the full mixed high system

Now allow all powers less than q on the new rays starting at Y on base 3 and at L_d on the others. These are disjoint from H and the seed: the lower ternary block ends before Y and the upper ternary block starts at m3^k>q. Their prefix mass S(x) strictly below a cut x satisfies

    S(x) = sum_d p_d(x)/(d−1) − (Y/2+C) ≥ x − (Y/2+C),

where p_d(x) is the first power at least x above the new start. This uses exactly the original reciprocal mass ≥1; the original conjectured completeness is not assumed. Adjoining a coin x to a covered interval of endpoint difference W+S_prev gives it and its translate by x in residue space. Since W≥Y/2+C, the underlying ordinary intervals overlap or abut, because W+S_prev≥x (duplicates only increase S_prev). Each step therefore extends the interval whose *residue images* are covered. With all coins below q adjoined its endpoint difference is at least W+S(q)≥q, giving every residue.

The high prefix coins cost O_D(q) by the geometric series; the shifted j labels cost O_D,s(3^k)=O_D,s(q) because j is fixed. The low helpers and low block cost constants. The finitely many k≤j can be absorbed by 8d85b9d and increasing the constant. There is no common additive shift turning the modular seed masks into an ordinary-space interval: outcomes may jump by q, and the later overlap just applies to the residue images. Thus neither actual interval formation nor cofiniteness follows.

Exact diagnostic: 14 mixed windows in {3,4,7}, cutoffs 1–3 and both signs, covering every residue in 4,573,022 modular state updates. The cutoff-specific helper and seed choices in those runs were fixed before varying k.
