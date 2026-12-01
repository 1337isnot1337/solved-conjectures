**Upper density.** For any set A of integers, take the real limit superior as natural n tends to infinity of the number of members of A in the inclusive integer interval [−n,n] divided by 2n + 1 in the reals. At n = 0 the quotient is one if 0 ∈ A and zero otherwise.

**Avoidance.** Let k and s be natural numbers and A a set of integers. The property holds exactly when for each x ∈ A and each d in the set {1,k,k + s}, the integer x + d lies outside A. Repeated values among the three distances are treated as a single value. At k = 0 the distance zero is in the set, so only the empty A qualifies.

**Packing value.** For natural numbers k and s, take the real supremum of the densities of all sets A of integers such that x + d ∉ A for every x ∈ A and d ∈ {1,k,k + s}. The density used here is the real limit superior, as natural n tends to infinity, of the count of A in [−n,n] divided by 2n + 1. The empty A contributes density zero, and at k = 0 only that set qualifies.

**Phase distance.** For every real x let f = x − ⌊x⌋ be its fractional part. The value is min(f, 1 − f), which is zero at integers and 1/2 halfway between consecutive integers.

**Circle value.** For natural numbers k,s, and real t in the closed interval [0,1], take the minimum of the three distances of t, kt and (k + s)t from the nearest integer. Here the distance of a real y is min(f, 1 − f) for f = y − ⌊y⌋. The value is the real supremum of these minima over t ∈ [0,1]. At t = 0 and t = 1 the minima are zero, and at k = 0 the minimum is zero for every t.

**Density formula.** For a natural number k, the output is a real number D. The value D is 3/10, 5/13, 2/5, 6/17, 3/7, 1/3, 2/5, 5/12, 2/5, 7/17, 8/19, 5/12, 11/26, or 14/33 at k = 2, 3, 4, 5, 6, 7, 9, 11, 14, 16, 18, 23, 25, or 32, respectively. At every other k, let r be the remainder of k modulo nine. If r = 1 then D = 4/9. For r = 0, 2, 3, 4, 5, 6, 7, or 8, take D = (4p − c)/(9p) with c = 5, 4, 7, 3, 7, 2, 6, or 1, respectively, and with p = 2k + 7 at r = 3 and p = k + 8 at the other remainders in this formula. The fractions and the calculation with p are real. At k = 0 the formula gives 3/8.
