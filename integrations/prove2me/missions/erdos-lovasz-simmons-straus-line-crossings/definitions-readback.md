# Definitions

Let n be a nonnegative integer. The indices are the integers i with 0 ≤ i < n. Let v assign to each index i a point v(i) = (xᵢ, yᵢ) in the real plane.

## InGeneralPosition

The points are in general position if and only if distinct indices have distinct images under v and every triple of indices i < j < k satisfies

(xⱼ − xᵢ)(yₖ − yᵢ) ≠ (yⱼ − yᵢ)(xₖ − xᵢ).

## lineValue

For real numbers a, b, c and a point (x, y) in the real plane, the line value at (x, y) is ax + by + c.

## crossingCount

Let E be a finite set of ordered pairs of indices, and let a, b, c be real numbers. The crossing count for v, E, a, b, c is the number of pairs (i, j) in E for which

(axᵢ + byᵢ + c)(axⱼ + byⱼ + c) < 0.

## equitablePairCost

For nonnegative integers N and m, let q and r be the quotient and remainder of N divided by m when m > 0. When m = 0, set q = 0 and r = N. The equitable pair cost is

(m − r) · C(q, 2) + r · C(q + 1, 2),

where subtraction of nonnegative integers stops at zero and C(t, 2) is the number of ways to choose two distinct elements from a set of t elements without regard to order.
