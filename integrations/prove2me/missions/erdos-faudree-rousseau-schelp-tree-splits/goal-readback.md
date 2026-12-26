# The theorem in English

All graph orders, deletion counts, sizes, gap widths, gap starts and exponents are nonnegative integers. Graphs are simple and undirected, on n labeled vertices. For a graph G of order n, write M(G,h) for the set of integers s with 0 ≤ s and s + h ≤ n for which it is impossible to delete exactly h vertices and partition the remaining vertices into sets of sizes s and n − h − s with no edge between them. A gap of width w starting at a means w ≥ 1 and all of a, …, a + w − 1 belong to M(G,h). Write N(h,w) for the least order of a tree with such a gap at some start, when it exists.

The assertion has two parts.

## Least tree orders and two gaps

There exists a single real constant K ≥ 0 for which all three statements hold.

**1.** For every h ≥ 1 and w ≥ 1, N = N(h,w) exists and satisfies both bounds
```math
   (2h+w-K)3^h \le N, \qquad 2N+1 \le (4h+2w-1)3^h.
```

**2.** For every w ≥ 1, N(0,w) exists and equals w + 1.

**3.** For every n, h, w, a, b and every tree T of order n, if T has gaps of width w at both a and b for the same h, then, writing B = 2h + w,
```math
   B+\min\{|a-b|,B/3\}-K \le n/3^h.
```
This includes h = 0 and allows coincident or overlapping intervals.

## Number of missing sizes

For every integer r ≥ 0 and every real ε with 0 < ε < 4·3ʳ, there exist positive real constants c and C and an integer h₀ ≥ 1, depending only on r and ε, with the following property. For every integer h ≥ h₀ and every real u satisfying
```math
0 \le u \le (4\cdot 3^r-\varepsilon)h,
```
put
```math
L=\left\lfloor (2\cdot 3^r h+u)3^h\right\rfloor,
\qquad S=h^r(1+u).
```
Both conclusions apply with these same choices of h and u.

For every integer n with h ≤ n ≤ L and every acyclic graph G of order n, including disconnected forests, the number of distinct elements of M(G,h) is at most C S.

If r ≥ 1 or u ≥ 4, then for some integer n with h ≤ n ≤ L there exists a tree T of order n for which the number of distinct elements of M(T,h) is at least c S.

The constants in this part are quantified separately from K in the first part.
