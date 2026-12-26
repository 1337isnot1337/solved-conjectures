# Definitions and conventions

All names below belong to `Prove2MeErdosReveszLongestHeadRuns`. The natural numbers include zero. A supremum over a finite collection of natural numbers is its maximum when nonempty and zero when empty.

## Draws and dates

A `Draw` is a function ω from the natural numbers to the closed real interval [0, 1]. The measure `drawLaw` is the countable product of volume on this unit interval, one copy for each natural index. Thus the coordinates are independent and uniform on [0, 1].

Coordinate i describes toss i + 1. It is a head if ω(i) < 1/2 and a tail if ω(i) ≥ 1/2. Equality counts as a tail.

For a draw ω and a natural number j, take the largest date i + 1 among indices 0 ≤ i < j with ω(i) ≥ 1/2. Use date zero if there is no such index. The value `headSuffix ω j` is j minus that date, with natural-number subtraction. It counts consecutive heads ending at the end of the first j tosses. It is zero for j = 0 or for a prefix ending in a tail, and j if all j tosses are heads.

For a draw ω and a natural number n, let L be the supremum of `headSuffix ω j` over dates 1 ≤ j ≤ n. Then `longestMultiplicity ω n` is the number of those dates j for which both L > 0 and `headSuffix ω j` = L. Each tied longest positive run contributes its endpoint once, including a run ending at n. No following toss is required. The count is zero for n = 0 or when the prefix has no heads.

## Thresholds and real quantities

For any function k from the natural numbers to the natural numbers and any natural n, `previousDate k n` is the largest m with 1 ≤ m < n and k(m) ≤ k(n), or zero if none qualifies. An equal threshold qualifies. The search excludes date zero and n itself.

For any real y, `phi y` is φ(y) = y − 1 − log(y), using the real natural logarithm. The real logarithm here is zero at zero and takes the value log(|y|) at a negative argument.

For natural n and r, `latticePenalty n r` is the real infimum

```math
P(n,r) = \inf_{h\in\mathbb N,\ h\ge 1}
  \varphi\!\left(\frac{n}{2^{h+1}r}\right).
```

The set consists of the displayed values for every positive integer h. The first power of two is 4. The definition takes an infimum without selecting a minimizing h.

For any k as above and any natural n, put r = k(n). Let g be n minus `previousDate k n`, subtracting after conversion to real numbers. Put w = min(1, rg/n). Then `seriesTerm k n` is the real number

```math
a_k(n) = \frac{w\,(1/2)^r}{\sqrt{r}}\,\exp\!\bigl(-r P(n,r)\bigr).
```

In the real formulas natural arguments are converted to reals where they enter real arithmetic, and the powers have natural exponents. The square root is the nonnegative real square root. Real division by zero returns zero. Thus if n = 0 or r = 0, every argument of φ in the infimum is zero, P(n,r) = −1, and the series term is zero. These definitions impose no positivity, growth or monotonicity condition on k.
