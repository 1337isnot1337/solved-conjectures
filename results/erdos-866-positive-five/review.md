# Verification record for C3

The original [proof](proof.md), programs and author audit date from 11 December 2026. A separate code review on 12 December caught a circular bound in the second program. No mathematical refereeing is claimed. The later [Lean verification](../../docs/verification/shared-lean-20261218.md#erdos866positivefive) covers the eventual formula, the extremizers on a tail and failure at 12. The [temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) allows publication with that limitation disclosed.

## Reproduction

Run from the directory containing the two sources. Use GCC or Clang on a platform with 128-bit unsigned integers. The second implementation uses assertions and rejects builds which disable them.

```sh
g++ -std=c++20 -O2 -Wall -Wextra -Werror verify.cpp -o verify
./verify
clang++-17 -std=c++20 -O3 -Wall -Wextra -Werror -fsanitize=undefined -fsanitize-trap=undefined crosscheck.cpp -o crosscheck
./crosscheck
```

Observed with GCC 13.3.0 and Clang 17, respectively, with successful exits and no diagnostics

```text
No least failure for 13 <= n <= 64.
Windows by surplus: 52152 5931 251. Later even cases: 2375244.
Fifth even cases: 4413960. All checks passed.
```

```text
Positive graph proof of the base complete.
window 52152 5931 251 late 2375244
fifths 4413960
```

SHA-256 of the checked sources

```text
b8cff338fb89887040dd8eb6190c5360ce7215ffeaacb5cda38ea85bed4b4de5  verify.cpp
754365ee1d2f9caa3761155eca564797fb426d326a264e5522a20b7176cb282c  crosscheck.cpp
```

## Prefix bound in the second program

The former search applied the proposed bound at the root and returned immediately for each $n$ from 13 to 64. The corrected search only uses the even-prefix bound for $`L\lt 2n`$. Then $L/2$ is a smaller index, covered by the trivial bound below 13 or by an earlier iteration. An assertion checks that both choices for the first label are explored at every $n$. Restoring the old pruning condition trips this assertion. The first program already used strictly smaller prefixes.

## Different checks of the finite assertions

[verify.cpp](verify.cpp) uses reflection at $2n$, searches on the largest pair sum and branches on individual missing labels. [crosscheck.cpp](crosscheck.cpp) instead reveals labels in decreasing order in the original positive coordinates. When the smallest sum $a+b$ appears, a new witness must have three larger vertices forming a triangle in the common neighborhood of $a,b$ in the sum graph. Every possibility has $b\le n-3$ since the fourth vertex is at most $n-1$. The graph code permits the fifth vertex to exceed $n$. It also tests the $n=12$ boundary example by plain enumeration.

For the short windows, reflection at 92 suffices for the second implementation. If five increasing integer vertices have all sums in $[0,45]$, their second vertex is positive, their fourth is at least 3 and their largest is at most 42. Thus reflecting them at 46 yields positive vertices, and conversely the reflected vertices from the positive test meet the required cap of 64.

For extensions the second program represents an odd label $2i+1$ by bit $i$. Given the three vertices $x,y,v$, write $r=(y-x)/2$ and $s=(v-x)/2$. If the split pair is $p\lt q$ with $p+q=2u$ and the two sums with $x$ have indices $i,j$, then $i+j=x+u-1$. Their six cross sums have indices $i,j$ and the two translates by $r,s$. The program constructs these sets, removes immutable labels and checks for a set of holes meeting every surviving constraint. Disjoint constraints need separate holes. The remaining cases are checked by exhaustive branching. This implementation uses no shortcut based on the size of the interval of splits.

These tests share the mathematical reduction and the starting parameters. Agreement can detect implementation mistakes but cannot detect every error in the reduction.

## Mathematical checks

* **Statement.** The original problem uses the threshold surplus. The starting example is due to Erlbacher. The [source record](prior-art.md) separates the arbitrary-integer theorems from the positive question.
* **Small prefixes.** An exploratory version imposed positive reflected surplus even when fewer than 13 original pairs remained. That condition was unjustified. Both final checks use the trivial bound of twice the remaining number of pairs in this range and were run afresh.
* **Endpoints.** For $n\ge65$, $M\lt m$ implies $M\le(n+31)/2$, so $2M-32\le n-1$. The fifth label case uses at least 13 possible splits at $M=104$. The first extra label after a dense window has at most eight odd holes to contend with. A hole can block at most three splits, even when several pair sums coincide.
* **Last triangle.** The bound on $B$ forces the middle term of the first triangle above $n/2$. If there is another term, the next triple is a triangle whose largest associated vertex is too small. If there is none, the triangle-free initial sequence has length $z(n)+d$, forcing $d=0$. This uses the entire initial sequence.
* **Large sets.** In the computation-free proof the four shifts must be distinct and positive. Their subset sums need not be distinct. Only the five resulting vertices must be distinct. The density estimate is uniform over translated intervals, so it applies even if the first usable half depends on the set.
