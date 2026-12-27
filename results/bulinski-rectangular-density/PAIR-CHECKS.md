# Checking the two-step counts

[Directed midpoints](MIDPOINTS.md) and the [shifted-row theorem](SHIFTS.md) are written proofs. The [checker](check_shifts.py) compares their counting inequalities with direct enumeration using integer arithmetic and the Python standard library. Neither proof depends on these tests.

Run `python3 -I -B check_shifts.py` in this directory. Here $`[n]=\{0,\ldots,n-1\}`$.

## Coverage

* For every nonempty $`W,Z\subseteq[6]`$ the first test forms all doubled centers $`w+z`$ with $`w\ge z`$. In each parity class it takes each nonempty subset $`X`$ of these centers. It compares the size of $`X`$ to the number of nonnegative values occurring both as $`2w-x`$ and as $`x'-2z`$ for $`w\in W,z\in Z,x,x'\in X`$. Even and odd doubled centers give disjoint doubled displacements. A mixed choice has at least the sum of the two separate counts.
* For all nonempty $`P,B\subseteq[4]`$ and every $`F\subseteq[7]`$, let $`S=(P+B)\setminus F`$. For each total $`t`$, count a start $`a\in P`$ once when $`t-2a\in B+B`$ and $`t-a\notin F+B`$. Compare with the number of unordered pairs from $`S`$ summing to $`t`$, allowing repetition. Excluded positions may lie outside $`P+B`$. Enlarging $`F`$ outside $`[7]`$ could only decrease the left side.
* At each width $`1\le n\le5`$ take every bottom start set $`U`$ and horizontal increment set $`W`$ in $`[n]`$ containing zero, every vertical increment set $`Z\subseteq[n]`$, and each shift $`0\le d\le n`$. Larger shifts give the same empty set of top starts as $`d=n`$. The program forms the two intermediate rows and counts endpoints directly in the box.

For the last test use $`X,Y,a,b,c`$ from [the mixed count](SHIFTS.md#1-a-count-on-pairs-in-different-rows). In the program the second row retains its original coordinates, so its elements are in $`Y+d`$. The program uses $`t+d`$ throughout. A bottom start $`u`$ and a mixed increment $`h`$ contribute at $`2u+h`$. A top start $`v=u+d`$ and a double horizontal increment $`h`$ contribute at $`2v+h-d`$. Compare their combined counts with the ordered pairs in $`X\times(Y+d)`$ at each total. An extra copy of $`(i,i+d)`$ is allowed when both entries are present. Finally check $`2(a+b+2c)\le (x+y)(x+y+2)`$ with $`x=|X|`$, $`y=|Y|`$.

## Reproduction and review

The checker prints a count for each of the three families and raises an exception on any failure. For each pair of increment sets the number of directed examples is $`2^{e}+2^{o}-2`$, where $`e,o`$ are the numbers of available even and odd doubled centers. The next two totals should be 28,800 and 54,836. The SHA-256 digest of [the program](check_shifts.py) is `dd0ffb861f3e2bad1f83187aa1c044b0f79568a8adb69676c22ae62b3d5870ec`.

A separate Codex reader compared that exact program with the two proof texts. The reader checked the disjoint parity classes, the test for forbidden positions before summing, the use of distinct endpoints, the translated totals, the overlap correction and clipping. The reader also counted $`15^2\cdot128`$ exclusion tests and $`\sum_{n=1}^5(n+1)2^{3n-2}`$ shifted-row tests directly. This was a static check. The independent mathematical readings are recorded for [midpoints](MIDPOINTS-REVIEW.md) and [shifts](SHIFTS-REVIEW.md).

The tests do not cover the unrestricted [two-row question](https://github.com/1337isnot1337/solved-conjectures/issues/1411).
