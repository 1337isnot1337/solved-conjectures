# A limit on recursive modular constructions

A possible construction puts the roots into residue classes. The low digit of a square sum identifies the unordered pair of classes. One more digit distinguishes choices of summands from two different classes. Sums inside a single class can be sent to another such test, with a different prime. Even a tree of these tests, with unrestricted depth and very unequal class sizes, cannot reach the exponent in #773.

## Counting theorem

Use an interval of $L$ consecutive integer arguments at a node. At the root the polynomial is $P(x)=x^2$ and $L=N$. Choose a prime $p$ with $2\le p\le L$ and partition the selected arguments by their residues. Within a residue class write $x=r+pt$ and use the interval of possible integer quotients $t$ at the next node. Its length is at most $\lceil L/p\rceil$. The child may use the restricted polynomial, normalize it by subtracting a constant or dividing out a fixed common factor, and choose a fresh modulus. The bounds below in fact need only that the values within a class have a fixed residue modulo the current prime.

Assume each node with more than one selected argument splits. Let $K,D\ge1$ be bounds for the following two multiplicities throughout the tree.

1. For each value modulo $p$, at most $K$ unordered pairs of occupied residue classes give that sum of labels. The label of class $r$ is $P(r)$ modulo $p$. Include the diagonal class pair.
2. Inside any fixed pair of *different* classes, at most $D$ choices of one argument from each give the same sum of values modulo $p^2$.

Then the number of selected roots is
```math
O\!\left(K^{1/2}D^{1/6}N^{2/3}\right)
```
with an absolute implied constant. In particular, keeping both ambiguity bounds subpolynomial cannot certify a near-linear construction. The conclusion also applies if classes are assigned abstract labels and the second digit is any symbol with at most $p$ values once the first is fixed.

**Proof.** Let $R$ denote the number of occupied classes and let $n_r$ be their sizes. Counting unordered class pairs gives $R(R+1)/2\le Kp$. For distinct $r,s$, all $n_rn_s$ sums have the same low digit, so $n_rn_s\le Dp$. Except for a largest child every class therefore contains at most $\sqrt{Dp}$ arguments. Each contains at most $\lceil L/p\rceil\le2L/p$ by its position in the parent interval. The total population outside one largest child is at most
```math
\sqrt{2K}\min\{\sqrt D\,p,\,2L/\sqrt p\}
\le 2^{7/6}\sqrt K\,D^{1/6}L^{2/3}.
```
Here the minimum is at most the weighted geometric mean with weights one third and two thirds. Follow a largest child, charging all other arguments at their first departure from this path. At each split the remaining interval has length at most $\lceil L/2\rceil\le 2L/3$ for integer $L\ge2$. Summing the resulting geometric series and including the final argument proves the bound.

If the ambiguity bounds vary, apply the same argument with the maximum of $K_v^{1/2}D_v^{1/6}$ on the chosen path, where the two factors are measured at the *same* node $v$. Consequently any near-linear set passed through such a tree has a node on that path with $K_v^3D_v\ge N^{2-o(1)}$. The argument allows ties for the largest child.

**Remaining possibility.** An integer equality requires agreement of every digit. A construction can allow large ambiguity modulo $p^2$ and disambiguate the mixed pairs at later digits, or couple several modulus tests. Neither operation satisfies the bounded-multiplicity hypotheses automatically. This leaves the unrestricted problem open.
