# Near-transversals through order thirteen

**Theorem.** Every Latin square of positive order $n\le13$ has $n-1$ entries with distinct rows, columns and symbols. For $2\le n\le20$ there are at least $n-2$ entries with those properties.

Best, Pula and Wanless proved the first statement through order eleven in the more general setting of Latin arrays in Theorem 14 at https://arxiv.org/pdf/1911.05936#page=10 . Their account explains the computational difficulty at order twelve. We use the fact that a row-symbol or column-symbol pair in a Latin square determines an entry just as a row-column pair does. Our argument does not extend the order range for arbitrary Latin arrays.

## Two small arrays suffice

Let $m$ be the maximum size of a partial transversal. If $m\le n-2$, the splitting theorem at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/SPLIT.md gives closed partial Latin arrays of parameters $h,k$ with $h+k\le m$.

Here a closed array of parameter $h$ has $h+1$ rows, $h+2$ columns and $h$ symbols. It has a matching using all the symbols. For each such matching, both cells in its unused row and its two unused columns must be filled. This is a condition on all the matchings in a partial array, without reference to how we found them.

**Finite lemma.** Every closed array has parameter at least six.

The lemma is a small computer-assisted exhaustion. Normalize one matching to the diagonal. Starting with the two cells required by that matching, fill a required cell with any legal symbol, considering just one representative for symbols still confined to their initial diagonal cell. A confined symbol forces that diagonal cell in every full matching. Its row and column cannot be requested. Simultaneously renaming all such rows, columns and symbols preserves the current assignments.

After every placement require both omitted cells of every newly available full matching. Such an obligation can never disappear in an extension. An empty domain or more than $h$ required or assigned cells in a row gives a contradiction. Every branch for parameters zero through five closes in this manner. The reproducible algorithms and counts are at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/half-audit.md .

It follows that $m\ge12$ and $n\ge14$ whenever at least two entries are missing. With at least three entries missing the three-array version gives $m\ge18$ and $n\ge21$. These are the two assertions of the theorem.

## Where the finite lemma stops

A closed array at parameter six exists. Here each dot denotes an empty cell.

```text
AF....DB
CB.E...A
.AC..D..
E..D..FC
F...E.C.
...CAF..
..B...AD
```

It has 24 full matchings, of which 4, 4, 3, 4, 3, 3 and 3 omit the respective rows, in order. Every filled cell is used by some matching and required by another. All eight columns can be omitted. This establishes sharpness of the bound in the finite lemma. The array by itself gives no counterexample to the near-transversal conjecture.

The question at https://github.com/1337isnot1337/solved-conjectures/issues/2443 asks for $n-1$ entries in every order. Montgomery proved this for sufficiently large $n$ at https://arxiv.org/pdf/2310.19779#page=3 . The present calculation does not cover the remaining intermediate orders.
