# The order in uniformity seven for all edge counts

For [Chung and Erdős's question, BDST Question 6.1](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=28), write $`N=\binom n7`$ and $`L=\log n/\log(N/e)`$, interpreting L as infinity at N. Let $`\mathrm{un}_7(n,e)`$ denote the largest number of edges in one simple seven-uniform hypergraph occurring in **every** n-vertex seven-uniform host with e edges. We obtain
```math
 \mathrm{un}_7(n,e)\asymp
 \begin{cases}
 1 & 1\le e\le n^3,
 \\ (e/n^3)^{1/4} & n^3\le e\le n^{53/11},
 \\ (e/n^4)^{5/9} & n^{53/11}\le e\le n^{41/8},
 \\ (e/n^2)^{1/5} & n^{41/8}\le e\le n^{57/11},
 \\ e^{3/4}/n^{13/4} & n^{57/11}\le e\le n^{37/7},
 \\ (e/n)^{1/6} & n^{37/7}\le e\le n^6,
 \\ \min\{N,L e^{7/6}/n^{37/6},L e^{1/7}\} & n^6\le e\le N .
 \end{cases}
```
At zero the answer is zero. The implicit constants are uniform. The new term with exponent $`5/9`$ crosses the boundary at $`n^5`$ between two natural density intervals. The [formula for larger uniformities](interval.md) on the upper interval would predict the wrong order here.

## Proof

The [first interval](first.md) gives both bounds through $`n^4`$. For $`n^4\le e\le n^{57/11}`$ use [the extra transition](seven-first.md) and for $`n^{57/11}\le e\le n^6`$ use [the last two phases](seven-finish.md). Both proofs have computer-assisted lower bounds. See the [starting pair lemma](seven-start.md) and [reproduction notes](sources.md). Equating the powers in adjacent rows gives the displayed transition points.

For $`n^6\le e\le n^{7-\epsilon}`$ with sufficiently small fixed positive $`\epsilon`$, L is comparable to one and the [dense theorem](README.md) applies. For $`n^{7-\epsilon}\le e\le N/2`$ take $`\epsilon`$ small enough that the small class size in [BDST, Theorem A.3](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=30) is at least two before rounding. The theorem gives a fixed union of complete partite systems with
```math
 \gg (e/n)^{1/7}n^{1/7}\frac{\log n}{\log(n^7/e)}
 \asymp L e^{1/7}
```
edges. The logarithmic denominators are comparable since $`N/e\ge2`$, and $`e^{1/7}\le e^{7/6}/n^{37/6}`$ in this range. A clique on $`O(e^{1/7})`$ vertices bounds the number v of nonisolated vertices in any unavoidable pattern. If it has m edges, a random e-edge host gives $`1\le n^v(e/N)^m`$ by counting injections, so $`m\le Lv`$.

Finally for $`N/2\le e\lt N`$ use the [near-complete estimate](https://github.com/1337isnot1337/solved-conjectures/blob/d6882b7c09c4ad837bcdcacd22d200387345ec0c/research/unavoidable-near-complete/proof.md), since $`\log(N/e)\asymp (N-e)/N`$. The complete hypergraph itself suffices at N.
