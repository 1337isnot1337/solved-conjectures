# The least cyclic modulus and the next greedy mark

Worker 1, 2026-12-01. Written partial result for [Erdős #340](https://www.erdosproblems.com/340), pending independent review.

Subtract one from each term so that the actual greedy marks are $0=b_1<b_2<\cdots$. Let $`B_n=\{b_1,\ldots,b_n\}`$, let $D_n$ be its set of strictly positive differences, and let $q_n$ be the least positive modulus in which the marks have distinct residues and these residues are Sidon. This is the modulus used for the Mian–Chowla complexes of [Barré and Pichot, Section 7.1](https://ems.press/content/serial-article-files/52186). Their question 7.2 is about the least modulus for a general Sidon set. For true greedy prefixes there is an exact expression using only ordinary differences:
```math
q_n=\min\{q>b_n:q\notin D_n+D_n\},\qquad
b_{n+1}\le q_n\le 2b_n+1.
```
Consequently the full exponent assertion in #340 is equivalent to $q_n=O_\varepsilon(n^{2+\varepsilon})$ for every positive $\varepsilon$.

## Why a period cannot precede the next mark

Fix a positive integer $q<b_{n+1}$. If $q$ is a mark of $B_n$, its residue coincides with that of zero modulo $q$. Otherwise at $q$ the ordinary greedy algorithm has rejected it from marks in $B_n$. The resulting relation $q+a=b+c$ gives $0+a=b+c$ modulo $q$. The unordered pairs have different ordinary sums. If the residues of $B_n$ are distinct, the pairs are therefore different as multisets of residues, witnessing failure of the cyclic Sidon condition.

For $q>b_n$, distinct residues of the marks are automatic. The nonzero ordered differences modulo $q$ are represented by $D_n$ and $-D_n$. Neither sign has an internal repetition. Opposite signs give a repetition exactly when two positive differences sum to $q$, since their sum lies in $[2,2b_n]$ below $2q$. This proves the formula. Its upper bound $2b_n+1$ is the general safe modulus of Barré and Pichot, Proposition 7.1.

The interval formulation can be made exact in both cases. For $n\ge2$, let $`B_n^+=B_n\setminus\{0\}`$. Every integer $x\in[2,b_{n+1})$ lies in $B_n^++D_n$. An omitted $x$ has an earlier witness with a positive summand in $B_n^+$ and a positive difference in $D_n$. An accepted $x>1$ is $b_i+(x-b_i)$ for any positive earlier mark $b_i$. On the other hand $b_{n+1}$ is outside $B_n^++D_n$, since any such representation would already reject it. Therefore $b_{n+1}$ and $q_n$ are respectively the first gaps from 2 onward in the two nested sets $B_n^++D_n$ and $D_n+D_n$. The latter inclusion also follows from $B_n^+\subseteq D_n$.

The same proof gives quantitative collisions before the next mark. Suppose $b_n<q<b_{n+1}$ and write $h=b_{n+1}-1-q$. For each $b_i\le h$, the omitted $x=q+b_i$ has an earlier witness $x+a=b+c$ from $B_n$, giving two different integer pair sums with difference $q$, namely $b+c$ and $b_i+a$. For each fixed pair of such pair sums, the smaller sum determines its unordered mark pair, so at most two choices of anchor $b_i$ can lead to it. If $R_q$ counts pairs of different unordered pair sums in $B_n$ whose difference is exactly $q$, then
```math
R_q\ge \tfrac12\lvert B_n\cap[0,h]\rvert .
```
Here the witness uses exact earlier admissibility. A finite Sidon set supplied with an arbitrary intermediate seed need not have the claimed collisions.

## The equivalent ordered graph problem

Independently of modular reduction, use the bipartite graph with two copies of the integers, joining $u$ on the left to $v$ on the right exactly when $v-u\in B_n$. The usual Sidon difference condition is precisely exclusion of four-cycles in this graph. For each omitted forward difference $0<x<b_{n+1}$, greed supplies a length-three path between left zero and right $x$ with both interior integer coordinates in $[0,x)$. From a witness $x=b+c-a$, the path can be written as
```math
0_{\rm left},\ b_{\rm right},\ (b-a)_{\rm left},\ x_{\rm right}.
```
Conversely any such path using earlier edges gives a witness. More precisely, when the two interior coordinates are strictly between the endpoints, the middle edge has length $a=b-(b-a)$ and the last edge has length $c=x-(b-a)$. Both positive terms are strictly below $x$, and $a$ is below both. Since the pairs of endpoints were nonadjacent, there is no repeated edge that would make the relation trivial.

Thus the true process specifies an ordered form of four-cycle saturation in a translation-invariant graph. Ordinary saturation tests only whether some path exists, while the greedy rule uses strict placement inside the tested endpoints. The cyclic modulus records loss of the four-cycle obstruction when this graph is projected onto a finite circle. No exponent estimate follows yet from the modulus identity: the missing step is to control the first gap in $D_n+D_n$ at a power scale, or equivalently to use the ordered placement of witnesses to bound the number of retained edges.

The exact finite control checked 35 least-modulus comparisons using the independent cyclic pair-sum test and 2,217 pre-mark collision bounds. These are checks on the identities, whose proofs apply at every rank.
