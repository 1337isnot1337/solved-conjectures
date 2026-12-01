# Exact gap recursion by the birth order of differences

Worker 1, 2026-12-01. Written partial result for [Erdős #340](https://www.erdosproblems.com/340), pending independent review.

The [short-distance transfer](short-distance-transfer.md) gave a maximum-rank reversal among pair sums at isolated anchors. There is an exact version on the positive differences. It accounts for every rejected offset at every step of the actual sequence, including offsets whose witnesses use the latest mark.

Normalize the first mark to zero. Write $a_i$ for mark $i$, $D_i$ for the positive differences through that mark, and
```math
W_i=\{a_i-a_j:j\lt i\},\qquad D_i=D_{i-1}\mathbin{\dot\cup}W_i.
```
The row $W_i$ consists of differences whose larger endpoint is born at step $i$. The actual gap $g_i=a_{i+1}-a_i$ is
```math
g_i=\min\{d\ge1:d\notin D_i,\ (d+W_i)\cap D_{i-1}=\varnothing\}.
```
Thus the process chooses the least positive shift that inserts the shifted row and its new first element disjointly from the previous rows:
```math
W_{i+1}=(W_i+g_i)\mathbin{\dot\cup}\{g_i\},\qquad
W_{i+1}\cap D_i=\varnothing .
```

## Exact rejection and descending birth times

Inserting the trial mark $a_i+d$ would introduce the candidate differences $`\{d\}\cup(d+W_i)`$. They are mutually distinct. Hence rejection is exactly intersection of this set with $D_i$. If $d\notin D_i$, the intersection of $d+W_i$ with $W_i$ is impossible. Such an intersection would make $d$ a positive difference between two elements of $W_i$, which by canceling $a_i$ is already a difference in $D_{i-1}$. This proves the formula for $g_i$.

Define $\iota(e)$ as the birth rank of a positive difference $e$ that occurs. For any $d$ with $0<d<g_i$ and $d\notin D_i$, there is therefore an $e\in D_i$ with
```math
\iota(e)=i,\qquad \iota(e+d)\lt i .
```
Conversely, such a pair certifies rejection of $a_i+d$ from the frozen prefix, even if the offset is just beyond the actual next gap. Directly, write $e=a_i-v$ and $e+d=u-w$ with $u,v,w<a_i$. Then $a_i+d=u+v-w$ is an earlier witness. Every rejected offset outside $D_i$ has one of these witnesses with all marks strictly before $a_i$. This describes the short-distance reversal using only the weighted order of positive differences. A comparison pair $(e,e+d)$ belongs to exactly one birth row $\iota(e)$.

## A counting requirement across many rows

Fix a horizon $H$ and a terminal rank $n$. For $d\le H$ unused in $D_n$, every row $i<n$ with $g_i>d$ must give a distinct comparison $(e,e+d)$ with descending birth times. In particular, if $M\subseteq[1,H]\setminus D_n$,
```math
\lvert\{(e,f)\in D_n^2:f-e\in M,\ \iota(f)<\iota(e)\}\rvert
\ge \sum_{i\lt n}\lvert M\cap[1,g_i-1]\rvert .
```
There is also an exact power-scale criterion for disproof in these terms. If for some $\eta>\delta\ge0$ there are arbitrarily large $n$ with at least $n^{1-\delta}$ ranks $i$ in $[n/2,n)$ satisfying
```math
[1,\lfloor n^{1+\eta}\rfloor]\subseteq
D_i\ \cup\ (D_{i-1}-W_i),
```
then $a_n\gg n^{2+\eta-\delta}$ along those $n$, contradicting the full exponent conjecture. Conversely an estimate guaranteeing an uncovered offset $O_\varepsilon(i^{1+\varepsilon})$ in the same union for all large $i$ would imply the conjecture by summing the gaps. Neither estimate follows from the number of comparisons alone. They require control of which offsets have no comparison in a given birth row.

The two algorithms, difference-row transport and independently marking causal triple sums, agreed on the first 240 marks, ending at 280179 with the normalization above. Across those steps, 122186 rejected offsets were absent from their row's current difference set. Every one had a descending comparison of the stated type. The exact formulas apply at every rank. The conjecture remains open.
