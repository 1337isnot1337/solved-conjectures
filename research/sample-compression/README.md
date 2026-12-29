# How many voters can a short sample specify?

**General compression bounds.** [Yichen Huang, Theorem 1](https://github.com/yichenhuang/VC/blob/dee97d4f8f4363cb012c4ffe2e81189239e31a86/paper-v0.1.pdf), gives a scheme using $`O(d^2)`$ unlabeled sample inputs without side information. The [13 December manuscript](https://github.com/yichenhuang/VC/commit/dee97d4f8f4363cb012c4ffe2e81189239e31a86) precedes this voting result. [Wentao Huang and Guantong Lu](https://zenodo.org/records/25174014/files/Quadratic-Sample-Compression.pdf#page=1) and [Qiaoshu Li](https://doi.org/10.5281/zenodo.25236907) reported schemes of quadratic total size with labels on 14 and 15 December. [Li’s revision](https://zenodo.org/records/25522733/files/Quadratic-sample-compression-v1.0.1.pdf#page=1) credits Yichen Huang.

The number of voters in the construction here can exceed the number of inputs needed to specify them. These results concern different quantities. A lower bound on voters alone cannot rule out linear compression.

[Issue #2456](https://github.com/1337isnot1337/solved-conjectures/issues/2456) · [ProofAtlas rank 218](https://www.proofatlas.ai/open-problems/#problem-sample-compression-conjecture-linear-size-in-vc-dimension) · 14 December 2026

**Update.** The [universal theorem](PROOF.md) now gives the sharp number of first representatives for all VC classes and the sharp fractional Helly order. The examples below use a smaller row bound to exhibit an exact probe threshold.

**Partial result.** A class of VC dimension $d$ can require $2^d+1$ distinct voters for a strict majority built from first consistent representatives, even though $d+1$ probes suffice to specify that vote. The support obstruction survives a finite menu of more general learners, with different probes for each voter. The same class has a proper compression scheme using one point and at most $d-1$ bits. The general linear sample compression conjecture remains open in this investigation.

## Question and model

[Floyd and Warmuth, Section 9.1](https://mwarmuth.bitbucket.io/pubs/J30.pdf) and the [formulation linked by ProofAtlas](https://arxiv.org/html/2410.13012v1) ask for a message of size $O(d)$ for every realizable finite sample from an arbitrary binary class of VC dimension $d$. Here the message consists of a subset of the labeled examples and side bits, both charged. The decoder must agree on the entire sample and may return a function outside the class. A positive answer would match the dimension governing realizable PAC learning up to constants in the size of the retained description.

[Moran and Yehudayoff](https://arxiv.org/abs/1503.06960) sparsify a majority using the dual VC dimension. [Cai et al., Sections 1.1 and 2](https://arxiv.org/html/2611.25011v1) instead use a set of sample inputs, called probes below, to specify a pool. The trace of a concept on the probes is its binary answer vector. Each distinct trace contributes the first concept realizing it in a fixed order. The decoder can use a large vote without transmitting each voter. The December preprints of [Wentao Huang and Guantong Lu](https://doi.org/10.5281/zenodo.25174014) and [Yichen Huang](https://github.com/yichenhuang/VC) report quadratic bounds. The former asks for a vote that works with every choice of representatives in Proposition 2.1 and shows a limitation of one entropy objective in Proposition 10.1.

We test whether one can simplify this approach by keeping a small number of voters. Throughout, weights are nonnegative, sum to one and are fixed across queries. Error at a point means the total weight giving the wrong label there. A strict majority requires error strictly below one half at every sample point.

## One class and two different costs

Fix integers $d\ge 1$, $q=2^{d-1}$ and $N\ge 2q$. The domain consists of all subsets of $[N]$ of size at most $q$. The $N$ concepts are

```math
h_i(A)=\mathbf 1_{\{i\in A\}}.
```

On $d$ points use $2^d$ indices as the distinct binary columns of height $d$. Every row contains exactly $q$ ones, so these are legal points. Shattering $d+1$ points would require at least $2^d$ different indices in each row. Thus the VC dimension is exactly $d$.

There is a proper compressor for **every** realizable sample. If there is a positive example $A$, choose any index consistent with the sample and send its position in the increasing enumeration of $A$, with the example. This takes $d-1$ index bits. Otherwise choose the first index $i$ missed by the union of the negative examples. It exists by realizability. If $i=1$, send the empty message and return $h_1$. Otherwise some negative example contains $i-1$. Send that example and the position of $i-1$ in it. The decoder adds one and outputs $h_i$. The retained label distinguishes the two nonempty cases.

## The support obstruction

For $j\in[N]$ write $S_j$ for the sample of **all** domain points avoiding $j$, each labeled zero. It is realized by $h_j$.

A rule returns a consistent member of the class on every realizable input. Assume that extending the input by examples correctly labeled by the returned member leaves that answer unchanged. This is the batch [collusion-free condition](https://proceedings.neurips.cc/paper_files/paper/2019/file/4dc3ed26a29c9c3df3ec373524377a5b-Paper.pdf). Choosing the first consistent member in a fixed order satisfies it. The condition concerns the learner's output, with no assumption about deletion stability of a compression map.

**Theorem 1.** Fix $m\ge0$ and a menu of $t\ge1$ such rules. If $N>t(2mq+1)$, there is a single $S_j$ with the following property. Each voter may be obtained from any menu rule on any set of at most $m$ inputs from $S_j$, with any realizable labeling of those inputs. Every vote on $s$ distinct such members has maximum pointwise error at least

```math
\min\{1,q/s\}.
```

Consequently strict majority requires at least $2q+1=2^d+1$ distinct members. Error at most $1/4$ requires at least $4q$. These requirements allow arbitrary side information for choosing the probes, rules and weights.

**Proof.** For one rule, call $i$ attainable if some set of at most $m$ probes from $S_i$ returns $h_i$. Its labels necessarily are zero. Choose one witness per attainable index and let $B_i$ be the union of the sets used as its probes. Then $i\notin B_i$ and $|B_i|\le mq$.

For any two distinct attainable indices $i,j$, either $j\in B_i$ or $i\in B_j$. Otherwise their two witnesses have a union of examples consistent with both answers. Applying the extension property twice would give two different outputs on the union. This is the usual [non-clashing teaching](https://proceedings.mlr.press/v98/kirkpatrick19a.html) argument. Counting pairs among $r$ attainable indices gives

```math
\binom r2\le \sum_i |B_i|\le rmq.
```

At most $2mq+1$ indices are attainable per rule. Choose $j$ outside the union of these lists. No voter on $S_j$ can be $h_j$, even with synthetic probe labels, since $h_j$ would require all those labels to be zero. Take the point consisting of the $\min(q,s)$ heaviest voter indices. It belongs to $S_j$, and averaging gives the bound. This also explains the role of strictness at equality. $\square$

For one fixed order the sharper condition $N>mq+1$ suffices. Choose its last index as $j$. On all-negative probes some earlier index remains uncovered, and positive probe labels rule out $j$ outright.

## Exact error from a common probe set

Fix this last-index sample and order, and suppose $N>mq+1$. Let $W_m(L)$ be the sum of the $L$ smallest Hamming weights of **distinct** binary strings of length $m$. Weight $i$ occurs $\binom mi$ times. Put

```math
D(m,q)=\max\{1\le L\le 2^m: W_m(L)\le mq\}.
```

**Theorem 2.** If all voters come from the trace representatives of a common set of at most $m$ probes, the least possible maximum pointwise error equals

```math
\min\{1,q/D(m,q)\}.
```

With an additional support cap $s\ge1$, replace $D(m,q)$ by $\min(s,D(m,q))$. The same values hold if weights are assigned to traces and have to work for every choice of one representative per trace.

**Proof.** Each index has a signature recording which probes contain it. Distinct signatures use at most $mq$ ones in total, even if we pad the list with empty probes. Thus there are at most $D(m,q)$ traces. Their first representatives avoid $j$. The heaviest-indices argument applies. In the version requiring robustness one can choose those same representatives against the vote.

For the reverse inequality use the bounded-size separating systems of [Katona](https://www.sciencedirect.com/science/article/pii/S0021980066800248) and [Wiener, Hosszu and Tapolcai](https://www.sciencedirect.com/science/article/pii/S0166218X19304974). Here is the balancing argument for the form needed. Take $D(m,q)$ lightest columns, breaking ties to minimize the sum of squared row loads. If row $a$ exceeds row $b$ by at least two, more selected columns have entries $10$ there than $01$. Some $10$ column therefore has its swapped $01$ mate unselected. Exchanging them preserves weight and reduces the sum of squares, a contradiction. Thus the largest load is at most $q$ by the average bound. The case $m=0$ just uses the empty column.

The zero column is present and $D(m,q)\le mq+1$. Assign the columns to distinct indices other than $j$, giving all remaining indices zero columns. The rows are legal probes avoiding $j$. Removing duplicates preserves all distinctions. Vote uniformly on as many different traces as allowed. Representatives of different traces are distinct indices, and a sample point contains at most $q$ indices. This proves the claimed upper bounds simultaneously for every choice of representatives. $\square$

In particular $m=d$ permits at most $2q$ signatures. For $m=d+1$ append a zero to every $d$-bit column and add the unit vector in the last coordinate. Each row has load at most $q$. Hence the exact minimum for strict majority is $d+1$ probes when $N>(d+1)q+1$. For error at most $1/4$, divide $4q$ indices into four groups of size $q$. Use one group marker and $d-1$ within-group binary digits per group, zero outside that group. This uses $4d$ probes and gives $4q$ distinct signatures.

## What this leaves open

The bound on voter support is of the right exponential order for sparsifying a vote with a constant margin. Indeed, the dual VC dimension is less than $2^{d+1}$, since shattering that many concepts would realize the rows of a shattered $(d+1)$-set. The VC uniform convergence theorem on the dual class thus gives a strict majority on $O(2^d)$ draws from any distribution of worst error at most $1/4$. The lower bound persists even when the rule and probes can vary between draws.

The general question is whether one can always specify a useful distribution with $O(d)$ examples and bits. The hard sample above permits this. A proof based on making the support polynomial while retaining fixed-order representatives cannot work. A possible next step is to control the number of probes needed to distinguish a family of traces collectively, without paying separately for their representatives.

**Checks and limits, 14 December 2026.** Author argument only. No independent review or formal verification. As a check on the separating-system calculation, for each $0\le m\le5$ and $1\le q\le5$ I enumerated attainable row loads by starting at the zero vector with count one for the zero column. For each nonzero column I retained the skip and add choices up to load $q$, keeping the largest count at each load vector. All 30 maxima matched $D(m,q)$. The proof uses no computation.

The bounded prior-work screen used the branch catalogues and tracker, the authors' references, arXiv, DataCite, OpenAlex and Semantic Scholar citations, the proof registries and GitHub searches for sample compression, VC classes, representative pools, stable learners and sparsification. It found the work cited above and [Chernikov's proper compression result](https://arxiv.org/abs/2611.40502). The pair count and separating-system argument are existing tools. I did not locate this exact vote tradeoff. Indexed searches can miss recent or unindexed work and do not establish priority.
