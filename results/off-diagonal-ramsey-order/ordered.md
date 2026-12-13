# A common projection for many ordered sparse pairs

This is the open-band estimate for [the proof](proof.md). The geometric operation comes from [OpenAI, Proposition 3.4](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/build/sections/02-geometry.tex#L207-L319). We project the **whole ordered list** using a common center. This preserves the cross-incidences needed to perform sequential validations in the quotient. The restricted domain in which we work permits a single lift.

## 1. Statement

Use $q$ prime, $\sigma=\log q$, $Y=\log\sigma$, $Y\le K$, $\lambda\to\infty$, $P=K\lambda=o(\sigma)$. Fix $j\ge2$. A list of $p\le \sigma^2$ bins in time order comes with labels $b_1\ge\cdots\ge b_p$ in an interval $I=[a,a+G]\subseteq[\sigma,j\sigma]$. We assume $G\ge K/2$. In the opposite systems of $\mathrm{PG}(j,q)$ there are two common known domains $U,V$ and for each bin a pair of hidden sets $S_i\subseteq U,T_i\subseteq V$ such that

```math
 \begin{aligned}
 \log|S_i|&=(j+1)\sigma-b_i+O(K),&
 \log|T_i|&=b_i+O(K),
 \\ \log|U|&\le(j+1)\sigma-a+O(K),&
 \log|V|&\le a+G+O(K).
 \end{aligned}
 \tag{1}
```

For every $i\le l$ each point of $S_i$ has incidence fraction at most $C/(q\lambda)$ into $T_l$, and each point of $T_l$ has the analogous bound into $S_i$. Suppose

```math
 \mathop{\mathrm{dist}}(I,(\sigma/2)\mathbb Z)\ge C_j(G+P)
 \tag{2}
```

with $C_j$ sufficiently large for the hypotheses, including their implicit constants.

There are messages of total length

```math
 O_j\big(qP(G+pP)\big)
 \tag{3}
```

giving caps of both supports per bin. For each $i$ the first and second cap sizes are at most $C'q^{j+1}/|T_i|$ and $C'q^{j+1}/|S_i|$ respectively. Each contains at least $.8$ of its indicated set. Fresh public tables suffice with failure at most $O_j(\sigma^{-90})$.

We specify an additional guarantee for the top-level use. If a pair of target endpoints in $U,V$ at bin $i$ has first endpoint sparse into $T_l$ for every $l\ge i$ and second endpoint sparse into $S_h$ for every $h\le i$, each at the same rate up to fixed factors, the probability of producing caps missing this target is $O_j(\sigma^{-95})$. The target can be fixed before generating the tables. This guarantee needs no sparsity property for a projected **target**.

## 2. A common final step

Suppose for each bin we already have a description of one side, covering a fixed positive fraction of that support inside a set of size at most $e^{O(P)}$ times the support size. The side can vary with the bin. Partition the bins according to which side is described. The two traversals below give the conclusion at additional cost $O(qP(G+pK))$.

Consider bins with a first-side description $W_i$. Starting with $V$ as the current second domain, visit them from earliest to latest, skipping other bins. At bin $i$ let $V_0$ be the current domain. Require $|V_0\cap T_i|\ge .9|T_i|$ and abort otherwise. With $y=\log(|V_0|/|V_0\cap T_i|)$, use [fresh validation](sparse-pairs.md#two-sided-caps-and-pointwise-errors) with $O(q(y+Y))$ samples from $W_i\cap S_i$ to obtain $V_i'\subseteq V_0$ of size at most $Cq^{j+1}/|S_i|$ retaining $.99$ of $V_0\cap T_i$. The source density within $W_i$ is at least $e^{-O(P)}$. The required sparsity persists on both fixed positive fractions. Save this cap for bin $i$ and set it as the current domain for the next bin.

The first $y$ is at most $a+G-b_i+O(K)$, and each subsequent one is at most the preceding label minus $b_i$ plus $O(K)$. This telescopes to $G+O(pK)$ as an upper bound for the sum of $y+Y$, since $Y\le K$. The total cost is $O(qP(G+pK))$.

Visit the same bins from latest to earliest starting with $U$ as current first domain. This time take samples at bin $i$ from its **stored** $V_i'\cap T_i$, which has size at least $.8|T_i|$ and density at least $e^{-O(K)}$ within $V_i'$ by (1). As before require $.9$ of $S_i$ in the current domain and validate to a new cap with size at most $Cq^{j+1}/|T_i|$. Now the initial gap is at most $b_i-a+O(K)$ and subsequent gaps are bounded by the current label minus the preceding one plus $O(K)$. The total cost obeys the same bound.

For the bins starting from a second-side description do the reverse traversal first and the forward one second, exchanging systems. In each group we impose tests on second endpoints from donors with the same or earlier time index, and tests on first endpoints from donors with the same or later index.

To spell out the probabilities, each imposed validation tests only points that are sparse into the original opposing support by the ordered hypothesis. The validation sources are fixed positive fractions, so each fresh test rejects a specified such point with probability at most $\sigma^{-100}$ by [fresh validation](sparse-pairs.md#two-sided-caps-and-pointwise-errors). Summing over $O(\sigma^2)$ tests for a fixed point proves the target estimate. Averaging over a support, applying Markov and summing over $O(\sigma^2)$ supports bounds the failure probability by $O(\sigma^{-96})$ including the negligible table failures. The tested incoming domains are required to contain at least $.9$ of their respective supports before validation. Retaining $.99$ of that intersection gives the asserted $.8$. The probability estimates hold conditional on any successful initial descriptions, since only fresh validations are used as tests.

For $j=2,3$, the [short-row lemma](short-rows.md) supplies the initial descriptions at cost $O(pqP^2)$. Indeed (1) bounds the domain gaps by $G+O(K)$ each and (2) gives the required distances for the smaller log size, allowing $O(K)$ perturbations. For these base cases the stated failure bounds follow immediately.

## 3. Inductive projection

Let $j\ge4$. Throughout a nonempty interval satisfying (2), the predicted smaller side is the same by separation from $(j+1)\sigma/2$. By reversing time and interchanging systems if needed we may assume it is $S_i$. In this reversal replace the labels by $(j+1)\sigma-b_i$ in reverse order, preserving all the hypotheses. In particular

```math
 a\ge (j+1)\sigma/2+C_j(G+P),
 \qquad |T_i|\ge q^{(j+1)/2},\qquad
 |U|\le q^{(j+1)/2}
 \tag{4}
```

for sufficiently large $q$. Choose a uniform point $z$ in the first system. Project $`U\setminus\{z\}`$ to the quotient by $z$ and cut the opposite domain to $V\cap z^\perp$. This identifies the two images with the opposite systems of $\mathrm{PG}(j-1,q)$. Write $T_l'=T_l\cap z^\perp$.

The following events hold simultaneously with probability $1-o(1)$.

1. For all $l$ we have $|T_l'|\in[.5|T_l|/q,2|T_l|/q]$, and the cut domain has size at most $2|V|/q$. For any set $X$ on this side, its count on the random cut has mean $(1-o(1))|X|/q$ and variance at most $C|X|/q$ by incidence variance. Now use (4) and the bound on $p$.
2. The number of colliding unordered pairs in the projection of $`U\setminus\{z\}`$ is at most $.001\min_i |S_i|$. A pair can collide only when $z$ lies on its joining line, with probability $O(q^{1-j})$. The expectation divided by the smallest support is at most

```math
 C q^{1-j}|U| e^{G+O(K)}
 \le C q^{(3-j)/2}\exp(-(C_j-1)G-C_jP+O(K))
 =o(1).
```

3. For each $i$, discard the center if present and every $s\in S_i$ for which, for at least one $l\ge i$,

```math
 |s^\perp\cap T_l'|>C'|T_l|/(q^2\lambda).
 \tag{5}
```

The number discarded is at most $.01 |S_i|$. Indeed for a fixed $i,l,s$ apply the same random-cut variance to $X=s^\perp\cap T_l$, of size at most $C|T_l|/(q\lambda)$. The probability in (5) is at most $C'' q^2\lambda/|T_l|$ by Chebyshev, for $C'$ sufficiently large. This is at most $C''\lambda q^{-1/2}$. Sum over $l$, average over $S_i$, and use Markov and a union bound over $i$. No independence of the cuts for different points is assumed.

Fix a successful $z$ before calling the induction hypothesis. Send it in $O_j(\sigma)$ bits and use a fixed coordinate convention. Write $S_i'$ for the image of the remaining $S_i$ after these discards. Collisions lose at most their pair count, so $|S_i'|\ge .98 |S_i|$. Each projected point of $S_i'$ is sparse into every $T_l'$ for $l\ge i$ by (5) and the lower cut size bound. In the other direction the count of incidences of a given point of $T_l'$ into $S_i'$ can only decrease on collapsing fibers, relative to the original $S_i$. This proves the ordered hypothesis with changed fixed constants.

The labels in the quotient are $b_i-\sigma$. The interval has shifted by $-\sigma$ and still lies within $[\sigma,(j-1)\sigma]$ by (4). The sizes and gaps satisfy (1) for $j-1$, and the distance in (2) is unchanged. Choose $C_j$ large after fixing the constants needed for the lower dimension. Induction yields both quotient caps, at the cost (3) with a fixed dimensional constant.

Lift the first cap for each bin to all its preimages in $`U\setminus\{z\}`$. At least $.8\cdot .98 |S_i|$ points are covered. The size of the lifted cap is at most

```math
 C q^j/|T_i'|+.001 |S_i|\le |S_i| e^{O(K)},
```

by the collision bound in the entire domain and (1). This provides the initial descriptions required for Section 2. Applying that step with fresh tables in the current dimension completes the induction. There are only a fixed number of dimensions. In particular errors in the intermediate cap construction do not get union-bounded over any family of input targets.

## 4. Splitting near the exceptional sizes

Here is the outer tree used in [Section 2 of the proof](proof.md#2-open-bands). Its inputs are the individual time-ordered blocks with a donor in each. Thus the sparsity condition between distinct blocks is for strictly increasing indices. Use $j=d$ and the parameters of the proof, in particular $P(1+\log\lambda)=O(\sigma)$.

Start with $[\sigma,d\sigma]$ and the two whole point systems. Bisect this interval numerically down to a common fine partition with bin width between $K/2$ and $K$, fixing a boundary convention. A node of width $G$ stops as soon as it is a fine bin or its distance to the lattice $(\sigma/2)\mathbb Z$ is at least $C_d(G+P)$, with $C_d$ a sufficiently large fixed constant. At each width only $O_{C_d}(1+P/G)$ nodes split. For $G\ge P$ the widths sum geometrically. For $G<P$ they sum to $O(P)$ per width and there are $O(1+\log\lambda)$ widths. Thus the sum of all split widths is $O(\sigma+P(1+\log\lambda))=O(\sigma)$, and there are $O(1+Y+\lambda)$ nodes. Use this tree separately for each open band and both passes.

The domains at a node $[a,a+G]$ satisfy

```math
 \log |U|\le (d+1)\sigma-a+O(K),\qquad
 \log |V|\le a+G+O(K).
 \tag{6}
```

These bounds apply when processing a nonempty list. At the root (6) holds directly. At any time we may discard a fine bin left with at most two blocks. When passing to a child take its first two remaining blocks, in the earliest remaining bin there. For that pair $i<j$ use the [full sparse-pair estimate](sparse-pairs.md) on $S_i\cap U,T_j\cap V$ in the **parent** domains. Abort on losing more than $.1$ of either support in those domains. Since $|b_i-b_j|\le K$, the log product deficit is $O(K)$, the incidence fraction is $O(1/(q\lambda))$, and the sum of domain gaps is at most $G+O(K)$. The cost is $O(qP(G+K))$.

Keep only the resulting second domain $V'$ from the test on the earlier support. Its log size is at most $b_i+O(K)$ and all remaining blocks after these two are eligible for it. Delete those two blocks. In reverse, using the last two blocks in the latest remaining bin after the small bins are discarded, take the first domain $U'$ from the test on the later support, in the same incoming domains. Delete the two blocks. Empty children need no more tests. These operations give (6) on the child. The error in the size bound does not accumulate because each new cap is bounded in terms of an original support up to a fixed constant.

The total cost is $O(qP\sigma)$, including both sides at all children. Deleting endpoint blocks and all small bins costs $O(m\sigma/K)$ since there are $O(\sigma/K)$ fine bins and each discarded block leaves the list permanently. At a stopped fine bin, (6) gives sufficient domains directly. Indeed if $G\le K$ then $|U||V|\le q^{d+1}e^{O(K)}$, so mixing leaves at most $q^de^{O(K)}$ incident flags.

At any other stopped node use the first and last remaining donors in each nonempty fine bin, dropping their own targets. Feed the first support of the first and the second support of the last to Section 1 as a pair, after intersecting with the received domains and requiring $.9$ survival of each. The two donors are strictly ordered and their labels are within $K$. Thus (1) holds for the label of the earlier one.

For coverage, fix the histories, supports and actual targets. Each inherited restriction at a remaining block tests one of its endpoints against an opposing support strictly on the appropriate side in time. Thus every point at each survival check, and each retained endpoint in its pass, is sparse into the original opposing support. Intersecting with a domain retaining $.9$ changes the bound only by a fixed factor. Conditional on the past the fresh test at that split has probability at most $\sigma^{-100}$ of being produced and rejecting this point. Summing over the at most $O_d(\sigma^2)$ splits, averaging over a support and using Markov bounds its chance of failing a survival check. Summing over $O_d(\sigma^2)$ supports gives $O_d(\sigma^{-96})$ failure including table failures. Subsequent calls to Section 1 use fresh tables at the stopped nodes. Its pointwise guarantee applies since the two donors strictly bracket their own bin's retained targets. A failure can discard the entire class.
