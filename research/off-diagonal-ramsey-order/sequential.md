# A lower bound for the Ramsey number of a four-clique against an independent set

**Proposed partial result, 12 December 2026.** For an absolute constant $c>0$ and sufficiently large $t$,

```math
 r(4,t)\ \ge\ c\,\frac{t^3}{(\log t)^2(\log\log t)^3}.
 \tag{1}
```

The open [constant-factor question](https://github.com/1337isnot1337/solved-conjectures/issues/1531) asks for removal of the last factor. The [previous estimate](harmonic-scales.md) also paid $(\log\log\log t)^3$. We give the new parts of the derivation below and specify which earlier arguments to use. They rely on Bradač's construction and the techniques of OpenAI, as detailed in [sources](sources.md). The [short-row lemma](short-rows.md) also uses the smoothed Good–Toulmin estimator of Orlitsky, Suresh and Wu.

The idea is to split only near five special size parameters. Inside the remaining intervals we can describe a constant fraction of one side much more cheaply. Fresh tests can then be ordered so the **sum** of their logarithmic domain gaps is small. No persistence of the labels through consecutive steps is needed.

## 1. Parameters and inputs

Use [Sections 1–3 of the four-clique proof](scale-budget.md) with

```math
 \sigma=\log q,\qquad Y=\log\sigma,\qquad
 \lambda\to\infty,\quad\lambda\le\log Y,\qquad
 \kappa=Y\lambda^{12},\qquad k=\lfloor q\sigma\kappa\rfloor ,
```

where $q$ is prime. We again take $N=\lfloor q^3\sigma\rfloor$ random incident flags in projective three-space, conditioned on the rectangle event there. Each context consists of information of entropy at most $\Lambda$ giving length and domains of at most $q^3 e^\Delta$ flags per slot. Use the same deterministic schedule

```math
 D\ge 1+\Lambda/k+\Delta/\kappa,\quad D_0=1+3\sigma/\kappa,\quad
 D'=C_*+D/\lambda,\qquad
 K=DY,\quad P=K\lambda,\quad
 m=\lceil qK\lambda^4\rceil,\quad T=\lceil qK\lambda^2\rceil .
```

Stop once $`D\le2C_*`$. The new range is $Y\le K\le C\sigma/\lambda^{12}$, so $P=o(\sigma)$, $Y=o(P)$, $K=o(P)$. The [full sparse-pair estimate](sparse-pairs.md) applies in this range. We have

```math
 k/m=O(\sigma\lambda^8/D)\le\sigma^2,\qquad
 \frac{m\sigma}{K}=O(k/Y),\qquad
 \frac{qP\sigma}{k}=O(D/\lambda^{11}).
 \tag{2}
```

In particular $m=O(k/Y)$. The marking, two passes with common representatives, maximum trim and open supports, through (10) of the four-clique proof, require no other lower bound on $\kappa$. Their expected losses per step are $O(k/Y)$ by $D/K=1/Y$, $q\lambda^2D/T\le1/Y$ and (2). In that proof the excess cost of expensive slots in the temporary history after accounting for $3\sigma$ per slot is $O(q\sigma(\Delta+1))=O(kD)$, unchanged. In the open-band support construction $e^{8K}\gg\sigma$ still pays for the ambient union. We may omit the comparison to the coordinates of the individual target slots after (10).

For reference the open-class data we use are the following, fixed before constructing the new domains.

* There are two time-ordered lists of usable blocks of size $m$, one per class. Each block has one representative. The labels $b_i\in[\sigma,3\sigma]$ are nonincreasing in time. In each pass the representative's supports $S_i,T_i$ have log sizes $4\sigma-b_i+O(K)$ and $b_i+O(K)$.
* For $i<j$ every point of $S_i$ has incidence fraction $O(1/(q\lambda))$ into $T_j$ and conversely. The analogous assertions apply to the retained first endpoints of targets in blocks strictly before $j$ and second endpoints of targets in blocks strictly after $i$, in their assigned pass.
* A representative may be used without retaining its own block's targets. A test on $S_i$ is applied to second endpoints strictly later in time. A test on $T_j$ is applied to first endpoints strictly earlier. The two passes are processed separately. The chosen description is indicated by a constant-alphabet mask per slot.

## 2. Splitting only near the special sizes

Start with $[\sigma,3\sigma]$ and the two whole point systems. Bisect this interval numerically down to a common fine partition with bin width between $K/2$ and $K$, fixing a boundary convention. A node of width $G$ stops as soon as it is a fine bin or its distance to the set

```math
 \{\sigma,3\sigma/2,2\sigma,5\sigma/2,3\sigma\}
```

is at least $C_3(G+P)$, with $C_3$ a sufficiently large fixed constant. At each width only $O_{C_3}(1+P/G)$ nodes split. For $G\ge P$ the widths sum geometrically. For $G<P$ they sum to $O(P)$ per width and there are $O(1+\log\lambda)$ widths. Thus the sum of all split widths is $O(\sigma+P(1+\log\lambda))=O(\sigma)$, and there are $O(1+Y+\lambda)$ nodes. Use this tree separately for the two lists and both passes.

The domains at a node $[a,a+G]$ satisfy

```math
 \log |U|\le 4\sigma-a+O(K),\qquad
 \log |V|\le a+G+O(K).
 \tag{3}
```

These bounds apply when processing a nonempty list. At the root (3) holds directly. At any time we may discard a fine bin left with at most two blocks. When passing to a child take its first two remaining blocks, in the earliest remaining bin there. For that pair $i<j$ use the full sparse-pair estimate on $S_i\cap U,T_j\cap V$ in the **parent** domains. Abort on losing more than $.1$ of either support in those domains. Since $|b_i-b_j|\le K$, the log product deficit is $O(K)$, the incidence fraction is $O(1/(q\lambda))$, and the sum of domain gaps is at most $G+O(K)$. The cost is $O(qP(G+K))$.

Keep only the resulting second domain $V'$ from the test on the earlier support. Its log size is at most $b_i+O(K)$ and all remaining blocks after these two are eligible for it. Delete those two blocks. In reverse, using the last two blocks in the latest remaining bin after the small bins are discarded, take the first domain $U'$ from the test on the later support, in the same incoming domains. Delete the two blocks. Empty children need no more tests. These operations give (3) on the child. The error in the size bound does not accumulate because each new cap is bounded in terms of an original support up to a fixed constant.

The total cost is $O(qP\sigma)$, including both sides at all children. Deleting endpoint blocks and all small bins costs $O(m\sigma/K)$ since there are $O(\sigma/K)$ fine bins and each discarded block leaves the list permanently. At a stopped fine bin, (3) gives sufficient domains directly. Indeed if $G\le K$ then $|U||V|\le q^4 e^{O(K)}$, so mixing leaves at most $q^3e^{O(K)}$ incident flags. Coverage probabilities for these and the subsequent tests are handled together below.

## 3. Short descriptions in the interior

At each other stopped node take the first and last remaining block $i<j$ in each populated fine bin. Drop their targets and use them as donors. There are at least three blocks in any bin under consideration. Apply [the short-row lemma](short-rows.md) to $S_i\cap U,T_j\cap V$, again requiring at least $.9$ of each original. The product and sparsity hypotheses hold as in Section 2. The log of the smaller set is within $O(K)$ of $\min(b_i,4\sigma-b_i)$, so the distance in that lemma is at least $C_3(G+P)-O(K)$. The sum of gaps is at most $G+O(K)$. This verifies (1) of the lemma by the choice of $C_3$.

In each such bin the message supplies either a set covering a fixed positive fraction of $S_i$ with size at most $|S_i|e^{O(P)}$, or the analogous set for $T_j$. Call these alternatives first and second. The total cost of these descriptions is

```math
 O(qP^2\sigma/K)=O(qP\sigma\lambda)=O(kD/\lambda^{10}).
 \tag{4}
```

Use separate traversals for the two groups within a node. They may be different in the two passes.

## 4. Validations in order

Consider the first group, with one description $W$ of the first side per bin. Run through these bins from earliest to latest, in order of decreasing label. Write $V_0=V$ initially, and $V_0$ for the current second domain just before each bin. Take fresh samples from $W\cap S_i$ to restrict $V_0$ to a cap $V_1$ with

```math
 |V_1|\le C q^4/|S_i|,\qquad
 |V_1\cap T_j|\ge .8|T_j|.
 \tag{5}
```

More precisely, require $|V_0\cap T_j|\ge .9|T_j|$, aborting otherwise. Apply the [first validation](sparse-pairs.md#two-sided-caps-and-pointwise-errors) with desired retention $.99$ of this intersection, giving (5). It uses a row of length $O(q(y+Y))$ for $y=\log(|V_0|/|V_0\cap T_j|)$ and costs $O(qP(y+Y))$ since the source density in $W$ is at least $e^{-O(P)}$. The input pair remains sparse by the fixed positive fractions. Store $V_1$ for this bin and take it as the new current second domain for following bins of the group.

Write $b$ for the earliest label of a bin. The first $y$ is at most $a+G-b+O(K)$ by (3). At every later bin, $y$ is at most the preceding $b$ minus the current $b$, plus $O(K)$, by (5). Thus the sum of all these $y+Y$ in the group is $O(G+Kp)$ if there are $p$ bins in the group.

Now run from latest to earliest in this group. Start at $U$ and update the current first domain $U_0$ at each bin using fresh samples from $V_1\cap T_j$, with that bin's **stored** $V_1$. The source density is at least $e^{-O(K)}$ by (5) and the product bound. Require at least $.9$ of $S_i$ in $U_0$ and use a fresh validation to give a cap $U_1$ of size at most $Cq^4/|T_j|$, retaining $.99$ of $S_i\cap U_0$. The analogous gap is at most $b-a+O(K)$ for the first visited bin, and at most the current $b$ minus the preceding $b$ plus $O(K)$ afterwards. The second traversal therefore also costs $O(qP(G+Kp))$. For the second group start in reverse order with the descriptions of $T_j$, then go forward. This is the same argument with the systems interchanged.

The stored $U_1,V_1$ in each bin have product of sizes at most $q^4e^{O(K)}$, as needed. Summing the costs over groups and stopped nodes uses only $\sum G\le 2\sigma$ and $\sum p=O(\sigma/K)$ per list and pass. This costs $O(qP\sigma)$.

### Coverage

Condition on the original data in Section 1, including both histories, the supports and the actual retained endpoints. The tables used for each description or validation are fresh. A short-row description only supplies a source for validation. It is never imposed as a test on a target or a descendant support. It suffices that the selected source contains a fixed fraction of its original support.

Through the numerical splits each imposed test uses an opposing support strictly on the correct side in time. The same is true of every test accumulated in a traversal. In forward order we impose only tests on first supports of earlier donors to restrict second endpoints. In reverse order only tests on second supports of later donors restrict first endpoints. In a bin's own two tests the donors strictly bracket the covered targets. At the point where we check a donor for $.9$ survival, all previous restrictions of its domain are from other, strictly ordered blocks. The stored source in (5) has its guaranteed fraction by construction.

Consequently every point tested in any of these survival checks or at any covered target is sparse into the requisite original opposing support, with incidence fraction $O(1/(q\lambda))$. For each test, condition only on its past, including its choice of source. The chance of producing a test that rejects this point is at most $\sigma^{-100}$ by [fresh validation](sparse-pairs.md#two-sided-caps-and-pointwise-errors). Choices of group, bins and stored domains made before a fresh validation are allowed. We never condition a test on a later selection. For instance, to bound the loss at any prospective donor we may sum over every earlier test imposed on its domain before a survival check, counting only the event that the test is used for this donor and rejects the point. Alternatively sum over all earlier tests with a strictly ordered source in the proper direction, regardless of future use.

There are $O(\sigma/K)$ tests and at most $O(\sigma^2)$ original supports. Averaging the pointwise bound over each original support, using Markov's inequality and summing bounds the probability of any abort by $O(\sigma^{-90})$, including table failures. The analogous sum at actual targets gives expected loss $O(k/Y)$ even if all targets are discarded on abort. The endpoint and bin losses obey the same bound by (2).

## 5. Integer and high classes

Use [Section 4 of the four-clique proof](scale-budget.md#4-positions-near-the-integer-sizes), including the [high-hit test](high-hit.md) with $H=Y$. The retained atom bound $2e^Kq^{-3}\le q^{-11/4}$, the two extreme integer tests, and the high-class estimates hold verbatim using $K=o(\sigma)$, $K\ge Y$ and (2). The middle band needs a small change to the number of candidates in its last window. Use

```math
 w_0=\left\lceil q\sigma\lambda^4/m+C_4\log Y\right\rceil .
```

For each fixed first representative in one pass the expected number of later representatives with excessive rectangle charge, conditional as in that proof, is at most $Cq\lambda^2\sigma/m\le C w_0/\lambda^2$. The tail for reaching $w_0$ is at most $e^{-c w_0}$. The number of blocks is at most $C\kappa w_0$ and $\log\kappa=O(\log Y)$, so $C_4$ sufficiently large gives failure probability $o(1/Y)$ after a union bound in both passes. This uses only the law of each pass separately. Select the earliest usable donor and one from the last $2w_0+1$ usable blocks as there. The supports, tests and high-hit alternatives then give the same caps and cost $O(qP\sigma)$.

The endpoint loss here is $O(mw_0)=O(k/Y+m\log Y)$. To pay for the last term, sum $K$ over the performed steps. Consecutive performed values decrease by at least a factor $\lambda/2$, so $\sum K=O(\sigma/\lambda^{12})$. Hence

```math
 \sum_{\text{steps}}m\log Y
 =O(q\sigma(\log Y)/\lambda^8)
 =o(k).
```

No relation of the form $\log Y\le\lambda^C$ was assumed.

## 6. Conclusion

The delivered context has log domain excess $\Delta'\le CP$ and entropy $\Lambda'\le Ck+O(kD/\lambda^{10})$ by (2)–(5) and the description rules of [Section 6 of the four-clique proof](scale-budget.md#6-completing-the-bound). In particular, the membership in a group, the endpoints of a traversal and every needed support size can be sent for $\sigma^{O(1)}$ additional bits, and the masks use $O(k)$ bits. Fresh public tables can be fixed by averaging at each step. Since $P/\kappa=D/\lambda^{11}$, this validates the schedule with a sufficiently large fixed $`C_*`$. The expected losses are $O(k/Y)$ per step and another $o(k)$ in total. There are $O(1+Y/\log\lambda)=o(Y)$ steps.

If every conditioned stream admitted a consistent $k$-tuple, the final subsequence would therefore have expected length at least $k/2$. As in (2) and (5) of [the four-clique proof](scale-budget.md), for this sequence $F$ of random length $n$ the lower and upper entropy bounds imply

```math
 \mathbb E\left[n\log\frac{n}{Cq\sigma}\right]\le O(k).
```

This contradicts convexity and $\kappa\to\infty$. Thus the minimum independence number in the construction is eventually at most $q\sigma Y\lambda^{12}$ for every allowed divergent $\lambda$. If its ratio to $q\sigma Y$ were unbounded, take a subsequence with ratio $L(q)\to\infty$ and set $\lambda=\min(\log Y,L(q)^{1/24})$ on it. This would give $L(q)\le \sqrt{L(q)}$. Choosing a prime between $x$ and $2x$ for $`x=c't/(\log t\,\log\log t)`$ and a sufficiently small fixed $c'>0$ proves (1) from $N=\lfloor q^3\sigma\rfloor$.

This is a written partial result. It has no independent mathematical review or Lean verification. The [numerical checks](check_smoothing.py) test parts of the calculation only.

Run `python3 check_smoothing.py` with assertions enabled. It tests the smoothed Poisson series and differential identity on 1,040 inputs by finite sums using 135 decimal digits of precision, checks the covariance expansion on 80 small exact examples and visits 21,516 bins across 1,530 tests of the orders and gap sums. The tests do not establish the asymptotic estimates, the imported moment argument or the theorem.
