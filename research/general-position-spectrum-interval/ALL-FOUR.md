# The interval from four across a split

Let $`G`$ be a finite simple graph whose vertex set is partitioned into nonempty sets $`A,B`$. Suppose each part induces a graph with a Hamilton path. Suppose all the edges between them are precisely the pairs in $`Z\times C`$ for $`\varnothing\ne Z\subseteq A`$ and $`\varnothing\ne C\subseteq B`$.

Write $`g(D)`$ for the largest size of a set in general position in an orientation $`D`$. Every shortest directed path meets such a set in at most two vertices. Write $`c(G)`$ for the maximum size of a vertex set admitting a transitive orientation. By [Chandran et al., Theorem 4.4](https://arxiv.org/html/2604.15909v1#S4), $`c(G)`$ is the maximum score.

**Theorem.** Every integer $`t`$ with $`4\le t\le c(G)`$ is a score of $`G`$.

This is a partial result for [Chandran, Di Stefano, Erskine, Haritha, Thomas and Tuite, Conjecture 4.30](https://arxiv.org/pdf/2604.15909v1#page=25), tracked in [#878](https://github.com/1337isnot1337/solved-conjectures/issues/878). The lower bound four is sharp, as in the [example with three cliques](SPLIT.md#a-sharp-example-with-traceable-parts). The only remaining way the interval conjecture can fail in this class is for two to occur and three to be absent.

The [high-score theorem](SPLIT.md) and the [proof for score four](LOW-SPLIT.md#applications) leave only the range

```math
 5\le t\le\min\{c(A),c(B)\}+1.
```

If each side has a Hamilton path ending at a contact, concatenate the two paths and apply the [Hamilton path theorem](HAMILTON.md). Otherwise, after interchanging sides if necessary, no vertex of $`Z`$ can be a Hamilton endpoint in $`A`$. Hence the endpoints of any Hamilton path of $`A`$ are nonadjacent. Closing the path to a cycle would allow a contact as an endpoint. Also $`|A|\ge c(A)\ge4`$.

We will need an orientation of $`A`$ of score at most three with either a compatible triple or two vertices unable to reach the contacts. The next argument gives the triple for $`|Z|\ge2`$. For $`|Z|=1`$ use the [single-contact lemma](SINGLE-FOUR.md). There is no further restriction on $`C`$.

## A compatible triple

Let $`A`$ have a Hamilton order $`p_0=L,p_1,\ldots,p_n=R`$ with nonadjacent endpoints outside $`Z`$ and at least two vertices in $`Z`$. Call the vertices of $`Z`$ contacts. Adjoin a new sink $`z`$ whose neighbours are precisely the contacts. A set in $`A`$ is **compatible** if it remains in general position with $`z`$ added.

**Lemma.** There is an orientation $`F`$ on $`A`$ with $`g(F)=3`$ and a compatible triple.

In each construction, make one endpoint a sink and orient the order on the remaining vertices forwards or backwards, directing all its chords oppositely. The remaining path is geodesic since no arc advances more than one step and neither sink can be internal to a path. Thus $`g(F)\le3`$. It suffices to find a compatible triple.

If one endpoint is a leaf, call it $`R`$. Make $`L`$ a sink and direct the remaining path towards $`R`$. Both $`L`$ and $`R`$ are sinks, so they and any contact form a compatible triple. We now suppose both endpoints have at least two neighbours. Write $`p_q,p_r`$ for the first and last contacts, so $`1\le q\lt r\lt n`$.

When testing an endpoint sink $`v`$ and two further vertices $`x,y`$ for compatibility, a failure requires a shortest path from one of $`x,y`$ to one of $`v,z`$ through the other vertex. Indeed $`v,z`$ are distinct sinks.

**First orientation.** Make $`L`$ a sink and direct the path from $`R`$ to $`p_1`$. Try $`L,p_1,R`$. No shortest route from $`R`$ to either sink uses $`p_1`$. There is a chord from a vertex $`p_j`$ with $`j\ge2`$ to $`L`$, and $`R`$ reaches $`z`$ via $`p_r`$ before reaching $`p_1`$. Also $`p_1`$ points directly to $`L`$. Thus if the triple fails, a shortest route runs from $`p_1`$ through $`R`$ to $`z`$.

A shortest path from $`R`$ to $`z`$ takes $`n-r+1`$ steps via $`p_r`$. Consequently every path from $`p_1`$ to $`p_r`$ takes at least $`n-r+1`$ steps, since the final step $`p_r\to z`$ can be appended. Reversing the geodesic order on $`A-L`$ reverses every arc there. Therefore in the forward orientation on $`A-L`$ we have

```math
\text{every path from }p_r\text{ to }p_1\text{ has length at least }n-r+1. \tag{2}
```

The arc entering $`R`$ on the shortest route from $`p_1`$ comes from some $`p_i`$ with $`i\lt r`$. Otherwise $`p_i`$ could go directly along the order to $`p_r`$ and then to $`z`$ more quickly than via $`R`$. In particular $`p_iR`$ is a chord.

**Second orientation.** Make $`R`$ a sink and direct the path from $`L`$ to $`p_{n-1}`$. Try $`R,L,p_r`$. No shortest route from $`L`$ to either sink uses $`p_r`$. The chord $`p_iR`$ and the contact $`p_q`$ give earlier exits. Also $`p_r`$ points directly to $`z`$. If the triple fails, a shortest route must run from $`p_r`$ through $`L`$ to $`R`$. Its length is at most $`n-r`$ by the original order. Since $`LR`$ is absent, at least two steps are used after $`L`$. Thus there is a route from $`p_r`$ to $`L`$ of length at most $`n-r-2`$ avoiding $`R`$.

**Third orientation.** Make $`L`$ a sink again and direct the path from $`p_1`$ to $`R`$. Try $`L,p_1,p_r`$. The short route from $`p_r`$ to $`L`$ just found survives. It avoids $`R`$ and has $`L`$ as its last vertex. In contrast, every route from $`p_r`$ through $`p_1`$ to $`L`$ takes at least $`n-r+2`$ steps by (2). No shortest route from $`p_1`$ to $`z`$ uses $`p_r`$, since $`p_q`$ comes first. Finally $`p_1`$ and $`p_r`$ point directly to $`L`$ and $`z`$ respectively. This proves compatibility and the lemma.

## Two vertices unable to reach a contact

Here one contact suffices, with both endpoints outside the contact set. There is an orientation $`F_2`$ of $`A`$ with $`g(F_2)\le4`$ in which the largest general position set unable to reach $`Z`$ has size two. A contact counts as reaching itself.

If the strict suffix after the last contact has at least two vertices, make this suffix and the complementary prefix geodesic in the given order, directing their chords backwards and the cut from the prefix to the suffix. Exactly the vertices in the suffix cannot reach $`Z`$. They lie on one geodesic and any two can be selected. If the suffix is a singleton, make both endpoints sinks and orient the path on the remaining vertices geodesically towards the penultimate vertex, a contact. Only the two endpoints cannot reach $`Z`$. The two geodesics in the first construction and the one geodesic with the two additional sinks in the second give the claimed upper bound.

## Filling the low range

For an orientation $`F`$ on $`A`$ let $`s(F)`$ denote the largest compatible size and $`r(F)`$ the largest size of a general position set unable to reach the contacts. For an orientation $`E`$ on $`B`$ use the dual definitions with an extra source and vertices unreachable from $`C`$. Thus $`0\le r\le s\le g`$ on both sides. The [split formula](LOW-SPLIT.md#a-score-formula) for $`D`$ obtained by sending all crossing edges into $`B`$ is

```math
g(D)=\max\{g(F)+r(E),\,r(F)+g(E),\,s(F)+s(E)\}.
```

Take $`E`$ on $`B`$ of score $`t-2`$ by the Hamilton path theorem.

* If $`s(E)=t-2`$, orient a Hamilton order of $`A`$ as a geodesic. Its score and compatible size are both two by the [compatible pair argument](LOW-SPLIT.md#proof-of-the-reduction). The last term gives $`t`$.
* If $`s(E)\le t-4`$, take $`F_2`$. The middle term is $`2+(t-2)=t`$ and the other two terms are at most $`4+(t-4)=t`$.
* If $`s(E)=t-3`$, take $`F`$ with $`g(F)\le3`$ and either $`s(F)=3`$ or $`r(F)\ge2`$. If $`r(F)\le2`$, all three terms are at most $`t`$. Equality holds in the middle term for $`r(F)=2`$ or in the last term for $`s(F)=3`$. If $`r(F)=3`$, replace $`E`$ by an orientation of $`B`$ of score $`t-3\ge2`$. The middle term then equals $`t`$ and neither other term exceeds it.

## Verification

[GPFour.lean](GPFour.lean) proves `GPInterval.Rank.split_parts_band` for arbitrary nonempty contact sets. The [triple lemma](GPFourTriple.lean), the [single-contact lemma](SINGLE-FOUR.md) and the [construction](GPFourAway.lean) of $`F_2`$ are included in the [Lean replay](INTERVAL.md#lean-verification). If the graph has a [cut vertex](SINGLETON.md), score two implies score three. The [contact endpoint theorem](ENDPOINT.md) proves the same implication when each side has at least two contacts and a Hamilton path on one side ends at a contact. In either case the spectrum is an interval.

Clear1nsight used OpenAI Codex to develop and check these proofs.
