# Exact path counts for cones with a dense largest piece

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`G`$ be a cone with universal apex $`w`$, and let $`m=|V(G)|-1`$. Split its base into anticomplete nonempty pieces. Suppose a largest piece $`B_1`$ has one of these forms:

- For size $`2k-1`$, a complete graph with the edges of any linear forest removed.
- For size $`2k`$, a complete graph with a matching, star or single path of at most $`k-1`$ edges removed.
- For size $`2k`$, a complete graph with a path of $`s`$ edges and a disjoint matching of $`r`$ edges removed, where $`s+r\lt\lceil k/2\rceil`$.

No restriction is made on the other pieces. If there are at least two pieces then $`p(G)=\lceil m/2\rceil`$. With one odd-size piece the same formula holds; with one even-size piece the exact count is $`m/2+1`$.

## Rooted local constructions

In the odd-size case, label the cone's $`2k`$ vertices by residues modulo $`2k`$. For $`k\ge2`$ the Walecki Hamilton paths indexed by $`i=0,\ldots,k-1`$ are
```math
i,\ i-1,\ i+1,\ i-2,\ i+2,\ldots,\ i+(k-1),\ i-k.
```
They partition the edges: the successive sums within path $`i`$ alternate between $`2i-1`$ and $`2i`$, accounting for every unordered pair of those sums. Vertex $`x`$ is an endpoint exactly once, with endpoint edge $`x(x-1)`$. Thus the set of all endpoint edges is a Hamilton cycle. Embed the deleted linear forest on that cycle by concatenating its path components in cyclic order, using an isolated slot for $`w`$. Trim the missing edges from the path ends. Each path remains nonempty, and all still contain $`w`$ since none of the trimmed edges is incident with it. Exactly one ends at $`w`$, by counting the $`2k-1`$ spokes across $`k`$ paths. For $`k=1`$ just use the one spoke.

In the even-size case, use [the odd Walecki cycles and sum-color rule](DEGREE-TWO-CONTACTS.md#walecki-partitions-with-a-free-marked-path). The matching and star cases follow by taking the bonus path to end at $`w`$, which is outside the deleted edges. The $`k`$ cut cycles are Hamilton paths, so all $`k+1`$ paths include $`w`$.

For a single deleted path of $`r`$ edges choose the rainbow path $`w,0,\ldots,k-1`$, which uses every cycle color once if the special vertex is $`w`$. Put the deleted path at its finite suffix of $`r`$ edges. Cut each cycle at the edge of its color along the rainbow path. Keep the $`k`$ Hamilton paths and the rainbow prefix that was not deleted. Again all paths include $`w`$.

For the mixed case, set $`L=k-s-r`$ and $`c=\lceil k/2\rceil`$. Use bonus path $`w,0,\ldots,L-1`$ with colors $`0,\ldots,L-1`$. Use the successive finite edges from $`L-1`$ to $`L+s-1`$ as the missing path, with colors $`L,\ldots,L+s-1`$. For each remaining color $`i=k-r,\ldots,k-1`$ cut the antipodal edge $`\{i-c,i-c+k\}`$. Its color is $`i`$ by the sum-color rule. These edges form a matching. Their lower endpoints are nonnegative and strictly below $`L-1`$ because $`s+r\lt c`$; the upper endpoints are at least $`k`$ and thus above the missing path. Deleting one edge from each cycle again gives $`k`$ Hamilton paths, with the retained bonus path also through $`w`$. In each even-size case exactly two paths end at $`w`$: $`k+1`$ paths each use one or two of its $`2k`$ spokes.

## Absorbing arbitrary other pieces

For any other piece, its cone admits a partition in which every path contains $`w`$ by the [endpoint representative result](ENDPOINT-REPRESENTATIVES.md#the-assignment-exists-by-a-published-theorem), a consequence of Bucić–Montgomery's corollary of Lovász. Thus its minimum apex-avoiding cost is zero. In the [exact branch replacement](BRANCH-REPLACEMENT.md), retain the largest piece and replace all others by individual spokes at zero additive cost. The degree condition of the replacement holds because the degree of each smaller piece at $`w`$ is no more than half the total, rounded up.

If $`b=m-|B_1|`$ new leaves are needed, attach one to each of as many available endpoint paths at the apex as possible, and pair or isolate the remaining leaves. The odd local construction starts with $`k`$ paths and one available endpoint; the even construction starts with $`k+1`$ paths and two endpoints. For $`b\ge1`$ both give at most $`\lceil m/2\rceil`$ paths, matching the lower bound from degree $`m`$ at $`w`$. With just one even piece, the fewer than $`k`$ missing edges leave more than $`2k^2`$ edges; paths have length at most $`2k`$, so $`k+1`$ are necessary.

The local dense constructions were developed in an independent background research pass for this issue; the zero-cost replacement extends their scope from all pieces dense to only a largest one dense. See [Alspach–Bermond–Sotteau](https://www-sop.inria.fr/members/Jean-Claude.Bermond/PUBLIS/ABS90.pdf) for the Walecki construction and [Ramírez-Alfonsín, §2](https://ajc.maths.uq.edu.au/pdf/11/ocr-ajc-v11-p233.pdf#page=2) for the distinct-start terminology in the complete-graph setting. This does not resolve the case of an arbitrary cone with a connected base, or the full conjecture.

[Reproducible checks](verify_dense_cones.py).
