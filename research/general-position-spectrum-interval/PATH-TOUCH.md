# Scores above the capacity of a path complement

For a finite simple graph $`G`$, write $`c(X)`$ for the maximum size of a subset of $`X`$ inducing a comparability graph. A comparability graph admits an orientation in which every directed two-edge path has a forward shortcut. The score of an orientation is the largest size of a set meeting each shortest directed path in at most two vertices.

**Theorem.** Let $`B`$ be a nonempty path of $`G`$, with arbitrary chords, and let $`J=V(G)\setminus V(B)`$. Suppose an endpoint of $`B`$ has a neighbour in a noncomplete component of $`G[J]`$. Every integer $`t`$ satisfying

```math
c(J)\lt t\le c(G)
```

is a score of $`G`$. Both $`G`$ and $`G[J]`$ may be disconnected.

**Corollary.** Suppose the first three vertices of a path $`B`$ induce a three-vertex path. Every integer from $`c(V(G)\setminus V(B))+4`$ through $`c(G)`$ occurs. In particular if $`B`$ misses $`d`$ vertices, every score from $`d+4`$ through the maximum occurs.

These results concern the orientation spectrum in [#878](https://github.com/1337isnot1337/solved-conjectures/issues/878), [Chandran, Di Stefano, Erskine, Haritha, Thomas and Tuite, Conjecture 4.30](https://arxiv.org/pdf/2604.15909v1#page=25). The maximum score $`c(G)`$ is their [Theorem 4.4](https://arxiv.org/html/2604.15909v1#S4). The [bound on consecutive omissions](TRACEABLE.md) already gives at least one of every two consecutive scores in the displayed range for any path. Contact with the specified component gives every score in the range.

## One increase in capacity

Let $`e`$ be the first vertex of $`B`$ and put $`H=J\cup\{e\}`$. Suppose

* $`c(H)=c(J)+1`$,
* $`J`$ contains an induced three-vertex path, and
* the component of $`e`$ in $`H`$ is noncomplete.

We prove that $`c(H)`$ occurs. This step allows a weaker contact condition than the theorem. The induced three-vertex path in $`J`$ could lie in a different component of $`H`$ from $`e`$.

Suppose $`c(H)`$ is missing. Put $`N=N_G(e)\cap J`$. The [pivot argument](HAMILTON.md) gives two conclusions. The graph on $`N`$ contains no induced three-vertex path, and there is no edge between $`N`$ and $`J\setminus N`$. These conclusions use only a spanning path of the exterior $`B`$ starting at $`e`$, an induced three-vertex path in $`J`$, and the increase in capacity. In particular, in the case of a putative edge from $`N`$ to $`J\setminus N`$, that very edge supplies the contact needed to force an arc out of $`N`$.

So the component of $`e`$ in $`H`$ is exactly $`N\cup\{e\}`$. Since it is noncomplete, a shortest path between nonadjacent vertices there begins with an induced three-vertex path. The induced three-vertex path in $`J`$ lies entirely in $`J\setminus N`$. The two paths belong to different components of $`H`$ and have disjoint closed neighbourhoods in $`H`$. The exterior of $`H`$ is the remaining path after deleting $`e`$, possibly empty. The [separated-path theorem](SEPARATED.md) now gives score $`c(H)`$, a contradiction.

## The interval

Read $`B`$ starting at an endpoint adjacent to the given noncomplete component. Start with $`J`$ and successively adjoin the vertices of $`B`$ in this order. At each step the next vertex belongs, after addition, to the component containing the original noncomplete component. An induced three-vertex path in that original component survives throughout. Thus the preceding argument realizes the new capacity each time it increases. Since adding one vertex increases capacity by at most one, this gives the whole interval claimed.

For the corollary, leave the initial three vertices in the complement and apply the theorem to the rest of the path. Its new first vertex sees this triple, and the complement has gained at most three in capacity. If there is no remaining path, the claimed range is empty by the same bound.

The contact condition cannot simply be dropped. In the star $`K_{1,r}`$ with $`r\ge3`$, take the path consisting of the centre and two leaves. Its complement has capacity $`r-2`$. But every orientation has all $`r`$ leaves in general position, so $`r-1`$ is absent.

## Verification

[GPTouchStep.lean](GPTouchStep.lean) proves `touch_step` using `pivot_components` and `separated_score`. [GPTouchUpper.lean](GPTouchUpper.lean) proves `path_touch_upper`. A connected subset of the complement containing an induced three-vertex path witnesses the noncomplete component. [GPTouchTriple.lean](GPTouchTriple.lean) proves `path_triple_upper` with the capacity of the omitted set.

Clear1nsight used OpenAI Codex for the proof and its Lean formalization.
