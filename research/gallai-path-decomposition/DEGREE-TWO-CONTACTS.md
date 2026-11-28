# Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of $`H`$, not just on a chosen partition. They leave open both an even/even and an odd/odd obstruction.

## Parity and forced pairing

The graph $`H`$ is connected because the edge $`uv`$ replaces any route through $`x`$. A partition of $`H`$ can always be extended using the new ear as one extra path. For odd order of $`G`$, the smaller order gives that spare path by minimality. For even order, a partition with fewer than $`k`$ paths would also suffice. Thus $`G`$ is even and $`p(H)=k`$.

Delete just $`ux`$ or just $`vx`$ from $`G`$. The graph stays connected on the same vertex set and has fewer edges, so it has a partition of size at most $`k`$. The new pendant edge cannot be its own path: dropping it would give $`p(H)\le k-1`$. Dropping that edge from the path instead shows that the neighbor to which the pendant edge attaches can be an endpoint in an optimal partition of $`H`$.

If an optimum of $`H`$ has a $`u`$-ending path avoiding $`v`$, extend it by $`u,x,v`$ with no new path. The symmetric statement holds at $`v`$. Also, if the two vertices have endpoint paths on two **different** paths of one optimum, attach $`ux`$ and $`vx`$ separately. The paths may intersect each other; each remains simple. Neither option is possible. In mixed parity, choose an optimum exposing the even-degree port. It has two or more ends there, and the odd-degree port is automatically exposed, yielding two different paths. This proves the equal-parity claim. In the even/even case, simultaneous exposure would also give two different paths. In the odd/odd case every optimum has ends at both, so they must be uniquely paired on $`R`$.

## The odd/odd contact restriction

The path $`R`$ is not just the edge $`uv`$. If it were, take another path $`Q`$ meeting $`u`$: it exists because $`\deg_H(u)`$ is odd and $`\deg_G(u)\ne2`$. The contact is internal, since the unique endpoint at $`u`$ is already on $`R`$. If $`Q`$ avoids $`v`$, split it at $`u`$ and append $`uv`$ and $`u,x,v`$ to the two halves. This replaces $`R,Q`$ by two simple paths that cover the additional ear. If $`Q`$ visits $`v`$, orient it as $`A-u-S-v-B`$ with $`S`$ its $`u`$ to $`v`$ section. That section has an internal vertex $`w`$ because $`Q`$ does not use $`uv`$. Use $`A-u-x-v`$ followed by $`S`$ backwards to $`w`$, and the reverse of $`B`$ to $`v`$ followed by $`vu`$ and $`S`$ forwards to $`w`$. Again two paths suffice. This contradicts minimality of the counterexample, so $`R`$ is not a singleton. Since it starts at $`u`$ and ends at $`v`$, it cannot use $`uv`$ otherwise. Thus the path $`Q`$ covering that edge has it internally and can be written $`A-u-v-B`$.

If $`R,Q`$ meet only at $`u,v`$, choose any interior vertex $`w`$ of $`R`$ and apply the same two-path construction with $`R`$ playing the role of $`S`$. If they have exactly one further common vertex $`w`$, reverse and exchange $`u,v`$ if necessary to place $`w`$ in the tail $`A`$. There are then two edge-disjoint $`w`$–$`u`$ routes: the section of $`A`$ after $`w`$, and the section of $`R`$ before $`w`$. At least one has an internal vertex $`z`$ because the graph is simple. Call its route $`L`$ and the other route $`M`$. Write $`A_0`$ for the part of $`A`$ ending at $`w`$ and $`R_1`$ for the part of $`R`$ from $`w`$ to $`v`$. Replace $`Q,R`$ by these two paths:

1. Follow $`A_0`$ to $`w`$, then $`R_1`$ to $`v`$, then $`vu`$, then the section of $`L`$ from $`u`$ to $`z`$.
2. Follow $`B`$ in reverse to $`v`$, then $`v,x,u`$, then $`M`$ to $`w`$, then the section of $`L`$ from $`w`$ to $`z`$.

The four original segments between the named junctions have disjoint interiors because the only contacts of $`Q,R`$ are $`u,v,w`$. The remaining tails meet them only at their specified ends, including a possible empty $`A_0`$. Each new path is simple, and the two new paths cover every edge of $`R,Q`$ and the ear once. This proves the contact restriction.

The underlying endpoint transfers are related to [Fan's addibility arguments](https://doi.org/10.1016/j.jctb.2004.09.008) and the [one-mark contact program](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/). [Bonamy–Perrett](https://arxiv.org/html/1609.06257) and [Zhang–Liu–Hong](https://arxiv.org/html/2611.21673v1) also use local low-degree reductions in particular graph classes. The argument here does not import a classification of odd graphs that fail the floor bound. It identifies the residual two-contact case in the unrestricted minimum-counterexample analysis.

[Reproducible construction checker](verify_degree_two_contacts.py).
