# Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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

## Eliminating odd/odd by a published path-cycle lemma

The odd/odd case above is in fact impossible by [Arumugam–Hamid–Abraham, Lemma 18](https://doi.org/10.1155/2013/721051). Its sufficient condition applies to the edge-disjoint cycle formed by # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
R`$ and the ear, together with # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
Q`$: the level of intersection is unrestricted because # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
x`$ is a degree-two vertex of their union lying on that cycle. The union therefore decomposes into two simple paths. The direct constructions above prove the first two contact cases without that lemma; the published result removes the need for any bound on contacts.

The surviving case has two even-degree neighbors in # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
H`$. An optimum exposing # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
u`$ has at least two paths ending there, and both visit # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
v`$ internally. Hence # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
\deg_H(v)\ge4`$ and, symmetrically, # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
\deg_H(u)\ge4`$. The two neighbors of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
x`$ in # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
G`$ thus have **odd degree at least five**. Also the chord # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
uv`$ cannot be a bridge of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
H`$: otherwise every path from # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
u`$ to # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
v`$ uses that chord, contrary to the two edge-disjoint paths beginning at # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
u`$ and passing through # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
v`$.

## A dense family with no endpoint obstruction

Suppose # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
H=K_{2m+1}-M`$ where # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
M`$ is a matching of size # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
r\le m-1`$. For every distinct # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
u,v`$ with # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
uv\in E(H)`$, there is a minimum partition of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
H`$ with a path ending at **one** of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
u,v`$ and avoiding the other. Consequently adding a new vertex adjacent exactly to # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
u,v`$ does not increase the path number. This deals with a subfamily of the odd semi-cliques; arbitrary deleted edges, for which they need not form a matching, are not covered.

Use the Walecki cycles on # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
\{\infty\}\cup\mathbb Z_{2m}`$ indexed by # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
i\in\mathbb Z_m`$. In order, the finite vertices of cycle # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
i`$ are # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
i,i-1,i+1,i-2,i+2,\ldots,i-(m-1),i+(m-1),i-m`$, with # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
\infty`$ closing the cycle. Its finite edges are exactly the distinct pairs with sum # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
2i-1`$ or # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
2i`$ modulo # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
2m`$: the first sum contributes # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
m`$ edges and the second # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
m-1`$, and the displayed zigzag has exactly those counts. The two edges to # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
\infty`$ have other endpoint # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
i`$ or # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
i-m`$. This verifies that all cycles are Hamiltonian and partition the clique. Call their indices colors. The antipodal pairs # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
\{a,a+m\}`$ for # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
a\in\mathbb Z_m`$ form a matching, and their colors are # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
a+t`$ with # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
t=\lceil m/2\rceil`$.

Put # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
L=m-r`$. We construct an extra path of length # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
L`$ using distinct colors; the missing pairs are the # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
r`$ antipodal edges of the complementary colors. Deleting exactly one edge in every cycle, either a missing pair or a chosen extra-path edge, leaves # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
m`$ Hamilton paths. The extra path restores the chosen edges, giving # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
m+1`$ paths, which is optimal since # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
|E(H)|\gt m(2m)`$.

- If at least one of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
u,v`$ is unmatched in # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
M`$ call it # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
u`$. Use the extra path # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
\infty,0,1,\ldots,L-1`$ of colors # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
0,1,\ldots,L-1`$. Label its initial vertex # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
u`$. Each missing pair has an end outside the extra path, as its finite vertices lie in an interval of width less than # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
m`$. There are # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
2L+1`$ unmatched vertices and just # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
L+1`$ vertices on the extra path. Thus # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
v`$ can be placed outside the path whether matched or unmatched, and the rest of the matching labels extend by a bijection.
- If both are matched, then # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
r\ge2`$ since # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
uv`$ is present. Use the extra path # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
0,d,2d,\ldots,Ld`$ modulo # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
2m`$, taking # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
d=m+1`$ for even # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
m`$ and # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
d=m-1`$ for odd # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
m`$. The edge indexed # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
j=0,\ldots,L-1`$ has color # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
jd+\lceil d/2\rceil`$ modulo # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
m`$. As # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
d\equiv1`$ or # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
-1\pmod m`$, these colors are distinct, and in each case the skipped color # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
t`$ would first occur at # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
j=m-1`$. So the pair of vertex # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
0`$ is missing and we label that vertex # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
u`$. No antipodal pair lies entirely on this extra path: when # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
m`$ is even a difference of indices smaller than # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
m`$ cannot have product # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
m`$ modulo # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
2m`$ since # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
d`$ is odd and invertible, and when # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
m`$ is odd all its residues are even. Pick an endpoint outside the path from a different missing pair and label it # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
v`$. The remaining matching labels extend by a bijection.

In either case the extra path ends at # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
u`$ and avoids # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
v`$. Extend it through the new degree-two vertex to # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

These are restrictions on **all** minimum partitions of # Endpoint constraints at a degree-two triangle

Suppose $`G`$ is a counterexample to [Gallai's path decomposition conjecture](README.md) of minimum order, then minimum size. Let $`x`$ have degree two with neighbors $`u,v`$. By the [low-degree reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample), $`uv`$ is present and neither neighbor has degree two. Write $`H=G-x`$ and $`k=\lceil |V(G)|/2\rceil`$.

**Necessary conditions.** The order of $`G`$ is even and $`p(H)=k`$. The degrees of $`u,v`$ in $`H`$ have the same parity. More precisely:

- If both are even, each vertex separately can be an endpoint in a minimum partition of $`H`$, but no minimum partition has endpoints at both. Every path ending at one of these vertices visits the other.
- If both are odd, in every minimum partition there is exactly one endpoint at each, both on the same path $`R`$ from $`u`$ to $`v`$. The edge $`uv`$ lies on a different path $`Q`$, where it is internal. The two paths $`R,Q`$ have at least two additional common vertices outside $`\{u,v\}`$.

H`$, not just on a chosen partition. The next sections rule out the odd/odd obstruction and a dense family of the remaining cases.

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
v`$. This uses no other path and completes the proof. The Walecki construction is classical; the use here is to prescribe an endpoint and an avoided vertex after matching deletions.

The underlying endpoint transfers are related to [Fan's addibility arguments](https://doi.org/10.1016/j.jctb.2004.09.008) and the [one-mark contact program](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/). [Bonamy–Perrett](https://arxiv.org/html/1609.06257) and [Zhang–Liu–Hong](https://arxiv.org/html/2611.21673v1) also use local low-degree reductions in particular graph classes. The argument here does not import a classification of odd graphs that fail the floor bound. It identifies the residual even/even case in the unrestricted minimum-counterexample analysis.

[Reproducible construction checker](verify_degree_two_contacts.py).
