# A cut of size at least twelve

Use the hypotheses and notation of the residual partition theorem at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/PARTITION.md>. This is a necessary condition for a counterexample to <https://github.com/1337isnot1337/solved-conjectures/issues/375>.

**Proposition.** If the loopless 5-regular graph $G$ is 5-edge-connected, has a feasible three-slot choice and has no nowhere-zero 3-flow, then every maximum saturated set $Z$ satisfies $|\delta_G(Z)|\ge12$. At equality the partition in the theorem has one of the following forms.

1. Two parts with no edges between them have slacks one and two respectively. They have seven and five edges to $Z$ respectively.
2. From two to six parts all have slack two. Each part has $d$ edges to other parts, $1\le d\le3$, and exactly $8-2d$ edges to $Z$. Its total cut size is $8-d$ and its excess of negative over positive vertices is $4-d$.

For a part $B$ write $c=f(B)$, $d=e(B,W\setminus B)$, $z=e(B,Z)$ and $s$ for the excess of positive over negative vertices in $B$. By 5-regularity and the definition of slack,

```math
2c=d-z-3s,\qquad z+2d-4c=3z+6s.
```

The integers $z+2d-4c$ sum to $|\delta_G(Z)|-12$, because there are $\sum_B c-3$ edges between parts. Each is divisible by three. At $c=1$ it is at least three since $z+d\ge5$. At $c=2$ and $d\ge1$ it is at least zero since $z+2d-8\ge-2$.

The exception $c=2,d=0$ leaves the complement of that part in $W$ with slack one. This complement is nonempty and can contain no part of slack two, by the partition theorem. The remaining parts have no edges among them. Consequently the complement is a single part of slack one. Its cut size is at least seven and the first part has cut size at least five, giving the bound and equality case 1.

Without this exception, equality requires all parts to have slack two and $z+2d=8$. Connectivity gives $8-d\ge5$. Also $\sum_B d=4b-6$ where $b$ counts the parts. Thus $2\le b\le6$, and the formula for $s$ gives the other assertions in case 2.

## Extending some prescribed directions

For this observation we can drop 5-edge-connectivity. Only the hypotheses of the residual partition theorem are needed.

For either slack $c$, every prescription sending all $z$ edges from $Z$ into $B$ and exactly $c$ of the other $d$ boundary edges into $B$ extends to a modulo-three orientation on the vertices of $B$, whenever $d\ge c$. For $c=1$ each nonempty subset has slack at least one. For $c=2$ use a local choice exposing the endpoint of one of the two selected edges. A subset receiving both edges has slack at least two, and a subset receiving just one has slack at least one. Thus after charging the selected edges all internal edges can be assigned by the matching criterion. The slack of the full part becomes zero, as required.

In particular suppose contracting this part gives a graph with a nowhere-zero 3-flow. If $z=0$ and $|\delta_G(B)|<2c+6$, this contradicts the assumed failure on $G$. Indeed the merged vertex has indegree congruent to $c$ modulo three, and we can reverse globally to make this indegree at most half its degree. It must be exactly $c$, so the extension applies. Likewise if $c=z=1$ and $|\delta_G(B)|=4$, one can reverse to make the unique edge from $Z$ enter the part, and the other incoming edge supplies the required prescription.

The argument does not prescribe how edges incident with $Z$ are oriented by an arbitrary solution of a contraction. Even the equality cases of the cut bound leave that issue open.
