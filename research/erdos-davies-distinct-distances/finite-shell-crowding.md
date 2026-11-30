# Almost-everywhere crowding on finite concentric shells

Partial result for [Erdős–Davies (#657)](https://www.erdosproblems.com/657), tracked in [#1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This drops the near-minimum palette assumption from the almost-everywhere point-crowding result and allows other points outside the shells.

Suppose diameter-normalized isosceles-free n-point sets have at most Cn distances. An active subset of size at least cn, for fixed c>0, is divided into a fixed finite number of types. About one center the points of type i have radii within h>0 of R_i, where h→0 and all R_i lie in a fixed compact subinterval of (0,∞). Assume uniform angular diffuseness: the limsup, as n grows, of the largest number of active points in an arc of angular width ε, divided by n, tends to zero as ε→0.

**Theorem.** All but o(n) active points occupy a union of o(n) angular intervals of length O(h). In particular, it is not possible to find Ω(n) active points that are pairwise separated by at least a fixed positive multiple of h. The restriction is on the shell thickness itself, and the palette ratio need not tend to one.

## 1. Typed angles and light side labels

For endpoint types i,j and an exact length d, define its model folded angle by the cosine law:
~~~text
β_ij(d) = acos(clip((R_i²+R_j²−d²)/(2 R_i R_j), −1, 1)).
~~~
The error in the cosine is O(h) uniformly in the angles and the types, by the uniform lower and upper bounds on the model radii. Away from 0 and π the angle error is O_τ(h) if the true angular separation lies in [τ,π−τ]. When using this formula at the ends of the interval, one only needs continuity to conclude that true and model angles differ by o(1) uniformly.

For each type pair separately bin the entire exact palette by its model folded angle in intervals of width h. Call a bin light if it contains at most B exact labels, for a fixed cutoff B. For fixed ordered triangle types i,j,k and fixed lengths r=|a−b|, u=|a−x|, assume all three true angular separations are in [τ,π−τ]. Put v=|b−x|. The signed true phase differences add modulo 2π. Thus β_jk(v) is within O_τ(h) of one of the folded values of ±β_ij(r)±β_ik(u). This leaves only O_τ(1) possible type-(j,k) bins for v. If its bin is light, there are O_τ(B) choices for v given r,u.

For each r with at least ηn ordered occurrences in the whole set, the [popular-base energy bound](popular-base-triangles.md) now bounds the number of such triangles having light v by o(n²): for r fixed there are only O_(τ,B,C)(n) pairs (u,v), and the finite number of ordered type triples changes only the constant. Summing over r gives o(n³). Bases with fewer than ηn occurrences contribute at most Cηn³. Nonbulk triangles contribute in limsup a fraction tending to zero as τ→0 by uniform angular diffuseness: each endpoint has only o_τ(1)n possible partners with direction near its own or its antipode. Send η and τ to zero after n→∞. Every directed active edge b,x extends to exactly |active|−2 ordered active triangles. We conclude that for every fixed B, only o(n²) active edges have light labels for their type pair.

## 2. Simultaneously discard few edges and keep few bins

By taking B=B_n→∞ sufficiently slowly, the light-edge count remains o(n²). Explicitly, for each integer k, choose an index after which the fraction of light edges at B=k is at most 1/k, and increase B only when the next such threshold is crossed. The number of heavy bins for any typed palette is at most Cn/(B_n+1)=o(n). Thus at most o(n²) active edges fail to land in the o(n) heavy bins appropriate to their endpoint types. All but o(n) active pins miss at most o(n) active targets, with a common threshold by Markov's inequality. Call them good pins.

Choose two good pins whose angular separation stays at a fixed positive distance from both 0 and π. This is possible by uniform diffuseness: after choosing the first, two sufficiently short arcs around it and its antipode contain fewer than half of the active points for all large n. Pick the second good pin outside those arcs. There is then a fixed τ>0 such that every target direction has true folded separation in [τ,π−τ] from at least one of these pins. Otherwise its phase would be close modulo π to both pin phases, contradicting their separation modulo π.

Discard the two pins and all targets on light edges at either pin, only o(n) points. For each remaining target pick a pin for which its separation is bulk. The target's folded separation from that pin lies in an O(h) enlargement of one of the heavy bins for the pin and target types, by the cosine-law estimate. Each bin gives two possible target arcs, one on each side of the pin. Two pins and finitely many types therefore cover all the remaining target phases by o(n) arcs of length O(h). For each type an arc of this width intersects its shell in a set of Euclidean diameter O(h), coverable by a bounded number of balls of any fixed positive radius multiple of h. This proves the separation conclusion.

## Scope

For one circle the earlier [palette angle bunching](palette-angle-bunching.md) gave all-point crowding when the total palette was nearly minimal. Here the o(n) exceptions in the conclusion are essential to the argument: they are targets missed by the two good pins. The tradeoff is that the theorem works for arbitrary fixed C and for a diffuse positive fraction of points on finite concentric shells, even with another positive fraction collapsing to the center. Radii tending to zero are not covered directly because the error in the cosine law is then not uniform. Hypothetical configurations can still form many small crowded clusters at the actual shell thickness.

The [supporting checker](verify_finite_shell_angles.py) tests the typed cosine-law window on unequal radii and checks the exact cyclic folding relation. It is not part of the proof.
