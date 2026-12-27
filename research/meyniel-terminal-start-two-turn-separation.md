# Two-turn pursuit can require far more cops when starts are restricted to terminals

Meyniel research checkpoint, 2026-12-27. Equal-jump endpoint play; the only new restriction is on **initial cop placement**, and the capture deadline is the second cop turn. Cops may move anywhere afterward. This does not settle whether the apex cop is necessary for eventual, unrestricted capture. Self-audited, not independently reviewed or formally verified.

## Graph and bounds

Use the stem-and-corridor piece \(H\) of the [every-jump construction](https://github.com/1337isnot1337/solved-conjectures/blob/8a5b5c0345fb4e670fb0056cf7c3a9a1728481f1/research/meyniel-every-jump-cop-number-cliff.md), **without** the attached cycle. The seed is the incidence graph \(F\) of a projective plane of order \(q\ge2\), with \(n_0=q^2+q+1\) points and the same number of lines, degree \(d=q+1\), and \(M=n_0d\) incidence edges. The original vertices are called terminals. For each incidence edge insert a private corridor of length \(p\), mark it at distance \(r=\lfloor p/2\rfloor\) from the point and \(s=p-r\) from the line, and join each mark to an apex \(a\) by a private stem of length \(r+2\).

Let \(D_p(q)\) be the minimum number of cops able to capture by their second turn when every cop must initially be on some terminal. Initial co-location is allowed, as in the ordinary game. Then
\[
 D_2(q)=M,\qquad
 \left\lceil\frac{M}{2d-1}\right\rceil
 \le D_p(q)\le n_0+1 \quad(p\ge3).
\]
In contrast the unrestricted-start two-turn number is at most \(q+2\) on the **same** \(H^p\): the previous one-roster strategy with a cop initially at \(a\) captures by that deadline in \(H\), without needing any argument for an annex. The previous terminal evasion lower bound \(q+1\) also still holds on \(H^p\). Thus only constraining the starts raises the two-turn roster from order \(q\) to order \(q^2\), or to exact order \(q^3\) for jump 2. The terminal lower bound here allows both shores, repeated starts, and unrestricted subsequent movement.

## Apex start: the general lower bound

The point depth from \(a\) is \(2r+2\), the line depth is \(p+2\), so no terminal-start cop can catch a robber starting at \(a\) on the first cop turn. On each incidence route \(a\)-stem-mark-point choose its distinct depth-\(p\) site \(b_e\). The route up to this depth is shortest: the stem has no other way in except its mark, and going via a terminal is at least as long. Any robber move from \(a\) to \(b_e\) is legal.

After the first cop move, every cop has depth at least one. Thus no path of at most \(p\) from that cop to any \(b_e\) can go through \(a\). A cop at a terminal can see only sample sites of its incident edges: reaching any other incidence piece without \(a\) first uses a full length-\(p\) corridor to another terminal and then at least one more edge. For a cop on a particular corridor or its stem, any other sampled site must be reached through one of that corridor's two terminals. Therefore its sample coverage is contained in the union of the two incidence stars of that corridor, including its own sample. This union has at most \(2d-1\) members. If \(k(2d-1)<M\), the robber can choose an uncovered sample after the first cop turn; then no cop can capture on the second.

## Jump two: exact one cop per incidence edge

When \(p=2\), every stem has length three, marked vertices have depth three, and both terminal shores have depth four. A robber starting at \(a\) can instead use as reply targets the **first stem vertices** \(b'_e\), at depth one. Each cop after its first move has depth at least two, and so cannot reach a target via \(a\) in two steps. To enter a different piece one has to approach its marked vertex through a terminal before taking the last two stem edges toward \(b'_e\); from a terminal or a different piece the distance is therefore already more than two. Each cop can cover targets in at most one piece. Hence \(M\) cops are necessary.

Conversely, start one cop per incidence edge at its point terminal (using shared starts). All cops move to depth two on their respective stems on the first turn; each such move has length two. These positions dominate all of \(H^2\): each one covers its stem, mark, and both incident terminals, and the apex itself. This works for any initial robber and any legal reply. It proves \(D_2(q)=M\).

## Jump at least three: a terminal roster of size \(n_0+1\)

Leave a cop at every point terminal. Those cops cover the entire incidence corridor to each neighboring line, as well as every stem site of depth at least two if \(p\) is even, or at least one if \(p\) is odd. Indeed the point-to-stem distance along its own incidence route is its point depth minus the stem depth. Start one additional cop at any point terminal, allowed to share the site. In the first turn move it onto an incident stem at depth two for even \(p\) or depth one for odd \(p\); its distance from the point is exactly \(p\). With even \(p\ge4\), it now covers \(a\) and all depth-one stem sites through \(a\), since the latter are at distance at most three. With odd \(p\ge3\), it covers \(a\), the only remaining site. The team after its first move thus dominates \(H^p\), giving the upper bound against every robber start and reply.

## Audit and scope

BFS for planes of orders 2 and 3 at jumps 2 through 8 checked all 3,711 reachable post-first-turn single-cop sites for the sample coverage bounds and verified domination by the stated upper-bound rosters. In the tested families the largest sample coverage was exactly one at jump two and exactly \(2d-1\) at larger jumps. No finite check is needed for the proof.

[Nowakowski and Winkler](https://www.sciencedirect.com/science/article/pii/0012365X83901607) give the classical ordinary-game setting; the projective-plane incidence lower-bound method stems from [Aigner and Fromme](https://doi.org/10.1016/0166-218X(84)90073-8), with projective planes discussed in [Bonato et al.](https://math.ryerson.ca/~abonato/papers/GRASTA_BMPGP_zombies-03-30.pdf#page=6). The previous regional guard results concern different certificate questions. [Erde v2](https://arxiv.org/abs/2611.36721) proves a weaker universal bound than square-root Meyniel. Targeted source checks do not establish priority. The present separation concerns the deadline and the initial-placement rule; it proves neither \(c(H^p)=q+2\) nor a bound on additional time needed by a small terminal roster.
