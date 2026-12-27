# Meyniel's conjecture: weighted shadow sweeps of overlapping retract covers

2026-12-27 research checkpoint, self-audited and not independently reviewed. This is a cop-number transfer for structured hosts, not a universal square-root bound. No priority claim.

Fix \(p\ge1\) and a finite connected graph \(H\). Cover \(V(H)\) by induced subgraphs \(R_i\), each with a retraction \(\rho_i:H\to R_i\) (maps may send adjacent vertices to equality). Cover sets may overlap. Let the **contact graph** \(L\) have the indices as vertices, with \(ij\) an edge if \(R_i,R_j\) intersect or if there is a host edge between their vertex sets. Put \(k_i=c(R_i^p)\).

Take a rooted tree decomposition of \(L\). For a bag \(B_t\), let \(A_t\) be its intersection with its parent bag (empty at the root). List the new indices \(B_t-A_t\) in nonincreasing order of \(k_i\), as \(i_1,\ldots,i_b\). Ignore bags with \(b=0\) when taking the maximum. Then
\[
\max_i k_i\ \le\ c(H^p)\ \le\
\max_{t}\ \max_{1\le j\le |B_t-A_t|}
\bigl(|A_t|+j-1+k_{i_j}\bigr).
\]
In particular \(c(H^p)\le\max_i k_i+\operatorname{tw}(L)\). With one exceptional retract \(R_h\) of cop number \(K\) and all other \(R_i^p\) cop-win, rooting a width-\(w\) decomposition at a bag containing \(h\) gives
\[
K\ \le c(H^p)\ \le\max\{K,w+1\}.
\]
This is exact equality when \(K\ge w+1\).

## Acquisition costs \(k_i\), maintenance costs one

Each \(\rho_i\) induces a retraction from \(H^p\) to \(R_i^p\): project short walks through \(\rho_i\), and use the fact that paths inside \(R_i\) are also host paths. This proves the lower bound.

To acquire a guard on \(R_i\), send \(k_i\) free cops to a winning starting configuration there and play against the projected robber in \(R_i^p\). At projected capture keep just the capturing cop at the projected position and release the rest. Thereafter this cop can follow the projection after every robber reply. More precisely, if the robber was at \(x\) when the cop was at \(\rho_i(x)\), and an available base path of length at most \(p\) from \(x\) to the new robber vertex \(y\) visits \(z\in R_i\), project the path's prefix into \(R_i\) (ending at \(z\), since it is fixed) and append the original suffix to \(y\). The resulting host route has length at most \(p\), so the cop captures on the next cop turn. This uses only the endpoints and existence of a route, not information about an actual route. If no capture is available, the cop resumes its projected shadow. If the initial projected coincidence is on a robber reply, designate the shadow by holding on the next cop turn.

## Sweep and proof of the weighted bound

For a set \(J\) of guarded indices, any host vertex not in their union has a nonempty set of membership indices in \(L-J\); these indices form a clique because their retracts meet at that vertex. For adjacent host vertices outside the union, any indices for the endpoints are equal or adjacent in \(L-J\). Thus every base path avoiding the guard union stays within a single component of \(L-J\) as measured by membership. The same restriction is imposed on the endpoints of a surviving powered move: a path through a guarded retract would give next-turn capture by the prefix argument. A vertex actually inside the guard union also gives that capture.

Acquire shadows on the root bag. After it is guarded the robber's membership component belongs to one branch of the decomposition. Choose the adjacent bag in that branch. Retain only shadows on the intersection \(A_t\) during the handoff. As in the [disjoint layer argument](https://github.com/1337isnot1337/solved-conjectures/issues/2026#issuecomment-8120759842), \(A_t\) separates the exclusive sides of the decomposition edge: any index occurring on both sides appears in the intersection and any graph edge must occur together in a bag. Therefore the robber cannot return toward the root while new shadows are acquired. The same argument can be repeated until capture because the chosen branch descends strictly. A violating robber reply is met with capture immediately on the next cop turn rather than continuing the descent.

At a bag, just before acquiring \(i_j\), exactly \(|A_t|+j-1\) designated shadows have to stay, and \(k_{i_j}\) additional cops can carry out its acquisition. The bound accounts for every step and covers the total number of retained shadows (each \(k_i\ge1\)). Among orders of the new indices, sorting \(k_i\) in nonincreasing order minimizes this peak: for adjacent requirements \(a\le b\) appearing in that order with \(s\) existing shadows, the local peak \(s+1+b\) cannot increase upon reversing them (new peak \(\max(s+b,s+1+a)\)). This is an optimum for the specified acquisition schedule, not a lower bound on all pursuit strategies. In the exceptional-retract case the expensive acquisition goes first at the root. That index cannot be a new acquisition later on the pursued branch, because its bags are connected. Every remaining acquisition costs one and fits within the size of its current bag, at most \(w+1\).

## Nontrivial no-overhead applications

Let one layer be a full copy of \(G\), and take other layers to be copies of potentially different retracts \(S_i\) of \(G\) (for example geodesic paths of differing lengths). Allow arbitrary interlayer edges projecting to equal or adjacent base vertices of \(G\). Projection gives a global retraction onto the full layer. For layer \(i\), compose the projection with \(G\to S_i\) and identify the output with its layer copy; this is a global retraction onto layer \(i\). If the layer-contact graph has width \(w\) and each \(S_i^p\) is cop-win, then the entire powered host has cop number exactly \(c(G^p)\) whenever \(c(G^p)\ge w+1\). In particular, with a star of layers this has no additive loss as soon as \(c(G^p)\ge2\), even if a leaf is joined by multiple portals. If the cheap retracts are geodesic paths, their powers are cop-win by successive endpoint deletion: the closed neighborhood of the endpoint is contained in that of its neighbor.

For uniform cost one with quotient width one an overhead can still be necessary, for example the edge-layer decomposition of the two-sheet \(C_4\) at \(p=1\). Thus the equality for an expensive root does not make the extra cop disappear in the neighboring cop-win regime.

## Prior art and audit scope

[Bonato, Clarke, Finbow, Fitzpatrick and Messinger, A note on bounds for the cop number using tree decompositions](https://arxiv.org/pdf/1308.2839#page=2) explicitly develop guarding by retracts and covers by overlapping retracts. Those ingredients and the use of decomposition handoffs are prior art. The refinement worked out here is to keep only the projected capturing cop after acquisition, to use the contact graph of a fixed retract cover, to block transit in graph powers, and to account separately for the one-cop maintenance and the varying acquisition costs. The result also extends the earlier identical disjoint-layer checkpoint linked above. Targeted searches did not establish priority for the weighted form. [Erde v2](https://arxiv.org/html/2611.36721v2) concerns weak Meyniel, not a universal square-root result. A graph is not asserted to admit a favorable retract cover or contact decomposition.
