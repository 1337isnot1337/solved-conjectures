# Saturated detours with high-multiplicity directed interfaces

Research checkpoint for [Chvátal's toughness conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/390). The following is a self-audited sufficient condition in the saturated-detour model, not a resolution of the conjecture or a claim of priority. The existence of the required certificate for arbitrary pairings is not proved. No independent mathematical review or Lean proof.

## Setup and certificate

Let the core be partitioned into independent fibres over a finite simple scaffold. Blue edges may join adjacent fibres only. For each adjacent pair every vertex misses at most $d$ neighbours in the opposite fibre, where $d$ is a nonnegative integer. A fixed red pairing partitions all core vertices into pairs, with each pair representing a prescribed path disjoint from the core internally; the prescribed paths are internally vertex-disjoint. A pair may represent a virtual red edge if only pairing extension is being tested. Assume at least two red pairs.

Orient each red pair from entry endpoint to exit endpoint. Split every fibre label $v$ into an entry bin and an exit bin. Insert each red pair as a distinct label-level arc from its entry bin to its exit bin. A certificate assigns a nonnegative integer $q_{vw}$ to each ordered adjacent pair $v,w$, representing that many blue arcs from the exit bin of $v$ to the entry bin of $w$. Require:
1. At every exit bin, outgoing blue multiplicity equals incoming red multiplicity; at every entry bin, incoming blue multiplicity equals outgoing red multiplicity.
2. All bins incident with arcs are in one weak component of the resulting directed multigraph.
3. For $d>0$, every positive $q_{vw}$ is at least $3d+1$. For $d=0$, no lower quota beyond positivity is needed.

Then there is an alternating Hamilton cycle on the core using all red pairs and only present blue edges. For actual prescribed paths, expansion gives a single cycle covering the core and all the prescribed paths.

## Proof

The first two conditions give a directed Euler circuit in the bin multigraph: a finite balanced directed graph is strongly connected on each nontrivial weak component, because its condensation is acyclic and a source component with an outgoing arc would violate degree balance. At a bin, incoming and outgoing arcs have opposite colours. Thus the Euler circuit alternates and specifies a cyclic order of the individual oriented red pairs. In the complete-join model each blue step can be lifted from the exit vertex of its preceding red pair to the entry vertex of its following red pair. These use each endpoint once and give one cycle. No step connects the endpoints of its own red pair because the cyclic successor is a different pair.

Now fix an absent blue arc $e_0=t_0h_0$ of ordered type $v\to w$. Starting after it around the current oriented tour, list the other $m-1$ blue arcs of that type, where $m=q_{vw}$. Their tails are distinct in fibre $v$, and their heads are distinct in fibre $w$. Since $h_0$ is itself absent from the neighbourhood of $t_0$, at most $d-1$ of those other heads are forbidden to $t_0$. Choose $e_1=t_1h_1$ with $t_0h_1$ present among the first $d$ arcs. At least $m-1-d\ge 2d$ listed arcs lie strictly after $e_1$. Of these, at most $d$ have head forbidden to $t_1$, and at most $d-1$ have tail forbidden to $h_0$ because $t_0$ already accounts for one missing neighbour. Choose one remaining arc $e_2=t_2h_2$. Replace the three blue arcs by $t_0h_1,t_1h_2,t_2h_0$.

Verification of the exchange: cutting the original tour at the three blue arcs gives directed paths from $h_0$ to $t_1$, from $h_1$ to $t_2$, and from $h_2$ to $t_0$, in that original cyclic order. The new arcs concatenate these paths in the order first, third, second into a single directed cycle, preserving each red orientation. All three new blue arcs exist. Their ordered type is unchanged; every other arc is unchanged. Thus the number of missing arcs strictly decreases while all quotas are invariant. Iterate to zero. Red paths can then be substituted without a repeated interior vertex. The output is a Hamilton cycle of the full host only if the prescribed paths also cover all its noncore vertices.

## Sharpness for the single forward three-arc repair

The local threshold cannot be lowered by one for this particular exchange. Take one ordered interface with $m=3d$, $d\ge1$, and a cyclic list of blue arcs $e_0,\ldots,e_{m-1}$ with distinct tails and heads. Forbid $t_0h_0$, the arcs from $t_0$ to the first $d-1$ subsequent heads, and the arcs from the last $d-1$ tails to $h_0$. The remaining middle block has $d+1$ positions; forbid $t_i h_j$ for every increasing pair of positions in that block. Each row and column has at most $d$ missing entries. Any forward pair eligible for the repair of $e_0$ must either lie within the middle block or fail the first or last adjacency check. Within that block the middle adjacency always fails. Thus no forward three-arc repair of $e_0$ exists in this tour. This is not a counterexample to extension: a different tour or a longer move might succeed.

## What remains open

This does not show how to orient an arbitrary saturated pairing and choose connected blue quotas without small positive entries. It is not enough to construct quotas when the joins are complete: a rare ordered interface could be essential and cannot be repaired by this same-interface move. Next step: either build a quota certificate from a suitably robust scaffold and arbitrary red pairing, or identify an obstruction to the certificate that distinguishes low-traffic interfaces from failure of actual Hamiltonicity. No graph counterexample or global toughness threshold is claimed.

## Attribution and audit

The pairing-extension framework is standard; see [Abreu–Mazzuoccolo–Romaniello–Zerafa, The Pairing-Hamiltonian property in graph prisms](https://doi.org/10.1016/j.disc.2025.114441). The three-arc exchange is directed 3-opt, not claimed novel; see [Kanellakis–Papadimitriou, Local Search for the Asymmetric Traveling Salesman Problem](https://www.jstor.org/stable/170145). [Zhang–Zhang–Wen's directed / matching-alternating correspondence](https://doi.org/10.1137/110837188) gives global degree conditions in a related setting; it does not supply the quotas used here. The localized counting argument is recorded without a priority claim. This complements [the sparse-port construction](https://github.com/1337isnot1337/solved-conjectures/pull/2527), rather than replacing that proof.

Run `node research/chvatal-toughness/check_saturated_interface_repair.js` from the checkout root. The deterministic replay uses one ordered type with the extremal positive quota, varies the per-interface defect bound from 1 through 20, tests 500 repairable instances, and checks 20 local sharpness matrices. This tests the exchange, not existence of the multi-interface quota certificate, and is separate from the all-orders proof.
