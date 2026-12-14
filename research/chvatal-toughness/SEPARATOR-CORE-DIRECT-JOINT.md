# Exact cuts for joint direct routing and core repair

**Scope.** An exact criterion for a specified two-assignment construction in the complete-interface slot model. It is a partial result toward Chvátal’s toughness conjecture; it gives no general existence theorem for a suitable separator, core, or reference assignment. No independent review or priority claim.

Fix a reference quota assignment M, a nonempty core C, and a set P of core-owned reserved slots admitting two assignments on P with the same per-label counts as M on P whose disagreement connects C. Let U be the outside labels. Require that across the two new assignments, measured relative to M:
- Each outside label receives exactly one move from a core-owned slot and sends exactly one move on one of its reference-owned slots back to some core label.
- All other moves outside P are between core labels. An unreserved core-owned slot may serve as a source, a repair, or both (one in each color).

For v in U let E(v) be the union of eligible core labels over all reference v-owned slots. For S⊆C and J⊆U, let g(S) count outside labels v with E(v)⊆S, and let h(S,J) count the unreserved slots owned in S having either an eligible core label in C minus S or an eligible outside label in U minus J.

Then the required pair exists if and only if
```text
g(S) ≤ 2 h(S,J) + |J|     for all S ⊆ C and J ⊆ U.
```
Its disagreement is connected. Empty E(v) is allowed in the input; the cut at S=J=empty excludes it.

## Proof

Use separate input and output copies of each outside label. A source feeds one unit to each input copy; its arcs to E(v) have capacity L+3, where L=|U|. Each unreserved core-owned slot has a gate with capacity two from its actual owner and high-capacity arcs to its eligible other core labels and eligible outside output copies. Connect each output copy to the sink with capacity one. If L=0, P alone suffices, so suppose L>0. The minimum cut has capacity at most L. For a fixed source-side core family S and output family J, minimize over the input copies and gate vertices. An input can be on the source side without paying a high-capacity arc precisely if its entire eligible set lies in S, so the source arcs cost L−g(S). A gate owned in S and eligible outside the cut costs two, cut on its owner arc. A gate owned in S and eligible only within the cut can be included for free; a gate whose owner is on the sink side can be left there. The terminal arcs cost |J|. Thus the least cut capacity is L−g(S)+2h(S,J)+|J|. The displayed inequalities give an integral L-flow.

For each input token choose a v-owned slot witnessing the chosen core destination. There is only one token per v, and different v own disjoint slots. Identify each outside input with its corresponding output, remove source/sink arcs, and reinstall the witnessed physical gates. This gives a balanced circulation on actual labels and gates, with at most two units per physical slot. Round around its fractional half using the integral circulation theorem and take the complementary color. Each color moves each physical slot at most once and balances all quotas. The unique return move at v makes disagreement between v and its chosen core destination, independently of how the flow paths paired the input and output copies. The assignments on P complete the required connectivity. Conversely, the aggregate moves of any such pair give a feasible L-flow in this network, and hence every cut inequality.

There is an equivalent matching interpretation. Let b(S) count the gates owned in S with an eligible core destination outside S. Remove those gates temporarily, and let rho(S) be the size of a maximum matching from the remaining S-owned gates (capacity two each) to outside labels (capacity one each). Minimizing over J gives the one-family test g(S)≤2b(S)+rho(S), by the ordinary cut formula for this bipartite matching. In particular, two separate feasibility tests for direct sources and repair do not suffice: the same gate can appear in both tests and must be charged only once in a cut.

## Examples

With core {a,b} anchored by P, take a single unreserved slot owned by a, eligible for {a,b,x}, and a b-owned slot eligible for {b,y}. Both outside labels x,y have one owned slot eligible to return only to a. The a-owned gate **must** send one unit to x and one to b. This is feasible only by using the same physical gate as a source in one color and a repair in the other. The earlier disjoint-reserve construction cannot realize the stipulated moves with these unreserved slots.

For a failure of uncoupled feasibility, use outside labels x,y,z, all returning only to a. The only a-owned unreserved slot sees {a,b,x}, and b has one unreserved slot seeing b,y,z. A direct assignment exists: send x from a and y,z from b. If repairs have separate use of the a-owned gate, it can independently transfer two units from a to b, exactly the departures at b. But the joint problem fails on S={a}, J=empty: three returns are forced into S, while its sole gate has combined capacity two. In particular the isolated direct assignment does not certify that its actual departure counts are repairable.

## Attribution and replay

The proof uses classical [Ford–Fulkerson max-flow/min-cut](https://doi.org/10.4153/CJM-1956-045-5) and [Hoffman integral circulation](https://doi.org/10.1090/psapm/010/0114759), extending the repository’s earlier [fixed-routing core repair](SEPARATOR-CORE-REPAIR.md) to simultaneous direct choices without a disjoint repair reserve. Earlier prior art on the unrestricted conjecture is documented there; contemporaneous primary literature [Draganić et al.](https://doi.org/10.1017/fmp.2026.10039) treats it as open. No priority is asserted for the cut criterion.

Run `node check_core_direct_joint.js`. It checks the cut criterion against enumeration of concrete gate moves, and checks that fixing gate roles loses the positive example. These finite replays are not a general proof.
