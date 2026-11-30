# Quadratic bridge-splice joins

Partial research on [Gallai's path decomposition conjecture](README.md), [Erdős #583](https://www.erdosproblems.com/583). The [closed local pairing rule](BRIDGE-LOCAL-PAIRING.md) evaluates an incoming count vector in constant work. The next improvement is to avoid building the table of all three counts. For n incoming arms, arbitrary weighted input rows now combine in O(n²) time and O(n) rolling score space.

## Record the surplus and the special arms

Each input row gives the best accrued shortage for each of its three feasible arm states. Keep the same complete-path objective and the same geometry: fixed links join variable trees in a forest, O marks can be restored afterward, and each anchor has at most one representative E. The row collection includes the local dummy arm when present. The identity of the outgoing arm is not given in advance.

Choose the mode: no E, E on the outgoing arm, or E on a closed pair. Reserve one role for the outgoing arm if required and two roles for the exceptional closed pair if required. There are at most three roles. Their number fixes the number of ordinary arms, which must be nonnegative and even. For the ordinary arms, the closed formula needs only the signed difference d = c2 − c0 and whether a pair exists. Their individual three counts no longer affect the local optimum.

Start with difference zero and every role unset. Process one row at a time. Choose a feasible type s and pay its row cost. If it is an ordinary arm, add s−1 to d. Otherwise assign it to one unset role and store s there without changing d. Retain the least score for each new difference and role pattern. Every row is consumed exactly once, so the roles always refer to distinct arms, including when two roles have the same state.

At the end discard records with unset roles. For each other record, evaluate the distinguished arms and the ordinary contribution by the constant-work rule. If there are ordinary pairs, charge max(0,d+2u_remaining); if there are none, require u_remaining = 0. Take the best closed score, or the best score for each exported arm state, including the outgoing token label when appropriate. Exported states still pass through fixed links by the same three-state word scan.

## Exactness and complexity

Every legal incoming choice and assignment of special roles induces a table record. Conversely the row choices for any retained record determine all its arms. The ordinary pairing theorem supplies a witness for *every* represented ordinary count triple, since its cost depends only on the signed difference and existence of a pair. Thus replacing a record by a cheaper realization with the same state cannot lose a feasible continuation or change its optimal local charge. At most two canonical orders for the exceptional E still suffice as before. With backpointers, reconstruct the concrete roles and full ordinary counts and apply the greedy pairing witness.

After i rows there are at most 2i+1 differences and at most 4³ role patterns, including unset values. Each transition and final-record evaluation uses constant work. Thus the join costs O(n²) time and O(n) rolling score space; direct backpointers cost O(n²) space. Summing the join times over the forest gives a bound by the sum of the squares of the incoming row counts, plus linear work in the supplied vertices, fixed-word lengths and cycle stock. The JavaScript implementation computes scores; the reconstruction argument also recovers the geometric witnesses.

The [integration checker](verify_bridge_mark_profiles.js) compares 4,500 weighted row collections, including unavailable arm states, against a separate three-count aggregation. The resulting [solver](bridge_mark_shortage.js) also agrees with the earlier twelve-profile optimizer and direct enumeration on 2,200 generated forests and the explicit fixtures. This improves optimization of the supplied certificate; the unrestricted conjecture remains open.
