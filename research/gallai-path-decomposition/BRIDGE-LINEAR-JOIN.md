# Linear bridge-splice joins with integer scores

Partial research on [Gallai's path decomposition conjecture](README.md), [Erdős #583](https://www.erdosproblems.com/583). Integer ownership shortages admit a linear-time replacement for the [quadratic signed-surplus join](BRIDGE-QUADRATIC-JOIN.md). The at-most-three distinguished roles and supplied splice geometry stay unchanged.

## Ordinary rows collapse to one option or one common tradeoff

Fix the special roles and the number of U marks left for ordinary pairs. A row can contribute arm type s in {0,1,2}, at cost f(s), and contributes s−1 to the surplus. Apart from its row cost, the ordinary score is a hinge max(0,d+2u), which is nondecreasing and 1-Lipschitz in d. For two feasible states a < b, state a can replace b if f(a) ≤ f(b). State b can replace a if f(b)+(b−a) ≤ f(a). These comparisons hold for every setting of the other rows and the ordinary U stock. Equivalently the comparisons are coordinatewise dominance on (f(s),f(s)+s), so removing dominated choices preserves an optimum.

With integer scores any two feasible adjacent states are comparable: either the lower state is no more expensive or the upper state is at least one unit cheaper. Thus the only possible two survivors are 0 and 2. In that case f(0)=f(2)+1, since otherwise one of the two dominance tests applies. Take the lowest surviving state as the baseline at each row. A row with two survivors can save one unit at the price of increasing surplus by two. All these flexible rows become interchangeable for ordinary scoring. Choices for special roles must still use the original full rows; dominance need not hold there.

## Track only baseline removals

Sum baseline costs, baseline surpluses, and the number of flexible rows before assigning any role. For each E-placement mode, track a state with the distinguished role types (or unset), the sum of removed baseline surpluses, and the number of removed flexible rows. Its value is the smallest increase over the full baseline due to those role assignments; it may be negative. A row can either remain provisionally ordinary or fill one unset role at any of its feasible types. In the latter case add its actual role cost minus its baseline cost, and record its baseline surplus and flexibility among the removals. Process each row once. Role choices are distinct by construction.

There are at most three roles, removed surplus lies in [−3,3], and removed flexibility lies in [0,3]. Therefore the number of records is bounded independently of the number of incoming rows. A complete record determines the ordinary baseline and available flexible count after subtracting its removals. For a given special-stock allocation, write D for ordinary baseline surplus plus twice the residual U stock, and F for the number of ordinary flexible rows. The optimum extra charge over that baseline is

~~~text
min over integer 0 ≤ k ≤ F of (max(0,D+2k) − k).
~~~

Test the two integers bracketing −D/2 after clamping to [0,F]. The objective decreases to the hinge and increases afterward. Flipping any k flexible rows gives the chosen score by the ordinary pairing theorem. With no ordinary arms F is zero, and the stock allocation must leave zero ordinary U marks.

The [constant-work regime choices](BRIDGE-LOCAL-PAIRING.md) are still enough. For every fixed k, diverting t ordinary U marks to a special part in an unbounded regime saves at most 2t on its hinge and adds 2t to that part. Minimizing over k preserves this comparison. With no ordinary arms, the same finite exact-stock test applies. Finish as before by closing the exceptional pair, or taking one of the three outgoing states, appending the export token label if needed.

Every assignment is represented after replacing dominated ordinary choices; every minimizing record reconstructs from its selected roles, chosen flexible rows, and the greedy ordinary pairing. Each new row updates a constant-size score table; the baseline can be recomputed per row when needed, so the join uses O(n) time and O(1) additional scalar score storage given the input rows. Witnesses can store the at most three role identities with each state and scan the remaining rows to realize the flips and pairing. Consequently the recurrence on the supplied forest is linear in the number of rows, explicit marks, and fixed endpoint word lengths, once that decomposition is supplied. The result assumes integral scores; the implementation retains the quadratic join for noninteger inputs.

The [integration checker](verify_bridge_mark_profiles.js) retains the 2,200 full-forest comparisons and 4,500 weighted comparisons with the count-vector reference. It adds 9,000 comparisons with the quadratic join, emphasizing flexible rows and missing states, and a fractional fallback fixture. This solves the supplied bridge combination step, not the unrestricted Gallai conjecture.
