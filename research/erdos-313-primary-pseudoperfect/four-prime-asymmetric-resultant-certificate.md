# When the pair resultant check certifies the whole template

Partial work on [Erdős #313](https://www.erdosproblems.com/313), [issue #1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This converts the [pair resultant formulas](four-prime-asymmetric-pair-resultants.md) into an exact verifier for reconstructed three-quadratic templates. It does not supply a successful candidate.

Let d>0, D=t(t+d), and q_i be positive-leading rational quadratics. Suppose a reconstruction has passed the endpoint values, both endpoint derivative moments, and the leading coefficient test. For the residual
```
W(t) = d product q_i-D sum_{i<j} q_i q_j-1
```
this means degree at most five and double zeros at 0,-d. Thus W=D² U where U is affine. Assume the endpoint products are positive and the exact pair resultant equalities from the earlier note also pass. At the two roots x_i,y_i of q_i, counted with multiplicities, these equalities imply
```
(1+W(x_i)) (1+W(y_i)) = 1 .
```
Indeed 1+W=-D q_j q_k at the roots, whose product there is the resultant row product divided by the sixth power of the leading coefficient.

## Two real root intervals suffice

Suppose at least two quadratics have real roots, their closed root intervals are disjoint and contained in (-d,0), and the other quadratics are positive at the roots under consideration. These are necessary real-root geometry tests for an actual template: nonreal quadratics are everywhere positive, and the root intervals on the real side do not overlap.

At these roots 1+W is positive. If their product is 1 then the two values of W are on opposite sides of zero or both zero. Since D² is strictly positive at the roots, the same is true of U. Thus U must vanish somewhere in each of the two disjoint intervals (a repeated root simply gives a singleton interval). An affine polynomial cannot do so unless it is zero. In this real-root slice the endpoint/derivative, leading and exact pair resultant checks already certify the complete polynomial identity.

## One extra trace suffices in the squarefree case

For any one squarefree q_i, additionally require W(x_i)+W(y_i)=0. The product condition then gives W(x_i)W(y_i)=0, hence both values are zero. Since q_i has no common root with D, U has two distinct zeros and is zero. The trace is rational and can be computed as the sum of the linear remainder of D²U at the two roots; no algebraic-root approximation is required. This provides an exact certificate even when no second real root interval is present. For a repeated root, the trace by itself is not sufficient.

Equivalently, if the resultant equalities hold and the residual is not zero, every real-rooted quadratic must have its interval contain the *same* zero of U, assuming the endpoint confinement and the positivity just stated. This recovers the real-root certificate as an obstruction to false candidates. It does not show pair resultants alone always suffice when fewer than two quadratics have real roots.
