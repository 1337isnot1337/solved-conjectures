# Ordering two private ternary flows localizes every failed switch

Suppose two circulations $A,B$ on a graph have respective sole zeros at distinct physical edges $h,k$. Put $C=A+B$ and $D=A-B$ over the ternary field. Partition each of the four supports into arbitrary disjoint conserving parts. The parts can now switch signs independently. Any switches making the sum nonzero on every physical edge produce a nowhere-zero three-flow on the original graph. A minimum counterexample supplies the two private circulations for **every** choice of $h,k$. [Four-layer switches and the two marked rows](FOUR-LAYER-CUTS-AND-RANK-LOSS-IN-A-MINIMUM-THREE-FLOW-OBSTRUCTION.md).

Index each ordinary edge by the pair $(i,j)$ consisting of its $A$ part and its $B$ part. It also belongs to precisely one part of $C$ or $D$. Call its label red or blue accordingly. After multiplying each physical row by an overall sign, its switched current is
```math
   a_i+b_j-c_l\quad\text{for red label }l,
   \qquad a_i-b_j-d_l\quad\text{for blue label }l .
```
The rows at $h,k$ are $b_{j_h}+c_h-d_h$ and $a_{i_k}+c_k+d_k$. Here the subscripts $h,k$ on the diagonal labels denote their actual parts, which may coincide. A row of three signed entries passes precisely when it contains both signs.

Give real coordinates $p_i,q_j$ to the two sets of parts, allowing ties. Require that any two ordinary edges with the same red label have their first coordinates in the reverse order to their second coordinates, with a tie in one precisely when there is a tie in both. For a common blue label require the orders to agree instead. These conditions depend only on two weak orders.

**Localization theorem.** Keep $h,k$ and only those ordinary edges for which both $p_i=p_{i_k}$ and $q_j=q_{j_h}$. Sign switches satisfy the retained rows if and only if sign switches satisfy every physical row. Moreover every inclusion-minimal unsatisfiable row set was already inside the retained set. This holds simultaneously for every compatible pair of weak orders. One may therefore intersect the retained sets, or recompute compatible orders after each restriction. Throughout, the parts are the original switching variables.

For the proof, choose for each red label a strictly decreasing continuous function $f_l$ through all its points $(p_i,q_j)$. For a blue label choose a strictly increasing function instead. Piecewise linear interpolation followed by linear extension on the two ends suffices, also for a label with at most one specified point. Define real thresholds $s,t$ by
```math
  p_{i_k}-s+f_{C_k}(s)-f_{D_k}(s)=0,
  \qquad 3t=q_{j_h}+f_{C_h}(s)+f_{D_h}(s).
```
The left side of the first equation is continuous and strictly decreasing from positive infinity to negative infinity. Use the following real numbers as partial switch choices, assigning the signs of the nonzero numbers and leaving zero entries free.
```math
  a_i=p_i-s,\quad b_j=q_j-t,\quad
  c_l=f_l(s)-t,\quad d_l=t-f_l(s).
```
Both marked rows sum to zero over the reals. At an ordinary red edge, $f_l(p_i)=q_j$. If $a_i,b_j$ have opposite signs, the row already passes. If both are nonnegative and at least one is positive, strict decrease gives $f_l(s)>t$; hence $-c_l$ is negative. The two nonpositive signs give the reverse conclusion. When $a_i=b_j=0$, the entire row vanishes. At a blue edge apply the same argument to $a_i,-b_j,-d_l$ using the strict increase of $f_l$. Consequently each touched row already contains both signs, even if some of its entries remain free.

Take any inclusion-minimal unsatisfiable set. It contains both marked rows, since constant switches on each layer can concentrate every failure on any one prescribed missing-layer type. If this partial assignment touches a row of the minimal set, the untouched proper subset is satisfiable and its columns are all free, giving a contradiction. Thus on the minimal set the two marked rows are entirely untouched, so $s=p_{i_k}$ and $t=q_{j_h}$. Every ordinary edge there uses this same pair of coordinates. This proves the localization, including the assertion for simultaneous orders.

There is also a direct extension. Form the partial assignment above for the full system. If either marked row is touched, the untouched rows omit one missing-layer type and can be satisfied by constant layer signs on the free parts. If neither is touched, all untouched ordinary rows belong to the retained set. Use any satisfying assignment of that set on the still-free parts. All previously touched rows keep the opposite signs that already made them pass.

## Four physical edges when both orders separate parts

Suppose that distinct $A$ parts have distinct first coordinates, and distinct $B$ parts have distinct second coordinates. Failure of all four-layer switches occurs **if and only if** the following conditions hold together.

* The red parts at $h,k$ coincide, and the blue parts at $h,k$ coincide.
* In the single cell $(i_k,j_h)$ there is an ordinary edge of that red part and an ordinary edge of that blue part.

Indeed the retained ordinary edges all use the same two switches $a,b$. If the two red parts at the marks differ, choose $a=+1$, $b=-1$, all blue switches positive and the two red switches at $h,k$ respectively positive and negative. If their blue parts differ, take $a=b=+1$, all red switches positive, and the blue switches at $h,k$ respectively positive and negative. In each case every retained row passes. If the marked red part has no ordinary edge in the cell, take $a=b=+1$, choose its red sign negative and every other red sign positive. If the marked blue part is absent there, take $a=+1$, $b=-1$, choose its blue sign negative and every other blue sign positive. Conversely the four stated edges, on the four specific parts, have one of each missing-layer type. Every choice of those four signs makes one of those edges fail. This gives the complete witness regardless of the number of physical edges outside the cell.

Even with tied coordinates, failure forces **each** red or blue part at either mark to have an ordinary point in the retained cell. Otherwise one can choose its strictly monotone interpolant to avoid $(p_{i_k},q_{j_h})$. If an ordinary point has that same first coordinate this is immediate; if none does, all compatible interpolants leave an open interval of possible values there. At least one marked row is then touched by the partial signing, giving the direct extension above.

## Two disjoint tree selections inside every minimal failure

There is an unconditional packing requirement even if the only compatible orders are constant. Work inside a minimal unsatisfiable physical row set. In each red or blue label, join all its ordinary rows by any auxiliary tree. Each link between two rows gives an edge between their $A$ parts and an edge between their $B$ parts, allowing loops. One can assign distinct links to form a spanning tree on all the $A$ parts and a spanning tree on all the $B$ parts. This holds for every choice of the auxiliary trees.

To prove it, let $M$ be the integer matrix of the used physical rows and parts, with the row signs normalized as above. It has full real column rank by the [partial-signing argument](FOUR-LAYER-CUTS-AND-RANK-LOSS-IN-A-MINIMUM-THREE-FLOW-OBSTRUCTION.md#an-integer-obstruction-containing-two-prescribed-physical-edges). The vectors constant on layers with respective values $(0,1,1,-1)$ and $(1,0,1,1)$ map exactly to $3\mathbf e_h$ and $3\mathbf e_k$. In particular the two coordinate classes of the physical marks themselves generate a copy of $(\mathbb Z/3\mathbb Z)^2$ in the integer cokernel. Indeed an integral preimage of $u\mathbf e_h+v\mathbf e_k$ has to equal the unique rational one, the indicated combination of those two vectors divided by three. Its $A$ and $B$ entries force $3\mid v$ and $3\mid u$.

Deleting both marked rows removes exactly two real ranks. The kernel on all ordinary rows consists exactly of the two translations
```math
  a_i=P,\qquad b_j=Q,\qquad c_l=P+Q,\qquad d_l=P-Q .
```
These are independent and two deletions can cost at most two ranks. Every diagonal label must occur on an ordinary row, since otherwise its coordinate alone would supply another kernel vector. Eliminate each diagonal variable by differencing its ordinary rows along its chosen auxiliary tree. The resulting equations are differences of $a$ coordinates plus or minus differences of $b$ coordinates. After fixing one $a$ and one $b$ to zero, these columns are independent. Take a nonsingular square minor on them and expand its determinant along all the $a$ columns. Some summand is nonzero. Its two factors are minors of the two ordinary incidence matrices with one site column deleted. They are nonzero exactly on spanning trees of the respective parts, and their rows are disjoint, proving the packing.

In particular divide the $A$ and $B$ parts arbitrarily into $u$ and $v$ nonempty classes. For diagonal label $l$ let $t_l$ count the distinct ordered pairs of classes met by its ordinary rows. Necessarily
```math
                \sum_l(t_l-1)\ \ge\ u+v-2 .
```
Within each label, first connect rows sharing a class pair and then connect the resulting groups with exactly $t_l-1$ links. The two disjoint selections need at least $u-1$ and $v-1$ class-crossing links respectively. This inequality and the tree selections apply to every minimal obstruction for the two prescribed physical marks.

The constant orders are always available. To deduce a three-flow in general would require finding private inputs and orders that discard a necessary row, or excluding the four specified physical edges whenever the orders separate the parts. [Exact finite checks of localization and the four-edge witness](verify_ordered_private_ternary_layers.py).
