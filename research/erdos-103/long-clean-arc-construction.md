# An exact long-clean-arc example shows why the index span matters

Research checkpoint for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This is an obstruction to a proof strategy, not a counterexample to the conjecture.

**Construction.** There are arbitrarily large $`D`$ and strictly convex unit-separated hulls of diameter $`D`$ such that every hull vertex belongs to exactly one diameter pair, all but two hull sides are unit sides in one fixed ternary chain, and the diameter sweep has a clean block of $`\Theta(D)`$ changing double advances. The two exceptional sides have bounded lengths. One can even fill their interiors with unit-separated sites to reach the asymptotically optimal leading-order population $`\pi D^2/(4q)+O(D)`$, $`q=\sqrt3/2`$. Exact global minimum diameter is not certified. Crucially their occupied chain-index span is superlinear, so they do not contradict the [connected-chain exception bound](polynomial-many-off-chain-hull-sides.md).

The example realizes a fixed point of the [two-state arc recurrence](clean-arc-quadratic-diameter-field.md). It shows that common exact diameters, nearby support angles and the quadratic field by themselves cannot bound the length of a clean arc.

## Choose the rotations in the fixed chain

Recall $`\zeta=e^{i\pi/3}`$ and the generator $`t`$ with $`\nu_+(t)=-1`$. It is not a root of unity, so the powers of $`\arg t`$ are dense modulo 60 degrees, in both positive and negative index directions. (This is the elementary irrational rotation density theorem.) Choose
```math
r=\zeta^j t^g=e^{i\theta},\qquad g>0,\quad \theta>0,\quad \theta\longrightarrow0 .
```
For every such choice choose
```math
\lambda=\zeta^\ell t^V=e^{i\epsilon},\qquad V<0,\qquad
\theta/2<\epsilon<3\theta/2,\quad \epsilon\ne\theta .
```
The negative-index orbit is dense, so the choice is always possible. Set $`N=\lfloor\pi/\theta\rfloor-3`$ and for $`0\le i\le N`$ put
```math
p_i=\frac{r^{i+1}}{r-1},\qquad q_i=-\frac{\lambda r^i}{r-1}.
```
The two lists lie on the same circle of radius $`R=|r-1|^{-1}`$. On each list, successive steps have length one, and their directed vectors are $`r^{i+1}`$ and $`-\lambda r^i`$, both in the fixed chain. The cyclic order is the entire $`p`$ list followed by the entire $`q`$ list. The two end gaps between the lists have angles $`\pi-N\theta\pm(\epsilon-\theta)`$, each strictly between $`2.5\theta`$ and $`4.5\theta`$. Thus they are the only nonunit sides and have uniformly bounded lengths. All angular gaps between successive sites are at least $`\theta`$; this proves unit separation, since the shorter circular arc between any two sites has angle at least $`\theta`$.

## The diameter graph and the clean sweep are exact

For cross-pairs the angular offset from the antipode is $`(j-i)\theta+\epsilon-\theta`$ between $`p_i`$ and $`q_j`$. Its absolute value is less than $`\pi`$ for all $`i,j`$, and is minimized uniquely when $`j=i`$, since $`|\epsilon-\theta|<\theta/2`$. Same-list pairs span angles at most $`N\theta\le\pi-3\theta`$, so are strictly shorter than the longest cross-pairs. The only diameter pairs are therefore $`p_iq_i`$, and
```math
w_i=p_i-q_i=r^i y,\qquad y=\frac{r+\lambda}{r-1},\qquad
D=\frac{\cos((\epsilon-\theta)/2)}{\sin(\theta/2)}\asymp\theta^{-1}.
```
In the oriented-diameter list all the $`w_i`$ occur consecutively before all the $`-w_i`$: each string spans angle $`N\theta<\pi`$. Between each pair $`w_i,w_{i+1}`$ both endpoints advance one unit side, with signed steps $`r^{i+1}`$ and $`\lambda r^i`$. Their event angles lie strictly within the actual diameter gap. Indeed one can take $`\arg y=-\pi/2+\epsilon/2`$ by factoring the numerator and denominator into their half-angle forms. Subtracting $`\pi/2`$ from the step arguments, the event angles relative to $`\arg(w_i)`$ are $`\theta-\epsilon/2`$ and $`\epsilon/2`$, both strictly between zero and $`\theta`$.

The valuation of $`y`$ is zero: $`r`$ dominates $`\lambda`$ in the numerator and $`1`$ in the denominator, because $`g>0`$ and $`V<0`$. Hence $`-\nu_+(w_i)=ig`$ is strictly increasing throughout the first block. Also $`y=-\lambda\bar y`$ exactly, so the normalizer $`y`$ is a fixed point of $`J(y)=-\lambda\bar y`$, and $`\nu_+(D^2)=V`$. There are $`N=\Theta(D)`$ consecutive clean changing transitions. The occupied chain span is at least $`(N-1)g`$, because the $`p`$ sides alone use exponents $`g,2g,\ldots,Ng`$. By nonperiodicity $`g\to\infty`$ along $`\theta\to0`$; with the logarithmic lower bound from the exception theorem one even has $`g\gg D^\kappa`$. Thus a linear connected-chain span cannot be inferred from just this hull geometry.

## Near-optimal leading density is not enough to exclude this geometry

Let $`K`$ be the constructed hull. Its largest angular gap is $`O(\theta)`$, so it contains the concentric disk of radius $`R\cos(O(\theta))=D/2-O(1/D)`$: the line through each successive chord lies at distance $`R\cos(\text{gap}/2)`$ from the center. Put all sites of one triangular lattice pose in the concentric disk of radius $`D/2-C`$, for a fixed $`C>2`$ and sufficiently large $`D`$. The disk is more than one away from the boundary, hence the old vertices and new lattice sites are mutually separated. The diameter and hull are unchanged. By translation averaging a lattice pose gives at least $`\pi(D/2-C)^2/q=\pi D^2/(4q)-O(D)`$ interior sites. For a matching upper bound uniform in the pose, each lattice site's fundamental cell has bounded diameter and area $`q`$, so its assigned translates fit in a disk with only $`O(1)`$ extra radius; the $`O(D)`$ old boundary sites also preserve the stated error.

The exact optimum and the contact structure in the strip between this interior and the rim are uncontrolled. In particular no claim is made that the hull directions are linked by a connected ternary class component of the augmented contact graph. The construction explains why the proof must use such a global link or another exact feature of a minimizer, rather than just exclude long strings of the local two-state recurrence. The full conjecture remains open.
