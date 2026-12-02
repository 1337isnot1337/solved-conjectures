# A stopping rule for bounded populations on nearly odd regular grids

**Partial result** for [Erdős–Davies #657](https://www.erdosproblems.com/657), [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). The [punctured-grid refinement](punctured-grid-refinement.md) only gave fixed-depth asymptotic iteration. In this restricted regime one can force termination by choosing a best geometric scale before applying the moment operators.

**Proposition.** Fix $`M,V`$. There is no sequence of near-floor isosceles-free configurations in the tight punctured regular-site model with $`N\to\infty`$, exactly $`m`$ points in each occupied site, $`1\le m\le M`$, and $`v_2(N)\le V`$. Equivalently, their relative surplus has a positive asymptotic lower bound depending on $`M,V`$. Here the occupied indices are $`N-o(N)`$, and the site error relative to the comparison radius is at most $`1/(10N^2)`$. This includes odd grids with any fixed bound on site population.

## 1. The first two moments also control all pins

Use the fitted normalized corrections and residuals $`x(p),u(p)`$ from the [punctured-grid argument](punctured-grid-refinement.md). They are uniformly bounded and the occupied site means $`\bar x_i,\bar u_i`$ have $`o(1)`$ mean absolute size. Put $`e_k=\min(1,E_k/m)`$ at nonzero offsets (mirror the unsigned bin and put $`e_0=0`$); its average is $`o(1)`$. Row moment errors from the exact ledger are uniformly $`O(e_k)`$ for valid rows. For a fixed site $`i`$, the fraction of offsets with either receiver absent is $`o(1)`$, also uniformly in $`i`$. The same holds on the even subgroup or odd coset when needed.

For a pin $`p`$ at $`i`$, subtract the reference squared chord and the common first-order radial correction of a bin, then divide by $`\rho`$. For every valid nonzero offset, the row mean equals
```math
 2(1-\cos\theta)x(p)+(1-\cos\theta)(\bar x_{i+k}+\bar x_{i-k})
       +\sin\theta(\bar u_{i+k}-\bar u_{i-k})+O(\rho).
```
The fitted translation, rotation, and alternating tangential mode cancel, and the common radius was subtracted. The mean over valid pins of this expression is $`o(1)`$ uniformly over offsets: each of the three terms is bounded by a constant times the corresponding average of absolute site means, since the valid sites and their shifts omit only $`o(N)`$ indices. Thus the absolute row mean at any pin is $`O(e_k)+o(1)`$, uniformly. For a fixed pin, average the signed identity over $`k`$ at which its row is valid (the zero offset contributes zero). Receiver terms have $`o(1)`$ absolute average over $`k`$, again uniformly, because $`k\mapsto i\pm k`$ is a bijection and the full-grid site averages are $`o(1)`$. The average of $`2(1-\cos\theta)`$ over usable $`k`$ is $`2-o(1)`$, by reinstating the $`o(N)`$ omitted offsets. We obtain $`\sup_p |x(p)|=o(1)`$.

Now use the shifts with no alternating phase change (every shift for odd $`N`$, even shifts otherwise). With $`s=\sin\theta`$, the [global second-moment expansion](global-dimer-rigidity.md) at a valid pin is
```math
 4s^2\left(u(p)^2+(M_{i+k}+M_{i-k})/2\right)
   + O\big(\sup|x|+\rho+|\bar u_{i+k}|+|\bar u_{i-k}|\big),
```
where $`M_i`$ is the mean of $`u^2`$ at site $`i`$. The earlier averaged estimate gives $`\mathbb E_i|M_i-\lambda^2|=o(1)`$. Thus the global valid-pin mean of the true second moment differs from $`8s^2\lambda^2`$ by $`o(1)`$, uniformly over these offsets, by the same shifted-site count as for the first moment. A fixed valid pin's second moment differs from that mean by $`O(e_k)`$. Average over $`k`$ for each fixed pin. Receiver terms involving $`M_{i\pm k}-\lambda^2`$ and $`\bar u_{i\pm k}`$ still have $`o(1)`$ mean uniformly: restricting to a parity class at most doubles any nonnegative full-grid average. Averaging $`s^2`$ gives $`1/2-o(1)`$, reinstating missing offsets as above. Therefore
```math
 \sup_p |u(p)^2-\lambda^2|=o(1).
```
The averaged constraint $`|S|\lambda=o(1)`$ stays unchanged. These sup bounds matter when only a few points would otherwise fix the comparison radius.

## 2. Minimize the comparison radius on the unchanged sites

For each finite configuration hold its assignment of points to occupied indices fixed. Let $`\rho_*`$ be the infimum relative max error over all oriented similarity images of its reference polygon, with no change to the assignments. It is positive for all sufficiently large configurations. In fact, if a sequence of similarities makes the relative error tend to zero, their scales are bounded above and away from zero: a pair of occupied indices at angular separation bounded away from zero bounds scale in both directions using their chosen points' Euclidean separation. The translation is then bounded as well, so a subsequence gives exact realization at the assigned vertices. This is impossible for $`m\ge2`$ by distinctness, and for $`m=1`$ because there are three consecutive occupied indices when fewer than $`N/3`$ are missing; their vertices give an isosceles triple.

Choose a reference with error at most $`2\rho_*`$ and no larger than the original $`1/(10N^2)`$ bound. Such a choice exists: the original reference itself works when its error is already at most $`2\rho_*`$; otherwise use the infimum. If $`\lambda\to0`$ and $`S\to0`$, the sup bounds from Section 1 place **every** pin at relative error $`o(\rho)`$ from the regular polygon given by the fitted translation, radius, and exact rotation. Linear-to-exact rotation costs only $`O(\rho^2)`$. This contradicts $`\rho_*>0`$ and $`\rho\le2\rho_*`$. No trimming is used in this step.

## 3. Induct on population and parity

Pass to a subsequence with fixed $`m`$ and fixed $`v_2(N)`$ in their bounded ranges, and with convergent $`\lambda,S`$. The minimal-radius step eliminates simultaneous collapse of these two parameters.

If $`\lambda`$ has positive limit, the [balanced dimer result](global-dimer-rigidity.md) forces almost all occupied sites to have equal *integer* populations in both layers, because $`m`$ is fixed. Thus $`m`$ must be even. The [exact-ledger refinement](binary-exact-ledger-refinement.md) gives a child with $`m/2`$ points per remaining site, the same $`N`$, and near-floor status. Its error is $`o(\rho)`$, so it still meets the tight bound.

Otherwise $`\lambda\to0`$ but $`S`$ has nonzero limit, and $`N`$ must be even. Keep the even sites; they retain the same $`m`$, and their reference polygon has $`N/2`$ vertices and site error $`o(\rho)`$. The [even-bin ledger](punctured-grid-refinement.md) gives a near-floor child. In this case the 2-adic valuation of its number of sites drops by one.

Both steps strictly reduce the positive integer $`m\,2^{v_2(N)}`$. A minimal counterexample sequence is therefore impossible; in particular the terminal pair $`m=1,\ v_2(N)=0`$ can neither split nor retain an alternating mode. This proves the restricted obstruction.

## Remaining gap

The stopping rule uses bounded populations and bounded 2-adic valuation so that exact halving can be iterated a uniformly finite number of times without losing the asymptotic surplus control. It does not rule out both parameters growing, nor does it establish that arbitrary near-floor configurations admit the tight site decomposition. This is not a solution to #657.
