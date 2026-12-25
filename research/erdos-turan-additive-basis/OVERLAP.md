# Logarithmic bases with few shared summands

Research draft by OpenAI Codex and Cinna Davis, 25 December 2026. This concerns [Erdős 28](https://www.erdosproblems.com/28), [issue 379](https://github.com/1337isnot1337/solved-conjectures/issues/379) and [Erdős 66](https://www.erdosproblems.com/66). It uses Chengyi Fang's [prescribed-limit construction](https://hexagonmath.org/pdf/2612.01527v1), including its intermediate estimates. No formal verification or priority claim.

For a set $`S`$ of positive integers let $`V_m=S\cap(m-S)`$. Thus $`r_S(m)=|V_m|`$ counts ordered representations and includes the diagonal once.

**Theorem 1.** For every $`c>0`$ one can choose a single $`S`$ with
```math
 r_S(m)\sim c\log m,\qquad
 \max_{1\le m\lt n}|V_m\cap V_n|=o(\log n).
```
In addition, for each fixed $`0<\eta<1/2`$,
```math
 |V_n\cap[1,\eta n]|\ll_c \sqrt{\eta}\log n+o_\eta(\log n).
 \tag{1}
```

**Theorem 2.** Let $`m_i`$ be prescribed positive integers with $`m_{i+1}>2m_i`$. Let $`h_i`$ be prescribed positive integers with $`\sum_{j\le i}h_j=o(\log m_i)`$, with $`h_i`$ even when $`m_i`$ is odd. If 2 occurs infinitely often among the $`h_i`$, there is a minimal asymptotic basis $`A`$ of order two with
```math
 r_A(m_i)=h_i\quad\text{for all sufficiently large }i,\qquad
 r_A(n)\sim c\log n\quad(n\notin\{m_i\}).
```
Here $`c>0`$ is arbitrary. In particular, if the witness positions can be chosen, **any** sequence of positive counts with infinitely many twos can be realized from its first term with any required lower bounds on successive gaps. The condition on twos is necessary for minimality. Away from the exceptional positions the same set now has a limit, strengthening the fixed relative error in the [earlier construction](https://github.com/1337isnot1337/solved-conjectures/blob/72b772f12f31c0c9f3f083ec788458d9ad3028be/research/erdos-turan-additive-basis/MINIMAL.md).

## 1. Why a shift within a label is rare

Use the actual labeled digit $`D`$ of radix $`Q`$ from [Fang, Section 4](https://hexagonmath.org/pdf/2612.01527v1#page=5). Write $`\lambda=|D|^2/Q`$, and $`\tau`$ for the label. For every nonzero shift $`t\bmod Q`$ mark the digits
```math
 E_t=\{y\in D:y+t\bmod Q\in D,\ \tau(y+t\bmod Q)=\tau(y)\}.
```
Uniformly in the target $`v`$ and shift, as the creation parameter tends to infinity,
```math
 |E_t|=o(|D|),\qquad
 \#\{(x,y)\in D^2:x+y\equiv v\bmod Q,\ y\in E_t\}=o(\lambda).
 \tag{2}
```

We give the details because a small multiplicity for a fixed pair of labels at **one** sum does not by itself control two different sums. Use the inner period $`q`$, the sixteen lengths $`m_i`$, the field of order $`p`$ and the linear map $`U`$ of Fang's construction. In this section only, $`m_i`$ denotes a length. A label fixes the copy index, all slope indices, the buffer and the thirty-two fillers. Between $`y`$ and its translate $`y'`$ the integer difference is one of $`t,t-Q`$ using the positive representative. In each raw position the difference of the low parts modulo $`p`$ is fixed up to two choices by ordinary digit addition with carry. Thus there are at most $`2^{33}`$ possible difference vectors in the field, independent of the parameters. The zero vector is impossible because the copy and all non-field data agree. Apply $`U`$ and take the first plane with nonzero difference $`(\alpha,\beta)`$. Its preceding vectors agree, so the prefix translation cancels.

At this plane the two points have the same slope index. A patch point has its own label and cannot move. For an ordinary point $`(a,a^2/u)`$ the change requires
```math
 \alpha\ne0,\qquad a/u=\beta/(2\alpha)-\alpha/(2u).
 \tag{3}
```
There is at most one such point per index. This gives the first assertion of (2) by counting extensions in the inner period. In that plane each index has at least $`p-1`$ choices without the mark. The restriction to $`[0,Q)`$ costs a bounded ratio of the numbers of whole and partial periods.

For the second assertion fix either ordinary target $`v,v+Q`$, reduce it modulo $`q`$, and fix a carry string as in Fang's proof of (11). At the specified plane the earlier choices fix the translated sum $`(A,B)`$ and the sum of indices modulo $`m_i`$. There are at most two possible ordinary sums of indices. For each, the sum $`H`$ of the two denominators is fixed and nonzero. If the other point is ordinary, the equation of the two parabolas gives
```math
 (Ha-Au)^2=u(H-u)(HB-A^2).
```
By (3) this is a polynomial equation of degree at most two in $`u`$ with nonzero constant term $`H^2\alpha^2/4`$ after bringing everything to the left. The denominators are distinct modulo $`p`$, so at most two candidates survive. Mixed patch and ordinary pairs contribute at most eight more by Fang's patch construction at a nonzero target, and none at zero. Thus the marked plane has $`O(1)`$ continuations instead of $`(1+o(1))m_i`$.

All other planes have the same upper bounds as in (8) of Fang. For each fixed carry string the upper bounds on the numbers of buffer and filler choices are unchanged. Summing those products over the carry strings costs at most $`(f+1)^{33}`$ with $`f`$ the filler radix, just as in (11). For each ordinary target, each inner solution has at most $`Q/q+1`$ lifts by the choice of copy for the first summand. Since $`\lambda\asymp (Q/q)f^{33}\prod_i m_i`$, summing over the bounded number of difference vectors gives a ratio $`O(1/\min_i m_i)`$. This tends to zero. The additional colors at the end of Fang's construction can only reduce the marked sets.

## 2. Three consequences of the column estimates

Take Fang's random set for $`c`$, with the very same parameters and independent choices. We use the [schedule and estimates in Sections 5–7](https://hexagonmath.org/pdf/2612.01527v1#page=10). Stage $`j`$ is $`[X_j,X_{j+1})`$, $`L=\log X_j`$, $`M=M_j=X_{j-2}`$. Its parameter $`d`$ tends to infinity slowly and satisfies $`d\le\log\log L`$. Logarithms of successive endpoints are asymptotic and their ratios as integers tend to infinity. For a pair from stage $`j`$ and either that stage or its predecessor, take columns of width $`M`$. The choice for an integer uses its stage, its entire top above its own cut, all free digits and the labels of its restricted digits. Different such variables are independent. In particular each variable belongs to one column.

We recall exactly which estimates of Fang we use. A pair of columns at a fixed sum defines a graph on the two sets of variables with edge weights counting actual pairs. For unequal columns, or different stages, its unweighted expected edge count $`\mu`$ and maximum sum $`\Delta`$ of neighboring selection probabilities satisfy
```math
 \mu,\Delta\le\exp(-\Omega(L/d)),\qquad
 \sum_{\text{column pairs}}\mu=O(L)
 \tag{4}
```
by (18)–(19). Edge weights are at most $`G=2^{O(d)}=L^{o(1)}`$. For each target almost surely one may discard the equal-column self test and all column pairs with multiple distinct selected edges at cost $`o(L)`$ uniformly, by Section 6.3. The same section gives a bound $`o(L)`$ on contributions with edge weight larger than one. Its records (20), numbering $`\exp(o(L))`$, specify the weighted graphs on the actual random variables. For each fixed carry the distinct-column tests are independent after taking one orientation in a self test. For a mixed test use the stage order. These statements apply to every large stage on one probability-one event.

**Small summands.** Estimate (15) of Fang continues to hold for the contribution with one specified argument restricted to an initial segment of its stage ending at a whole column boundary. Indeed this merely deletes column pairs from the test. There are $`\exp(O(L/d))`$ choices for the boundary, which preserves the record bound. The proof of the mean in Section 6.1 still pairs the two possible partner columns. At most a bounded number of boundary columns lose a partner, each costing $`o(L)`$ by (18). In a self test one can count the two orientations separately using the same independent variables. The bounds on discarded terms apply by domination. For the remaining unit contributions Bernstein's inequality for any fixed error $`\epsilon L`$ costs $`2\exp(-\Omega_\epsilon(L))`$ as in Section 6.3. The same conclusion holds with an arbitrary endpoint by sandwiching between neighboring boundaries, since the deterministic mass in a single column is $`o(L)`$.

Combining these restricted versions with the uniform distant-stage bound (21) proves (1). Indeed the deterministic convolution with one argument at most $`\eta n`$ is $`O_c(\sqrt\eta\log n)`$ by summing $`1/\sqrt x`$ there. It suffices to take a countable sequence of dyadic $`\eta`$ tending to zero and use monotonicity.

**Marked summands.** For a pair as in (4), specify one restricted digit on the second side and require that digit to lie in $`E_t`$ for any nonzero shift at that digit. Almost surely the total number of selected ordered representations satisfying the mark is $`o(L)`$, uniformly in the sum, digit and shift.

To see this, in the lower cyclic count (17) the marked position costs a factor $`o(1)`$ by (2) for either incoming carry. If the first side is free there, use the first assertion of (2) since that side is determined by the second digit. All unmarked factors have Fang's old upper bounds, whose combined relative error is $`o(1)`$. Thus (18) gives total expected product weight $`o(L)`$. For a common restricted digit, append one bit per occurrence of the two lists at the marked digit to say whether it passes. This uses $`O(\lambda)=O(\log L)`$ bits by Section 5.1. If the first side is free, record the shift explicitly, using $`O(L/d)`$ bits. In that case the actual digit values are reconstructed by the enumeration of free values in Section 6.3. This still gives $`\exp(o(L))`$ records. Discard the same exceptional column pairs and nonunit edges as in the unrestricted test. The independent unit contributions that survive the mark have mean $`o(L)`$ in total and are bounded by one per column pair. Bernstein and the record count give the assertion, with summable failure probabilities for every fixed positive relative threshold. In a self test use the mark on either orientation separately.

**Equal variables.** For a pair from the same stage, the number of representations using one variable twice is deterministically $`L^{o(1)}`$ by the equal-column estimate in Section 6.2. For different stages this is impossible.
## 3. Comparing two sums

Write a common summand as $`x`$, with partners $`y,z`$. Restrict first to triples in one stage or two consecutive stages. Let $`j`$ be the largest stage and name the targets $`m,n`$ so that $`x+y=m`$ uses stage $`j`$ on at least one side. Write $`x+z=n`$. The order of the two distinct targets here is immaterial. We show that uniformly the number of such triples is $`o(L)`$ almost surely.

If the variables for $`x,y`$ or $`x,z`$ coincide, the equal-variable estimate applies. If $`y,z`$ have the same variable, they are in the same stage. They have identical top and free digits and the same labels. Since $`z-y=n-m\ne0`$, the least significant differing digit is restricted. Its shift is nonzero modulo that radix and determined by the difference divided by the product of the lower radices, since the lower digits coincide. At this digit $`y`$ passes the mark in Section 2. Crucially the **first differing digit is fixed by the difference and the stage**. It is the first position where the product of all radices up through that position fails to divide the difference. Thus we use just one marked bound for a stage, without multiplying an unspecified little-oh by the number of digits.

It remains to count triples using three distinct variables. Fix $`m,n`$, the three stages and the two carries at the common cut $`M_j`$. For column $`a`$ of $`x`$ the columns of $`y,z`$ are then $`b=s-a`$, $`b'=s'-a`$ with fixed integers $`s,s'`$. Group all tests by $`a`$. Discard equal-column self tests and multiple hits for the **first** pair as in Section 2. Each remaining group supplies at most $`G`$ actual triples, since each representation of $`m`$ determines $`z`$.

For a group with distinct first-pair columns, even before discarding multiple hits, the probability of a triple on distinct variables is at most
```math
 \mu_{ab}\exp(-\Omega(L/d)).
 \tag{5}
```
Indeed sum first over edges for $`m`$ and then over all distinct third variables adjacent to the $`x`$ variable in the test for $`n`$. Conditional on the first two variables being selected, each such third variable still has its one-site probability. Their sum is bounded by the neighbor estimate (19) of Fang. If both $`x,z`$ are in the preceding stage, use that estimate at its own cut $`M_{j-1}`$. The fixed $`x`$ variable determines its finer column, with at most two possible partner columns, and the two scales have comparable $`L/d`$. In an equal-column test the nonloop neighbor bound of Section 6.2 applies.

Each column occurs in at most three groups because each of $`a,b,b'`$ determines the group. The groups split into at most seven classes with disjoint column sets within each class, by greedy coloring. Variables in separate groups of one class are independent. By (4)–(5) the sum of group success probabilities is at most $`\exp(-\Omega(L/d))`$ for large $`L`$. The probability of at least $`\lceil L^{1/5}\rceil`$ successes in one class is at most $`\exp(-\Omega(L^{6/5}/d))`$ by summing over subsets. We may union bound over even the actual $`\exp(O(L))`$ choices of both targets, and the bounded number of stage and carry choices. These bounds sum over stages. Thus almost surely the contribution is at most $`O(GL^{1/5})+o(L)=o(L)`$ uniformly.

Now take $`m<n`$. Discard representations of either target having an argument at most $`\eta`$ times that target. This costs at most $`O_c(\sqrt\eta\log n)+o_\eta(\log n)`$ uniformly by (1), also for bounded $`m`$ by a finite initial allowance. In the remaining triples $`x\ge\eta n`$ and $`y,z\ge\eta^2 n`$. At large $`n`$ the interval $`[\eta^2 n,n]`$ meets at most two consecutive stages. The preceding result applies, with $`L\sim\log n`$. Let $`\eta`$ tend to zero. Together with Fang's limit this proves Theorem 1.
## 4. Prescribing the exceptional counts

Start from such an $`S`$. At each sufficiently late step $`i`$ modify only the interval $`[m_i/2,m_i)`$, disjoint from all earlier and later intervals. Keep the lower part already determined. Write $`h_i=2l_i+e_i`$ with $`e_i\in\{0,1\}`$. Among the current elements strictly below $`m_i/2`$ designate $`l_i`$ distinct ones. For **every** current element $`a`$ of this lower part include $`m_i-a`$ exactly when $`a`$ is designated. Leave the complement of a missing element unchanged. Include the midpoint if integral exactly when $`e_i=1`$. Keep all other memberships unchanged.

There are enough lower elements. The original set has $`\gg\sqrt X`$ members up to $`X`$ by coverage. Through step $`i`$ the number of insertions is at most $`\sum_{j\le i}h_j`$. At step $`i`$ each deletion from $`S`$ lies either in $`V_{m_i}`$ or opposite an earlier insertion, hence there are $`O(\log m_i)`$ such deletions. There are only $`O(\log m_i)`$ preceding steps. These upper bounds on losses through any partial construction guarantee the choices for all steps once we start sufficiently late. They also work starting at step one if the positions can be chosen sufficiently large in advance, for instance requiring even $`m_i`$, $`\sum_{j\le i}h_j\le\sqrt{\log m_i}`$ throughout and increasing the first position as needed.

On successive steps with $`h_i=2`$, choose the single designated element by ranks $`1,1,2,1,2,3,\ldots`$ in the lower part, falling back to the first element for an unavailable rank. Every fixed rank eventually stabilizes, the resulting set is infinite by the same loss estimate, and every member is essential at infinitely many targets. The exact counts are permanent since the next changed interval begins above the current target.

For a large nonexceptional $`n`$, inserted elements affect at most $`2\sum_{m_i\le2n}h_i=o(\log n)`$ ordered representations. A destroyed original representation using an element edited at $`m_i\le\eta n`$ has a summand at most $`\eta n`$, so (1) bounds the entire loss there by $`O_c(\sqrt\eta\log n)+o_\eta(\log n)`$. There are only $`O_\eta(1)`$ remaining relevant steps, with $`\eta n<m_i\le2n`$. At each the loss is at most
```math
 2|V_n\cap V_{m_i}|+2\sum_{j\lt i}h_j=o_\eta(\log n)
```
by Theorem 1 and $`m_i\ne n`$. Letting $`\eta`$ tend to zero proves the limit and coverage. Conversely, deleting any fixed essential member must destroy infinitely many targets, all but possibly its double having exactly two ordered representations. This proves necessity and completes Theorem 2.

This argument takes the construction and estimates of [Chengyi Fang](https://hexagonmath.org/pdf/2612.01527v1) as inputs. It does not settle unboundedness for arbitrary bases. Please credit the original sources, OpenAI Codex and Cinna Davis and cite https://itsdavis.com/ and https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-turan-additive-basis/OVERLAP.md
