# A weighted comparison for three-element lists at degrees 81 and 82

**Theorem.** Let each outdegree be 81 or 82 and each indegree at most 82 in a finite loopless digraph without parallel arcs. Give every vertex a list of three distinct colors. One can choose a color from each list so that at most half the outgoing neighbors of any vertex have its color.

The [Lean proof](../../lean/Conjectures/MajorityRegular/ListGraph.lean) and the proof below use an extra property of actual colors. If two tests prescribe different colors at one common position, their prescriptions differ at every common position. Independent arc permutations can lack this property. For them the [formal result](REGULAR-83.md) starts at degree 83.

## Shorter rows

Use the [pivotal argument](REGULAR-PIVOTAL.md) with $s=40$ and $B=82$. At each vertex keep 81 successors. A test for a center color uses only successors with that color on their lists. Its violation requires that color at the center and at least 41 active matches. Index the lists independently by three symbols. The actual target color determines a symbol at each position used by a test.

For an absent test we bound the probability of a pivotal event and survival by $w_m Z(S)$. This event requires two forced symbols and exactly 40 hits among $m$ earlier trials. Write $b$, $F$ and $g$ as in the pivotal argument. Set

```math
 X=0.001016,\quad Y=0.0002265,\quad L=1.04,\quad
 P=(1-X)^{-1},\quad Q=1+YP,\quad \rho=0.9.
```

For $m\lt40$ use zero. For $40\le m\lt80$ use 17 marks, $n=m-17$ and $r=23$. Round the following quantity down in units of $10^{-7}$ and add one unit.

```math
 \frac{b(m,40)L^{19}}{9F(m,40)}\bigl(1+n g_{23}(L-1)\bigr).
```

Set $w_{80}=Y$. The [integer certificate](../../lean/Conjectures/MajorityRegular/ListPrices.lean) gives $P^2 Q^{164}\le L$, a total weight of $0.0010133$ and the two discounts

```math
 w_m\le Y\rho^{80-m},\qquad
 \sum_{j=0}^{m}w_j\le X\rho^{80-m}.
```

The second inequality bounds the cost of a whole violation by $X\rho^{81-q}$ for a test with $q$ active trials. Partition by the position of the 41st hit. As before, deleting one test costs a factor at most $P$, and deactivating an occurrence costs at most $Q$. Aligning a position to a primary prescription drops at most two conflicting center tests and deactivates at most 164 conflicting occurrences. These estimates use the induction hypotheses on systems with fewer tests.

## Charging a missing alternative

For $m=80$ use the basic crossing with zero primary marks, so $n=80$ and $r=40$. Align the two forced positions at cost at most $L^2$ and call the resulting system $S$. Fix one of the 80 trials, say $v$. Let $A$ consist of the other 79 and let $j$ count their hits. In the crossing sum the hit at $v$ has coefficient $2g_{j+1}$ and each of the two alternatives has coefficient $-g_{j+1}$. Sum over the three choices at $v$ with all other labels fixed. Positive excess can occur only when the hit survives and some alternative fails. Charge $g_{j+1}$ for each such alternative.

An explanation of a missing alternative is a test $i$ that the hit avoids and the alternative violates. Its prescribed color differs from the primary color at $v$. There are two possibilities.

* If $v$ is its center, charge a whole violation of $i$.
* If $v$ is an active trial, charge the pivotal event for $i$ with exactly 40 hits on its remaining active trials.

Delete $i$ and align $v$ in the remaining system, giving $R_i$ with $Z(R_i)\le LPZ(S)$. The alternative survives $R_i$ since the original hit survived. Write $E$ for the charged event together with survival of $R_i$. Use $D=XZ(R_i)$ or $D=YZ(R_i)$ as a bound on $\Pr(E)$, respectively. Lean uses sums over all draws for both sides of each mass inequality. Dividing by the common number of draws gives the probability version here. The discounts above allow a smaller budget as trials are removed. Each original count with a missing alternative maps to its alternative by replacing the label at $v$. Count all possible explanations by a union bound.

The key estimate for each explanation is

```math
 80\,\mathbb E\bigl[\mathbf{1}_E g_{j+1}\bigr]\le 33.2D. \tag{1}
```

## Marking one of the other 79 trials

Let $W\subseteq A$ consist of all positions of the charged event in $A$, including any forced positions. Choose $x$ in $A$ and remove it from $A$ and $W$. Align $x$ in the system testing survival and erase $x$ from the trials of the charged event if present. The resulting event $E_x$ has a budget at most $LD$ outside $W$ and $\rho LD$ inside $W$.

Two facts justify this step. A primary hit in $E$ at $x$ can be redrawn with any symbol in $E_x$. Indeed, where both tests use $x$ they prescribe different actual colors, so a primary hit contributes zero to the charged trial count. At a forced position of the charged event a primary hit is impossible and we may take $E_x$ empty. Also, outside $W$ a primary miss in $E$ can keep its label in $E_x$. Thus each erased trial earns the shorter-row discount. The system still omits $i$, so all recursive costs are covered by the same induction on the number of tests. See [ListEvents](../../lean/Conjectures/MajorityRegular/ListEvents.lean).

## Four integer tables

The following recurrence proves (1). The initial width $|W|$ selects an interval $[\ell,h]$. At depth $d$, there are $n=79-d$ positions left, and the current width $w$ satisfies $\max(0,\ell-d)\le w\le h$. We use integer payments $a_d$ at the three depths shown and zero elsewhere.

| Initial width | $a_0$ | $a_5$ | $a_{15}$ | $u$ | $v$ | $C_0$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0–10 | 20060 | 81710 | 117120 | 14 | 40 | 330408 |
| 11–19 | 20430 | 78780 | 130770 | 0 | 22 | 327494 |
| 20–29 | 20720 | 76690 | 146780 | 0 | 4 | 309928 |
| 30–79 | 25800 | 68780 | 179870 | 0 | 0 | 303587 |

Start at $G_{15}(j)=C_{15}=a_{15}$. For $d$ decreasing to zero let $\sigma(q)$ be $0,u,v,1000$ according as $q\lt37$, $q=37$, $q=38$ or $q\ge39$. Define

```math
 M_d(j)=\left\lfloor G_{d+1}(j)\,\sigma(j+d)/1000\right\rfloor,\qquad
 H_d(j)=3G_{d+1}(j)-2M_d(j).
```

With $j$ hits off $x$, give $H_d(j)$ to an original hit and $M_d(j)$ to each eligible miss. If the original hit occurs in $E$, the three labels in $E_x$ cover their combined weight. Otherwise each eligible miss pays for itself since $M_d(j)\le G_{d+1}(j)$. Now sum over $x$. A draw with $j$ hits has at least $\max(0,n-j-h)$ eligible misses. The average next cost factor is $L(1-w/(10n))$, at most $L(1-\max(0,\ell-d)/790)$. Therefore set

```math
 \begin{aligned}
 G_d(j)&=a_d+\left\lfloor
 \frac{j H_d(j-1)+\max(0,n-j-h) M_d(j)}{n}\right\rfloor,
 \\ C_d&=a_d+\left\lceil L\bigl(1-\max(0,\ell-d)/790\bigr)C_{d+1}\right\rceil.
 \end{aligned}
```

Terms of multiplicity zero are zero. Backwards induction gives the following estimate for the event and budget at depth $d$.

```math
 \mathbb E\bigl[\mathbf{1}_E G_d(j)\bigr]\le C_d D.
```

The [integer checks](../../lean/Conjectures/MajorityRegular/ListPlans.lean) show $G_0(j)\ge800000g_{j+1}$ for $0\le j\lt40$ and $C_0\le332000$. At larger $j$ the required weight vanishes. Division by 10000 proves (1). In the [formal transfer](../../lean/Conjectures/MajorityRegular/ListTransfer.lean) the index counts $15-d$ remaining steps, so `tariff p 15` is $C_0$.

## Final bound

The sum over the 80 positions cancels the factor 80 in (1). The two possible center tests and at most 164 conflicting trial occurrences give the [total charge](../../lean/Conjectures/MajorityRegular/ListFlux.lean) at most $33.2(2X+164Y)LPZ(S)$. The crossing bound including the two initial alignments becomes

```math
 \frac{b(80,40)L^2}{9F(80,40)}
 \bigl(1+33.2(2X+164Y)LP\bigr)
 \le 0.000226409941 < Y.
```

This closes the [induction](../../lean/Conjectures/MajorityRegular/ListInduction.lean). Restoring the optional 82nd successor adds at most one match and increases the allowance by one. Taking the same list everywhere gives ordinary majority three-coloring. For a separate arithmetic check run `python3 check_regular_81.py` using the [standard-library checker](check_regular_81.py). Lean checks the inequalities directly.
