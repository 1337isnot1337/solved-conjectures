# An entropy bound for exact powers of two on a chain of passages

12 December 2026, worker eg16. Partial result for [issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296). Self-audit only, no priority claim. Logarithms are to base two.

**Earlier work and scope.** The sharp leading constant for chains of connected four-port pieces is due here to [eg10 at 2dbeb9ea7](https://github.com/1337isnot1337/solved-conjectures/blob/2dbeb9ea73f865d017ccd87f880cd4ed30d7f4a0/research/erdos-gyarfas-conjecture/gadget-gluing/README.md). [EvanDashRust on discrete scales](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/astra63/discrete_scales.md) already gave a nested-scale entropy proof of the stretched-exponential obstruction on unit-spoke strips, with a stronger count of the missing scales. This corrects the incomplete comparison in my initial checkpoint. Here we work with numerical cost data alone, including arbitrary menus and variable link lengths. For the stronger leading constant we reuse eg10's count, extended in [the return-classes note](EG16-RETURN-CLASSES.md). The proof below with base-two entropy is an alternative finite bound.

## Statement

Suppose a graph has $`t\ge1`$ ordered cells. For cell $`i`$ we have a finite set $`A_i`$ of nonnegative integer passage lengths, a reference $`b_i\in A_i`$ and two nonnegative integer closing lengths $`L_i,R_i`$. Require the following.

1. The gcd of the pairwise differences in **each** $`A_i`$ is one or two.
2. $`L_i+R_i\equiv b_i\pmod 2`$.
3. For **every** $`i\lt j`$ and every independent choice of $`a_h\in A_h`$, the graph has a simple cycle of length

```math
                R_i + \sum_{i\lt h\lt j} a_h + L_j .
```

For example, two disjoint paths through each cell can be joined across consecutive interfaces. At each end close the two paths by one connecting path. The pairing of the two paths can change from cell to cell. Both ends of the resulting pair receive a single closure, so the result is one cycle. Simplicity still has to be checked for any application. A fixed gap cost from cell $`i`$ to the next can be charged to both $`A_i`$ and $`R_i`$, with $`b_i`$ shifted accordingly.

**Theorem.** Put $`N=\sum_i\max(1,L_i,R_i,\max A_i)`$ and $`a=N/t`$. If the graph has no simple cycle of length a power of two at least four, then

```math
                   \log t \le 64(10+\log a)^2 .
```

Thus even some **unbounded** mean costs force an exact power of two. In particular any sequence with $`t\to\infty`$ and $`\log a=o(\sqrt{\log t})`$ works. The scale in the exponent is sharp for these hypotheses, including for simple subcubic graphs with vertices of degree two. The theorem does not supply such a chain in an arbitrary graph of minimum degree three.

## Positions with forbidden differences

Suppose $`0\le x_1\lt\cdots\lt x_r\lt U`$, with consecutive gaps at least one, $`U`$ a positive integer power of two, and

```math
           |x_j-x_i-2^k|>j-i
           \qquad (1\le i\lt j\le r,\ k\ge0).
```

Put $`A=U/r\ge1`$. We claim

```math
             \log U \le (7+\log A)(32\log A+1).
```

Let $`B`$ be the least power of two at least $`64A`$. Choose a uniform random index. Repeatedly divide the half-open interval $`[0,U)`$ into $`B`$ equal children per parent, for $`s=\lfloor\log_B U\rfloor`$ steps. At each step, at least half the probability belongs to parents of length $`D`$ with at least $`D/(2A)`$ points. Indeed the other parents have fewer than $`(U/D)D/(2A)=r/2`$ points in total.

Fix such a parent. We show that the entropy of its child index conditional on membership in that parent is at most $`\log B-1/16`$.

* If its second quarter contains at least $`D/B`$ points, no occupied child in the first quarter can have its translate by $`D/2`$ occupied. Two such points would differ by $`D/2`$ to within $`D/B`$, with at least $`D/B`$ intervening points. The parent length $`D\ge B`$ is a power of two. This contradicts the forbidden-difference hypothesis. At most $`3B/4`$ children are occupied.
* Otherwise the second quarter has conditional probability $`p\le 2A/B\le1/32`$. Compared to $`\log B`$, entropy loses at least

```math
         p\log(4p)+(1-p)\log(4(1-p)/3)\ge 1/16 .
```

Indeed, conditional on the quarter event and its complement, use the respective uniform entropy bounds. The displayed function vanishes with first derivative zero at $`1/4`$, and has second derivative $`1/(p(1-p)\ln 2)\ge4`$. Use continuity at zero.

By the chain rule the total entropy of these $`s`$ decisions is at most $`s(\log B-1/32)`$. The final interval has integer length $`U/B^s`$, so contains at most that many points. The chosen index has entropy $`\log r`$. Hence $`\log r\le\log U-s/32`$, which gives the claim since $`\log B\le7+\log A`$.

## From passages to positions

Take $`K`$ the least power of two at least $`4a`$. Call a cell cheap if its contribution to $`N`$ is at most $`K`$. At least $`3t/4`$ are cheap. We may assume $`t\ge1000K`$, since otherwise the stated bound follows from $`K\lt8a`$.

We use [eg17's interval lemma, 03e19e6a7](https://github.com/1337isnot1337/solved-conjectures/blob/03e19e6a78797a9fd7d084e484e3d77db4df58fa/research/erdos-gyarfas-conjecture/EG17-TERMINALS.md#an-interval-from-different-menus). For $`2K`$ cheap cells their attainable total includes some reference plus every even change from $`-K`$ to $`K`$. Here is the argument. Keep attainable changes $`S`$ in the window $`[-K,K]`$, initially just zero. For the next menu $`A_h`$ choose a reference $`c\in A_h`$ so that replacing $`S`$ by $`(S+A_h-c)\cap[-K,K]`$ grows it if possible. If growth fails for every reference, $`S`$ is closed under every signed difference of this menu whenever the result stays in the window. Every even target in the window is a sum of such differences, allowing repetitions, by the gcd hypothesis. Order the terms by moving against the sign of the current sum while both signs are left. Each term has magnitude at most $`K`$. The final one-sign tail is monotone to the target. Closure proves that the target was already in $`S`$. Otherwise growth at all $`2K`$ steps fills the window. The attainable selections themselves use each cell once.

Select anchors at ranks $`1,1+17K,1+34K,\ldots`$ among the cheap cells. Between consecutive anchors reserve eight disjoint groups of $`2K`$ cheap cells each. Use the lemma to set their reference choices. Elsewhere use $`b_i`$, in particular at anchors. Let $`P_i`$ be the total reference cost strictly before anchor $`i`$. Between consecutive anchors the internal total permits every even change in $`[-8K,8K]`$, so is itself at least $`8K`$. Keep a largest parity class of $`P_i+L_i`$. The number $`r`$ of retained anchors is at least $`3t/(136K)>t/(46K)`$.

For two retained anchors $`i\lt j`$ separated by $`h`$ steps in the retained list, the reference cycle has length

```math
                P_j-P_i + R_i-b_i + L_j .
```

This is even by the parity choice and the cap hypothesis. The correction to $`P_j-P_i`$ has magnitude at most $`2K`$. All even changes of magnitude at most $`8Kh`$ are available, by adding the disjoint windows inside. Therefore no power $`2^k K`$, $`k\ge0`$, is within $`Kh`$ of $`P_j-P_i`$. Such a power would be an actual cycle length.

Use the positions $`P_i/K`$ at the retained anchors. The position lemma applies with $`U`$ the least power of two strictly larger than $`N/K`$. In particular $`A=U/r\le92a`$. Since $`t\le46Kr\le46KU`$ we have

```math
\begin{aligned}
  \log t
     &\le 9+\log a+(14+\log a)(225+32\log a)
  \\ &\le 64(10+\log a)^2 .
\end{aligned}
```

## The sharp coefficient

In fact, in natural logarithms,

```math
                 \ln a\ge\sqrt{2\ln3\,\ln t}-O(\ln\ln t).
```

Use $`x_i=\lfloor P_i/K\rfloor`$ at the retained anchors. The integer coordinates differ by at least eight consecutively. Two of rank gap $`h\ge2`$ at distance within $`h/4`$ of a power of two would give the original normalized difference within $`1+h/4\le h`$ of that power, already excluded. Thus [eg10's uneven-end argument](https://github.com/1337isnot1337/solved-conjectures/blob/2dbeb9ea73f865d017ccd87f880cd4ed30d7f4a0/research/erdos-gyarfas-conjecture/gadget-gluing/README.md#a-counting-argument-for-unevenly-spaced-ends) applies, or use the [return-classes estimate](EG16-RETURN-CLASSES.md) with $`H=2`$, $`q=2`$, $`D_0=4`$ and $`\rho=1/4`$. This gives

```math
       \ln r\le\frac{(\ln a)^2}{2\ln3}
                   +O(\ln(2a)\ln\ln(4a))
```

since the ratio of span to count is at most $`92a`$. We may take $`r`$ large, as bounded $`r`$ or $`t\lt1000K`$ implies $`t=O(a)`$. The difference $`\ln t-\ln r`$ costs only $`O(\ln(2a))`$. Taking square roots proves the assertion. The three-rail consequence below inherits the bound with $`W/t`$ in place of $`a`$.

## Three ordered rails

We use the choices of [EvanDashRust's bounded-mean three-rail argument](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/ThreeRailMeanOverlap.md). That argument also addresses consecutive powers and gives a linear scale under its bounded-mean hypothesis. We make neither of those additional claims.

Take three pairwise disjoint simple paths, called upper, middle and lower rails. There are $`m+1`$ columns in the same order along the three rails. In each column one link joins the middle rail to the upper and another joins the middle to the lower. A link is a path of positive length. All link interiors are private and avoid all rails. The two middle contacts of one column may coincide or occur in either order, but both precede the contacts of the next column. The upper and lower contacts strictly increase. Let $`W`$ be the total length of the rails and links. Assume only that the lower link at columns $`2,6,10,\ldots`$ (numbering from zero) has length one.

If $`t=\lfloor m/4\rfloor\ge1`$ and there is no dyadic cycle, then

```math
                \log t\le64(10+\log(W/t))^2.
```

Indeed, take the upper links at indices $`4i`$ as anchors, of lengths $`d_i`$. For $`0\le i\lt t`$ let $`b_i`$ be the total length along upper and middle rails from anchor $`i`$ to the next. Use $`L_i=d_i`$ and $`R_i=b_i+d_i`$. Allow three alternatives to $`b_i`$. Replace one segment of the middle rail by a trip along the lower rail using any two of the three lower links strictly between the anchor columns. For successive pairs write the two gains over baseline as $`g_1,g_2`$. The gain for the outer pair is $`g_1+g_2-2`$, because the shared intermediate link has length one. This calculation, also used in the cited argument, gives difference gcd one or two even if some gains vanish. All sums in the hypothesis are simple cycle lengths. Use both indicated upper links, both upper and middle passages in between, and choose each permitted lower trip independently. The lower trips have pairwise disjoint interiors. In particular the starting cell always uses its baseline. Each cell cost is bounded by its upper and middle segments plus its first upper link, three lower links and the corresponding lower span. These edge sets are disjoint between cells, so $`N\le W`$.

## Sharpness on three rails

Fix an integer $`r\ge2`$, put $`M=2^r`$, $`B=16M`$ and $`m=M^r-1`$. For $`0\le i\le m`$ write $`i`$ in base $`M`$ with digits $`d_h(i)`$ starting at the units place. Put

```math
                s_i=B\sum_{h=0}^{r-1}3d_h(i)B^h .
```

For $`i\lt j`$, let $`h`$ be their highest differing digit. Dividing $`s_j-s_i`$ by $`B^{h+1}`$ gives a positive multiple of three plus an error of absolute value at most $`3(M-1)/(B-1)\lt1/4`$. A power of two divided by $`B^{h+1}`$ is still a power of two with an integer exponent, at distance at least one from that multiple of three. Thus the original difference has distance at least $`3B^{h+1}/4`$ from every power of two. On the other hand $`j-i\le M^{h+1}`$.

Use four sites per column, joined in a path in order $`u_i,v_i,w_i,z_i`$. Between columns $`i`$ and $`i+1`$ add three paths of length $`(s_{i+1}-s_i)/2`$ each, with private interiors, from $`u_i`$ to $`u_{i+1}`$, from $`w_i`$ to $`v_{i+1}`$, and from $`z_i`$ to $`z_{i+1}`$. Take the middle edge of each column as part of the middle rail. This gives exactly the required layout, with degree at most three and both link lengths one.

Every cycle spans at least two columns because the individual columns are trees. Between its extreme columns $`i,j`$ every intervening cut has just three horizontal paths. The cycle uses exactly two, since their interiors have degree two and the cycle crosses the cut a positive even number of times. Its length therefore equals $`s_j-s_i`$ plus at most $`3(j-i+1)\le6M^{h+1}\lt3B^{h+1}/4`$. No power of two occurs.

Here $`W=3s_m/2+3(m+1)\le2 B^{r+1}+3(m+1)`$ and $`m=2^{r^2}-1`$. Thus $`\log(W/t)=O(\sqrt{\log t})`$, proving sharpness in the exponent for both the three-rail result and the chain bound. These graphs contain many **degree-two** vertices. They are ineligible as counterexamples to Erdős–Gyárfás.


For the matching **leading constant**, replace the list $`s_i`$ by four times the sorted coordinates in [eg10's sharpness construction](https://github.com/1337isnot1337/solved-conjectures/blob/2dbeb9ea73f865d017ccd87f880cd4ed30d7f4a0/research/erdos-gyarfas-conjecture/gadget-gluing/README.md#sharpness-when-degree-two-is-allowed). Each unscaled difference is farther than $`j-i+2`$ from every power of two at least four. Scaling by four therefore gives distance greater than $`4(j-i+2)`$ for powers of two at least sixteen. The smaller powers are excluded by the minimum gap of those coordinates. This again beats the maximum column correction $`3(j-i+1)`$. The total rail cost increases over the coordinate span by only a constant factor. Replacing the column count by the number of groups of four changes its logarithm by a bounded amount. This transfers the matching coefficient $`\sqrt{2\ln 3}`$ to the three-rail class, without a minimum-degree assumption.

## Controls and overlap, 12 December 2026 UTC

Run [the standard-library checker](verify_eg16_entropy.py) with Python 3.12. The two-rail state across any used cut of the last example is an unordered pair of three edges. In one column two disjoint passages along the vertical path have to join their endpoints in order and use disjoint intervals, allowing zero-length steps. The checker counts one connected cycle through all cuts in its span. It compares against direct weighted simple-cycle enumeration on prefixes of two to nine columns.

* With $`r=2`$ the count was 5,702,854 simple cycles of 348 different lengths, none dyadic. A separate full depth-first enumeration on the weighted 64-site skeleton agreed on every multiplicity.
* With $`r=3`$ all 130,816 pairs of columns passed the bounding interval check, even allowing unrealized shifts.
* Independent simple-cycle searches on 80 weighted five-column examples confirmed the four proposed lengths and the gcd test.

Related work includes [the guarded separator argument](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/GuardedSeparatingRimCalibration.md) using finite mean and [the entropy argument for nonbacktracking paths](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/TerminalPathEntropy.md). Here the entropy is that of **one endpoint index**, blocked into digits of a base chosen from the observed density. The transfer uses arbitrary menus of small individual gcd and a deterministic integer cost bound. No probabilistic model of the host graph is assumed.

A bounded search also covered GitHub code and issues, including the terms “Erdős–Gyárfás”, “entropy”, “diameter”, “lacunary” and “powers of two”, [Hexagon](https://hexagonmath.org/api/v1/works?q=dyadic%20density&limit=100), [DataCite](https://api.datacite.org/dois?query=%22cycle%20lengths%22%20AND%20%22powers%20of%20two%22&page%5Bsize%5D=50), [Zenodo](https://zenodo.org/api/records?q=%22cycle%20lengths%22%20%22power%20of%20two%22&size=10), OpenAIRE and MathOverflow. The search found no verified resolution of the full question. Index coverage, alternate terminology and unindexed branches are limitations. No independent mathematical review or formal verification is asserted.
