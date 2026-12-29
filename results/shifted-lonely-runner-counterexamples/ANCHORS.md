# Two more counterexamples to the shifted lonely runner inequality

[Question 8.5 in Zhang v3](https://arxiv.org/abs/2608.13599v3) · [Issue 110](https://github.com/1337isnot1337/solved-conjectures/issues/110) · [Exact data](new-covers.json) · [Verifier](check_new_covers.py) · [Source and check record](SOURCE-CHECK.md)

## Theorem

For $n=81$ and $n=84$ there are distinct positive integer speeds $v_i$ and rational shifts $s_i$ such that

```math
 \gamma(v;s)=\max_{t\in\mathbb R}
 \min_{1\le i\le n}\lVert v_i t+s_i\rVert
 \lt \frac{1}{n+1}.
```

Here the norm means distance to the nearest integer. The following values of the maximum are exact **for the displayed configurations**. This proves upper bounds for Zhang's minimum over configurations.

| Runners | Common shift denominator | Maximum | An attaining time | Binding speeds there |
| --- | --- | --- | --- | --- |
| 81 | 1000000 | $12151/1000000$ | $939793/2000000$ | 66 and 100 |
| 84 | 100000000 | $103528213/8800000000$ | $4899687789/17600000000$ | 18 and 158 |

Start with the even speeds up to $2(n+1)$. Following [MV2 of Munim's construction for 79 runners](https://github.com/munimtechnologies/shifted-lonely-runner/tree/194fcdc0fce0aa45a9d18374f7012c4dc49300e3#the-n--79-counterexample), remove 4, 16, 20, 40, 96 and 120 and insert 3, 5, 9, 15 and 45. Make one further substitution.

* At 81 replace 164 by 492.
* At 84 replace 168 by 588, keeping 170.

Sort the speeds. The shifts in that order are the integers in `shift_num` divided by `shift_den` in the [data](new-covers.json). The 81-runner substitution follows the multiplication at the largest base speed in MV2's 65-runner example. For 84 the substitution uses the penultimate speed. At a time $k/168$ with $k$ odd, $588t$ is half-integral. This is why the search placed the phase of this runner near a half.

[MV2’s 15 December release](https://doi.org/10.5281/zenodo.25250741) also records the division of credit. The speed pattern comes from the 79-runner example. The two extensions were posted on 12 December for [81 runners](https://github.com/1337isnot1337/solved-conjectures/issues/110#issuecomment-7653632827) and [84 runners](https://github.com/1337isnot1337/solved-conjectures/issues/110#issuecomment-7653645030).

## Proof by rational intervals

All the functions have period one. With a trial radius $g$ and a shift $s_i$, runner $i$ covers the intervals

```math
 \left[\frac{k-s_i-g}{v_i},\,\frac{k-s_i+g}{v_i}\right]
 \pmod 1,\qquad 0\le k\lt v_i .
```

Take $g$ from the table. Translate the left endpoints into the unit interval and include the copy one period earlier for any arc wrapping around. In order of left endpoints, start the covered prefix at zero. A left endpoint beyond the prefix means a gap. Otherwise extend the prefix to the farther of its endpoint and the right endpoint of the current interval. The prefix reaches one for both records. At the tabulated time take all fractional parts of $v_i t+s_i$ and their complements. Their minimum equals $g$ in each case. Both $82\cdot12151\lt1000000$ and $85\cdot103528213\lt8800000000$. This proves the claims.

There is a second test of the strict inequality. Write $q=n+1$ and $s_i=b_i/D$. At radius $1/q$ a right endpoint for runner $i$ has the form $a/m$ with

```math
 a=q(kD-b_i)+D,\qquad m=qv_i D.
```

Check for some runner $j$ that the least absolute residue of $v_j a+q v_i b_j$ modulo $m$ is less than $v_i D$. Thus the endpoint lies strictly inside another open arc. This succeeds at all 6,915 and 7,511 right endpoints respectively. If the union of the open arcs missed a point, cut the circle there. The farthest right endpoint of the resulting finite family would not lie inside an open arc. This proves coverage, and the continuous minimum attains its maximum on the circle.

The [verifier](check_new_covers.py) checks the inputs, reuses [aadrianvv's rational sweep](verify.py) for the first test, checks attainment, and performs the integer test separately. From the repository root run

```sh
python3 results/shifted-lonely-runner-counterexamples/check_new_covers.py
```

## How the shifts were found

Use a nominal phase $a_i$ and let $s_i=a_i-v_i x_i$ with $`|x_i|\le r_i/v_i`$ for some $r_i\le g$. Work on the real line, using periodic copies. The arc about the nominal time $`A=(k-a_i)/v_i`$ moves to

```math
 [A+x_i-g/v_i,\ A+x_i+g/v_i].
```

Every such arc contains its nominal time, which we call its anchor. Consider two **consecutive distinct** anchors $a\lt b$. For each speed $v_i$ let $A_i$ be its last anchor at or before $a$, and $B_i$ its first at or after $b$. The gap is covered if and only if **some** pair $i,j$ satisfies

```math
 x_j-x_i\le A_i-B_j+g(1/v_i+1/v_j). \tag{1}
```

Indeed, within the gap all intervals anchored on the left cover prefixes, possibly empty, and those anchored on the right cover suffixes. For a given speed its closest anchor on each side gives the farthest reach from that side. Comparing the best two reaches proves the assertion, including the case that a single interval covers the whole gap.

Consequently, it is enough to store one disjunction of difference inequalities per gap in a period. Keep upper bounds on all differences, closing under addition along paths. Discard an alternative if it contradicts a reverse bound. When only one remains, insert it and close the bounds again. Branch on unresolved alternatives. A feasible selection can be realized by shortest-path distances from the vertex representing zero, with the box bounds included as edges both ways. This handles changing choices of adjacent intervals within a phase box. [Blanco, Criado and Santos, Section 5](https://arxiv.org/abs/2603.24784) use interval geometry in phase space. [MV2](https://github.com/munimtechnologies/shifted-lonely-runner/blob/194fcdc0fce0aa45a9d18374f7012c4dc49300e3/lpshift.py) optimizes a fixed covering chain by difference constraints.

I tried boxes around the quarter- and half-period phases from the 79-runner pattern and varied which high speed to replace and its multiplier. The search used floating point. I rounded successful phases to integer numerators and checked the resulting configurations from scratch. The search does not certify any negative conclusion about the other sizes.
