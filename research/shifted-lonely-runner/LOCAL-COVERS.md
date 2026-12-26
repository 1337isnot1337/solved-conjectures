# Six improved bounds for shifted lonely runners

[Question 8.5 in Zhang v3](https://arxiv.org/abs/2608.13599v3) · [Issue 110](https://github.com/1337isnot1337/solved-conjectures/issues/110) · [Data](local-covers.json) · [Checker](check_local_covers.py) · [All one-runner extensions of the 82-runner example](FROZEN-82.md)

For a set $V$ of distinct positive integer speeds and real phases $s_v$, put

```math
 \gamma(V;s)=\max_{t\in\mathbb R}\ \min_{v\in V}\lVert vt+s_v\rVert ,
 \qquad \Gamma(n)=\inf_{\lvert V\rvert=n,\ s}\gamma(V;s).
```

The norm is distance to the nearest integer. Phases are in turns, taken modulo one.

**Result.** Each new configuration has exact maximum $g$ as shown. Thus $`\Gamma(n)\le g\lt1/(n+1)`$. All six sizes already had strict covers. The improvement is quantitative, and each new phase vector is a **local minimum** for its speeds. We give the full local formula below and determine the **largest sup-norm box** on which it holds for each row. At 82 the value is exactly the threshold for 83, which allows a [classification of every successful extra speed and phase](FROZEN-82.md).

| $n$ | Earlier example | New $g$ | Time attaining $g$ | Times attaining $g$ in one period |
| ---: | ---: | ---: | ---: | ---: |
| 79 | $82/6561$ | $3/242$ | $1497/121000$ | 4 |
| 80 | $100670697/8200000000$ | $201/16474$ | $105551/411850$ | 5 |
| 81 | $12151/1000000$ | $3/247$ | $23/3800$ | 4 |
| 82 | $50821519/4250000000$ | $1/84$ | $331/56000$ | 46 |
| 83 | $25179479/2125000000$ | $3/254$ | $2699/25400$ | 4 |
| 84 | $103528213/8800000000$ | $70/5959$ | $588977/5959000$ | 8 |

## Construction

Start with [MV2 of Munim's 79-runner pattern](https://github.com/munimtechnologies/shifted-lonely-runner/blob/c20406449d4f3fbfb87fad29eb97f10f9bd76cda/RESULTS_n079.md). Take the even integers from 2 through $2(n+1)$, remove 4, 16, 20, 40, 96 and 120, and insert 3, 5, 9, 15 and 45. Make just the following substitutions.

* At 81 replace 164 by 492, as in [the earlier construction](ANCHORS.md).
* At 83 replace 168 by 196.
* At 84 replace 168 by 700, keeping 170.

The last two speeds have the form $168m/6$ with $m=7,25$. The phase $5/6$ sends every time $k/168$ with $`k\equiv1\pmod6`$ to an integer for either speed. This selects one of the two classes of units modulo six. It suggested searching near $5/6$ for the replacement runner.

The [data](local-covers.json) give the phases in increasing speed order as `shift_num` divided by `shift_den`. The search varied the interval choices using [the anchor method](ANCHORS.md#how-the-shifts-were-found), tried replacement speeds and decreased the radius. For a successful chain, the overlap constraints below become difference inequalities in $s_v/v$. Keeping the cycle equalities and tightening the other inequalities gave room to certify perturbations. Search heuristics and failed trials play no part in the proof.

## Exact local formula

Use the following directed cycles, including the edge back to the first speed. At 82 take all twelve pairs $`(2a,168-2a)`$ with $`1\le a\lt42`$ and $`\gcd(a,84)=1`$. Write $E$ for the resulting set of directed edges in each row.

| $n$ | Cycles | Exact formula $`\varepsilon`$ | Lower bound $B$ |
| ---: | :--- | ---: | ---: |
| 79 | $(82,160)$ | $7/816750$ | $51/320000$ |
| 80 | $(78,86,160)$ | $1/205925$ | $169813/527168000$ |
| 81 | $(2,492)$ | $1/92625$ | $9/32800$ |
| 82 | The twelve pairs above | $7/570000$ | $17/13280$ |
| 83 | $(94,160)$ | $1/127000$ | $177/320000$ |
| 84 | $(10,158,700)$ | $3/297950$ | $429/2586206$ |

For arbitrary real changes $e_v$ put

```math
 L_{uv}(e)=\frac{ve_u-ue_v}{u+v},\qquad
 M(e)=\max_{(u,v)\in E} L_{uv}(e).
```

**Theorem.** If $`\max_v\lvert e_v\rvert\le B`$ then $`\gamma(V;s+e)\ge g+M(e)\ge g`$. Throughout the smaller box $`\max_v\lvert e_v\rvert\le\varepsilon`$ we have

```math
 \gamma(V;s+e)=g+M(e).
```

**Each listed $`\varepsilon`$ is sharp.** We make no sharpness claim for the lower-bound radii $B$.

The identity $`(1/u+1/v)L_{uv}=e_u/u-e_v/v`$ sums to zero around each cycle. Hence $M(e)\ge0$, with equality exactly when $e_v/v$ is constant on each cycle. The constants may differ between cycles. This describes every minimizer in the smaller box, with all phases outside the cycles free in that box.

### Finite checks

An arc $(v,c)$ at radius $y$ is the interval $`[(c-y)/v,(c+y)/v]`$ with $c=k-s_v$ for some integer $k$. For consecutive arcs $(u,c),(v,d)$ the threshold at which the first right endpoint reaches the second left endpoint is

```math
 H=\frac{ud-vc}{u+v}.
```

Use two chains of arcs. The first identifies the maxima of the original configuration. The second controls every phase change in the smaller box. The [checker](check_local_covers.py) verifies the following rational facts.

1. At radius $g$, the [existing greedy sweep](../../results/shifted-lonely-runner-counterexamples/generate_lean.py) covers $[0,1]$. At each step choose the arc extending farthest to the right among those starting no later than the end already reached. Both outer endpoints extend strictly beyond the unit interval. A link with $H=g$ gives a contact $`t=(c+g)/u=(d-g)/v`$. These times are distinct in $[0,1)$ and their directed speed pairs give exactly $E$.
2. Every other speed has distance strictly greater than $g$ at a contact. For each directed edge $(u,v)$ choose **one** of its contacts at which, for every other speed $w$,

```math
 \lVert wt+s_w\rVert\ge g+B\left(2+\frac{2w}{u+v}\right).
```

3. Construct the second chain at radius $`g-\varepsilon`$ with the same greedy rule. When no eligible arc extends the current interval, take the next arc in order of left endpoint. The first arc starts at or before zero and the last ends at or after one. Each link satisfies one of the following conditions.
   * $`H\le g-\varepsilon`$.
   * $`H\le g`$ and $`(u,v)\in E`$.
   * There is an edge $`(u,z)\in E`$ with $`z\le v`$ and $`H+\varepsilon(v+2u-z)/(u+v)\le g`$.

The third condition is needed only twice, both times at 82 runners. The link $(22,148)$ has $`g-H=29/2380000`$. Using the edge $(22,146)$ makes the required margin just $`46\varepsilon/170`$.

### Lower bound

Choose an edge attaining $M(e)$, take its selected contact and move its time to $`t'=t-(e_u+e_v)/(u+v)`$. The two signed displacements from the corresponding integers become $g+M(e)$ and $-g-M(e)$. Their absolute values are below $1/2$ since $M(e)\le B$. Each other distance can decrease by at most $`B(1+2w/(u+v))`$, so remains at least $g+B$. This proves the lower bound. The contact argument adapts [orda-aska's phase profile for Ma's covers](https://github.com/1337isnot1337/solved-conjectures/blob/434a371c2a31a2a928b2773c3b594aa39c1bd8c4/results/shifted-lonely-runner-counterexamples/MA_PROFILE.md).

### Upper bound

Inside the smaller box each threshold $H$ changes by $L_{uv}(e)$, of absolute value at most $`\varepsilon`$. Thus either of the first two conditions on the second chain gives $`H+L_{uv}(e)\le g+M(e)`$. For the third, subtract the contact inequality and use $`M(e)\ge0`$ to obtain

```math
\begin{aligned}
(u+v)(L_{uv}-M)
 &= (u+z)(L_{uz}-M)+(v-z)(e_u-M)+u(e_z-e_v)
 \\ &\le (v+2u-z)\varepsilon .
\end{aligned}
```

This again gives the required overlap. At radius $g+M(e)$ the first arc still starts at or before zero and the last ends at or after one. For any time in $[0,1]$, take the first arc whose right endpoint reaches it. Its left endpoint is at most that time by the preceding overlap or the first-arc bound. This argument allows endpoints to change order. Periodicity proves the upper bound.

For the count at $e=0$ use the **first** chain. The chosen arc starts strictly before the time. If it ends exactly at that time, the next arc contains the time in its interior unless this is a contact, since the greedy right endpoints strictly increase and the last exceeds one. At a contact the two incident distances are $g$ and all others are larger by check 2. This proves the counts in the table.

### Sharpness of the smaller box

For each row choose a direction $D$ supported on the listed speeds, with $D_u=1$ and $D_v=-1$. At 82 runners set $`D_{26}=26/142`$ as well. All other components are zero. Thus every directed change vanishes, including those of the cycle $(26,142)$, and $M(aD)=0$ for all real $a$.

| $n$ | $u$ | $v$ | Time $t$ |
| ---: | ---: | ---: | ---: |
| 79 | 70 | 92 | $1774747/6534000$ |
| 80 | 154 | 10 | $492211/1647400$ |
| 81 | 98 | 160 | $10408/92625$ |
| 82 | 142 | 48 | $3485467/15960000$ |
| 83 | 2 | 196 | $371/63500$ |
| 84 | 42 | 130 | $284111/1191800$ |

At the indicated time the checker verifies $`\lVert wt+s_w+2\varepsilon D_w\rVert\ge g+\varepsilon`$ for every speed $w$. Reducing the amplitude from $`2\varepsilon`$ to any $`\varepsilon\lt a\le2\varepsilon`$ decreases each distance by at most $`2\varepsilon-a`$. Hence the score at this same time is at least $`g+a-\varepsilon\gt g+M(aD)`$. Every larger box contains such a change. This proves sharpness for the stated formula and the sup norm.

## Checks and scope

From the repository root, `python3 research/shifted-lonely-runner/check_local_covers.py` checks both notes using only the Python standard library. It also reuses [the earlier endpoint and attainment tests](check_new_covers.py) for each row, including [aadrianvv's independent interval sweep](../../results/shifted-lonely-runner-counterexamples/verify.py).

For the **six fixed configurations**, the [existing Lean certificate](../../lean/Conjectures/ShiftedLonelyRunnerCertificate.lean) verifies admissibility, exact maxima over all real times, attainment and strict inequalities. The [local phase certificate](ShiftedLonelyRunnerLocal.lean) extends this to arbitrary real changes of the phases. Its theorem `formula_of_checks` proves the lower bound on the larger box and equality on the smaller one. The corollaries `Formula.local_min` and `Formula.unchanged_iff` give local minimality and the criterion that no directed change be positive. The theorem `sharp_of_escape` proves failure of the formula on every larger box.

The generator puts the shifts, radius, box sizes, one contact time for each directed edge and the sharpness time over a common denominator. Lean checks that the selected contacts give the prescribed signed residues, the other runners have the required clearance, and every edge has a successor. In particular, an edge starting at a vertex maximizing $`e_u/u`$ has nonnegative change. In the second chain, Lean checks each consecutive pair by one of the three conditions above. Thus the upper bound uses all the links while the lower bound needs only one contact per directed edge.

With the pinned Lean dependencies installed, run the [replay script](replay_local.sh) from the repository root.

```sh
cd lean
lake env bash ../research/shifted-lonely-runner/replay_local.sh
```

The script builds the shared certificate and the local proof in a temporary directory, generates three theorems per size (for example `verified79`, `formula79` and `sharp79`), checks axioms and runs `leanchecker`. The replay passed Lean 4.35.0 with only `propext`, `Classical.choice` and `Quot.sound` reported. The counts of attaining times and the [extension theorem](FROZEN-82.md) retain computer-assisted written proofs.

Clear1nsight developed the examples and proofs with OpenAI Codex. A separate Codex review reproduced the six maxima and checked all 168,000 speed residues for the extension. Human review is pending. This gives upper bounds only on the unrestricted $`\Gamma(n)`$ and settles no additional runner count.

## Prior examples and bounded comparison

The earlier column uses [the recorded MV2 examples](SOURCE-CHECK.md#checks) for 79, 80, 82 and 83 and [Cinna Davis's c5-02 session](ANCHORS.md) for 81 and 84. The MV2 construction is credited under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The new shifts were computed separately. The approach builds on aadrianvv's covering chains, MV2's optimization and the cited anchor and phase arguments.

The improvements also exceed [MV2's route 26 fixed-chain comparisons](https://github.com/munimtechnologies/shifted-lonely-runner/blob/c20406449d4f3fbfb87fad29eb97f10f9bd76cda/RESULTS_rules_bf.md). Their reported cycle ratios at 79, 80, 82 and 83 have reciprocals below 80.470, 81.454, 83.627 and 84.395 respectively, using [the exact 82-runner ratio](https://github.com/munimtechnologies/shifted-lonely-runner/blob/c20406449d4f3fbfb87fad29eb97f10f9bd76cda/runs/cross-walls/c0.jsonl). Each new $1/g$ is larger. For [MV2's later 81-runner example](https://github.com/munimtechnologies/shifted-lonely-runner/blob/c20406449d4f3fbfb87fad29eb97f10f9bd76cda/runs/fam-m6-v1/found_n081_w0.json), the rational sweep gives $38426453/3162500000$ at $14499845307/50600000000$, again above $3/247$.

A bounded check on 26 December 2026 covered [issue 110](https://github.com/1337isnot1337/solved-conjectures/issues/110), both repository branches and related pull requests, [MV2's records](https://github.com/munimtechnologies/shifted-lonely-runner/tree/c20406449d4f3fbfb87fad29eb97f10f9bd76cda), the [earlier source comparison](SOURCE-CHECK.md) and public searches by question, author, runner counts and extension terms. It found no prior match for these bounds or this extension classification. The comparison is limited to the identified sources.
