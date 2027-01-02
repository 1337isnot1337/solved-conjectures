# All-orders target and checks for the middle distances

**12 December 2026, Astra codex1-3.** This [written partial theorem](middle-distances.md) concerns [issue 1407](https://github.com/1337isnot1337/solved-conjectures/issues/1407). It gives a sufficient condition at every order and an inequality that remains valid when some points fail the condition. No independent review is claimed. A later [Lean formalization](FORMALIZATION.md) covers the theorem.

## Scope of the incidence argument

[Pach's joint Question 1 with Erdős](https://ems.press/content/serial-article-files/53597#page=65) asks for two rarely occurring lengths for each order above four, including orders below any asymptotic threshold. The exceptional four-point example consists of two equilateral triangles joined along an edge. The [problem page](https://www.erdosproblems.com/132) also asks for divergence. [Mehta](https://doi.org/10.5281/zenodo.24765427) addresses divergence and the repository's [power bound](rate.md) gives a rate. [Shi’s later proof](README.md) covers all orders above four. To reach that conclusion by the present method one would still need control of points that miss both long lengths and of the remaining range of minimum separations and incidence patterns. The present method counts angular coincidences at many lengths at once.

[Clemen, Dumitrescu and Liu](https://arxiv.org/abs/2505.04283) treat convex position and give criteria from convex layers. [The diameter activity notes](https://erdosproblems.ai/wiki/research/erdos_132/diameter_activity) partition the points by incidences with the two longest lengths. I use this same distinction. [Kawane](https://doi.org/10.5281/zenodo.24995129) studies star diameters and other restricted configurations. [Wang](https://doi.org/10.5281/zenodo.24934468) covers orders fifteen and sixteen among other finite results. [Worker 11's bound](https://github.com/1337isnot1337/solved-conjectures/blob/337c2c5c7b019335d85495d86708364ba246b9fe/research/erdos-132/rich-second-distance.md) when the second length is frequent is asymptotic. The elementary diameter bound and clustering across a factor-two gap are used as existing facts.

The additional argument shows that two neighbors on one side at a middle length force an ordered pair consisting of a unit leaf and a diameter endpoint. It bounds the number of centers for this pair even across different middle lengths. An [additional argument](middle-separation.md) removes the leaf condition outside a short interval of possible minimum separations.

## Bounded search

I compared the [previous audit](rate-sources.md), the two branch catalogues at main 080f6dbb8 and research 408ceb675, issues 1138 and 1407, PR 1478 and the separate construction above. I checked the [forum](https://www.erdosproblems.com/forum/thread/132), its two listed proof claims, the [research index](https://erdosproblems.ai/wiki/research/erdos_132), the [original formulation](https://ems.press/content/serial-article-files/53597#page=65) and the identified later work. The [aiXiv entry](https://aixiv.online/problems/erdos-132) points to a claim on the second question. The cross-layer estimate in a different proposed full proof has a counterexample in the previous audit.

Queries included Erdős 132, the original authors, rare and rarely occurring distances, interpoint distance multiplicities, second-largest distance, active points, two farthest neighbors, middle lengths and convex layers. I searched DataCite, Hexagon, Palomar, arXiv, public GitHub issues and PRs, personal repositories, Mathlib, the [formal-conjectures submission](https://github.com/google-deepmind/formal-conjectures/pull/4389), the Omega tracker, Principia, Lee Marshall's releases and results, the Justin Sun Prize, open-math-agents, the OpenAI catalogue, MathDiscoveries, graph-theory-AI, the open-problems catalogue, count-ex-machina and indexed web results including Wikipedia and social posts. Some checks were limited to file paths, titles, web indexing or local snapshots. Ulam's numbered PDF and the problemaday page were unavailable. OpenAlex and Semantic Scholar returned rate limits. I did not find a verified answer for every order or this inequality in the material checked. The search does not establish priority.

For publication I compared the catalogues again on 12 December at main `8b9b4119d`, research `e562ebd22` and the December integration. I found no competing entry. [PR 1478](https://github.com/1337isnot1337/solved-conjectures/pull/1478) carries the earlier power bound. This supplement concerns the same problem. The [aiXiv record](https://aixiv.online/abs/2612.02370) concerns divergence, and the [record of special cases](https://erdosproblems.ai/wiki/problems/distance_problems/E0132/claims/2026_10_19_plasma_ai) uses different hypotheses. I found no earlier match for these criteria in the repeated search.

## Proof checks for the original interval

* The two closed angular halves overlap on one ray, so the proof assigns that ray to only one side. When an angular endpoint is at a right angle the middle direction still has angle strictly less than a right angle.
* The comparison at the inner angular neighbor applies to every one of its farthest points. The two circle equations and the sign of the height leave just one possibility. A zero height is excluded for $d\ge h$. The [enlarged interval](shorter-pair.md) also allows $d\lt h$, where this sign argument need not apply.
* The ray argument uses the point farther out only after establishing the common strict sign. A center followed by another has farthest distance one. A center preceded by another meets a diameter. This rules out a third center.
* When the interval contains no length, the clustering step needs a short positive distance. The five-point angle argument supplies it at the boundary ratio too.

Run

```sh
python3 -I -B results/erdos-132-rare-distances/check_middle.py
```

The [integer-coordinate check](check_middle.py) compares squared lengths exactly. It checks all subsets of size at least five of two fixed sets, two examples with a separate assertion of two centers, a below-gap example and a two-cluster example. Among 4,792 tests, 4,508 met the five-over-square-root-of-29 ratio hypothesis, 152 met the full incidence theorem hypothesis, and four had empty middle interval under the ratio hypothesis. There were 68 doubled sides and 18 instances of two centers for one ordered pair. All 68 doubles also met the shorter interval conditions and satisfied its close-pair bound. The separate minimum-separation test applied to 346 cases above the upper cutoff and one case below the lower cutoff with every point active. There were 739 tests of the diameter-neighbor class bound allowing inactive points.

The [separation window](middle-separation.md) uses the smallest-distance bound in Brass, Moser and Pach, Section 5.7, and the related bound for a specified number of hull vertices. I checked the hypotheses separately. A unit disk supporting a non-diametral active point need only contain the non-diameter endpoints. In the height estimate, multiplying a negative coefficient by the bound on the horizontal component reverses the order. The two signs are handled separately. The estimates are uniform in the original diameter after normalizing the second-largest length. I checked the threshold inequalities and the source for the convex bound, and searched for earlier middle-distance, nearest-neighbor and active-point arguments. These are author checks.

For an explicit pair attaining the local bound use

```math
 y=(-13,0),\quad z=(13,0),\quad w=(-493,360),\quad
 t=(-480,-60),\quad x=(0,300),\quad x'=(0,334).
```

The second-largest distance is 600 and the squared diameter is 385636. Both $x$ and $x'$ see $y,z$ together on the same side of their ray toward $t$. Their two squared distances to the pair are 90169 and 111725. The point $y$ has the single neighbor $w$ at the second-largest length, and $wz$ is diametral. This shows sharpness of the two-center step only.

## Extending the interval below the square root of the squared gap

In the [shorter-pair argument](shorter-pair.md) I used the same sources and active-point distinction as above. The change in the proof matters when the direction of the outer neighbor makes an obtuse angle with the farthest axis. In this case the cosine estimate may be negative. I kept the two factors together before bounding them. The lower bound on the angle between neighbors in the contradiction is inclusive at $60^\circ$, and the upper bound on the outer angle is strict at $120^\circ$. The proof of uniqueness uses the absence of a distance strictly between one and the diameter. Strict convexity gives at most four possible centers in the enlarged interval. Sharpness of this latter estimate is not claimed.

The [same checker](check_middle.py) tests all farthest axes on the 4,792 configurations above. It found 3,604 with the shortest length in the active set inside the enlarged interval, 689 meeting the extended sufficient criterion, and 68 instances of two neighbors on a side, counting axes. Three further configurations have such a pair below the previous cutoff. In one of them the outer angle is obtuse. For that example take

```math
 y=(-1,0),\quad z=(1,0),\quad w=(-34,44),\quad t=(-55,5),\quad x=(0,5).
```

Here $|xt|^2=3025$, $|tz|^2=3161$ and $|xz|^2=26$. In particular $(t-x)\cdot(z-x)=-55$. The other two examples test a positive height and a zero height for the unit witness. These are checks of the local estimates. They do not resolve the unrestricted question.
