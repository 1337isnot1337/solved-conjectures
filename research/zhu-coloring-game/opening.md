# Three choices can defeat transfer even with a shared color

**Partial result for [Zhu's question](README.md), 12 December 2026.** On a connected graph with Bob to move, suppose that every list has two or three colors and all lists contain the same color. Alice can win on these lists and lose when a new color is added to every list. The maximum list size three is best possible by [the two-choice theorem](binary.md).

This rules out a transfer from arbitrary Bob turns just because one old color has yet to appear. It leaves open whether a reversal can arise from a winning strategy on a blank board with a uniform palette. The distinction matters for [Zhu, Question 1](https://doi.org/10.1006/jctb.1998.1878).

## Graph and lists

Use five different old colors $0,1,c,d,f$. Make three copies of the following graph.

- Take a complete bipartite graph with parts $X,Y$ of sizes three and seven. Call this the core.
- Partition six vertices of $Y$ into three pairs, leaving one extra vertex.
- Add four vertices called satellites. One sees all of $X$. Each of the other three sees a different pair of $Y$. There are no further edges within the copy.

Add two vertices $a,b$ shared by the three copies. Join $a$ to $b$ and to every satellite. Join $b$ to every core vertex. These are all the edges. The graph has $3(10+4)+2=44$ vertices. Use the following lists.

| Vertices | Old list |
| --- | --- |
| Core | $`\{0,1,c\}`$ |
| Satellites | $`\{c,f\}`$ |
| $a,b$ | $`\{c,d\}`$ |

The distinction between $d$ and $f$ lets Alice protect $a$ when a satellite takes $c$. All 44 vertices admit $c$.

## Alice with the old lists

Until the first move outside the cores or the first use of $c$, Alice answers each core move within its copy, using only 0 and 1. On the first such move in a copy she colors a vertex in the opposite part with the opposite color. Subsequently she can use the same orientation on any blank in the copy. Each core has even size, so a reply is always possible. In a started core the two colored representatives exclude any future use of 0 or 1 on the wrong side. Every other core is untouched.

Now take Bob's first move outside these rules. The following table gives Alice's immediate reply. The last column names the effect on all cores.

| Bob | Alice | Effect |
| --- | --- | --- |
| $a=d$ | $b=c$ | Two colors |
| $b=c$ | $a=d$ | Two colors |
| A satellite takes $c$ | $b=c$ | Two colors |
| $a=c$ | $b=d$ | Three colors |
| $b=d$ | $a=c$ | Three colors |
| A core vertex takes $c$ | $a=c$ | Three colors |
| A satellite takes $f$ | $a=c$ | Three colors |

Every reply is legal by the choice of this first move.

**Two colors.** The move $b=c$ removes $c$ throughout the cores. In the third row $a$ is still blank but its remaining color $d$ is safe, since no satellite can use $d$. All uncolored satellites can use $f$ permanently. No satellite move affects a core any more. The number of blanks outside the cores is even, since there were fourteen such vertices and two have just been played. Alice pairs moves there and continues her earlier two-color strategy within each core.

**Three colors.** The move $a=c$ leaves every unplayed satellite forced to $f$, and $b$ forced to $d$ if still blank. These colors are safe and neither can affect any core. Within a previously started core, each side is protected by its representative of color 0 or 1. An untouched complete bipartite core with three colors is also safe for Alice, even if Bob gets its first two moves. Until both parts receive colors, a move in the other part has at least one option after at most two moves in the first part. Once each part has a representative, its color is permanently available to the rest of that part.

For clarity, only one core can have a single part represented just after the table, namely one first touched by Bob with $c$. On the next Bob move, if he plays there again on the same side, Alice immediately represents the other side. If he starts another core instead, Alice can represent the opposite side in that new core and keep the original one pending. In general after each Bob move answer any core with two moves all on one side by coloring the other side. On a free move complete a representation if possible, then play anywhere safe or open a fresh core. Thus before every Bob move each core with just one part represented has only one colored vertex. This proves the defense.

## Bob after adding a common color $e$

Bob starts at $a$ with $d$. If Alice does not immediately color $b$, Bob colors it next. Its two choices $c,e$ cannot both have been forbidden by one Alice move. In either case, by the start of a Bob turn both $a,b$ are colored and at most two copies have been touched. Pick an untouched copy.

Write $u$ for the color at $b$ and $v$ for the other member of $`\{c,e\}`$. In this copy the core lists are $`\{0,1,v\}`$ and satellite lists are $`\{u,f,v\}`$. This is precisely the enlarged [bipartite list example](groups.md#bobs-attack-with-the-new-color), with three groups of two, one extra vertex and no isolates. Here is the attack in these parameters.

Bob plays $v$ at the satellite seeing $X$, so $X$ has only 0 and 1. If Alice immediately plays one of these two colors in either part, Bob plays the other color in the same part. Two such colors on $Y$ block $X$. Two on $X$ force all of $Y$ to $v$. Alice cannot touch all three pairs with their satellites on her next move, so Bob can block a pair by playing $v$ at its satellite.

Otherwise Alice delays by playing a satellite or using $v$ on $Y$. Bob plays $v$ on the satellite of an untouched pair, which must now remain uncolored during all delays. Count one delay per untouched pair together with its satellite, and one for the extra vertex. The first delay in a pair leaves either zero further delays there (its satellite took $v$) or two compatible individual delays (its satellite can use $u$ or $f$ if a vertex of the pair took $v$). So every delay changes parity. Starting from four units after Bob's opening in the copy, he can answer each of Alice's delays by a delay. Eventually she plays 0 or 1. Another blank in her part can take the opposite color, blocking $X$ or the reserved pair. In $Y$, the reserved pair supplies a second blank even if Alice played in that pair.

The number of blanks outside the chosen copy was either 28 or 26 when Bob selected it. Whenever Alice moves outside, Bob answers outside. The shared vertices are already colored, so these paired excursions do not affect the attack and they cannot continue indefinitely. A blocked vertex anywhere already wins for Bob. This completes the proof.

## Scope and checks

The graph uses nonuniform lists. They can be realized by precolored private leaves, one per missing color, all avoiding $c$. This does not supply a strategy forcing those leaves or their colors from the empty board. In particular it does not produce the [single forbidden color after one opening](README.md#one-prescribed-vertex) that would suffice to disprove the ordinary conjecture.

The proof is by strategies, with an author check and no independent mathematical review or Lean verification. See the [tracking thread](https://github.com/1337isnot1337/solved-conjectures/issues/1567) for the literature screen and the history of the smaller list obstructions.
