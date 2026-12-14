# The losing positions of the Figure 17 game

The theorem and proof are NHLOCAL’s, developed with OpenAI ChatGPT (GPT-6.2). This is the repository’s exposition. Every step is checked by the Lean module [`LSYFigure17.lean`](../../lean/Conjectures/LSYFigure17.lean).

## The game and the question

Fix an integer $a\ge 1$. A position is a pair $(X,Y)$ of nonnegative integers. A move subtracts one of $(a,2a)$, $(3a,4a)$ or $(4a,6a)$ from it, provided both coordinates stay nonnegative. The player with no move loses. Larsson, Saha and Yokoo call this the *arithmetic additive* ruleset (Definition 48 of *Subtraction games in more than one dimension*). For $a=1$ they write:

> “We leave it as an open problem to verify that the coloring scheme updates in Figure 17 correspond to the middle segment’s P-positions of arithmetic additive S = {(1, 2), (3, 4), (4, 6)}.”

The caption of Figure 17 gives the rules. In the middle segment, purple → green $(2,4)$ and blue $(6,8)$, green → purple $(5,8)$ and blue $(6,8)$, and blue → blue $(6,8)$. The lower segment has the blue rule, with initial colouring $`\{(x,0),(x,1): x\ge 1\}`$. The upper segment has red → yellow $(2,4)$ and yellow → red $(5,8)$, with initial red colouring $`\{(0,y): y\ge 2\}`$. The segments are separated by lines of slopes $4/3$ and $12/7$.

## Statement

Write $x=\lfloor X/a\rfloor$ and $z=\lfloor Y/(2a)\rfloor$, and put $u=3z-2x$ and $v=6x-7z$.

**Theorem 1.** The Sprague–Grundy value of $(X,Y)$ is

- $z \bmod 4$ if $u\le 0$;
- the entry of $(0,1,0,1,2,3,2)$ at index $x \bmod 7$ if $u>0$ and $v\le 0$;
- the entry of $(0,3,2,3,2,1,0,1)$ at index $v \bmod 8$ if $u>0$ and $v>0$.

Indices start at $0$.

**Theorem 2.** The position $(X,Y)$ is losing exactly when $(x,z)$ lies in one of the following families. Here $i,j,h\ge 0$ and $`e\in\{0,1\}`$.

- **Lower:** $(6j+h,\ 4j)$.
- **Upper:** $(7i+2e,\ 6i+2e+h)$.
- **Middle:** $(7i+6j+2e,\ 6i+4j+2e)$.

## Proof

**Step 1: scaling.** Subtracting $(ka,2la)$ from $(X,Y)$ subtracts exactly $(k,l)$ from $(x,z)$. The move is legal exactly when $x\ge k$ and $z\ge l$. So the scaled game has the same values as the game on $(x,z)$ with moves $(1,1)$, $(3,2)$ and $(4,3)$. In Lean these are `accessible` and `original_grundy`.

**Step 2: the formula satisfies the mex recurrence.** Let $g(x,z)$ be the value given by Theorem 1, and set $g=-1$ off the board so that missing options are ignored. We must show that $g(p)$ is the mex of $g(p-o)$ over the three moves $o$. The four translations $(1,0)$, $(0,1)$, $(6,4)$ and $(7,6)$ preserve $g$ at a position and at its three options, under the following conditions on the position:

| Translation | Conditions |
| --- | --- |
| $(1,0)$ | $x\ge 5$, $u\le -2$ |
| $(0,1)$ | $z\ge 4$, $u\ge 5$, $v\le -8$ |
| $(6,4)$ | $x\ge 10$, $z\ge 7$, $v\ge 13$ |
| $(7,6)$ | $x\ge 11$, $z\ge 9$, $u\ge 6$ |

Each condition follows from how subtraction changes $u$ and $v$. The moves $(1,1)$, $(3,2)$ and $(4,3)$ change $u$ by $-1$, $0$ and $-1$. Removing $(6,4)$ fixes $u$ and lowers $v$ by $8$, so it preserves the middle residue $v \bmod 8$. Removing $(7,6)$ lowers $u$ by $4$ and fixes $v$. Under $u\ge 6$, the position, its options and their translates all stay in $u>0$, where the value depends only on the sign of $v$ and on $x \bmod 7$ or $v \bmod 8$.

Outside the square $0\le x,z\le 24$, take the first case that applies: $u\le -2$, then $v\le -8$, then $v\ge 13$, then the rest. Its conditions hold by linear inequalities. For instance, in the last case $-1\le u$ and $-7\le v\le 12$, and leaving the square forces $z\ge 20$ and $u\ge 9$. The translation lowers $x+z$ and carries the mex equation at $p$ to the same equation at a smaller position. By induction on $x+z$, everything reduces to the $625$ positions of the square, which Lean checks by `decide` (`mex_recurrence`).

**Step 3: uniqueness.** The mex recurrence determines a function on the board by induction. So $g$ is the Sprague–Grundy function (`complete_value`). This proves Theorem 1.

**Step 4: the zeros.**

- **Lower region.** For $u\le 0$, $g=0$ means $z=4j$, and then $x\ge 6j$.
- **Upper region.** For $u>0$ and $v\le 0$, it means $x=7i+2e$, and then $7z\ge 6x$ forces $z\ge 6i+2e$.
- **Middle region.** For $u>0$ and $v>0$, it means $v=8j-2e$. Then $i=x-z-2j$ satisfies $u=4i+2e$, $x=7i+6j+2e$ and $z=6i+4j+2e$.

Conversely, every member of the families is a zero (`colored_iff_generated`). This proves Theorem 2.

## The answer to the question

Take $a=1$, so $x=X$ and $z=\lfloor Y/2\rfloor$. Each normalized cell $(x,z)$ is the pair of cells $(x,2z)$ and $(x,2z+1)$, so a step $(d,e)$ in normalized coordinates is the step $(d,2e)$ in the figure.

- **Middle family.** Purple cells are $(7i,6i)$ and green cells are $(7i+2,6i+2)$. They alternate by the steps $(2,2)$ and $(5,4)$, starting from purple at the origin, and blue rays leave both with step $(6,4)$. In the figure’s coordinates these steps are green $(2,4)$, purple $(5,8)$ and blue $(6,8)$, starting from both parity copies of the origin.
- **Lower family.** This is the row $z=0$ with blue rays of step $(6,4)$, which is the lower segment’s initial colouring and blue rule.
- **Upper family.** This is the column $x=0$, $z\ge 1$, with the red–yellow alternation $(2,2)$, $(5,4)$, which is the upper segment’s rule.

The lines $u=0$ and $v=0$ are the figure’s boundaries of slopes $4/3$ and $12/7$. On the lower family $u=-2h\le 0$, and on the upper family $v=-2e-7h\le 0$. So neither meets the middle region $u>0$, $v>0$. The losing positions in the middle segment are therefore exactly the cells coloured by the middle rules, which answers the question. The lower and upper colourings are also correct.

The [checker](check_figure_17.py) confirms Theorem 1 by brute force for $a=1,2,3$ on a $240\times 480$ box. For $a=1$ it also runs the caption’s update rules from their seeds and compares the coloured cells with the losing positions.
