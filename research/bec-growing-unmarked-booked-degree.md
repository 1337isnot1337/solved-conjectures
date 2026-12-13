# Growing external degree among unmarked booked clique slots

**Status:** Structural partial at the Bollobás–Eldridge–Catlin threshold. Direct written self-audit only; no independent review, Lean certification, unrestricted resolution, or priority claim.

Keep the [unmarked-interface theorem](https://github.com/1337isnot1337/solved-conjectures/blob/71db76b14ba3254b21543679a7315a11f7770575/research/bec-unmarked-booked-interfaces.md), except for its fixed external-degree and quotient-degree requirements. Let k be a fixed positive integer and set $\delta=1/(100000k\log s)$. Require that each unmarked slot have at most k unmarked neighbors in any particular other booked clique and at most $s/8192$ such neighbors in total. Require the maximum degree of the quotient of unmarked interfaces to be at most $\delta s/1024$. Keep the original per-interface limit $s/1024$ on the number of unmarked edges, the minimum unmarked clique size $s/3$, and the stronger light average condition of that theorem. Then the graphs pack against arbitrary red of maximum degree at most s.

## Avoid heavy pairs in a random pool layout

Choose the s independent prospective filler pools of size $s+1$. Join pools I and J by a heavy edge when $e_R(I,J)\ge\delta s^2$, so the maximum heavy degree is at most $2/\delta$. Pad the blue unmarked quotient to s vertices and assign pools uniformly to quotient vertices. For each orientation of a heavy red edge onto a quotient edge there is a two-assignment canonical bad event. Each red row or blue column is incident with at most $s\Delta_H\Delta_Q$ such events, by summing over incident edges in one graph and over both orientations of edges in the other. With denominator $s(s-1)$, the total endpoint probability is at most $2s/(1024(s-1))$, below $1/64$ for large s. Consequently the [canonical local lemma](https://people.math.sc.edu/lu/papers/randinj.pdf) gives a positive-probability event G of avoiding all heavy collisions.

The conditional canonical estimate proved in the [unmarked-interface theorem](https://github.com/1337isnot1337/solved-conjectures/blob/71db76b14ba3254b21543679a7315a11f7770575/research/bec-unmarked-booked-interfaces.md#preserve-the-light-row-bound-after-conditioning) applies here: an event specifying $\ell$ positions has its probability inflated by at most $\exp(\ell/8)$ under conditioning on G. The bound uses only the $1/64$ endpoint load, the standard asymmetric local lemma conditional avoidance estimate, and the canonical lopsided property.

## Obtain a light layout simultaneously

For each unmarked blue slot y in booked clique A and each candidate red pool I, put $a_J=e_R(I,J)/(s(s+1))$ on nonheavy pairs, and $a_J=0$ for $J=I$ or a heavy pair. These coefficients sum to at most one and have maximum at most $\delta$. Give a blue quotient vertex D the weight $b_D$ equal to the number of unmarked neighbors of y in D, with zero for A and padded vertices. Thus $0\le b_D\le k$ and the average weight over all s positions is at most $1/8192$. For the random pool layout $\pi$, put $Y=\sum_J a_J b_{\pi(J)}$. We test every candidate pair (y,I) without conditioning on I being assigned to A.

Let $\theta=1/(\delta k)=100000\log s$. Expand the product for $\exp(\theta Y)$ and use the chord inequality
~~~math
\exp(\theta a_J b_{\pi(J)})-1\le(e-1)\theta a_J b_{\pi(J)}.
~~~
For a subset of $\ell$ indices J, sum over its possible assignments of distinct positions. Under G every such canonical probability is at most $\exp(\ell/8)$ times its unconditional probability. In the uniform unconditional layout the expected product of the $\ell$ sampled weights is at most the $`\ell`$th power of their mean, by the elementary symmetric mean inequality for sampling without replacement. Thus the conditional product expansion yields
~~~math
\mathbb E[\exp(\theta Y)\mid G]\le
\exp\bigl(e^{1/8}(e-1)\theta/8192\bigr).
~~~
Markov at $1/1024$ gives a tail at most $s^{-60}$, since $100000(1/1024-e^{1/8}(e-1)/8192)>60$. The union bound over at most $s^2(s+1)$ slot/pool pairs fixes a layout in G with all these bounds. Whenever a slot y of A is actually assigned pool I, every booked clique with positive $b_D$ has a nonheavy pair with I by G. Therefore truncation made no change in its true load. The contribution to the unmarked interface event probabilities at any blue endpoint, after the fillers are trimmed, is at most
~~~math
9(1+1/s)Y\le 9(1+1/s)/1024<1/64
~~~
for large s. Here the unmarked-slot denominators are at least $(s/3)^2$.

Now select the marked preimages and fill the cliques as in the connected-clique theorem. The red-row endpoint bound remains $9/1024$ by the unchanged interface edge count. Hence the subsequent local lemma packs the unmarked interfaces at endpoint load at most $1/64$. Its conditional light-row argument, the marked lists in the core, and the buffer proof are unchanged. The first conditioning concerned a layout of whole pools; the second concerns the filler bijections inside the chosen layout. Neither conditioned law is treated as independent.

## Equality with growing unmarked degree

For even s use $L=s+2$ and an even h asymptotic to $s/8$. Put $w=s-h$, and take $m=\lfloor s/16\rfloor$ booked cliques of order $c=s-w/2+1$. As before, in each booked clique use two marks with complementary half-neighborhoods in a distinct core cluster. There are no light edges to the core. Connect a single unmarked slot of the first booked clique to one unmarked slot in each of $q=\lfloor s/(200000000\log s)\rfloor$ other booked cliques; add no other booked inter-clique edges. The unmarked quotient is a star with maximum degree q, each per-interface degree is at most one, and the first slot has unbounded unmarked external degree. It still has total degree below s since $c/s\to9/16$ and $q=o(s)$. Marked slots have degree s. With $k=1$ all new conditions hold for large s.

Use no actual buffer attachments. On the $Q=Lh-mc$ buffer slots take a cycle power of maximum degree at most $s/1000$. Here $Q$ is of order $s^2$, $r=2m$ is of order s, and $\mu'$ is of order s, so the width condition holds. Since $T'\le s$, the buffer load is at most $s^2/(1000(Q-1))$ and in the limit below $1/16$ (indeed $Q/s^2\to23/256$). The degree product at red maximum degree s is $Ls+1$. This family fails the earlier fixed external-degree hypothesis for the stated decomposition.

## Audit and source boundaries

Checked heavy-edge packing orientation, the conditional moment at all candidate slot/pool pairs, the use of no conditioning on a specific source assignment, and the growth-exact example. [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) and [Lin–Yang v1](https://arxiv.org/abs/2612.05794v1) treat fixed actual degree; Kim–Liu separately treat fixed general slack. A written proof of Kun's announced exact large-order bound has not been verified. A supplied smooth core and quantitative interface restrictions still remain.
