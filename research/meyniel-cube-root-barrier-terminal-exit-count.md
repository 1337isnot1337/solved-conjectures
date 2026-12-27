# A cube-root barrier for uniform terminal-exit counting

Meyniel research checkpoint, 2026-12-27. This is a limit on one lower-bound argument for ordinary endpoint pursuit on graph powers, not a cop-number upper bound. Self-audited; no independent review, formal verification, novelty, or priority claim.

## Result

Let \(H\) be a finite \(N\)-vertex graph, \(p\ge2\), and \(R\) a set of \(n\) terminal vertices. Let \(F=H^p[R]\) be the induced terminal graph, with minimum degree \(d\), and assume that for an integer \(B\ge1\)
\[
 \tag{*}
 |N_F(x)\cap B_H(v,p)|\le B
 \quad\text{for every }x\in R,\ v\in V(H)\setminus\{x\}.
\]
Here \(N_F(x)\) is the open neighborhood, and the metric ball is closed. This is the uniform per-cop blocked-exit assumption: when a robber stays on terminals and starts a turn outside all cop balls, no cop can land at its terminal \(x\); the displayed bound then allows a safe neighbor after any move of fewer than \(d/B\) cops. The argument also needs a safe initial terminal, which is separate. Under (*) and with \(r=\lfloor p/2\rfloor\), one necessarily has
\[
 n\ge 1+\frac{d(d-1)}B,\qquad
 N\ge n\max\!\left\{1,\frac{r(d/B-1)+2}{B+1}\right\}.
\]
In particular the number \(\lceil d/B\rceil\) certified by uniform exit counting cannot exceed
\[
 2+\left(\frac{2N}{\lfloor p/2\rfloor}\right)^{1/3}.
\]
Private corridors are not assumed. Attempting to share arbitrarily many routes cannot evade this bound while maintaining (*).

## Proof

For distinct terminals \(x,y\), common terminal neighbors lie in \(N_F(x)\cap B_H(y,p)\), so number at most \(B\). Fix \(x\), and count two-step walks in \(F\) from \(x\) to other terminals. There are at least \(d(d-1)\), since each of at least \(d\) neighbors has at least \(d-1\) other neighbors. There are at most \(B(n-1)\), proving the bound on \(n\).

An edge of \(F\) is short if its ambient distance is at most \(r\). At any terminal \(v\), the set \(Q\) of its short neighbors is a clique: the route via \(v\) between any pair has length at most \(2r\le p\). For \(x\in Q\), all of \(Q\setminus\{x\}\) and \(v\) are in \(N_F(x)\cap B_H(v,p)\). Thus \(|Q|\le B\) and there are at most \(nB/2\) short edges. Choose one shortest route for each remaining edge. It has at least \(r\) **interior** vertices, which can be terminals as well as ordinary vertices. We count the capacity of each vertex to lie inside these routes.

For vertex \(v\), let \(D=R\cap B_H(v,p)\), and let \(A=(R\cap B_H(v,r))\setminus\{v\}\). Let \(a=|A|\). Every route through \(v\) has both endpoints in \(D\setminus\{v\}\) and at least one in \(A\): their integer distances to \(v\) along the shortest route sum to at most \(p\). The set \(A\) is a clique by the same \(2r\) observation. If \(v\notin R\), then (*) gives \(a\le B+1\), and the number of eligible endpoint edges is at most
\[
 \binom a2+a(B-a+1)
 =aB-\tbinom a2
 \le \frac{B(B+1)}2.
\]
The first term counts edges inside \(A\); for each \(x\in A\) the other \(a-1\) clique members already use that much of its \(B\) budget in \(D\). If \(v\in R\), it itself also uses one unit of the budget at each \(x\in A\), but cannot be an interior witness and an endpoint simultaneously. Thus \(a\le B\) and the same calculation with \(B-1\) gives capacity at most \(B(B-1)/2\). Empty \(A\) gives capacity zero in either case.

There are at least \(n(d-B)/2\) nonshort edges. Double-counting their chosen interior vertices gives
\[
 \frac{rn(d-B)}2 \le
 (N-n)\frac{B(B+1)}2+n\frac{B(B-1)}2.
\]
Rearrange and also use \(N\ge n\) for the stated inequality. Put \(t=d/B\). When \(t\ge1\), the first bound gives \(n\ge Bt(t-1)\). Thus
\[
 N\ge \frac{B}{B+1}t(t-1)\bigl(r(t-1)+2\bigr)
       \ge \frac r2(t-1)^3.
\]
The case \(t<1\) is trivial. Taking ceilings proves the claimed cap.

## Matching order and interpretation

At \(B=1\) the counting condition also excludes triangles and four-cycles in \(F\): use as cop location a different triangle vertex or the vertex opposite \(x\) in the four-cycle. Then the usual two-level count sharpens \(n\ge d^2+1\). The middle-vertex calculation says each nonterminal vertex can witness at most one edge and a terminal cannot be interior to any chosen edge route. It gives \(N\ge n(1+r(d-1)/2)\).

The [prior rapid-drop construction](https://github.com/1337isnot1337/solved-conjectures/blob/8a5b5c0345fb4e670fb0056cf7c3a9a1728481f1/research/meyniel-every-jump-cop-number-cliff.md), on projective-plane seeds, satisfies (*) with \(B=1\), \(d=q+1\) and \(N=\Theta(pq^3)\), with constants uniform for \(p,q\ge2\). A terminal cop sees its seed neighborhood; a nonterminal cop sees at most the two incident terminals of one corridor. Those two are adjacent and cannot both be neighbors of \(x\). The seed has no triangles or four-cycles, and starting safety was checked separately. This supplies the same order \((N/p)^{1/3}\) as the barrier. A stronger cop-number lower bound, including a square-root example on these powers, would have to use something not captured by (*), such as dependence on which states can actually arise or coordinated evasion beyond the union bound.

## Audit and sources

The witness caps and volume inequalities were cross-checked by BFS on every simple labeled graph through five vertices, all terminal subsets with positive minimum terminal degree, and \(p=2,3,4\): 65,358 cases and 325,188 vertex witness checks. They are checks of the stated inequalities, not substitutes for the proof.

[Aigner and Fromme](https://doi.org/10.1016/0166-218X(84)90073-8) provide the classical girth-five neighbor-count idea. The two-level walk count is standard Moore-bound geometry; [Alon, Hoory, and Linial](https://web.math.princeton.edu/~nalon/PDFS/ahl1.pdf) give the general irregular Moore bound. The route-witness calculation here is specialized to a terminal set in an arbitrary host power under the stated uniform condition. [Erde v2](https://arxiv.org/abs/2611.36721) concerns weak Meyniel. The targeted review does not establish exhaustive priority; neither the construction nor this method barrier resolves the universal conjecture.
