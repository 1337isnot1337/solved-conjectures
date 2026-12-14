# A linear reserve-to-width range for complete interfaces

Scope: balanced complete-interface slot assignments with positive integer reserve t and q labels. These are results about the separator model, not a resolution of Chvátal's toughness conjecture. Written self-audit; no independent review or claim of priority. This uses the classical Jackson–Jordán brick partition and [the full terminal-quotient protection proof](SEPARATOR-TERMINAL-QUOTIENT.md).

## Statement

Suppose $q\le 2t+1$, and put $d=q-t$. A disconnected minimum-component support would force $t\le 8d-24$ when $d\ge3$. In particular the complete-interface model admits a connected realization throughout
```text
q ≤ min(2t+1, t + floor((t+23)/8)).
```
A separate sharper small-excess bound gives connected realization for $q\le t+5$ whenever $t\ge9$. Neither bound asserts that arbitrary t-tough graphs have a complete clique interface.

## The general counting argument

Use one protected tree per old quotient and its unique terminal host C, as in the preceding theorem. Protect every quotient edge of C and leave the other trees protected; denote this enlarged protected set by P. We abbreviate:
- b and k: total bricks and old components;
- v and k0: bricks and old components outside C;
- u=v−k0: the number of protected slots outside C;
- s=|P|−2t, so s≥2 by the preceding theorem.

The host C contains at least t+1 bricks (it hosted the original unique terminal with at least 2t protected incidences), hence v≤t and u≤t−1. Also sparsity of its simple quotient gives
```text
s ≤ 2d - v - k0 - 3.
```

Choose an exterior brick z, a terminal SCC K reachable from it in the fully protected digraph, and W consisting of all bricks that reach z. The same arguments work if W is the predecessor set of several exterior bricks each of which reaches this same terminal SCC. K lies properly in C (if it were all of C only u≤t−1 protected slots could see W). Put O=C minus K. All protected slots incident with K are invisible to W: releasing one eligible such slot would give a mixed SCC, and the even old quotient stays connected after any one release. Define r=|δ(K)|/2≥1, a=d_P(K)/2−t≥0, h=s−a−r, and β=ceil(d_P(W)/2). We have
```text
|E(Q[K])| = t + a - r,
|E(Q[O])| = t + h - u.
```
Reverse reserve shows that at least t+β protected slots see W. Since at most u of those lie outside C, at least t+β−u>0 edges inside O see W. In particular h≥β. Let A be all endpoints of these visible O-edges, B=O−A. At most h−β edges in O are invisible. Every edge of O touching B is invisible. The cut of nonempty A in the connected even host meets Q in at least two edges. Counting half-degrees thus yields
```text
d_P(B)/2
 = |E(B)| + |E(B,A)|/2 + |E(B,K)|/2
 ≤ h - β + r - (|E(B,A)| + |E(A,K)|)/2
 ≤ h - β + r - 1,
d_P(A)/2 ≥ t - u + β + 1.
```
Apply reverse reserve to all predecessors of A. At least 2t−u+β+1 protected slots see them, so at most H=s+u−β−1 protected slots are invisible to that predecessor set.

Every edge on any cycle wholly in Q[K] must be one of those invisible slots. Otherwise release a visible cyclic edge f of K, follow its target to A, and release a W-visible edge e of O incident with the reached brick of A. The cycle through f in K avoids e, so there is no 2-edge cut consisting of f and e. Thus the two releases retain protected spanning trees and connect K to W and back through z, giving a mixed switch. The converse is not asserted.

Let g_K be the cycle rank of the induced graph on K. Delete its bridges; this preserves cycle rank. Every remaining edge lies on a cycle and there are at most H such edges. In each nontrivial remaining connected piece with x vertices and y edges, quotient sparsity gives y≤2x−3, hence twice its cycle rank 2(y−x+1) is at most y−1. It follows that $2g_K\le\max(0,H-1)$. Since H≥a+r+u−1≥0, if H=0 then r=1,a=u=0 and β=s−1. Since O spans at least one edge it has at least two vertices, and
```text
|K| ≥ t+a-r+1-g_K,
|O| ≤ d-v-a+r-1+g_K,
t+s-a-r-u = |E(Q[O])| ≤ 2|O|-3.
```
Substituting gives
```text
t ≤ 2d - 2v - a + 3r + u - s + 2g_K - 5.
```
If H≥1 then use $2g_K\le s+u-\beta-2$, $u=v-k0$, $r\le s-a-\beta$, and the upper bound on s to obtain
```text
t ≤ 8d - 3v - 5k0 - 16 - 4a - 4β ≤ 8d - 24.
```
If H=0 the displayed inequality instead gives t≤2d−2v−s−2≤2d−6≤8d−24 for d≥3. Values d≤2 are already covered by the preceding width bound. This proves the claimed linear range, not just a fixed additive extension.

## Width t+5 for t≥9

Assume q≤t+5; if a disconnected minimum exists then q≤2t+1 is automatic for t≥9 and the former bounds give v+k0≤5. There are only four possible outside quotient patterns: one singleton; two singleton quotients; one triangle; or one four-cycle. This uses that a connected simple even quotient on two vertices is impossible, and the only nontrivial such quotients through four vertices are cycles. If there are two singleton quotients then P has no exterior edges, |P|≤2t+3 and |C| in bricks is at most t+3; the previous near-budget two-release proof applies verbatim (it only needs those properties and that z reaches K).

**One exterior singleton.** Here u=0, s≤5. The cyclic edges of K number at most H≤4; consequently g_K≤1 (the above sparsity bound also gives this directly). Thus |K|≥|E(K)|=t+a−r and |O|≤4+r−a. Sparsity of O gives
```text
t ≤ 5 + 3r - a - s.
```
If h=s−a−r≥3, this gives t≤6, impossible. Therefore at most h≤2 edges of O are invisible to W. If h≤1 the cycle rank of O is at least t+h−3−r+a≥t−8≥1, and any cycle has at least two visible edges. If h=2 then r≤3 and the same rank bound is at least t−4≥2. At most one cycle can contain at most one visible edge: it would be a triangle containing the two invisible edges, and a simple graph has at most one triangle containing two given edges. Choose an O-cycle with at least two visible edges. The endpoints J of its visible edges have at least three vertices, thus d_P(J)/2≥3. At least t+3 protected slots see predecessors of J, more than the t+h protected slots not incident with K. Release a suitable f incident with K to reach J, then use an incident visible edge e on the chosen O-cycle to reach W. The O-cycle avoids f, proving the two releases do not disconnect the host. This is a mixed switch.

**One exterior four-cycle.** The exterior protected tree has six degree incidences; |P|≤2t+2. There are at most two terminal SCCs, since each uses at least 2t incidences and t≥9. Assign each exterior brick to a terminal SCC it reaches. Some terminal is reached by a group of exterior bricks with at least three protected incidences; take W to be predecessors of that group. Thus β≥2. Since K is proper and at least t+1 protected slots meet it, the reverse reserve inequality would require at least 2t+3 protected slots. Contradiction.

**One exterior triangle.** Here u=2, |P|≤2t+3, and there are at most two terminal SCCs. The two leaves of the protected exterior tree can reach exactly the same terminals: the unprotected third physical edge joins them and supplies both directed arcs. The middle brick contributes two incidences and the two leaves together contribute two. Either one terminal is reached from all three exterior bricks, or two distinct terminals are reached separately by those two groups.

In the first case take the predecessor set of all three, so β≥2. Equality forces s=3, r=1, a=0, h=2, β=2; every edge wholly in O is visible to W, and there are t such edges. The sides of the two-edge quotient cut are connected. Reverse reserve for predecessors of O makes at most two protected edges invisible there (since d_P(O)/2=t+1); if K contains a cycle, release a visible edge on that cycle and then an O-edge to reach W. If K is a tree, O contains a cycle: otherwise C would have as many edges as bricks, contrary to |E(Q_C)|=2t+1 and b_C≤t+2. Choose an O-cycle and the endpoints J of its visible edges, with d_P(J)/2≥3, and use the same incident-K then inside-O releases as before.

In the second case consider each reached terminal separately, taking W as predecessors of its exterior group so β≥1. This yields r≤2, h≤2, and at most one invisible edge within its O. If either O contains a cycle, choose its at least two visible edges and repair as above. If neither does, both terminals themselves are forests (each lies in the other's O). For either terminal, both sides are forests and the quotient cut has at most four edges. Then $|E(Q_C)|\le b_C-2+4\le t+4<2t$. But $|E(Q_C)|=|P|-2\ge2t$, a contradiction. This disposes of the last outside pattern.

## Replay

The [standalone checker](check_terminal_width.js) independently substitutes 1,329,133 feasible integer shape tuples into the sparsity inequality and checks 99,816 proper reserve cuts on 12 concrete supports with singleton, triangular, and four-cycle exterior quotients. It recomputes the predecessor sets and reverse counts, and physically checks the residual host is connected and the two released arcs give mutual reachability to an exterior brick. The shape and fixture tests supplement the analytic proof and do not constitute independent review.
