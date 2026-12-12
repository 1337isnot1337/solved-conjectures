# Checks and scope of the 4-pair bounds

Run the following in this directory, using only the Python standard library.

```sh
python3 -I -B check.py
```

The [checker](check.py) evaluates the two rational terms used at the endpoint of the [upper estimate](counts.md). Separately it compares a finite portion of a greedy table with ordinary recursion on game positions. The proof of the asymptotic estimates uses neither a guessed pattern in the table nor an assumption that partners increase along either parity.

## What the table comparison tests

Use the [labels of the proof](matchings.md). For $u<v$ of opposite parity with $v\le3u+1$, store color $k<u$ if $Q_k(u)=v$, the value $u$ if $p(u)=v$, and otherwise leave the cell empty. Values in a row or column cannot repeat. Visit pairs in increasing order of $u$, then $v$. This visits every earlier incident cell with smaller other endpoint first.

A value is blocked at an endpoint if it already occurs there. If a partner has already occurred, also block all values above the smaller member of that 4-pair. This last restriction amounts to the domain $h>k$ for the color matchings. Select the least unblocked value from 0 through $u$, leaving the cell empty if there is none. To see why this works, a value $k<u$ not yet blocked has $h(u),h(v)>k$. Otherwise one endpoint has a partner at most $k$, already encountered. If the two endpoints are not matched at color $k$, a winning move at $S[a_u,a_v,b_k]$ must lower one of the odd representatives, which would block $k$ in an earlier cell, or it must lower the even representative to a matching color in this very cell. The latter would be a smaller unblocked value. For the final value $k=u$ use $S[a_u,a_v]$. If the endpoints are not partners, an odd winning move would be an earlier partner and an even winning move would be a smaller matching color. Thus choosing the first available value gives exactly the table. All incident cells needed in the scan have $v\le3u+1$ by the distance inequalities and parity.

The other calculation records the three least positive representatives in residues 1, 2 and 3 modulo four. A move lowers one of them and closes under sums. For example, lowering the first to $x$ changes the middle one to $y=\min(b,2x)$ and the last one to $\min(c,x+y)$. This gives the full set of moves other than 2 and 3, each of which loses to the other. The comparison covers both odd labels up to 70. The first seven ordered pairs are also compared with [Eaton and Herzinger's list, p. 13](https://math.colgate.edu/~integers/xg2/xg2.pdf#page=13).

## Prior work and attribution

* [Guy's 1976 problem](https://doi.org/10.1080/00029890.1976.11994197) is transcribed by [Sicherman](https://sicherman.net/sylver/20q.html), [Eaton and Herzinger](https://math.colgate.edu/~integers/xg2/xg2.pdf#page=13) and [Boyers, Burton, Rushall, Warner and Zurick](https://math.colgate.edu/~integers/yg2/yg2.pdf#page=15). The publisher did not provide the original full text in this session. We use the orientation and examples in the 2023 paper.
* The [2024 paper](https://math.colgate.edu/~integers/yg2/yg2.pdf) develops the Conway table, gives the unique odd partner and recursive computation, and discusses the bounds between twice and three times the smaller coin, with the exceptional pair $(7,13)$. These are prior results. The estimates here use a separate count of colored edges. In particular they do not appeal to the finite slice assertion corrected by [Hughes](https://mathdiscoveries.org/results/sylver-coinage-openings).
* The [search record and limitations](https://github.com/1337isnot1337/solved-conjectures/issues/1852) give a bounded prior-resolution check. The original question is still open in this work. There is no claim of Lean verification, independent review or external refereeing.
