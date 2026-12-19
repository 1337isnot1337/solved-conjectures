# The sharp gap for Grundy value 3 in i-Mark({1}, {2, 3})

The theorem, the window certificates and the sharp witness are NHLOCAL’s, developed with OpenAI ChatGPT (GPT-6.2). This is the repository’s exposition; [`check_imark_gap.py`](check_imark_gap.py) checks every computational step.

## The game and the question

A position is an integer $n\ge 0$. From $n>0$ a player may move to $n-1$, to $n/2$ if $n$ is even, and to $n/3$ if $3$ divides $n$. Position $0$ has no moves. Let $G$ be the Sprague–Grundy function, so $G(0)=0$ and $G(n)$ is the least nonnegative integer that is not the value of an option of $n$. A position has at most three options, so $`G(n)\in\{0,1,2,3\}`$.

Friman and Nivasch observed that each value $i$ seems to have a constant $c_i$ such that every interval $[n+1,n+c_i]$ contains a position of value $i$. They proved this for $i=0,1,2$ and left the existence of $c_3$ open. Their computations, extended by a referee to $`943\,700\,000\,000`$ positions, found largest gap $240$.

**Theorem.**

1. For every $n\ge 0$ there is an $m$ with $n<m\le n+240$ and $G(m)=3$.
2. The constant $240$ is optimal: $G(147707580)=G(147707820)=3$, and no $m$ with $147707580<m<147707820$ has $G(m)=3$.

So $c_3$ exists and its least value is $240$. With Friman and Nivasch’s Theorems 5–7, every Grundy value of this game recurs with bounded gaps.

## Local equations along progressions

Let $s$ be a positive multiple of $6$ and let $j\ge 1$. For every $k\ge 0$ the position $N=sk+j$ is positive and has the same residues as $j$ modulo $2$ and $3$. Its options are therefore

```math
sk+(j-1),\qquad \tfrac s2k+\tfrac j2\ \ (\text{if } 2\mid j),\qquad \tfrac s3k+\tfrac j3\ \ (\text{if } 3\mid j).
```

Write $(s,j)$ for the progression $k\mapsto sk+j$. For every $k\ge 0$,

```math
G(sk+j)=\mathop{\mathrm{mex}}\left\{G(sk+j-1),\ G(\tfrac s2k+\tfrac j2)\ [2\mid j],\ G(\tfrac s3k+\tfrac j3)\ [3\mid j]\right\}.
```

The bracketed options occur only under the stated divisibility. This identity does not depend on $k$. Progressions $(s',j')$ with $6\nmid s'$ can occur as options, but no equation is written for them.

A **window** is a finite list $E$ of progressions $(s,j)$ with $6\mid s$ and $j\ge 1$, together with a list $C$ of candidate progressions $(1296,j)$. Consider the finite constraint system with one unknown $`x_p\in\{0,1,2,3\}`$ for each progression $p$ that occurs. It has the equation above for each $p\in E$ and $x_c\ne 3$ for each $c\in C$. Unknowns for progressions outside $E$ are unconstrained. For each fixed $k$, the actual values $x_p=G(p(k))$ satisfy every equation of $E$. So if the system has no solution, then for **every** $k\ge 0$ some candidate $c\in C$ has $G(c(k))=3$. The candidate may depend on $k$.

## Covering all large positions

For $n\ge 3888$ put $k=\lfloor (n-3888)/1296\rfloor\ge 0$ and $r=n-1296k$, so $3888\le r<5184$. The thirteen windows in [`imark_windows.json`](imark_windows.json) cover $[3888,5184)$ by consecutive intervals $[\ell,h)$. In each window every candidate $(1296,j)$ satisfies $h\le j\le \ell+240$. Hence $r<j\le r+240$ for every $r$ in the interval, and $m=1296k+j$ lies in $(n,n+240]$.

| $r$ interval | Candidate offsets $j$ | Equations |
| --- | --- | ---: |
| 3888–4044 | 4044, 4056, 4074, 4092, 4110 | 129 |
| 4044–4164 | 4164, 4182, 4188, 4194, 4200, 4236, 4242, 4254, 4260, 4266 | 203 |
| 4164–4344 | 4344, 4362, 4398, 4404 | 116 |
| 4344–4362 | 4362, 4524, 4542 | 92 |
| 4362–4506 | 4506, 4524, 4566, 4578, 4590, 4596 | 133 |
| 4506–4590 | 4590, 4620, 4632, 4668, 4674, 4692, 4710, 4722 | 209 |
| 4590–4620 | 4620, 4626, 4668, 4686, 4692, 4716, 4758, 4764, 4776, 4794 | 215 |
| 4620–4776 | 4776, 4794, 4830, 4836 | 115 |
| 4776–4884 | 4884, 4890, 4902, 4908, 4914, 4974 | 126 |
| 4884–4956 | 4956, 5010, 5052, 5064 | 121 |
| 4956–5010 | 5010, 5028, 5046, 5052, 5064, 5100, 5124, 5130 | 214 |
| 5010–5052 | 5052, 5058, 5100, 5118, 5124, 5148, 5208, 5226 | 200 |
| 5052–5226 | 5226, 5292 | 83 |

Intervals include the left endpoint and exclude the right one; the last extends past $5184$. The windows contain $1956$ equations and $78$ candidates in all. Each of the thirteen constraint systems is unsatisfiable. The checker decides this with a SAT solver from an encoding written directly from the game rules. In the encoding each unknown is one of four values, and $x_e=v$ forbids $v$ among the options of $e$ and requires every smaller value among them. Two sanity checks guard the encoding. Each system without the candidate constraints is satisfiable. The true values at $k=0,1,2$ satisfy every listed equation.

## Small positions and the sharp gap

For $n<3888$ a direct computation of $G$ on the first $8125$ positions shows that $(n,n+240]$ contains a position of value $3$; the first is $G(60)=3$. This completes part 1.

For part 2 the checker computes $G(0),\dots,G(147707820)$ directly from the game rules. It confirms $G(147707580)=G(147707820)=3$ and that no position strictly between them has value $3$. Taking $n=147707580$ shows that no constant below $240$ works.

## Remarks

- The contributor found the windows with a SAT solver. The contributor’s Lean development records each refutation as unit-resolution steps checked by the kernel, and proves the sharp witness from 1,638 local transitions instead of the full prefix. That development uses Lean 4.19.0 and was not replayed for this publication; see [AUDIT.md](AUDIT.md).
- Nivasch and Rubinstein later gave a polynomial-time algorithm for single values of $G$ in this family. That result does not bound the gaps.
