# Eventual uniqueness forces almost perfect additive complements

**Written proof, 11 December 2026.** [Issue 1490](https://github.com/1337isnot1337/solved-conjectures/issues/1490) · [Scope and sources](REVIEW.md) · [An auxiliary result on differences](https://github.com/1337isnot1337/solved-conjectures/blob/5bd30c3f070700d466c8f98772fd3423b3cbb808/research/eventual-additive-complements/README.md). No independent review is claimed. See the later [Lean verification](../../docs/verification/shared-lean-20261218.md#eventualcomplementlimit) for the full implication.

**Theorem.** Let $A,B$ be infinite subsets of the nonnegative integers. Suppose that every sufficiently large integer has exactly one representation as $a+b$ with $a\in A$, $b\in B$. Write $A(n)$ and $B(n)$ for their counting functions through $n$ inclusive. Then
```math
 -\infty\lt\liminf_{n\to\infty}\big(A(n)B(n)-n\big)\lt\infty .
```
This answers [van Doorn, Liu and Tang, Question 5.1](https://arxiv.org/pdf/2610.35027#page=11) affirmatively. Their reverse implication follows by counting. The proof below is elementary and allows both missing sums and repeated sums at the start.

## 1. Counting across a gap

Translate $B$ down by its minimum so that $0\in B$. This preserves the hypothesis, and the original counting function is bounded above by the translated one. Choose an integer $m\ge1$ such that the representation count $r(n)$ equals one for $n\ge m$ in the translated problem. Put
```math
 E=\sum_{0\le n\lt m}\max(r(n)-1,0).
```
For nonnegative integers $u,v$ we have
```math
 A(u)B(v)\le u+v+1+E. \tag{1}
```
Indeed all those sums lie in $[0,u+v]$. Fixing $u$ and letting $v$ tend to infinity, then letting $u$ grow, gives $B(v)=o(v)$. Similarly $A(u)=o(u)$.

For an integer $k$, let $D(k)$ count the representations $k=a-b$. As in [Zhang, Lemma 2.2](https://arxiv.org/pdf/2610.29963#page=3), two distinct ones give $a+b'=a'+b$. Thus in a repeated difference every entry is less than $m$. In particular
```math
 F(k)=\max(D(k)-1,0)
```
is finite and vanishes for $|k|\ge m$. Put $M=\sum_{k\in\mathbb Z} F(k)$.

Let $x\lt y$ be consecutive members of $B$, with gap $g=y-x$. Call the members through $x$ old. For $m\le s\lt g$ let $T(s)$ count triples satisfying
```math
 a\in A,\quad b,c\in B,\quad b\le x,\quad c\ge y,\quad a+b=s+c .
```
Dropping $c\ge y$ gives $\sum_{b\in B,\ b\le x}D(s-b)$ triples. Exactly $B(x)$ of these have $c\le x$, since each $s+c$ then has one representation and $s+c\lt y$ forces its $B$ entry to be old. Hence
```math
 T(s)\le\sum_{b\in B,\ b\le x} F(s-b),\qquad
 \sum_{s=m}^{\min(R,g-1)}T(s)\le M B(R+m) \quad(R\ge m). \tag{2}
```
For the last inequality only $b\le R+m$ can contribute, each with total weight at most $M$.

## 2. Many neighbors of every member of B

For every sufficiently large integer $L\lt g$,
```math
 |B\cap[y,y+L]|\ge\frac{L}{2A(L)}. \tag{3}
```
Indeed for $m\le s\le L$ the integer $y+s$ has a unique representation. If it uses an old $b$, it contributes a triple to $T(s)$ with $c=y$. This happens at most $M B(L+m)=o(L)$ times by (2). Every other representation uses $b\in[y,y+L]$ and $a\le L$. Counting the possibilities proves (3). The lower bound tends to infinity, and its threshold is independent of the gap.

We deduce that for every integer $P\ge1$ there is an integer $h\ge1$ such that
```math
 |B\cap[b-h,b+h]|\ge P \qquad(b\in B). \tag{4}
```
To see this, choose $L$ large enough that the bound in (3) is at least $P$. Take $h$ at least $PL$ and at least the $`P`$th member of $B$. If $B(b)\lt P$ the first $P$ elements are in the required window. Otherwise, if $[b-h,b]$ contains fewer than $P$ elements of $B$, among the last $P$ elements through $b$ there is a gap greater than $L$. Choose the last such gap. Its right endpoint $y$ is within $PL$ of $b$, as the gaps after it through $b$ are at most $L$. Thus $[y,y+L]\subseteq[b-h,b+h]$, and (3) applies.

## 3. Excluding the interior of the gap

There is a fixed positive integer $K$ such that for **every** gap as above there is no representation
```math
 a+b=y+t,\qquad b\le x,\qquad K\le t\le g-K . \tag{5}
```
Here and below $a\in A$ and $b\in B$. To prove this take $P=32(M+1)$ and $h$ as in (4). Take $K\ge3\max(h,m,1)$ large enough for the estimates below.

Suppose (5) holds. Fix $a$, set $L=\lfloor t/3\rfloor$, and vary the other two entries over
```math
 b_1\in B\cap[b-h,b+h],\qquad c\in B\cap[y,y+L].
```
Every $b_1$ is old because $h\lt g$. Each resulting triple $(a,b_1,c)$ is counted at the shift
```math
 s=a+b_1-c=t+(b_1-b)-(c-y).
```
We have $s\ge t-h-L\ge t/3\ge m$ and $s\le t+h\lt g$, with $s\le 2t$. All triples are distinct, even when some shifts coincide. By (2), (3) and (4),
```math
 \frac{P L}{2A(L)}\le M B(2t+m).
```
But $L\ge t/4$ and $A(L)B(2t+m)\le L+2t+m+1+E\le3t$ by (1) for all sufficiently large $t$. This would force $P\le24M$, a contradiction. All lower thresholds on $t$ were fixed independently of $x,y$.

## 4. Record gaps give the required sequence

Putting $b=x$ in (5) shows that
```math
 A\cap[g+K,2g-K]=\varnothing
```
for every gap length $g$ of $B$. Such lengths are unbounded since $B(n)=o(n)$. Consider the successive strictly increasing record lengths. Infinitely often a new record $g$ exceeds the preceding record $G$ by more than $2K$. Otherwise for consecutive large records the displayed forbidden intervals would overlap, covering an entire tail, contrary to $A$ infinite.

Take such a record $g=y-x$. We claim every $a\in A$ below $y$ satisfies $a\lt g+K$. Otherwise choose the first $b\in B$ for which $a+b\ge y+K$. It exists with $b\le x$ since $a+x\ge y+K$. Also $b\gt0$ since $a\lt y$ and $0\in B$. The gap preceding $b$ is at most $G$. Therefore
```math
 K\le a+b-y\lt K+G\lt g-K,
```
contradicting (5). Consequently all sums of members of $A,B$ below $y$ are less than $g+K+x=y+K$. Counting these sums with their bounded initial excess gives
```math
 A(y-1)B(y-1)\le y+K+E .
```
The record endpoints are unbounded. Undoing the translation preserves the desired upper bound. The original eventual coverage gives $A(n)B(n)\ge n-O(1)$, completing the proof.

## Consequence and credit

Combined with [sadougu, Theorem 1 and Corollary 2](https://github.com/sadougu/almost-perfect-additive-complements/blob/4be0b72c11e923e9438f3474358cd5fcd930d710/structure_of_almost_perfect_additive_complements.pdf), this would give the same finite modular factor and mixed-radix description for all eventually unique pairs. In particular initial repetitions could never occur. That classification is prior work. The proof above uses no classification or limit theorem. The reflected count is related to [Zhang's convolution argument](https://arxiv.org/pdf/2610.29963). The additional step here is to vary both $b_1$ and $c$ to exclude (5) without assuming any bounded-excess sequence.
