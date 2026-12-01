# Linear word palettes and the information in a difference

A possible route to a negative answer to Erdős #483 is to label a triangle-free edge-colouring by a small-doubling binary set so that, for each colour, the sums of the endpoints of its edges form a sum-free set. Such sets of sums may overlap. The [binary code transfer](additive-codes.md) applies by using one copy of the labels per colour, distinguishing two labels whenever their difference lies in the corresponding set. The different distinguishing sets can be combined on separate axes as in the same note.

We can give the recursive multicolour triangle Ramsey construction linear *block indices*, with its full superexponential rate. There is a quantitative limit to what the sum of two vertex labels can reveal about the missing colours at their endpoints. Both statements concern a possible transfer. A construction making the differences of each colour sum-free is still missing.

## Word palettes at every stage

Use the parameters of the Ramsey construction. There are $H$ stages, $s$ guesses in each direction, $t=s\lceil\log H\rceil$ rows, and $jt$ colours at stage $j$. The logarithm is natural. In each row there are $j$ colours. A block omits one colour per row. For $j\ge2$ let $q_j$ be the largest power of two at most $j$. Inject the symbols of $\mathbb F_{q_j}$ into the row's colours. There exists a linear code $C_j\le\mathbb F_{q_j}^t$ of minimum distance at least $s$ such that

```math
 \log |C_j| \ge t\log j-O(t)
```

uniformly in $j\le H$. To see this, if $V_j$ is the number of words of weight less than $s$ including zero, use a uniformly random parity-check matrix with $r=\lceil\log_{q_j} V_j\rceil$ rows. The expected number of nonzero words of this weight in the kernel is $(V_j-1)q_j^{-r}<1$. The kernel has size at least $q_j^{t-r}$. Since $V_j\le 2^t q_j^s$, $s\log q_j\le t$ and $j/2<q_j\le j$, the asserted bound follows. At $j=1$ use a singleton.

Use each codeword as a block index. Two words differ in at least $s$ rows, so each palette has at least $s$ colours absent from the other. The colours left in a block consist of $j-1$ per row and can be relabelled row by row. These are exactly the separation and relabelling properties used by the two-sided guessing construction. Its proof gives a triangle-free colouring on the product of the $C_j$, with each colour graph at stage $j$ properly vertex-colourable with $j+1$ colours. The product of the indices is a binary vector space and, with $k=Ht$, its order $n$ satisfies

```math
 \log n \ge t\log(H!)-O(Ht) \ge k\log H-O(k).
```

In particular the indices range over full linear spaces at every recursive stage, and their row symbols give the palettes by an explicit rule. The function sending a word to the incidence vector of its palette is generally nonlinear. The argument leaves open whether one can choose the edge colours or labels to obtain sum-free difference sets. [Original recursion, Chapter 9, Lemmas 2.2–2.3 and Proposition 3.1](https://cdn.openai.com/pdf/ten-proofs-oai.pdf#page=233)

## Recovering both endpoints' palette difference

Suppose $\mathcal P$ consists of $B$ distinct $t$-subsets of $[Ht]$, with $B\ge e^{-Ct}\binom{Ht}{t}$ for fixed $C$. Both the original final-stage family and the word family above meet this bound, using $\binom{Ht}{t}\le(eH)^t$. Give each palette one block of $n/B$ vertices. Label the $n$ vertices injectively by elements of any abelian group, with image $X$ and $|X+X|=Kn$. For two independent uniform vertices $u,v$, write $D=P_u\mathbin\triangle P_v$ and $Z=a(u)+a(v)$. Assign a list of at most $L$ candidate values of $D$ separately to each possible $Z$. For sufficiently large $H$, the probability that the list contains the true value satisfies

```math
 \Pr[D\text{ is on the list for }Z]
 \le e^{-t}+ e^{O_C(t)}\frac{KL}{B}.
```

Here $t=s\lceil\log H\rceil$ as above, though the argument only requires $t\ge\log H$. Indeed, for fixed $P$, a random $t$-subset of $[Ht]$ contains any prescribed $r$-subset of $P$ with probability at most $H^{-r}$. Restricting to $\mathcal P$ increases this probability by a factor at most $e^{Ct}$. Take $r=\lceil (C+3)t/\log H\rceil$. A union bound over at most $2^t$ subsets of $P$ gives $\Pr[|P_u\cap P_v|\ge r]\le e^{-t}$.

On the complementary event a specified value of $D$ comes from at most $e^{O_C(t)}$ ordered block pairs. In fact $h=|P_u\cap P_v|=t-|D|/2$ is determined. The number of ways to choose which half of $D$ belongs to $P_u$ and then the common $h$ elements is at most $4^t\binom{Ht}{h}$. For $h<r$, the inequality $\log\binom{Ht}{h}\le h\log(eHt/h)=O_C(t)$ includes the case $h=0$ by continuity.

For fixed $Z$ and an ordered block pair there are at most $n/B$ vertex pairs: the first vertex fixes the second label. There are $Kn$ possible sums and at most $L$ guesses per sum. Dividing the resulting count by $n^2$ proves the estimate. Thus a fixed positive success probability requires $KL\ge B e^{-O_C(t)}$, even for an arbitrary decoder. With a bounded doubling constant this requires a list of size $H^t e^{-O_C(t)}$. An edge witness only needs to select an eligible colour, which leaves open a transfer that does not recover the pair of palettes' symmetric difference.
