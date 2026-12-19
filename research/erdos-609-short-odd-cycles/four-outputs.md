# Four outputs can gain four on the shortest half-length

This is a construction test for [Erdős 609](README.md). Three successive splits of [Zhu's type](https://arxiv.org/abs/2402.10025), always on the shortest path, can raise its half-length from $`n`$ to $`n+3`$ for $`n\ge3`$. Is one per added coordinate a limit on this kind of progress? The following expansion rules that out for general simultaneous replacements. It does **not** improve the asymptotic Ramsey lower bound. In particular, it leaves two equally short coordinates to be expanded again.

**Claim.** For $`t\ge0`$ integral there is a one-coordinate expansion with half-lengths

```math
 9+2t\quad\longrightarrow\quad
 (13+3t,\ 13+3t,\ 13+2t,\ 13+2t).
```

As in [the general restriction](fixed-dimension.md), each input value gives a group of eight rows. Every pair of distinct rows in the union of two consecutive groups must differ by one somewhere, and every row of the first or last group must hit an endpoint. These are the only requirements apart from the label ranges. In particular, the goal is to replace a path in a good box, with the stronger condition imposed on all consecutive inputs whether or not the box needs that particular pair.

## Construction

Use the following table of groups. Each of the four strings in a line is a column, with A through Z representing the integers 1 through 26. Read position $`k`$ across the four strings to get row $`k`$, starting at zero. For instance, row zero of group 00 is $`(1,21,17,3)`$. Write $`(a,b,c,d)`$ for a base row.

```text
00 ABABABAB UYVZWYXZ QQQQRRRR CAECXZVX
01 CDCDCDCD UWVXSWTX PPPPQQQQ WYUWDBFD
02 EFEFEFEF QURVSUTV OOOOPPPP ECGEVXTV
03 GHGHGHGH QSRTOSPT NNNNOOOO UWSUFDHF
04 IJIJIJIJ OQNROQPR MMOMNNNN GEIGTVRT
05 KLKLKLKL MONPMONP NNNNMMMM SUQSHFJH
06 MNMNMNMN MMLNMMLN MMOMLLNL IGKIRTPR
07 ONOPOPOP KKLLKKLL LLPNKKOM QSOQJHLJ
08 QPQPOPQP KKJJKKJL KKQMJJNL KIMKPRNR
09 OPQRQRQR IIJJKKLL JJRLIIMK OQMQLJNL
10 SRSRQRQR IKHLMMLL IISKHHLJ MKMMNPNP
11 STSTMNQR GMHLMMNN HHTJIGKI MOMOLLLL
12 UTUTKLOP GOFNOOPP IIUKHFJH MMMMNNNN
13 UVUVIJMN EMFNQQRR JJVLGEIG MMMMLLLL
14 WVWVGHKL EKDLSSTT KKWMFDHF KKMMLLLL
15 WXWXEFIJ CIDJUUVV LLXNECGE MMMMLLLL
16 YXYXCDGH CGBHWWXX MMYODBFD MMMMLLNN
17 YZYZABEF AEBFYYZZ NNZPCAEC MMMMLLNN
```

The two extra layers at either end of the middle section let the two shortest outputs trade roles. At the left the fourth column reaches both endpoints, and at the right the third column does. Moving the ends apart increases these two ranges at the same rate. Use the following groups **in order**, adding the given vectors to the base rows.

**Left end.** For $`j=0,\ldots,t`$ take groups 00 and 01 in that order, adding

```math
(4j,\ 6t-4j,\ 4t-2j,\ z),\qquad
z=2j+(4t-4j)\mathbf{1}_{d>13}.
```

**Middle.** Take groups 02 through 13 once each, adding $`(4t,2t,2t,2t)`$.

**Right end.** For $`j=0,\ldots,t`$ take groups 14 and 15 in that order. Then take groups 16 and 17 once each with $`j=t`$. For all these groups add

```math
\begin{cases}
 (4t+2j,\ 2t-2j,\ 2t+2j,\ 2t)&0\le k\le3,
 \\(4t-4j,\ 2t+4j,\ 2t-2j,\ 2t)&4\le k\le7.
\end{cases}
```

There are $`2(t+1)+12+2(t+1)+2=2(9+2t)`$ groups, as required.

## Finite proof for all repetition counts

The [certificate checker](verify_four.py) reads the table directly. Run `python3 -I -B -O verify_four.py` here. It uses only integer arithmetic. Below are the reductions that make a finite check decisive.

Each base entry is in its column's range at $`t=0`$. Each added component is between zero and the increase in its column's upper endpoint, by $`0\le j\le t`$. The endpoints in the first group are witnessed by columns 1, 4, 1, 2, 1, 4, 1, 2 in row order, numbering columns from one. In the last group they are witnessed by 2, 1, 3, 1, 1, 3, 2, 2. The checker also compares these ranges and the existence of endpoint witnesses as affine identities.

For each pair of row positions in the list below, there must be one column and one sign in which their difference is identically that sign. Set $`j=p`$ and $`t=p+q`$ when the repetition index is free. At a join to the next repetition use $`j=p`$, $`j'=p+1`$ and $`t=p+q+1`$. This covers precisely the feasible indices for nonnegative integers $`p,q`$. A fixed last repetition uses $`j=t`$ and a fixed first one uses $`j=0`$. Thus every difference is affine in $`p,q`$. A single signed witness valid at $`(0,0),(1,0),(0,1)`$ works everywhere by subtracting the first evaluation from each of the other two.

| Pair type | Group choices | Row choices each | Cases sharing a signed witness across all three points |
|---|---:|---:|---:|
| Within a group | 18 | 28 | 504 |
| From one table line to the next | 17 | 64 | 1,088 |
| From 01 to the next 00 or from 15 to the next 14 | 2 | 64 | 128 |

These 1,720 cases cover the whole sequence. For example, between 01 and the next 00, row zero of 01 and row one of 00 have third-column difference $`16+4t-2j-(17+4t-2(j+1))=1`$. For the joins 01 to 02 and 15 to 16 use the final repetition, and for 13 to 14 use the first. The other joins follow directly within a repeated pair or within a fixed section. This proves the claim.

## Scope and checks

The starting array came from a SAT search at input half-length nine, using the parity of the last two columns to distinguish consecutive groups. Two entries were adjusted in the third column to repeat the left end. The search itself is unnecessary for checking existence. The proof is author-checked with no independent review or Lean verification.

This continues the [source comparison](sources.md). A 12 December 2026 refresh of the problem and forum, the citing papers returned for Zhu by Semantic Scholar, DataCite, Hexagon, Palomar, the OpenAI index and the proof repositories found no general resolution or matching expansion. The [small-power work of Tomar, Section 9](https://hexagonmath.org/pdf/2612.00226v3#page=40) concerns whole boxes and codes. A single input path and a four-dimensional good box are different objects. The two four-colour repositories in the refreshed search are about the extremal function at four colours. OpenAlex citing queries and two other Semantic Scholar requests were rate-limited, and the Ulam endpoint returned 404. The search is bounded.

The additive gain here is compatible with $`n+O_d(\sqrt n)`$. Whether even an unbounded additive gain is possible at fixed output dimension remains unresolved in this approach.
