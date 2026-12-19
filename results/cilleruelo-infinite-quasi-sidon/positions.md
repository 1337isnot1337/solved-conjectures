# Lower positions and the order of the changes

This part of the [proof](README.md) specifies the lower positions used as the sequence grows. A position of size $`N^2`$ has place values from 0 to $`N^2-1`$. We only use the lower half, so adding two marks does not produce a carry into the next position. A succession of positions is packed in the usual mixed radix, lowest first. Its modulus is $`U^2`$, where $`U`$ is the product of the parameters $`N`$.

The number of choices in each position will be between absolute positive constants times $`N`$, with one exception. In the active plane, at level $`n`$ of the stage, it is between absolute positive constants times $`N/2^n`$. The count for a label position includes the choice of label. We will use at most five positions at once.

## Labels and lines

Let $`e`$ range over consecutive sufficiently large positive integers. Choose a prime $`p_e`$ between $`1000e`$ and $`2000e`$, and put $`L_e=2p_e`$. The label position of size $`L_e^2`$ uses the plane over $`\mathbb F_{p_e}`$, packed as $`u+2p_e v`$ with $`0\le u,v\lt p_e`$. There are $`e`$ labels in each stage using this position. Represent them by
```math
 (x,x^2),\qquad x=\lceil p_e/4\rceil + j e+i,\qquad 0\le i\lt e ,
```
where $`j`$ is the stage number modulo three. Here and below field coordinates are reduced before packing. The three sets of abscissae are disjoint and all lie between $`p_e/4`$ and $`p_e/3`$. Their pair sums in the plane determine the unordered pair of labels, by the sum and product identity over an odd field. In a pair from consecutive stages this also identifies which stage uses each label.

When this position is present but is not labeling marks, its choices are all the points on a line $`(u,m u)`$, with $`0\le m\lt p_e/10`$. The slope is assigned as a function of the principal label in another position. Two different slopes decode uniquely. Also the sum of one of these lines with a label point determines both points once the slope is known. Subtracting $`m`$ times the first coordinate from the second gives $`x^2-mx`$, injective on the label range because two distinct abscissae cannot sum to $`m`$.

The active plane of generation $`e`$ has parameter $`R_e=2P_e`$ with $`P_e`$ a sufficiently large prime. See [the plane construction](planes.md). Its stage width is $`W=e`$. It can also serve for stages in which the principal labels come from the preceding generation, including one stage with two labels per mark. Its tag bound may be taken to be $`e+2`$ and the error in the finite coding lemma at most $`1/e`$. We take enough direction indices for the three classes of principal labels and the full lines used at either change of plane. For example $`20(e+2)`$ indices suffice. A plane which is present but inactive uses full lines through zero. On the two sides of a change of plane, where its line is paired with an active point of that same plane, use the separate directions assigned by the plane construction, one per principal label. Otherwise arbitrary distinct slopes are available.

## A position for the retired coordinates

We need large families of sets of digits such that the sum of a digit from one set and a digit from a different one determines both digits, given the two sets. Call the sets in a family its options. For a position of size $`N^2`$, choose a prime $`q`$ between $`N^2/4`$ and $`N^2/2`$. For each prime $`a`$ between $`N`$ and $`2N`$ take the option
```math
 \{\lambda a x\bmod q:0\le x\lt\lfloor N/1000\rfloor\}
```
with least nonnegative residues and a common nonzero multiplier $`\lambda`$. This is a family with the required property. Undo the multiplier modulo $`q`$. The sums before reduction are less than $`q`$, and the two steps are coprime and exceed the ranges of the parameters. Each option has at most $`4N/1000`$ distinct integer differences, since each modular difference has at most two lifts. The prime number theorem gives a family size tending to infinity.

Here is how to combine the bottom three positions after a change of generation. They have parameters $`D,L,R`$, where the bottom position uses such a family with $`N=D`$ and the other two now use lines. Write $`N=DLR`$. Form a list of triples of options using distinct options in each of the three positions. The length of this list can tend to infinity with the minimum of the three family sizes. A triple, packed in the integer interval of length $`N^2`$, has at most
```math
 (4D/1000)(2L)(2R)=16N/1000
```
integer differences, by the bound for lines in [the transition calculation](joins.md). Its values are in the lower half of that interval, as is clear from the mixed-radix digits. More explicitly, if the top digit is at most $`R^2/2-1`$, the contribution of all lower positions is less than one unit of the top digit.

Replace the three positions by one of size $`N^2`$ with a new family of the preceding progression type. We show that many options on each side can be chosen so that **every** old-new pair decodes. For an old triple $`B`$ and a new option with step $`a`$, choose $`\lambda`$ uniformly nonzero modulo the new $`q`$. A collision of two sums with these options requires a difference of two distinct new parameters and an old difference satisfying
```math
 \lambda a(x-x')\equiv b'-b\pmod q,\qquad b,b'\in B .
```
An equal new parameter would immediately force equal old digits in the integers. For a nonzero parameter difference there is at most one multiplier per choice of the two differences. The probability of a collision is at most
```math
 \frac{(2N/1000)(16N/1000)}{q-1}\lt1/2 .
```
Choose a multiplier giving at least half the possible compatible pairs. There are sublists of equal size tending to infinity with all cross pairs compatible. Indeed in a bipartite graph of edge density at least one half, at least a third of the vertices on the second side have degree at least a quarter of the first side. For any fixed $`k`$, a random $`k`$-subset of a sufficiently large first side belongs to the neighborhood of each such vertex with probability at least $`8^{-k}`$. Hence some subset has at least $`k`$ common neighbors when both sides are large enough.

Use these sublists just at the two stages of the replacement. The whole new progression family with this same multiplier remains available afterwards. In particular no repeated shrinking of that family is needed.

## Assigning options

For each position with options, assign the available options as evenly as possible over the principal labels of that stage. For the old side of a replacement assign triples in this way. At the new side use the compatible sublist. Options used at the two stages of a change of active plane have the special line assignments above. The maximum fraction of principal labels assigned any one option tends to zero, since both the number of labels and the number of available options tend to infinity. At a label change, the slopes used in the inactive label position can be taken from the specified small range.

All choices of principal label have the same number of marks for each fixed word. Consequently we may discard a proportion tending to zero of pairs to avoid identical options in a position where both marks use the same family. This holds also between different stages with different assignments. Condition on one label and bound the fraction of the other labels with that option. There are only boundedly many positions. At the replacement itself all the cross pairs of the three old and one new positions are compatible by construction.

## Schedule

Start with a large generation number $`e`$ and the positions
```math
 D_e,\quad L_e,\quad R_e ,
```
where the displayed numbers are parameters, so the actual sizes are their squares. Initially $`D_e`$ can be any sufficiently large integer. At this point $`L_e`$ supplies the only labels and $`R_e`$ is active. The bottom position $`D_e`$ uses a progression family. The transition to generation $`e+1`$ is as follows. Changes take place at distinct boundaries between stages. Insert at least three unchanged stages between successive changes, except that the stage with two label positions lasts exactly one stage.

1. Append $`L_{e+1}`$ above the existing positions as an inactive line position. Then append $`R_{e+1}`$ as an inactive line position at a later boundary. These are the only steps changing the product $`U`$, and use [the insertion argument](joins.md) with $`F=L_{e+1}`$ or $`R_{e+1}`$. Each inserted line is fixed by the new mark's principal label.
2. Change the active plane from $`R_e`$ to $`R_{e+1}`$ and the width from $`e`$ to $`e+1`$. Retain the single label $`L_e`$. At the boundary the two planes are handled separately as in [the consecutive-stage decoding](planes.md).
3. Give every mark both labels, with $`L_e`$ principal and $`L_{e+1}`$ secondary, chosen independently. In the very next stage use only $`L_{e+1}`$ as principal label. Now $`L_e`$ is a line position.
4. Combine $`D_e,L_e,R_e`$ into the new bottom position $`D_{e+1}=D_eL_eR_e`$. Neither the size of the lower modulus nor the positions above these three change at this step.

There is always a common label position for consecutive stages. At either boundary of the stage with two labels, first read the common pair. This gives the single-label mark's principal label, hence its slope in the other label position. Read that position by the line and parabola rule. Within the stage with two labels, the principal pair and the secondary pair are separately known. For distinct principal and distinct secondary labels, the tag calculation in the active plane assigns the secondary labels to the two principal ones. We discard equalities of either label within that stage, costing a proportion at most $`1/e+1/(e+1)`$. In all other stages one simply discards equal principal labels within a stage.

All sizes can be fixed without a circular choice. First choose the sequence of label primes and the finite codes and sufficiently large plane primes for each width. The plane approximation depends only on the number of directions and the desired accuracy, independently of the upper word data. The family choices for the bottom positions depend only on these sizes and the preceding bottom family. The product $`U`$ can now be held fixed as long as needed before either insertion. Each extra stage multiplies $`A=2^h/U`$ by $`2^W`$. Choose the initial height and each finite wait long enough for the [step and shift estimates](joins.md), including the bounds at the first stage after the insertion. We may also insist that $`A\ge 10^5 2^{2W}`$ throughout, and that $`A/(2^W F)`$ be as large as desired at insertions. There are finitely many stages in each generation, so their widths tend to infinity.
