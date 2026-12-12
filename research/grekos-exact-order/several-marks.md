# Lifting the cyclic construction while protecting several marks

**Finite extension theorem.** Let $`C\subseteq E`$ be finite sets of nonnegative integers with $`0\notin C`$. Suppose that for each $`c\in C`$ the multiplicity of $`c`$ in a three-term sum of elements of $`E`$ depends only on the sum. Fix $`b\in C`$.

There are arbitrarily large squarefree moduli $`M`$, with all prime factors as large as desired, and sets $`A\subseteq\mathbb Z/M\mathbb Z`$ containing $`E`$ injectively such that

```math
4A=\mathbb Z/M\mathbb Z,\qquad 6(A\setminus\{b\})\ne\mathbb Z/M\mathbb Z,
```

and **all** the multiplicity conditions persist in $`A`$. Every residue has a four-term representation with at least one term outside $`E`$.

The theorem concerns a single finite extension. It does not assert the existence of a sequence of compatible cutoffs on the nonnegative integers. That is still needed to attain the larger value in the endpoint problem in [the overview](README.md).

## What we use from the single-mark construction

Use the group $`G`$ and set $`A_0`$ of the [single-mark lemma](finite-extension.md). Keep the labels in its last enlargement. We refer to the groups $`L`$ and the group containing $`W`$ of that proof by the same notation. The following facts specify the finite input to the lifting argument.

* Keep $`E`$ itself. There are four kinds of forms of $`p_i`$, indexed by $`i\in D=\{1,2,3,4\}`$. Each form projects to the corresponding $`p_i`$ in $`L`$.
* For each $`x\in G`$ fix one of the supplied representations. It uses either four forms of different kinds, $`2b`$ and two forms of different kinds, four slots outside $`E`$, or $`b`$ and three slots outside $`E`$. In the third case all four slots are regular long slots or are from copy 2. In the fourth the three slots are regular short slots or are from copy 2.
* Regard each selected slot as a class, indexed by $`x`$ and its position. Also use one class per form of $`p_i`$, and one per member of $`E`$. A class has a specified value in $`G`$. Classes may share a value. No form or selected slot has a value in $`E`$. For regular slots this follows from their projections to additional slots in $`L`$ or to private slots of copy 1. The other assertions on the representations follow from [the last enlargement](finite-extension.md#the-last-enlargement).

Here is the needed restriction on a possible equality of **class values** in $`G`$, for $`c\in C\setminus\{b\}`$,

```math
c+u+v=w_1+w_2+w_3,\qquad w_i\ne c.
```

1. The right side consists of regular short slots, one in each position of a common type in the last enlargement. These classes come from three-slot choices, though their $`G`$-targets may differ.
2. Neither $`u`$ nor $`v`$ is a regular short slot of that type. They cannot both be forms of $`p_i`$ of different kinds. They cannot both be members of $`E`$.

To check this, pair sums preserve multiplicity at $`c`$ in $`W`$. Indeed, the preliminary group in the single-mark proof has the very same pair argument for $`c`$ as for $`b`$, since the fixed triples on $`E`$ preserve $`c`$. Every enlargement projects only $`c`$ to $`c`$. Among fixed labels a triple containing $`c`$ cannot equal one avoiding $`c`$. After cancellation the only private row that could fit is a short row on the right, and $`c+u+v=b+p_J`$ with $`|J|=2`$ is impossible by independence of the fixed labels. In particular an equality without regular slots is excluded by the first prime.

With just one regular occurrence the observation about one or two regular slots in the last enlargement excludes the equality. With at least two, an untouched factor is available there. Balance would cancel at least one term on projection to $`W`$, contradicting pair uniqueness at $`c`$. Thus the right side has the full regular short type. If the left side contained any slot of that type we could again cancel on projection, since its earlier slot is fixed by position.

Let $`x_0`$ be the target of this type in the group containing $`W`$. By construction $`s=n-x_0`$ is a pair of members of $`W`$ avoiding $`b`$. Projecting the equality gives

```math
c+s+u+v=b+R
```

in that group, using the projected values on the left. If $`u,v`$ are forms of different kinds, further projection to $`L`$ gives $`c+s=b+p_J`$ for a complementary pair of indices. If both are in $`E`$, we would need $`s=b+R-c-u-v`$ in $`L`$. Neither is possible. Property 3 of $`L`$ in the single-mark proof excludes any additional slot in $`s`$. For fixed labels use the independence of the $`p_i`$ and private variables. In the first case $`s`$ would have to consist of exactly the two $`p_j`$ in $`J`$, giving $`c=b`$. In the second a pair cannot supply all four independent $`p_i`$. This proves the restriction.

## The lifting problem

Take a new product $`H`$ of cyclic groups of distinct large prime orders, coprime to $`|G|`$. Keep each $`e\in E`$ at its actual integer reduction in $`H`$. For a class of value $`a`$ choose a subset of $`H`$ as its possible new coordinates. Put all the corresponding $`(a,z)`$ into $`A`$.

We call a three-slot choice a row, indexed by $`x`$. Its job for a high target $`z\in H`$ is to give the sum $`z-b`$ when we are trying to represent $`(x,z)`$. For a mark $`c\ne b`$ in $`C`$ the dangerous case is

```math
(x-b-c,z-b-c)\in 2A.
```

If this happens, $`(x,z)`$ already has a representation using $`b,c`$ and that pair. The pair includes a term outside $`E`$ by the class restriction. For every row, list every $`c\in C\setminus\{b\}`$ and unordered pair of classes with sum of class values $`x-b-c`$. These lists are finite, fixed before choosing $`H`$. The two classes never include forms of different kinds.

We will allow versions of a row. Each version gives all high targets extending a partial assignment of digits, with only a bounded number of digits specified. The assignment certifies the absence of the dangerous pairs. For coverage we must prove that if none of those pairs works, some allowed version supplies the given target. We will obtain this by making failure of an individual class pair detectable from a bounded number of target digits.

There is a dependency to handle. The possible terms of a class themselves come from allowed versions. To decide what is allowed, we use a fixed, local description of a computation. A new version only has to point out **one** failed local condition per candidate pair. It never runs the computation it is checking.

## Coordinates and versions

Let $`u`$ be a sufficiently large integer and write $`L_*=2^u`$. The group $`H`$ has $`L_*`$ coordinates of orders $`q_d`$ between $`2^{12u}`$ and $`2^{12u+1}`$. We use ordinary representatives starting at zero. A digit is one entire field coordinate.

We can arrange for $`q_d`$ to be computable from $`d`$ in time polynomial in $`u`$, with a fixed advice string of polynomial length common to all the positions. Indeed choose $`u^3`$ independent uniform affine maps from $`u`$ bits to $`12u`$ bits over $`\mathbb F_2`$. Add $`2^{12u}`$ to their outputs and take the first prime for each address. The [prime number theorem](https://dlmf.nist.gov/27.12) gives probability at least a constant times $`1/u`$ per trial. The probability that any address fails tends to zero. Outputs at distinct addresses in one trial are pairwise independent and uniform. The probability of any repetition among all the candidates is at most $`(2^u u^3)^2 2^{-12u}`$. Fix successful maps as advice. Use [deterministic polynomial-time primality testing](https://annals.math.princeton.edu/2004/160-2/p12).

For a version of a row, its identifier contains the following data.

* A list of at most $`K`$ digit assignments $`z_d=a_d`$, with distinct addresses.
* For each entry of the row’s list of mark and class pair choices, a description of a failed test using only the assigned digits of $`z`$. The tested sum in $`H`$ is $`z-b-c`$.

Here $`K`$ is a fixed constant chosen below. Descriptions just specify a test and a bounded number of indices, for example a cell address or the index of a list entry. They will have length polynomial in $`u`$. Use fixed fields with padding and reject malformed data. The row name and the identifier determine a single accepted word when the version is allowed. The [word construction](#local-description-of-allowed-versions) below ensures three properties.

1. A word is a list of $`D_*`$ symbols, each in $`[0,2^u)`$, where $`D_*`$ is polynomial in $`u`$. We include a class header giving the row and slot. The rest of the word is common to the three slots. The identifier bits are directly accessible as individual symbols. Each digit address and value in the list can also be read as a bounded number of symbols using base $`2^u`$.
2. Correct words are exactly those satisfying a list of local conditions, each reading a bounded number of symbols. These check that the identifier is accepted. Given a condition index one can find its positions and check the condition in time polynomial in $`u`$.
3. The bounds on symbols **read per condition** do not depend on $`K`$ or the length or running time of the program being checked. Similarly, the bound on digits read per failed test below will be independent of $`K`$.

For a given version, at every coordinate select one of the three slots to be free. In the four-slot choices and in each family of forms use rules given below that do not require an identifier. At a nonfree slot we prescribe a fixed value by the coordinate rules. Free slots take arbitrary values, subject only to this proviso for the row versions. At a coordinate $`d`$ specified in the list for the version, pin the selected slot to

```math
a_d-b-\sum_{\text{other two slots}}\text{prescribed value}\pmod{q_d}.
```

In particular the sum of the slots and $`b`$ has exactly the assigned digits. Each individual slot of a fixed version is a product of singletons and full fields. Pinning never changes what a nonfree slot must display. This is important for reading the words.

## Selecting free slots

At every coordinate select one free slot per four-slot choice and one per version of each three-slot row. Also designate one kind of form of $`p_i`$ to be nonfree, making the other three kinds free. A nonfree form or four-slot position always has value zero. Thus four forms of different kinds, or even two forms of different kinds, can supply all high sums. The same is true for a four-slot choice.

Reserve a block of coordinates for each unordered pair of classes occurring in the lists, including repeated classes. In its whole block select slots so that both classes are nonfree, treating members of $`E`$ as always fixed. This is possible since at most two slots in a row need to be avoided and there are no forms of different kinds in the pair. The selections in these blocks are independent of identifiers.

Each block has a position for every word entry $`w_i`$ and every product $`w_iw_j`$. At each such coordinate every nonfree three-slot class of a version displays the specified entry or product from its own word. Products and sums of two such products are much smaller than the prime orders.

Use other coordinates for separating choices of slots. Here a nonfree three-slot position displays zero. We need the following property for lists of at most five occurrences, apart from fixed members of $`E`$.

* If the list includes at most one kind of form and does not contain all slots of any single four-slot choice or single three-slot version, at some separating coordinate every occurrence is nonfree.

Indeed take all samples of at most ten bit positions of the identifier, and for each sample take all tables selecting a free slot as a function of the row and the sampled bits. Include every selection for the four-slot choices and every choice of nonfree kind of form. For up to five occurrences we can distinguish every pair of different identifiers in a common row by sampling one distinguishing bit per pair. The table can then select an absent slot for each. Reading the selection for any given word requires at most ten of its symbols. The number of coordinates required is polynomial in $`u`$, since the numbers of choices, rows and slots are fixed. Fill any unused coordinates by repeating one separating rule. Take $`u`$ large enough to accommodate all the blocks and rules. The addresses of the blocks and tables and the selections can be computed from their indices by elementary enumeration of this polynomial size list. For the running time clarification below one may instead index the samples as padded ten-tuples and the tables by fixed length strings.

## How to refute a proposed pair

Fix an entry of a list, with two specified classes, and a proposed sum $`t=z-b-c`$ in $`H`$. In the block of that class pair both slots are nonfree. Subtract the known contributions of fixed members of $`E`$ in the corresponding fields. No four-slot class or form contributes to this block for this pair.

If neither class comes from a three-slot row there are no words to recover. With one such class, read its word directly from the first part of the block and test the product entries as well. With two, the block must give

```math
S_i=w_i+w'_i,\qquad T_{ij}=w_iw_j+w'_iw'_j.
```

Use the least nonnegative representatives after subtraction. These equations must hold over the integers, since the displayed sums for legitimate words are smaller than the moduli. For each $`i`$ we have

```math
\Delta_i=2T_{ii}-S_i^2=(w_i-w'_i)^2.
```

A nonsquare or negative value gives an immediate failed test. If some $`\Delta_p`$ is a positive square, name such a position in the test description. Orient the decoded words by $`w_p>w'_p`$. Their individual symbols must be

```math
w_i=\frac12\left(S_i+\frac{2T_{ip}-S_i S_p}{\sqrt{\Delta_p}}\right),\qquad
w'_i=S_i-w_i.
```

Each symbol is now obtained by reading a bounded number of digits. When all differences vanish use $`w_i=w'_i=S_i/2`$. For a test using this latter rule, check $`\Delta_i=0`$ **only at each symbol actually read by that test**. This is sound because the two symbols must agree there regardless of their order or differences elsewhere. In particular the rule requires no global certificate of equality.

The possible failures are the following.

1. A decoded symbol is invalid, an entry or product equation fails, or the headers fail to give the requested classes. Nonintegral or out-of-range values are invalid. For different headers the assignment to the two classes is given by those headers. Identical headers need no ordering.
2. A local condition on one of the words fails.
3. At some coordinate $`d`$ both terms are forced and their values do not add to $`t_d`$.

In the third test a word determines whether its slot was selected, using the coordinate rules. A nonfree value uses at most two word symbols. To prove a selected slot is pinned, give the **index** of its assignment of $`d`$ in the identifier. One reads its address and assigned value, and at most two displayed entries or products from the other slots of the same version. The latter use the same word with just the header changed. This verifies the forced value. There is no test here requiring a scan for a missing assignment. A free unpinned term can attain any value in that coordinate. Membership in a product of coordinate sets imposes no further restriction.

Each failed test uses a bounded number of digits of $`z`$. The check for a claimed failure must obtain every digit it reads from the partial assignment. It cannot infer a failure from an unavailable digit, a bad description or a decoding rule with unmet prerequisites. In the equal-symbol rule both symbol values agree wherever read, including the headers if used. If only a header mismatch is being tested, unequal requested headers and equal recovered headers themselves give a failure.

These tests are sound for any system of words with the three properties above. They are also complete. For a whole target first try decoding in the indicated block, using one common positive pivot if possible. If the entry, product, header and word conditions hold everywhere, the words give allowable versions. For this fixed class pair and these versions the two sets are products. Their sum is exactly the product of the coordinate sums, so either the target is available or some coordinate supplies the third failure. This proves that an unavailable pair has a failed test using boundedly many digits. In cases without two words, simply omit the unneeded decoding steps.

## Local description of allowed versions

We give details on the size and logical order of the construction. In particular there is no assumption that one can decide membership in a recursively defined set by exhaustive search with a small certificate.

Use a fixed deterministic universal Turing machine with a program on a read-only part of its input. The program can inspect that input, including its own text. Use a fixed finite tape alphabet, or encode a fixed number of tracks on one tape. Use a rectangular computation history, with time and tape length bounded by a polynomial $`T`$ in $`u`$. The machine is required to accept and then stay in a designated state at a specified cell, padding the history to the bound. Use fixed blank boundary cells outside its possible range. A constant factor more tape than time plus input length suffices. A word stores the following.

* The header and an input area with the row, identifier, parameters, program and common advice. Fields for bits are checked to contain bits. Fixed strings are checked one position at a time. The index and digit-value fields are repeated as base-$`2^u`$ limbs. For an address one limb suffices using zero-based indexing, and for a residue thirteen suffice. Check agreement with their bits by storing successive binary prefixes within each limb and checking $`v_{\rm next}=2v_{\rm old}+\text{bit}`$, starting with zero and ending at the claimed limb. The fixed finite indices fit in one symbol for sufficiently large $`u`$.
* A history of the machine on the displayed input. Check the initial tape against the input one cell at a time. With the state stored at the head, each next cell is checked against the three adjacent cells in the preceding tape, including the cell directly above it. A fixed universal single-tape implementation can use a copy of the read-only data on a separate track. The head starts at one specified cell. The deterministic transition from a legal configuration has a unique successor, so local checks and induction give the actual history. Check the padded accepting state at the end.

Thus each local condition uses a bounded number of symbols. Its address and rule are obtained by indexing the fields and the rectangular array, including the boundary cases. We can take all local conditions to use at most ten symbols, splitting any fixed bookkeeping into individual bit copies or cell checks. The word uses polynomially many symbols and its correct contents are unique if the machine accepts. Slot numbers reside only in the header, checked against the row. They have no effect on the computation.

Fix first an upper bound on the number of digits read per failed test. It is independent of the identifier length and of $`T`$. For instance $`10^5`$ suffices. The first two tests need the headers, at most ten symbols for one local condition, or entries for one product, and the pivot data. In the third test, per term, at most ten bit positions determine selection, at most fifteen limbs give a named address, list status and value, and at most four symbols determine the two other displays. Use a fixed unused-entry flag per address. Each recovered symbol requires at most six block digits including the pivot data. Reading $`t_d`$ itself takes one more digit. These bounds also allow range and decoding checks on the symbols read. Set $`K`$ to $`10^5`$ times one plus the maximum length of the finite lists.

Now the program for the universal machine is the following validator. Check the identifier format and digit assignments, rejecting repetitions, invalid addresses or values and noncanonical padding. For every entry of the row’s finite list check the **one claimed failed test**, by the formulas and address rules above, against those assignments. For the local word tests the program knows the universal machine transition table. It can compare any claimed bit of the program or advice in a word with the corresponding bit of its own input. The program implements the checks on individual cells. It does not run any machine on a decoded identifier or look up any already accepted word. It accepts precisely when all the required failures are verified.

For clarity on the time bound, take fixed length descriptions with fields for a test kind, pivot mode and positions, condition or coordinate index, and any pinning indices. All of these fit in a fixed number of $`u`$-bit fields for sufficiently large $`u`$. The parameters describing the sizes, including $`T`$, are part of the fixed input, with lengths checked against the layout. The program uses arithmetic on indices, computes primes by the given advice and inspects only polynomially many bits of its input. It computes a history cell address by arithmetic with the row stride. It never enumerates the full history. In particular its running time is bounded by a polynomial in $`u`$ and $`\log T`$, with an exponent independent of the eventual polynomial chosen for $`T`$. The same is true for indexing products, samples of at most ten positions and tables of fixed size. Choose $`T=u^a`$ with a sufficiently large fixed $`a`$, then take $`u`$ sufficiently large. All the words, product blocks and separating coordinates still fit in the prescribed $`2^u`$ digits.

This gives concrete finite sets. On each row allow exactly the identifiers accepted by this program, using their actual computation histories as words. The soundness and completeness of the tests apply to these sets because membership of a word is exactly the conjunction of the local conditions just described. There is no iteration to a fixed point. A failure of a local transition can be checked even in a purported computation of the validator itself, by comparing a few tape cells.

## Proof of the finite extension theorem

Consider a target $`(x,z)`$. The choices using forms or four slots lift immediately. For a three-slot choice, if one of the listed pairs gives $`z-b-c`$ in the new coordinates, append $`b,c`$. Otherwise choose one failed test for each entry of the list, and take the union of all the digits read, with their values in $`z`$. The size bound allows these consistent assignments and the descriptions in one identifier. The corresponding version is accepted. Its three slots can supply $`z-b`$ in every coordinate independently. This proves coverage, with at least one element outside $`E`$ in every case.

Conversely the high sums of a complete version, plus $`b`$, extend its assigned digits. By soundness **none** of their listed pairs works. We use this to check all the marks.

Only the fixed element $`b`$ projects to $`b`$. The omission and multiplicity at $`b`$ follow by projection to $`G`$. Fix $`c\in C\setminus\{b\}`$. It is enough to exclude $`c+u+v=w_1+w_2+w_3`$ with the right side avoiding $`c`$, by cancellation and padding. Label every occurrence by one of its classes and, where needed, an accepted identifier. The restriction on class values applies, since only $`c`$ projects to $`c`$.

If all three right slots belong to one complete version, the two terms on the left give one of its forbidden pairs, impossible. Otherwise the five occurrences other than the displayed $`c`$ satisfy the hypotheses for a separating coordinate. Indeed the right side has three regular short slots of a common earlier type. Neither other term uses that earlier type, so those terms cannot help complete one of the right-hand versions. The two terms cannot by themselves contain an entire choice of length three or four, and they include at most one kind of form. At the separating coordinate the right side is zero. The left side is $`c`$ plus at most two other fixed nonnegative integers from $`E`$. This is strictly positive and smaller than the prime, a contradiction. This proves the theorem by the Chinese remainder theorem.

## Scope and checks

The order of choices is essential. The class lists come from the first finite group, before any new digits or version identifiers. A pair needs a block on which **both** slots are nonfree independent of versions. This is why excluding pairs of forms of different kinds in the class restriction matters. For a repeated class the two words need not agree. The product entries resolve this even for that case. When a decoded word is needed, its header can always be queried along with the other entries. For equal headers the unordered pair gives exactly the same two available classes. A version needs to show a contradiction for every possible class pair, but only one local contradiction for each pair. Pinning just the selected slot lets a version realize all the assignments its program used.

The [small Python checks](check_lift.py) cover all 2,080 unordered pairs of three-symbol words over four values, with 4,672 decodings over the eligible orientations. They also verify 53,598 separations for lists with at most five distinct occurrences among eight versions of a three-slot row. These test the algebra and selection rule only.

This is a self-reviewed written research argument. It has no independent or formal verification. The digit count is an existence bound, and no instance of the full construction has been computed.
