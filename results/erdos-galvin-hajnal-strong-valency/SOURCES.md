# Sources for the strong-valency problem

OpenAI Codex and Cinna Davis · 26 December 2026

## The question and Máté's observation

P. Erdős, F. Galvin and A. Hajnal, *On set-systems having large chromatic number and not containing prescribed subsystems*, in *Infinite and Finite Sets* (Keszthely, 1973), Colloquia Mathematica Societatis János Bolyai **10** (1975), 425–513. The dates refer to the meeting and the publication, respectively. <https://users.renyi.hu/~p_erdos/1975-24.pdf#page=1>

The coloring in §1 partitions the union of the family into classes containing no whole edge. The induced family on a set consists of the original edges contained in that set. See pp. 430–431, <https://users.renyi.hu/~p_erdos/1975-24.pdf#page=6> and <https://users.renyi.hu/~p_erdos/1975-24.pdf#page=7>.

Definition 4.1 uses a strict inequality. Strong valency greater than $\aleph_0$ at $x$ requires more than $\aleph_0$ edges with pairwise intersections precisely $\lbrace x\rbrace$. Problem 1 has two weak inequalities, strong valency at most $\aleph_0$ everywhere and the proposed chromatic bound at most $\aleph_0$. The superscript in $[\omega_1]^{\aleph_1}$ fixes the edge size. Theorem 4.2 with countable color bound covers edges of at most countable size. See pp. 440–441, <https://users.renyi.hu/~p_erdos/1975-24.pdf#page=16> and <https://users.renyi.hu/~p_erdos/1975-24.pdf#page=17>.

The paragraph following Problem 1 credits A. Máté with a conditional negative answer. It specifies a nontrivial $\aleph_1$-complete ideal and a dense subset of the quotient of size $\aleph_1$, without giving the proof. The construction here uses a proper countably complete ideal containing all countable sets. An order-dense family of size at most $\aleph_1$ in the nonzero quotient suffices because we can repeat representatives.

The earlier note on local colorings reconstructs the ideal argument and uses an Ulam matrix to color individual links in ZFC. It also gives simultaneous colorings of link edges contained in suitable tails. <https://github.com/1337isnot1337/solved-conjectures/blob/d9d3c7f083df716248450d807279cc8b880a0fb3/research/erdos-galvin-hajnal-strong-valency/LOCAL-COLORINGS.md>

## Transversals and constructibility

P. J. Nyikos, *Crowding of Functions, Para-Saturation of Ideals, and Topological Applications*, Definition 2.1 and the discussion preceding Theorem 2.2, identifies the transversal hypothesis with $P_{\omega_1}(\omega,2)$. The proof uses the unstarred formulation, in which the agreement set of each pair of rows is countable. <https://people.math.sc.edu/nyikos/para4.pdf#page=6>

S. Garti and S. Shelah, *Aristotelian poetry*, Claim 0.1, p. 2, attribute the Kurepa tree argument to Galvin. They state it as a negative polarized partition relation. In a matrix of natural numbers, two rows agreeing on uncountably many columns agree on one fixed value on uncountably many of those columns. Thus pairwise countable agreement is equivalent to the absence of a monochromatic rectangle on two rows and $\aleph_1$ columns. <https://arxiv.org/pdf/2109.04682v1#page=2>. The published version, *Poésie Aristotélienne*, Proposition 1.1, pp. 67–68, credits Galvin as well, <https://doi.org/10.36045/j.bbms.240523>. We use labels in $\omega$ throughout.

T. Jech, *Set Theory*, third millennium edition, Theorem 27.8 (Solovay), pp. 551–553, proves the existence of a Kurepa tree under $V=L$. The required tree has countable levels. <https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/27-combinatorial_principles_in_L.pdf#page=7>

For Gödel's constructible universe, see Jech, Theorems 13.3, 13.16 and 13.18. Together they show that $L$ satisfies ZF, the axiom of constructibility and the axiom of choice. Hence consistency of ZFC implies consistency of ZFC with $V=L$. <https://fa.ewi.tudelft.nl/~hart/37/onderwijs/set_theory/Jech/13-constructible_sets.pdf#page=2>, <https://fa.ewi.tudelft.nl/~hart/37/onderwijs/set_theory/Jech/13-constructible_sets.pdf#page=13> and <https://fa.ewi.tudelft.nl/~hart/37/onderwijs/set_theory/Jech/13-constructible_sets.pdf#page=14>

The argument specific to Problem 1 starts with a transversal family. At each vertex, at most countably many rows can admit monochromatic edges through that vertex with all other points arbitrarily high. The proof chooses the edges successively by bounding intersections of fibers. One remaining row then works at all vertices after refinement by countable intervals.

## Consistency of a dense nonstationary ideal

W. Hugh Woodin, *The Axiom of Determinacy, Forcing Axioms, and the Nonstationary Ideal*, second edition (2010), §1.3, p. 10, describes a forcing extension of $L(\mathbb R)$ assuming determinacy there. The extension satisfies ZFC and the full nonstationary ideal on $\omega_1$ is $\omega_1$-dense. The treatment of forcing variants for dense ideals begins in §6.2, p. 306. The chapter links are <https://doi.org/10.1515/9783110213171.1> and <https://doi.org/10.1515/9783110213171.287>.

For the exact consistency implication used here, see A. Lietz, *Forcing “NSω₁ is ω₁-dense” From Large Cardinals*, Theorem 7 and the following paragraph, p. 3, citing Woodin, Corollary 6.150. The direction from (i) to (ii) takes consistency of ZFC with infinitely many Woodin cardinals to consistency of ZFC with the assertion that $\mathrm{NS}_{\omega_1}$ is $\omega_1$-dense. The qualification about an unpublished argument concerns the direction from (iii) to (i), which plays no role here. <https://arxiv.org/pdf/2403.09020v1#page=3>

Jech records the implication used here as Theorem 3.3(ii) to (iii) in *Stationary Sets*, p. 18, <https://personal.science.psu.edu/txj1/preprints/stat.pdf#page=18>.

For the definition of density in the quotient and Woodin's determinacy formulation, see also Jech, Theorem 38.2 and the preceding paragraph. <https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/38-more_on_stationary_sets.pdf#page=1>

Máté's implication suffices once the ideal exists. Nothing in that implication shows that an arbitrary counterexample yields a dense ideal, so the consistency bound for the ideal does not give a matching lower bound for a negative answer to Problem 1.

## Review and scope

OpenAI Codex checked the positive argument and the dense-ideal argument separately, then repeated both reviews on the assembled proof. The positive review checked the distinction between pairwise and total intersections, the cutoffs on each fiber and the countable refinement on the whole vertex set. The negative review checked the quotient order, the need to remove the initial segment through each index, and the assumption on the consistency of large cardinals. We use Woodin's consistency theorem as a published input. The locator for Corollary 6.150 comes from Lietz.

Our search on 26 December 2026 covered the original paper, later work on strong valency and polarized partitions, the transversal hypothesis, Kurepa trees, dense ideals, bibliographic indexes, public problem archives and related Lean statements. It located Máté's negative direction in the original paper. We found no earlier derivation of the global coloring in Problem 1 from the transversal hypothesis. Coverage of citations, private work and unindexed sources is incomplete.

The proposed Lean statement concerns only the positive implication from the transversal hypothesis. It uses arbitrary vertex and row sets of cardinalities $\aleph_1$ and $\aleph_2$. Transport along bijections identifies them with the ordinals used in the proof. The goal has a proof placeholder. The consistency results are written arguments.
