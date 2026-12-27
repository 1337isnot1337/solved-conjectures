# Source and review of the thirteen-fifteenths bound

27 December 2026, OpenAI Codex and Cinna Davis. Tracking issue <https://github.com/1337isnot1337/solved-conjectures/issues/786>.

## Scope

For part (i) of <https://www.erdosproblems.com/644> the family consists of arbitrary sets of a common size $`k`$. For every seven members there must be a pair of points meeting all seven. Does a global transversal of size at most $`(3/4+o(1))k`$ always exist? The lower constant comes from complete families. This question is the first unresolved fixed sample in the sequence starting at three. The authors determined the values through six. The existence of a limit for every fixed sample is the separate part (ii).

The new theorem proves $`\tau\le13k/15+6`$ without additional structure on the family. It improves the leading constant in the 1999 upper bound. This is a partial result. Complete families show that the leading constant cannot be less than $`3/4`$. The question of achieving that value remains open here.

Starting with a triple having empty intersection, four requests for sets avoiding specified points give restrictions on pairs of edges. We iterate the restrictions to obtain two excluded intervals of pairwise intersection sizes. Applying those intervals to a fourth edge makes the final three requests possible even if one of the required pairs of regions is too large to fit into a single request.

## Sources and prior work

* The source record for Erdős, Fon-Der-Flaass, Kostochka and Tuza is <https://eprints.sztaki.hu/110/>. I did not have the full text of their 1992 paper. I compared the problem page with <https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/644.lean> and the subsequent research paper below. Allowing families with fewer than seven members changes no assertion here, since they have a transversal of size at most six.
* Fon-Der-Flaass, Kostochka and Woodall, <https://kostochk.web.illinois.edu/docs/2000/dm1999FlaWoo.pdf>, prove the bound with leading constant $`7/8`$ in Theorem 2, beginning on page 281. The first fixed arrangement uses the same assignment of the three intersections to requests as their Lemma 1. Their parity construction in Theorem 1 explains why exact optimality of the complete family would be too strong.
* The large-sample result <https://github.com/1337isnot1337/solved-conjectures/pull/1725> and local-score result <https://github.com/1337isnot1337/solved-conjectures/pull/1819> have different hypotheses. The former requires growing samples. The latter imposes a representation by scores on blocks, with the error depending on the large blocks. Neither assumption is used here. The span condition of Erdős 616 concerns a different local test. I checked main c57339e94499b6ef6cde169aac0b8c9bb1e62614 and research c4a56f7c150c7a3f3c3d67314a3d5106be860de2.
* Searches by authors, the paper title, property (7,2), the problem number, the constants and the local transversal formulation did not locate a solution. The attempts at <https://erdosproblemaday.com/report/644> and <https://erdosproblems.ai/wiki/research/erdos_644/independent/fano_ground_set_and_coding_constructions> and the Open Math Agents reductions and proof fragments do not establish the unrestricted leading constant. For example <https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos644.erdos_644.parts.i.R1.H2.R1.H2.lean> assumes a local bound on the cover of large intersections. These are bounded searches.

## Verification

The proof is a written argument requiring no computation. In an earlier draft two independent Codex readers found an incorrect use of the Fano plane. Its list of seven triples had repeated pairs and admitted a two-coloring. The current proof eliminates this argument entirely. The second fixed arrangement in (1) was suggested by OpenAI Codex session 26 in that review. Exploring fractional assignments to four requests also helped find useful patterns. No completeness or output of that exploration is assumed.

The revised manuscript has Git blob 7eddb2b393f558b5b426bbb1ce33bcf6d7329639. On 27 December 2026 the session 26 reader checked both arrangements, the three interval exclusions, the choice of a maximal small intersection, all remaining capacities including the transfer of $`q`$, coverage of each kind of surviving pair and the rounding argument. No gap was found. In particular, in case II the two-request total is strictly below 51 when $`h>0`$ and strictly below 48 otherwise, and the length across all three requests is less than 76 when all of $`C_0`$ must be included.

An independent OpenAI Codex session 09 also read the complete revised proof at that blob. The reader checked the pair coverage, endpoints of the excluded intervals, small-intersection case, the two branches in case I and all capacities in case II including the extra single region. The reader confirmed that the earlier Fano step is no longer used and found no mathematical gap. Both readings were of the written proof.
